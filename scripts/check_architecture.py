#!/usr/bin/env python
"""Check import boundaries, cycles, and independently usable library entrypoints."""
from pathlib import Path
import re

from check_formalization import lean_code

ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = {"Analysis", "LinearAlgebra", "Probability", "Statistics", "Privacy", "PrivateStatistics"}
FOUNDATIONS = {"Analysis", "LinearAlgebra", "Probability"}
ENTRYPOINTS = {
    "FormalDP", *(f"FormalDP.{name}" for name in LIBRARIES),
    "FormalDP.Papers.PreciseEfficiency", "FormalDP.Papers.FiniteSample", "FormalDP.Papers.FederatedVanTrees",
}
PAPER = "FormalDP.Papers.PreciseEfficiency."
PAPER_DEPENDENCIES = {
    "Setup": {"Setup", "Geometry"},
    "Geometry": {"Geometry"},
    "Reductions": {"Reductions", "Geometry"},
    "Contraction": {"Contraction", "Reductions", "Geometry"},
    "LowerBounds": {"LowerBounds", "Contraction", "Setup", "Geometry"},
    "UpperBounds": {"UpperBounds", "Setup", "Geometry"},
    "Efficiency": {"Efficiency", "LowerBounds", "UpperBounds", "Setup", "Geometry"},
    "Extensions": {"Extensions", "Efficiency", "UpperBounds", "Setup", "Geometry"},
}


def check_paper_dependency(name: str, dependency: str) -> None:
    """Keep common interfaces below theorem assembly and applications."""
    if not name.startswith(PAPER):
        return
    topic = name.removeprefix(PAPER).split(".")[0]
    if topic not in PAPER_DEPENDENCIES and topic != "Applications":
        raise ValueError(f"Unclassified paper module: {name}")
    if not dependency.startswith(PAPER):
        return
    target = dependency.removeprefix(PAPER).split(".")[0]
    if topic == "Applications":
        return
    # Compact target efficiency combines the nonlinear local target theorem
    # with its upper bound; the ordinary efficiency core stays independent.
    if (name == PAPER + "Efficiency.Compact.Target" and
            dependency == PAPER + "Extensions.DifferentiableTarget"):
        return
    if target not in PAPER_DEPENDENCIES[topic]:
        raise ValueError(f"Paper dependency crosses responsibility boundary: {name} -> {dependency}")


def check() -> None:
    paths = [*ROOT.glob("*.lean"), *(ROOT / "FormalDP").rglob("*.lean")]
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace("/", "."): p for p in paths}
    imports = {
        name: set(re.findall(r"(?m)^import (FormalDP(?:\.[\w.]+)?|FormalDPAudit)\s*$", lean_code(path.read_text())))
        for name, path in modules.items()
    }
    for name, dependencies in imports.items():
        for dependency in dependencies:
            if dependency not in modules:
                raise ValueError(f"Missing import: {name} -> {dependency}")
        if name in ENTRYPOINTS and any(d.startswith("FormalDP.Audit.") or d == "FormalDPAudit" for d in dependencies):
            raise ValueError(f"Mathematical entrypoint imports audit commands: {name}")
        if name in ENTRYPOINTS or name.startswith("FormalDP.Audit.") or name == "FormalDPAudit":
            continue
        if "." not in name:
            raise ValueError(f"Unclassified source root: {name}")
        layer = name.split(".")[1]
        if layer not in LIBRARIES | {"Papers"}:
            raise ValueError(f"Unclassified source module: {name}")
        for dependency in dependencies:
            check_paper_dependency(name, dependency)
            if dependency in ENTRYPOINTS:
                raise ValueError(f"Internal module imports an umbrella: {name} -> {dependency}")
            target = dependency.split(".")[1] if "." in dependency else dependency
            if target == "Audit" or dependency == "FormalDPAudit":
                raise ValueError(f"Library imports audit commands: {name} -> {dependency}")
            if layer != "Papers" and target == "Papers":
                raise ValueError(f"Shared library imports the paper: {name} -> {dependency}")
            if layer in FOUNDATIONS and target not in FOUNDATIONS:
                raise ValueError(f"Foundation imports an applied layer: {name} -> {dependency}")
            if layer in {"Statistics", "Privacy"} and target == "PrivateStatistics":
                raise ValueError(f"Basic theory imports the private-statistics bridge: {name} -> {dependency}")
            if layer == "Privacy" and target == "Statistics":
                raise ValueError(f"Privacy theory imports statistical regularity: {name} -> {dependency}")

    completed, active = set(), set()

    def visit(name: str) -> None:
        if name in active:
            raise ValueError(f"Cyclic import through {name}")
        if name in completed:
            return
        active.add(name)
        for dependency in imports[name]:
            visit(dependency)
        active.remove(name)
        completed.add(name)

    for name in modules:
        visit(name)

    for entry in ENTRYPOINTS:
        if entry not in modules:
            raise ValueError(f"Missing library entrypoint: {entry}")
        reachable = set()

        def collect(name: str) -> None:
            if name in reachable:
                return
            reachable.add(name)
            for dependency in imports[name]:
                collect(dependency)

        collect(entry)
        expected = {
            name for name in modules
            if name.startswith(entry + ".") and not name.startswith("FormalDP.Audit.")
        }
        if expected - reachable:
            raise ValueError(f"Unexported modules in {entry}: {sorted(expected - reachable)}")
    if imports["FormalDPAudit"] != {"FormalDP.Audit.All"} or imports["FormalDP.Audit.All"] != {"FormalDP"}:
        raise ValueError("Audit must have its own entrypoint above the complete library")
    print(f"Architecture valid: {len(modules)} modules; shared libraries and paper topic boundaries valid.")


if __name__ == "__main__":
    try:
        check()
    except ValueError as error:
        raise SystemExit(str(error)) from error
