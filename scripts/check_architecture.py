#!/usr/bin/env python
"""Check import boundaries, cycles, and independently usable library entrypoints."""
from pathlib import Path
import re

from check_formalization import lean_code

ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = {"Analysis", "LinearAlgebra", "Probability", "Statistics", "Privacy", "PrivateStatistics"}
FOUNDATIONS = {"Analysis", "LinearAlgebra", "Probability"}
PAPERS = {"Papers.PreciseEfficiency", "Papers.FiniteSample", "Papers.FederatedVanTrees"}
ALLOWED_LAYERS = {
    **{name: FOUNDATIONS for name in FOUNDATIONS},
    "Statistics": FOUNDATIONS | {"Statistics"},
    "Privacy": FOUNDATIONS | {"Privacy"},
    "PrivateStatistics": LIBRARIES,
    **{name: LIBRARIES | {name} for name in PAPERS},
}
ENTRYPOINTS = {"FormalDP", *(f"FormalDP.{name}" for name in ALLOWED_LAYERS)}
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


def layer_of(name: str) -> str:
    parts = name.split(".")
    if parts[0] != "FormalDP" or len(parts) < 2:
        raise ValueError(f"Unclassified source root: {name}")
    layer = ".".join(parts[1:3]) if parts[1] == "Papers" else parts[1]
    if layer not in ALLOWED_LAYERS:
        raise ValueError(f"Unclassified source module: {name}")
    return layer


def source_imports() -> dict[str, set[str]]:
    paths = [*ROOT.glob("*.lean"), *(ROOT / "FormalDP").rglob("*.lean")]
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace("/", "."): p for p in paths}
    header = re.compile(r"(?m)^[ \t]*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?"
                        r"(FormalDP(?:\.[\w']+)*|FormalDPAudit)[ \t]*$")
    return {name: set(header.findall(lean_code(path.read_text()))) for name, path in modules.items()}


def check_imports(imports: dict[str, set[str]]) -> None:
    """Check project-local imports, whether read from source or compiled modules."""
    modules = imports.keys()
    for name, dependencies in imports.items():
        for dependency in dependencies:
            if dependency not in modules:
                raise ValueError(f"Missing import: {name} -> {dependency}")
        if name in ENTRYPOINTS and any(d.startswith("FormalDP.Audit.") or d == "FormalDPAudit" for d in dependencies):
            raise ValueError(f"Mathematical entrypoint imports audit commands: {name}")
        if name in ENTRYPOINTS or name.startswith("FormalDP.Audit.") or name == "FormalDPAudit":
            continue
        layer = layer_of(name)
        for dependency in dependencies:
            check_paper_dependency(name, dependency)
            if dependency in ENTRYPOINTS:
                raise ValueError(f"Internal module imports an umbrella: {name} -> {dependency}")
            if dependency.startswith("FormalDP.Audit.") or dependency == "FormalDPAudit":
                raise ValueError(f"Library imports audit commands: {name} -> {dependency}")
            if layer_of(dependency) not in ALLOWED_LAYERS[layer]:
                raise ValueError(f"Import crosses layer boundary: {name} -> {dependency}")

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
        if entry != "FormalDP":
            allowed = ALLOWED_LAYERS[layer_of(entry)]
            for target in sorted(reachable):
                if target == "FormalDP" or layer_of(target) not in allowed:
                    raise ValueError(f"Entrypoint reaches forbidden layer: {entry} -> {target}")
        expected = {
            name for name in modules
            if name.startswith(entry + ".") and not name.startswith("FormalDP.Audit.")
        }
        if expected - reachable:
            raise ValueError(f"Unexported modules in {entry}: {sorted(expected - reachable)}")
    if imports.get("FormalDPAudit") != {"FormalDP.Audit.All"} or imports.get("FormalDP.Audit.All") != {"FormalDP"}:
        raise ValueError("Audit must have its own entrypoint above the complete library")


def check() -> dict[str, set[str]]:
    imports = source_imports()
    check_imports(imports)
    print(f"Architecture valid: {len(imports)} modules; shared libraries and paper topic boundaries valid.")
    return imports


if __name__ == "__main__":
    try:
        check()
    except ValueError as error:
        raise SystemExit(str(error)) from error
