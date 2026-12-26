#!/usr/bin/env python
"""Build the library and audit its named and compiled theorem declarations.

This checks proof placeholders, audit coverage, and actual transitive axioms.
It does not certify alignment with the manuscript or completeness of the formalization.
Run from the repository root with python3 scripts/check_formalization.py --lean-only.
"""
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def lean_code(text: str) -> str:
    """Blank comments (including nested ones) and strings, preserving line numbers."""
    out = list(text)
    index, depth, quoted = 0, 0, False
    while index < len(text):
        pair = text[index:index + 2]
        if depth:
            if pair == "/-":
                depth += 1
            elif pair == "-/":
                depth -= 1
            else:
                out[index] = "\n" if text[index] == "\n" else " "
                index += 1
                continue
            out[index:index + 2] = "  "
            index += 2
        elif quoted:
            if text[index] == '"':
                quoted = False
            elif text[index] == "\\":
                out[index] = " "
                index += 1
            if index < len(text):
                out[index] = "\n" if text[index] == "\n" else " "
            index += 1
        elif pair == "/-":
            depth = 1
            out[index:index + 2] = "  "
            index += 2
        elif pair == "--":
            stop = text.find("\n", index)
            if stop == -1:
                stop = len(text)
            out[index:stop] = " " * (stop - index)
            index = stop
        elif text[index] == '"':
            quoted = True
            out[index] = " "
            index += 1
        else:
            index += 1
    if depth or quoted:
        raise ValueError("Unterminated Lean comment or string")
    return "".join(out)


def checked_source(path: Path) -> str:
    code = lean_code(path.read_text())
    if re.search(r"\b(sorry|admit|axiom)\b", code):
        raise ValueError(f"Proof placeholder or new axiom in {path.relative_to(ROOT)}")
    return code


# Scan the same command stream for inventory and coverage. Lean allows
# whitespace, including comments and line breaks, before a declaration name.
DECLARATION = re.compile(
    r"(?m)^[ \t]*(?:(?P<scope>namespace|end)[ \t]+(?P<scope_name>[\w.']+)[ \t]*$"
    r"|(?:@\[[^\]]+\]\s*)?(?P<private>private\s+)?(?:@\[[^\]]+\]\s*)?"
    r"(?:theorem|lemma)\s+(?P<name>[\w.']+)(?=[\s:({\[⦃]|$))"
)


def source_theorems() -> set[str]:
    names = set()
    for path in [*sorted(ROOT.glob("*.lean")), *sorted((ROOT / "FormalDP").rglob("*.lean"))]:
        code = checked_source(path)
        namespaces = []
        inventoried = 0
        for match in DECLARATION.finditer(code):
            if match["scope"] == "namespace":
                namespaces.append(match["scope_name"])
            elif match["scope"] == "end":
                if namespaces and namespaces[-1] == match["scope_name"]:
                    namespaces.pop()
            else:
                inventoried += 1
                # Private helpers have no stable name for the standalone audit.
                if match["private"]:
                    continue
                name = ".".join([*namespaces, match["name"]])
                if name in names:
                    raise ValueError(f"Duplicate theorem {name}")
                names.add(name)
        # Fail closed if a new declaration style escapes this lightweight inventory.
        declarations = len(re.findall(r"\b(?:theorem|lemma)\b", code))
        if declarations != inventoried:
            raise ValueError(f"Unsupported theorem layout in {path.relative_to(ROOT)}")
    return names


def run(*args: str) -> str:
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True)
    output = result.stdout + result.stderr
    if result.returncode:
        raise RuntimeError(output)
    return output


def check_downstream() -> None:
    tests = ROOT / "tests"
    for path in [tests / "Downstream.lean", *sorted(tests.glob("Focused*.lean"))]:
        checked_source(path)
        run("lake", "env", "lean", "-DwarningAsError=true", path.relative_to(ROOT).as_posix())


AXIOM_RECORD = r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"


def build_axiom_report(build_output: str) -> str:
    """Keep only the actual #print results emitted by the audit module in lake build."""
    header = r"^info: FormalDP/Audit/All\.lean:\d+:\d+: "
    return "".join(m[1] + "\n" for m in re.finditer(header + "(" + AXIOM_RECORD + ")",
                                                    build_output, re.MULTILINE))


def validate_axiom_output(output: str, declarations: set[str]) -> None:
    """Accept both Lean audit formats while rejecting missing or unsafe records."""
    records = re.findall(AXIOM_RECORD, output)
    if len(records) != len(declarations) or {name for name, _ in records} != declarations:
        raise ValueError("Incomplete or duplicate actual axiom output")
    for name, dependencies in records:
        check_axioms(name, {x.strip() for x in dependencies.split(",") if x.strip()})


def check_axioms(name: str, dependencies: set[str]) -> None:
    unexpected = dependencies - ALLOWED_AXIOMS
    if unexpected:
        raise ValueError(f"Unapproved axioms for {name}: {sorted(unexpected)}")


def environment_records(report: dict, key: str) -> dict[str, set[str]]:
    rows = report.get(key)
    if not isinstance(rows, list):
        raise ValueError(f"Missing compiled {key}")
    result = {}
    for row in rows:
        if (not isinstance(row, list) or len(row) != 2 or not isinstance(row[0], str)
                or not isinstance(row[1], list) or not all(isinstance(x, str) for x in row[1])):
            raise ValueError(f"Invalid compiled {key} record")
        name, dependencies = row
        if name in result:
            raise ValueError(f"Duplicate compiled {key} record: {name}")
        result[name] = set(dependencies)
    return result


def validate_environment(output: str, imports: dict[str, set[str]], declarations: set[str]) -> int:
    """Compare all library edges and audit every theorem visible in the compiled environment."""
    prefix = "FormalDP.environment "
    reports = [line[len(prefix):] for line in output.splitlines() if line.startswith(prefix)]
    if len(reports) != 1:
        raise ValueError("Expected exactly one compiled environment report")
    report = json.loads(reports[0])
    if not isinstance(report, dict):
        raise ValueError("Invalid compiled environment report")
    compiled = environment_records(report, "modules")
    # The standalone inspection imports the library, never the two audit roots.
    expected = imports.keys() - {"FormalDPAudit", "FormalDP.Audit.All"}
    if expected != compiled.keys():
        raise ValueError(f"Compiled module mismatch: missing {sorted(expected - compiled.keys())}, "
                         f"extra {sorted(compiled.keys() - expected)}")
    for name, deps in compiled.items():
        if deps != imports[name]:
            raise ValueError(f"Compiled import mismatch in {name}: missing {sorted(imports[name] - deps)}, "
                             f"extra {sorted(deps - imports[name])}")
    theorems = environment_records(report, "theorems")
    missing = declarations - theorems.keys()
    if missing:
        raise ValueError(f"Missing compiled audit targets: {sorted(missing)}")
    for name, dependencies in theorems.items():
        check_axioms(name, dependencies)
    return len(theorems)


def main() -> None:
    from check_architecture import check as check_architecture

    parser = argparse.ArgumentParser(description=__doc__)
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--require-source-match", action="store_true",
                         help="Require all four efficiency sources to match the reviewed snapshot")
    sources.add_argument("--lean-only", action="store_true",
                         help="Build and audit Lean without reading external manuscript sources")
    args = parser.parse_args()
    print(run(sys.executable, "-m", "unittest", "discover", "-s", "scripts",
              "-p", "test_verification_inputs.py", "-q").strip(), flush=True)
    print(run(sys.executable, "scripts/check_dependencies.py").strip(), flush=True)
    if args.lean_only or (not args.require_source_match and not (ROOT / "notes/main-source-snapshot.json").exists()):
        print("Lean-only audit: manuscript correspondence was not checked.", flush=True)
    else:
        source_args = [] if args.require_source_match else ["--report-only"]
        print(run(sys.executable, "scripts/check_manuscript_sources.py", *source_args).strip(), flush=True)
    imports = check_architecture()
    declarations = source_theorems()
    audit = lean_code((ROOT / "FormalDP/Audit/All.lean").read_text())
    targets = re.findall(r"(?m)^#print axioms ([\w.']+)$", audit)
    if len(targets) != len(set(targets)):
        raise ValueError("Duplicate axiom audit targets")
    if set(targets) != declarations:
        raise ValueError(f"Missing audits: {sorted(declarations - set(targets))}; "
                         f"unknown targets: {sorted(set(targets) - declarations)}")
    build_output = run("lake", "build")
    print(build_output.splitlines()[-1])
    check_downstream()
    print("Downstream imports, Euclidean measures and privacy APIs checked.")
    output = build_axiom_report(build_output)
    validate_axiom_output(output, declarations)
    environment = run("lake", "env", "lean", "-DwarningAsError=true", "scripts/CheckEnvironment.lean")
    count = validate_environment(environment, imports, declarations)
    print(f"Compiled library imports match. Axioms checked for {count} theorems including generated declarations.")
    (ROOT / "notes/axiom-audit.txt").write_text(output)
    if (ROOT / ".git").exists():
        run("git", "diff", "--check")
    print(f"All {len(declarations)} theorems covered; only approved foundational axioms.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
