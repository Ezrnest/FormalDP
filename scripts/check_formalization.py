#!/usr/bin/env python
"""Build and audit every theorem in this project's explicitly named namespaces.

This checks proof placeholders, audit coverage, and actual transitive axioms.
It does not certify alignment with the manuscript or completeness of the formalization.
Run from the repository root with python3 scripts/check_formalization.py --lean-only.
"""
from pathlib import Path
import argparse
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


def source_theorems() -> set[str]:
    names = set()
    for path in [*sorted(ROOT.glob("*.lean")), *sorted((ROOT / "FormalDP").rglob("*.lean"))]:
        code = lean_code(path.read_text())
        if re.search(r"\b(sorry|admit|axiom)\b", code):
            raise ValueError(f"Proof placeholder or new axiom in {path.relative_to(ROOT)}")
        namespaces = []
        for line in code.splitlines():
            if match := re.match(r"\s*namespace\s+([\w.']+)\s*$", line):
                namespaces.append(match[1])
            elif match := re.match(r"\s*end\s+([\w.']+)\s*$", line):
                if namespaces and namespaces[-1] == match[1]:
                    namespaces.pop()
            elif match := re.match(
                r"\s*(private\s+)?(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+([\w.']+)",
                line,
            ):
                # Private helper lemmas are implementation details and do not
                # have stable names for the standalone #print axioms audit.
                # They still participate in the layout/placeholder checks
                # below, while only public declarations enter the audit set.
                if match[1] is None:
                    name = ".".join([*namespaces, match[2]])
                    if name in names:
                        raise ValueError(f"Duplicate theorem {name}")
                    names.add(name)
        # Fail closed if a new declaration style escapes this lightweight inventory.
        declarations = len(re.findall(r"\b(?:theorem|lemma)\s+[\w.']+", code))
        inventoried = len(re.findall(
            r"(?m)^\s*(?:private\s+)?(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+[\w.']+",
            code,
        ))
        if declarations != inventoried:
            raise ValueError(f"Unsupported theorem layout in {path.relative_to(ROOT)}")
    return names


def run(*args: str) -> str:
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True)
    output = result.stdout + result.stderr
    if result.returncode:
        raise RuntimeError(output)
    return output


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
        unexpected = set(filter(None, (x.strip() for x in dependencies.split(",")))) - ALLOWED_AXIOMS
        if unexpected:
            raise ValueError(f"Unapproved axioms for {name}: {sorted(unexpected)}")


def main() -> None:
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
    print(run(sys.executable, "scripts/check_architecture.py").strip())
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
    run("lake", "env", "lean", "tests/Downstream.lean")
    print("Downstream imports, Euclidean measures and privacy APIs checked.")
    output = build_axiom_report(build_output)
    validate_axiom_output(output, declarations)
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
