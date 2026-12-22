#!/usr/bin/env python
"""Compare active TeX inputs with the reviewed snapshot, without refreshing it.

This inventories literal input/include commands, not arbitrary TeX execution.
Unsupported include forms fail closed. Hash equality establishes source identity,
not mathematical coverage; a refreshed snapshot still requires semantic review.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CONTEXTS = ("CDP_Cons.tex", "Supp_CDP_Cons.tex", "Efficiency_under_DP.tex", "Supp_DP_Cons.tex")
COMMAND = re.compile(r"\\(?:input|include|includeonly|import|subimport|InputIfFileExists)\b")
LITERAL = re.compile(r"\s*\{([^{}\\#]+)\}")


def strip_comments(text: str) -> str:
    return "\n".join(strip_line_comment(line) for line in text.splitlines())


def strip_line_comment(line: str) -> str:
    for i, char in enumerate(line):
        if char == "%":
            backslashes, j = 0, i - 1
            while j >= 0 and line[j] == "\\":
                backslashes, j = backslashes + 1, j - 1
            if backslashes % 2 == 0:
                return line[:i]
    return line


def safe_path(project: Path, relative: str) -> Path:
    path = Path(relative)
    if path.is_absolute():
        raise ValueError(f"Absolute source path: {relative}")
    result = (project / path).resolve()
    result.relative_to(project)
    return result


def active_files(project: Path, contexts=CONTEXTS) -> dict[str, str]:
    project = project.resolve()
    files: dict[str, str] = {}
    visiting: set[Path] = set()

    def visit(path: Path) -> None:
        name = path.relative_to(project).as_posix()
        if path in visiting:
            raise ValueError(f"Cyclic TeX input: {name}")
        if name in files:
            return
        visiting.add(path)
        data = path.read_bytes()
        source = strip_comments(data.decode("utf-8"))
        for command in COMMAND.finditer(source):
            if command.group() not in (r"\input", r"\include"):
                raise ValueError(f"Unsupported source selection {command.group()} in {name}")
            match = LITERAL.match(source, command.end())
            if match is None:
                raise ValueError(f"Nonliteral TeX input in {name}")
            included = match[1].strip()
            if not Path(included).suffix:
                included += ".tex"
            target = safe_path(project, included)
            if not target.is_file():
                target = safe_path(project, (path.parent.relative_to(project) / included).as_posix())
            visit(target)
        visiting.remove(path)
        files[name] = hashlib.sha256(data).hexdigest()

    for context in contexts:
        visit(safe_path(project, context))
    return files


def compare_sources(project: Path, snapshot: dict, contexts=CONTEXTS) -> dict:
    project = project.resolve()
    reviewed_contexts = snapshot.get("contexts", [snapshot.get("context")])
    if (not isinstance(reviewed_contexts, list) or not reviewed_contexts
            or any(not isinstance(c, str) for c in reviewed_contexts)):
        raise ValueError("Invalid snapshot contexts")
    for context in reviewed_contexts:
        safe_path(project, context)
    reviewed = {}
    for entry in snapshot["files"]:
        name, digest = entry["path"], entry["sha256"]
        safe_path(project, name)
        if name in reviewed or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid or duplicate source fingerprint: {name}")
        reviewed[name] = digest
    if not reviewed:
        raise ValueError("Empty source snapshot")
    current = active_files(project, contexts)
    changed = sorted(p for p in reviewed.keys() & current.keys() if reviewed[p] != current[p])
    removed = sorted(reviewed.keys() - current.keys())
    added = sorted(current.keys() - reviewed.keys())
    unreviewed = sorted(set(contexts) - set(reviewed_contexts))
    return {"matched": not (changed or removed or added or unreviewed),
            "snapshot_date": snapshot.get("date"), "active_file_count": len(current),
            "changed": changed, "removed": removed, "added": added,
            "unreviewed_contexts": unreviewed}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path)
    parser.add_argument("--snapshot", type=Path, default=ROOT / "notes/main-source-snapshot.json")
    parser.add_argument("--report-only", action="store_true",
                        help="Report unverified sources without failing the Lean-only audit")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        snapshot = json.loads(args.snapshot.read_text())
        project = args.project or ROOT / snapshot["manuscript_project"]
        report = compare_sources(project, snapshot)
    except (ValueError, KeyError, OSError) as error:
        report = {"matched": False, "error": str(error)}
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    elif report["matched"]:
        print(f"Manuscript fingerprints match: {report['active_file_count']} active files; "
              "semantic coverage remains a separate audit.")
    else:
        print("Manuscript correspondence UNVERIFIED: " + (report.get("error") or
              f"{len(report['changed'])} changed, {len(report['added'])} added, "
              f"{len(report['removed'])} removed files; "
              f"{len(report['unreviewed_contexts'])} contexts outside the reviewed snapshot."))
        if not args.json:
            for key in ("changed", "unreviewed_contexts"):
                if report.get(key):
                    print(f"  {key}: {', '.join(report[key])}")
    if not report["matched"] and not args.report_only:
        sys.exit(1)


if __name__ == "__main__":
    main()
