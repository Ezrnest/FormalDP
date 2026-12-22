#!/usr/bin/env python
"""Build an offline proof explorer from the compiled Lean environment and ledger.

Usage: python scripts/build_proof_graph.py [--serve] [--port 8765]
The default output is .lake/proof-graph; no generated assets enter Git.
"""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
from datetime import datetime, timezone
import hashlib
import html
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ASSETS = ROOT / "tools/proof-graph"

# These are distinct from the manuscript list. A code topic can have no paper.
PAPER_MODULES = {
    "FiniteSample": ("FiniteSample", "finite"),
    "FederatedVanTrees": ("VanTrees", "vantrees"),
}

# Only public mathematical tables may become records or source excerpts.
# Match whole headings so that adding a new internal section is opt-in.
PAPER_SECTIONS = {
    "zcdp": {"主文", "补充材料"},
    "dp": {"现行 approximate DP 稿"},
    "vantrees": {"van Trees 下界"},
}


def run(*args: str) -> str:
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def topic(module: str) -> str:
    parts = module.split(".")
    if len(parts) >= 3 and parts[1] == "Papers" and parts[2] in PAPER_MODULES:
        return PAPER_MODULES[parts[2]][0]
    if len(parts) > 3 and parts[1:3] == ["Papers", "PreciseEfficiency"]:
        return parts[3]
    return parts[1] if len(parts) > 1 else "Overview"


def regime(module: str) -> str:
    """Classify by paper package, topic directory and named application families."""
    for package, (_, track) in PAPER_MODULES.items():
        base = f"FormalDP.Papers.{package}"
        if module == base or module.startswith(base + "."):
            return track
    prefix = "FormalDP.Papers.PreciseEfficiency."
    if not module.startswith(prefix):
        return "shared"
    parts = module.removeprefix(prefix).split(".")
    applications = ("BernoulliDP", "BinomialDP", "BoundedMeanDP", "CategoricalDP",
                    "GaussianDP", "LocationDP", "ScalarDP", "StratifiedBinary")
    if parts[0] == "Applications" and parts[-1].startswith(applications):
        return "dp"
    if "DP" in parts or parts[-1].startswith("DP") or parts[-1] == "ApproximateDP":
        return "dp"
    return "zcdp"


def source_fingerprint() -> str:
    paths = sorted([*(ROOT / "FormalDP").rglob("*.lean"), ROOT / "FormalDP.lean",
                    *(ROOT / p for p in ("notes/theorem-map.md", "lakefile.toml", "lake-manifest.json", "lean-toolchain"))])
    digest = hashlib.sha256()
    for path in paths:
        digest.update(str(path.relative_to(ROOT)).encode() + b"\0" + path.read_bytes())
    return digest.hexdigest()


def table_cells(line: str) -> list[str]:
    """Split Markdown tables, respecting code spans and escaped pipes."""
    cells, cell, ticks, i = [], [], 0, 0
    while i < len(line):
        char = line[i]
        if char == "\\" and i + 1 < len(line) and line[i + 1] == "|":
            cell.append("|")
            i += 2
            continue
        if char == "`":
            j = i
            while j < len(line) and line[j] == "`":
                j += 1
            width = j - i
            ticks = width if not ticks else (0 if ticks == width else ticks)
            cell.append(line[i:j])
            i = j
            continue
        if char == "|" and not ticks:
            cells.append("".join(cell).strip())
            cell = []
        else:
            cell.append(char)
        i += 1
    cells.append("".join(cell).strip())
    return cells[1:-1]


def suffix_index(names: list[str]) -> dict[str, set[str]]:
    result = defaultdict(set)
    for name in names:
        parts = name.split(".")
        for i in range(len(parts)):
            result[".".join(parts[i:])].add(name)
    return result


def read_papers(nodes: dict, modules: dict, text: str) -> list[dict]:
    decl_index = suffix_index(list(nodes))
    mod_index = suffix_index(list(modules))
    section, headers, papers = "", [], []
    track = None
    for line_no, line in enumerate(text.splitlines(), 1):
        if line.startswith("## "):
            section, headers = line[3:].strip(), []
            track = next((name for name, sections in PAPER_SECTIONS.items() if section in sections), None)
        if not track or not line.startswith("|"):
            continue
        cells = table_cells(line)
        # The current DP table maps groups of labels to entrypoints. Its rows
        # do not provide an independent completion status.
        if cells[1:2] == ["状态"] or cells == ["现稿位置和标签", "Lean 对应及范围"]:
            headers = cells
            continue
        if not headers or len(cells) < 2 or set(cells[0]) <= {"-", ":", " "}:
            continue
        status = cells[1] if headers[1] == "状态" else ""
        if len(cells) == len(headers):
            fields = dict(zip(headers, cells))
        else:
            # Some legacy entries span fewer or more cells than their header.
            # Keep their text without assigning it to the wrong field.
            fields = {"Details": " | ".join(cells[2:] if headers[1] == "状态" else cells[1:])}
        refs, module_refs, unresolved = set(), set(), set()
        for token in re.findall(r"`([^`]+)`", " ".join(cells)):
            token = token.removesuffix(".lean").replace("/", ".")
            exact = decl_index.get(token, set())
            mods = mod_index.get(token, set())
            if len(exact) == 1:
                refs.update(exact)
            elif len(mods) == 1:
                module_refs.update(mods)
            else:
                # The ledger also writes File.declaration and File.Namespace.declaration.
                # Accept only a unique match in the cited module.
                parts = token.split(".")
                matches = {d for i in range(1, len(parts))
                           for d in decl_index.get(".".join(parts[i:]), ())
                           if nodes[d]["module"] in mod_index.get(".".join(parts[:i]), ())}
                if len(matches) == 1:
                    refs.update(matches)
                else:
                    unresolved.add(token)
        module_refs.update(nodes[n]["module"] for n in refs)
        identity = section + "\0" + cells[0]
        ident = "paper:" + hashlib.sha256(identity.encode()).hexdigest()[:16]
        if any(p["id"] == ident for p in papers):
            raise ValueError(f"Duplicate ledger identity in {section}: {cells[0]}")
        # A few rows in the original main/supplement tables explicitly cover DP.
        paper_regime = "dp" if track == "zcdp" and re.search(r"\bDP\b", cells[0]) else track
        papers.append({"id": ident, "label": cells[0].replace("`", ""), "regime": paper_regime,
                       "section": section, "status": status, "line": line_no,
                       "fields": fields, "declarations": sorted(refs),
                       "modules": sorted(module_refs), "unresolved": sorted(unresolved),
                       "topic": paper_regime})
    return papers


def paper_edges(papers: list[dict], nodes: dict) -> list[dict]:
    """Project real declaration paths onto explicitly named ledger theorems.

    Module-only associations are never promoted to theorem dependencies. Stop at
    the next named theorem, retaining one shortest witness for each drawn edge.
    """
    owners = defaultdict(set)
    for p in papers:
        for n in p["declarations"]:
            if nodes[n]["kind"] == "theorem":
                owners[n].add(p["id"])
    result = []
    for p in papers:
        seeds = [n for n in p["declarations"] if n in owners]
        seen, found = set(seeds), set()
        queue = deque((s, [s]) for s in seeds)
        while queue:
            current, path = queue.popleft()
            for dep in nodes[current]["deps"]:
                if dep not in nodes or dep in seen:
                    continue
                seen.add(dep)
                witness = path + [dep]
                targets = owners.get(dep, set()) - {p["id"]}
                if targets:
                    for target in sorted(targets - found):
                        result.append({"source": target, "target": p["id"],
                                       "witness": list(reversed(witness))})
                    found.update(targets)
                else:
                    queue.append((dep, witness))
    return result


def source_page(path: Path, destination: Path, include_lines: set[int] | None = None) -> None:
    lines = path.read_text().splitlines()
    rendered = "\n".join(f'<div id="L{i}"><a href="#L{i}">{i}</a> {html.escape(line)}</div>'
                         for i, line in enumerate(lines, 1) if include_lines is None or i in include_lines)
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text('<!doctype html><meta charset="utf-8"><title>' +
                          html.escape(str(path.relative_to(ROOT))) + '</title><style>'
                          'body{background:#fafbf8;color:#223c38;font:14px/1.65 monospace;padding:24px}'
                          'div{white-space:pre-wrap;overflow-wrap:anywhere}a{color:#889b95;display:inline-block;'
                          'width:48px;text-align:right;text-decoration:none}div:target{background:#fff0ab}'
                          '</style>' + rendered)


def assemble(raw: dict, output: Path) -> dict:
    nodes = {n["id"]: n for n in raw["nodes"]}
    modules = {m["id"]: m for m in raw["modules"]}
    for n in nodes.values():
        n["deps"] = sorted(set(n["typeDeps"] + n["valueDeps"]) - {n["id"]})
        n["topic"] = topic(n["module"])
        n["regime"] = regime(n["module"])
        n["generated"] = n["internal"] or n["line"] is None or n["kind"] in {"constructor", "recursor"}
    for m in modules.values():
        m["topic"] = topic(m["id"])
        m["regime"] = regime(m["id"])
        m["path"] = m["id"].replace(".", "/") + ".lean"
        m["count"] = sum(n["module"] == m["id"] and not n["generated"] for n in nodes.values())
        m["aggregate"] = not m["count"]
        source_page(ROOT / m["path"], output / "source" / (m["path"] + ".html"))
    ledger = (ROOT / "notes/theorem-map.md").read_text()
    papers = read_papers(nodes, modules, ledger)
    source_page(ROOT / "notes/theorem-map.md", output / "source/notes/theorem-map.md.html",
                {p["line"] for p in papers})
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    mathlib_path = str((ROOT / mathlib["dir"]).resolve()) if mathlib["type"] == "path" else str(ROOT / ".lake/packages/mathlib")
    metadata = {
        "generatedAt": datetime.now(timezone.utc).isoformat(),
        "sourceHash": source_fingerprint(), "lean": (ROOT / "lean-toolchain").read_text().strip(),
        "mathlib": run("git", "-C", mathlib_path, "rev-parse", "HEAD"),
        "mathlibDirty": bool(run("git", "-C", mathlib_path, "status", "--porcelain")),
        "ledger": "notes/theorem-map.md", "schema": 2,
        "edgeMeaning": "dependency → user; declaration type/value references; not tactic execution traces",
    }
    return {"meta": metadata, "nodes": list(nodes.values()), "modules": list(modules.values()),
            "externals": raw["externals"], "papers": papers, "paperEdges": paper_edges(papers, nodes)}


def encode_graph(data: dict) -> dict:
    """Intern repeated full Lean names; the browser restores them on load."""
    symbols = sorted({d for n in data["nodes"] for field in ("deps", "typeDeps", "valueDeps") for d in n[field]})
    indices = {s: i for i, s in enumerate(symbols)}
    for node in data["nodes"]:
        for field in ("deps", "typeDeps", "valueDeps"):
            node[field] = [indices[d] for d in node[field]]
    data["symbols"] = symbols
    return data


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--serve", action="store_true", help="Serve on loopback after generating")
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()
    initial_fingerprint = source_fingerprint()
    print("Building the mathematical library…", flush=True)
    subprocess.run(["lake", "build", "FormalDP"], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    output = ROOT / ".lake/proof-graph"
    output.parent.mkdir(exist_ok=True)
    # Stage a complete snapshot so a failed extraction cannot leave half-written data.
    with tempfile.TemporaryDirectory(prefix="proof-graph-", dir=output.parent) as work:
        stage = Path(work)
        raw_path = stage / "raw.json"
        print("Reading compiled declarations and proof bodies…", flush=True)
        subprocess.run(["lake", "env", "lean", "--run", "scripts/ExportProofGraph.lean", str(raw_path)],
                       cwd=ROOT, check=True)
        raw = json.loads(raw_path.read_text())
        raw_path.unlink()
        print("Linking the paper ledger and source locations…", flush=True)
        data = assemble(raw, stage)
        if source_fingerprint() != initial_fingerprint:
            raise RuntimeError("Mathematical sources or ledger changed during generation; please rerun.")
        for path in ASSETS.iterdir():
            if path.is_dir():
                shutil.copytree(path, stage / path.name)
            else:
                shutil.copy2(path, stage / path.name)
        (stage / "data.js").write_text("window.PROOF_GRAPH=" + json.dumps(encode_graph(data), ensure_ascii=False,
                                                                        separators=(",", ":")) + ";\n")
        (stage / "snapshot.json").write_text(json.dumps(data["meta"], indent=2))
        if output.exists():
            shutil.rmtree(output)
        shutil.move(str(stage), str(output))
    print(f"Ready: {output.relative_to(ROOT)}/index.html", flush=True)
    print(f"{len(data['modules'])} modules; {len(data['nodes'])} declarations; {len(data['papers'])} ledger objects.", flush=True)
    if args.serve:
        from functools import partial
        from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
        server = ThreadingHTTPServer(("127.0.0.1", args.port),
                                     partial(SimpleHTTPRequestHandler, directory=str(output)))
        print(f"Open http://127.0.0.1:{args.port}", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
        finally:
            server.server_close()


if __name__ == "__main__":
    main()
