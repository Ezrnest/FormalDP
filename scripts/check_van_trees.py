#!/usr/bin/env python3
"""Check the van Trees paper index against the audited library and both reading guides.

Use --pages with pdftotext for printed headings and formula numbers. Use
--graph after generating the proof explorer to check the compiled proof paths.
Mathematical correspondence still requires review of the statements.
"""
from collections import Counter
from dataclasses import dataclass
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from build_proof_graph import source_fingerprint, table_cells
from check_formalization import ROOT, lean_code, source_theorems, validate_axiom_output
from check_manuscript_sources import active_files, strip_comments

TEX = "FedVanTrees_main.tex"
PDF = "papers/van-trees/FedVanTrees_main.pdf"
KINDS = {"Definition": "定义", "Example": "例", "Assumption": "假设", "Proposition": "命题",
         "Theorem": "定理", "Corollary": "推论", "Lemma": "引理"}
COUNTS = Counter(Definition=2, Example=3, Assumption=1, Proposition=11, Theorem=6,
                 Corollary=5, Lemma=4)
NUMBER = r"(?:(?:II|III|IV|[ABC])\.)?[1-9]\d*"
LOWER_ONLY = {"IV.3", "IV.6", "IV.7", "C.1"}
SECTION = "## van Trees 下界\n"
TOKEN = re.compile(r"`([^`]+)`")
ITEM = re.compile(r"`([^`]+)`（(" + "|".join(KINDS.values()) + r") (" + NUMBER + r")，第 (\d+) 页）")
LINK = re.compile(r"\[`([\w.]+)`\]\((FormalDP/[\w/]+\.lean)#L(\d+)\)")
FORMULA = re.compile(r"-- van Trees \(([1-9]\d*)\), p\. ([1-9]\d*)(?:, (eq:[\w-]+))?")


@dataclass(frozen=True)
class Equation:
    number: int
    page: int
    label: str | None
    theorem: str


def equations(text, audited):
    """Match the paper's numbered displays to the next active axiom command.

    A single theorem can justify multiple displays, e.g. (9) and (40).
    The first three displays in the protocol section have no TeX label.
    """
    refs, pending = [], []
    for line, code in zip(text.splitlines(), lean_code(text).splitlines(), strict=True):
        if line.startswith("-- van Trees ("):
            marker = FORMULA.fullmatch(line)
            if not marker:
                raise ValueError(f"Invalid van Trees equation reference {line}")
            pending.append(marker)
        elif pending:
            command = re.fullmatch(r"#print axioms (FormalDP\.[\w.]+)", code)
            if not command or command[1] not in audited:
                raise ValueError(f"Missing audited theorem for van Trees ({pending[0][1]})")
            refs.extend(Equation(int(m[1]), int(m[2]), m[3], command[1]) for m in pending)
            pending.clear()
    refs.sort(key=lambda r: r.number)
    if pending or [r.number for r in refs] != list(range(1, 50)):
        raise ValueError("Missing or repeated van Trees equation number")
    labels = {r.label for r in refs if r.label}
    if [r.number for r in refs if not r.label] != [1, 2, 3] or len(labels) != 46:
        raise ValueError("Missing or repeated van Trees equation label")
    return refs


def check_equation_entries(refs, entries):
    """Keep the proof references within the scope of the van Trees ledger."""
    names = {"FormalDP." + name for entry in entries for name in entry.names}
    for ref in refs:
        if ref.theorem not in names:
            raise ValueError(f"Equation ({ref.number}) refers outside the ledger to {ref.theorem}")


def check_equation_source(text, refs):
    text = strip_comments(text)
    displays = re.findall(r"\\begin\{equation\}(.*?)\\end\{equation\}", text, re.S)
    labels = [re.findall(r"\\label\{([^}]+)\}", display) for display in displays]
    if labels != [[r.label] if r.label else [] for r in refs]:
        raise ValueError("Numbered equation labels or order differ from the audited formulas")


def check_equation_pages(text, refs):
    # Layout mode keeps equation numbers at the end of the line even for
    # multi-line formulas. Raw mode also puts superscripts on separate lines.
    numbers = [(int(m[1]), page) for page, block in enumerate(text.split("\f"), 1)
               for line in block.splitlines() if (m := re.search(r" +\((\d+)\) *$", line))]
    if numbers != [(r.number, r.page) for r in refs]:
        raise ValueError("Printed equation numbers or pages differ from the audited formulas")


@dataclass(frozen=True)
class Entry:
    label: str
    kind: str
    number: str
    page: int
    names: tuple[str, ...]
    line: int

    @property
    def title(self):
        return f"{self.kind} {self.number}"

    def heading(self, chinese):
        if chinese:
            return f"{KINDS[self.kind]} {self.number}，第 {self.page} 页"
        return f"{self.title}, p. {self.page}"


def ledger(text):
    if text.count(SECTION) != 1:
        raise ValueError("Expected one van Trees section")
    start, body = text.split(SECTION)
    body = body.split("\n## ", 1)[0]
    entries = []
    kinds = {v: k for k, v in KINDS.items()}
    for line, row in enumerate(body.splitlines(), start.count("\n") + 2):
        if not row.startswith("|"):
            continue
        cells = table_cells(row)
        if len(cells) != 4:
            raise ValueError(f"Expected four columns at line {line}")
        if cells[1] == "状态" or set(cells[0]) <= {"-", ":", " "}:
            continue
        match = ITEM.fullmatch(cells[0])
        if not match:
            raise ValueError(f"Expected one label, kind, number and page at line {line}")
        label, kind, number, page = match.groups()
        status = {"定义": "已定义", "例": "已验证", "假设": "已形式化"}.get(kind, "已完成")
        if number in LOWER_ONLY:
            status += "（下界）"
        if cells[1] != status or not cells[3]:
            raise ValueError(f"Review status and scope for {label}")
        names = tuple(TOKEN.findall(cells[2]))
        if not names or not cells[2].startswith("`"):
            raise ValueError(f"Missing primary Lean theorem for {label}")
        names += tuple(TOKEN.findall(cells[3]))
        entries.append(Entry(label, kinds[kind], number, int(page), names, line))
    if len({e.label for e in entries}) != len(entries) or len({e.title for e in entries}) != len(entries):
        raise ValueError("Duplicate label or numbered object in the van Trees section")
    if Counter(e.kind for e in entries) != COUNTS:
        raise ValueError("Unexpected inventory of van Trees objects")
    return entries, body


def tex_objects(text):
    text = strip_comments(text)
    env = "|".join(k.lower() for k in KINDS)
    begins = re.findall(r"\\begin\{(" + env + r")\}", text)
    objects = re.findall(r"\\begin\{(" + env + r")\}(?:\[[^\n]*?\])?\s*\\label\{([^}]+)\}", text)
    if len(begins) != len(objects):
        raise ValueError("TeX statement without an immediate label")
    return [(kind.capitalize(), label) for kind, label in objects]


def check_source(directory, entries, body, pdf, refs=()):
    revisions = re.findall(r"`([a-f0-9]{40})`", body)
    digests = re.findall(r"`([a-f0-9]{64})`", body)
    if len(revisions) != 1 or len(digests) != 1:
        raise ValueError("--source requires a theorem map with a unique TeX revision and digest")
    revision, digest = revisions[0], digests[0]
    if active_files(directory, (TEX,)) != {TEX: digest}:
        raise ValueError("The active van Trees inputs differ from the ledger")
    source = (directory / TEX).read_bytes()
    committed = subprocess.check_output(["git", "-C", str(directory), "show", f"{revision}:{TEX}"])
    if committed != source:
        raise ValueError("The reviewed revision does not contain this TeX source")
    if tex_objects(source.decode()) != [(e.kind, e.label) for e in entries]:
        raise ValueError("TeX kinds or labels differ from the ledger in manuscript order")
    if refs:
        check_equation_source(source.decode(), refs)
    if (directory / Path(PDF).name).read_bytes() != pdf:
        raise ValueError("The source PDF differs from the bundled paper")


def pdf_headings(text):
    # The internal bookmark of A.4 points to the preceding page. Read the
    # actual heading at the start of the printed statement in raw text order.
    header = re.compile(r"^(" + "|".join(KINDS) + r") (" + NUMBER + r")(?: \(|\. )", re.M)
    return [(kind, number, i) for i, t in enumerate(text.split("\f"), 1)
            for kind, number in header.findall(t)]


def check_paper(entries, pages, refs=()):
    pdf = (ROOT / PDF).read_bytes()
    record = hashlib.sha256(pdf).hexdigest() + "  " + PDF.removeprefix("papers/")
    if (ROOT / "papers/SHA256SUMS").read_text().splitlines().count(record) != 1:
        raise ValueError("Unrecognized bundled van Trees PDF")
    if pages:
        text = subprocess.check_output(["pdftotext", "-raw", str(ROOT / PDF), "-"], text=True)
        if pdf_headings(text) != [(e.kind, e.number, e.page) for e in entries]:
            raise ValueError("Printed heading, order or starting page differs from the ledger")
        if refs:
            layout = subprocess.check_output(["pdftotext", "-layout", str(ROOT / PDF), "-"], text=True)
            check_equation_pages(layout, refs)
    return pdf


def check_guide(text, chinese, entries, audited):
    rows = [table_cells(row) for row in text.splitlines() if row.startswith("|") and PDF + "#page=" in row]
    if len(rows) != len(entries):
        raise ValueError(f"Expected {len(entries)} numbered van Trees links in the reading guide")
    anchors, order = {}, []
    for entry, cells in zip(entries, rows):
        expected = f"[{entry.heading(chinese)}]({PDF}#page={entry.page})"
        if len(cells) != 3 or cells[0] != expected or not cells[1]:
            raise ValueError(f"Check the PDF link for {entry.title}")
        links = LINK.findall(cells[2])
        names = tuple(name for name, _, _ in links)
        if not names or names != entry.names[:len(names)] or len(links) != cells[2].count("]("):
            raise ValueError(f"Check the Lean links for {entry.title}")
        order.append(names)
        for name, file, line in links:
            key = "FormalDP." + name
            if key not in audited:
                raise ValueError(f"Unlisted or unaudited entrypoint {key} for {entry.title}")
            if anchors.setdefault(key, (file, int(line))) != (file, int(line)):
                raise ValueError(f"Inconsistent link for {key}")
    return anchors, order


def check_locations(anchors):
    files = {}
    for key, (file, line) in anchors.items():
        if file not in files:
            files[file] = lean_code((ROOT / file).read_text()).splitlines()
        source = files[file]
        declaration = re.match(r"^theorem\s+([\w.]+)", source[line - 1]) if 0 < line <= len(source) else None
        if not declaration or not key.endswith("." + declaration[1]):
            raise ValueError(f"Stale Lean link for {key} at {file}#L{line}")


def proof_dependencies(nodes, symbols, start):
    """Traverse proof bodies only. Signatures do not prove a dependency."""
    seen, todo = set(), [start]
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        if key in nodes:
            todo.extend(symbols[i] for i in nodes[key]["valueDeps"])
    return seen


def check_graph(data, entries, anchors):
    if data["meta"]["sourceHash"] != source_fingerprint():
        raise ValueError("Stale proof graph. Run python scripts/build_proof_graph.py")
    nodes = {n["id"]: n for n in data["nodes"]}
    rows = [r for r in data["papers"] if r["regime"] == "vantrees"]
    if [r["line"] for r in rows] != [e.line for e in entries]:
        raise ValueError("Graph locations differ from the ledger")
    for entry, row in zip(entries, rows):
        names = {"FormalDP." + name for name in entry.names}
        if set(row["unresolved"]) - {entry.label} or names != set(row["declarations"]):
            raise ValueError(f"Unresolved graph reference in {entry.title}")
    for key, location in anchors.items():
        node = nodes[key]
        if node["kind"] != "theorem" or (node["module"].replace(".", "/") + ".lean", node["line"]) != location:
            raise ValueError(f"Graph declaration differs from the link for {key}")

    # Regression checks on proof routes, independent of title or file name.
    # A mere import of an estimator module does not count as using its proof.
    excluded = {"FormalDP.OneRound.achieves", "FormalDP.OneRound.Achieves.minimax_le",
                "FormalDP.federatedMinimaxRisk_le_const"}
    for key in anchors:
        used = proof_dependencies(nodes, data["symbols"], key)
        if excluded & used:
            raise ValueError(f"{key} uses an estimator construction: {sorted(excluded & used)}")
    for e in entries:
        name = "FormalDP." + e.names[0]
        used = proof_dependencies(nodes, data["symbols"], name)
        expected = set()
        if e.number.startswith(("IV.", "C.")):
            expected.update({"FormalDP.singleClient_matrix_zcdp_information",
                             "FormalDP.HasProductPosterior.fisher_eq_sum",
                             "FormalDP.c1Prior_vanTrees_observation_matrix"})
        if e.number in {"III.1", "III.2", "III.3", "III.4", "A.5", "B.2", "B.3"}:
            expected.update({"FormalDP.IndexedProtocol.observe_posterior",
                             "FormalDP.singleClient_matrix_zcdp_information"})
        if e.number == "III.4":
            expected.update({"FormalDP.RecordSample.exact_matrix_dual",
                             "FormalDP.RecordSample.Likelihood.AssumptionOne.identity_risk"})
        if e.number == "B.2":
            expected.update({"FormalDP.RecordSample.functional_dual_capped",
                             "FormalDP.RecordSample.Likelihood.vanTrees_trace"})
        if expected - used:
            raise ValueError(f"Inspect changed proof of {name}: {sorted(expected - used)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Check a TeX checkout when the index includes a source revision and digest")
    parser.add_argument("--pages", action="store_true", help="Verify actual PDF pages with pdftotext")
    parser.add_argument("--graph", action="store_true", help="Inspect a freshly built proof graph")
    parser.add_argument("--equations", action="store_true",
                        help="List equation numbers, pages, labels and Lean theorems")
    args = parser.parse_args()
    entries, body = ledger((ROOT / "notes/theorem-map.md").read_text())
    audited = source_theorems()
    validate_axiom_output((ROOT / "notes/axiom-audit.txt").read_text(), audited)
    refs = equations((ROOT / "FormalDP/Audit/All.lean").read_text(), audited)
    check_equation_entries(refs, entries)
    pdf = check_paper(entries, args.pages, refs)
    if args.source:
        check_source(args.source, entries, body, pdf, refs)
    en = check_guide((ROOT / "README.md").read_text(), False, entries, audited)
    zh = check_guide((ROOT / "README.zh-CN.md").read_text(), True, entries, audited)
    if en != zh:
        raise ValueError("Lean links differ between reading guides")
    anchors, _ = en
    check_locations(anchors)
    if args.graph:
        js = (ROOT / ".lake/proof-graph/data.js").read_text()
        check_graph(json.loads(js.removeprefix("window.PROOF_GRAPH=").rstrip(";\n")), entries, anchors)
    if args.equations:
        for ref in refs:
            print(f"({ref.number})\tp. {ref.page}\t{ref.label or '-'}\t{ref.theorem}")
    print(f"Checked {len(entries)} objects, {len(refs)} equation references, "
          f"{len(anchors)} linked Lean theorems and the bundled PDF.")
    if args.source:
        print("Source revision and PDF match.")
    if args.pages:
        print("Printed headings and equation pages match.")
    if args.graph:
        print("Compiled proof paths match.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
