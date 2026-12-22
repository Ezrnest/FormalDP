"""Regression tests for the federated paper index, PDF and proof links."""
from dataclasses import replace
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_van_trees as vt


class ManuscriptTests(unittest.TestCase):
    def setUp(self):
        self.text = (vt.ROOT / "notes/theorem-map.md").read_text()
        self.entries, _ = vt.ledger(self.text)

    def test_labels_include_only_active_statements(self):
        source = r"""
            % \begin{theorem}\label{old}
            \begin{theorem}[Risk bound] % a comment
              \label{thm:lower}
              \begin{equation}\label{eq:risk}
            \begin{corollary}\label{cor:rate}
        """
        self.assertEqual(vt.tex_objects(source),
                         [("Theorem", "thm:lower"), ("Corollary", "cor:rate")])
        with self.assertRaisesRegex(ValueError, "immediate label"):
            vt.tex_objects(source.replace(r"\label{thm:lower}", ""))

    def test_missing_and_repeated_rows(self):
        row = self.text.splitlines()[self.entries[0].line - 1]
        for new in ("", row + "\n" + row):
            with self.subTest(row=new), self.assertRaises(ValueError):
                vt.ledger(self.text.replace(row, new))

    def test_lower_only_status(self):
        e = next(e for e in self.entries if e.number == "IV.6")
        row = self.text.splitlines()[e.line - 1]
        with self.assertRaisesRegex(ValueError, "status"):
            vt.ledger(self.text.replace(row, row.replace("已完成（下界）", "已完成")))

    def test_pdf_headings_use_actual_pages(self):
        text = "Corollary A.4 is on the next page.\fCorollary A.4 (Scores).\nLemma A.5. Bound"
        self.assertEqual(vt.pdf_headings(text), [("Corollary", "A.4", 2), ("Lemma", "A.5", 2)])
        entries = [vt.Entry("cor:score", "Corollary", "A.4", 2, (), 1),
                   vt.Entry("lem:bound", "Lemma", "A.5", 2, (), 2)]
        with patch.object(vt.subprocess, "check_output", return_value=text):
            vt.check_paper(entries, True)
            for wrong in (entries[::-1], [replace(entries[0], page=1), entries[1]],
                          [entries[0], replace(entries[1], kind="Theorem")]):
                with self.subTest(rows=wrong), self.assertRaisesRegex(ValueError, "Printed heading"):
                    vt.check_paper(wrong, True)

    def test_source_bundle_and_revision(self):
        entry = self.entries[0]
        with self.assertRaisesRegex(ValueError, "unique TeX revision"):
            vt.check_source(Path("."), [entry], "", b"example")
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            tex = folder / vt.TEX
            tex.write_text(r"\begin{definition}\label{" + entry.label + "}")
            digest = vt.active_files(folder, [vt.TEX])[vt.TEX]
            body = "`" + "a" * 40 + "` `" + digest + "`"
            pdf = b"example"
            (folder / Path(vt.PDF).name).write_bytes(pdf)
            with patch.object(vt.subprocess, "check_output", return_value=tex.read_bytes()) as show:
                vt.check_source(folder, [entry], body, pdf)
                with self.assertRaisesRegex(ValueError, "bundled paper"):
                    vt.check_source(folder, [entry], body, b"other")
                with self.assertRaisesRegex(ValueError, "kinds or labels"):
                    vt.check_source(folder, [replace(entry, label="different")], body, pdf)
                show.return_value = b"old"
                with self.assertRaisesRegex(ValueError, "revision"):
                    vt.check_source(folder, [entry], body, pdf)
                tex.write_text("changed")
                with self.assertRaisesRegex(ValueError, "active"):
                    vt.check_source(folder, [entry], body, pdf)


class EquationTests(unittest.TestCase):
    def setUp(self):
        self.text = (vt.ROOT / "FormalDP/Audit/All.lean").read_text()
        self.audited = {line.split()[-1] for line in self.text.splitlines()
                        if line.startswith("#print axioms ")}
        self.refs = vt.equations(self.text, self.audited)

    def test_same_proof_for_the_two_ky_fan_formulas(self):
        self.assertEqual(self.refs[8].theorem, "FormalDP.fractionalKyFan_floor")
        self.assertEqual(self.refs[39].theorem, self.refs[8].theorem)
        self.assertEqual(self.refs[48].label, "eq:app-functional-common-one-curve-information-bound")

    def test_equations_reference_the_van_trees_ledger(self):
        entries, _ = vt.ledger((vt.ROOT / "notes/theorem-map.md").read_text())
        vt.check_equation_entries(self.refs, entries)
        with self.assertRaisesRegex(ValueError, "outside the ledger"):
            vt.check_equation_entries(self.refs, [e for e in entries if e.number != "II.2"])

    def test_missing_repeated_or_inactive_equation_reference(self):
        first = "-- van Trees (1), p. 5\n"
        cmd = "#print axioms " + self.refs[0].theorem
        for bad in (self.text.replace(first, ""), self.text.replace(first, first + first),
                    self.text.replace(cmd, "-- " + cmd), self.text + first,
                    self.text.replace(self.refs[8].label, self.refs[39].label)):
            with self.assertRaises(ValueError):
                vt.equations(bad, self.audited)
        with self.assertRaisesRegex(ValueError, "audited theorem"):
            vt.equations(self.text, self.audited - {self.refs[0].theorem})

    def test_source_includes_unlabelled_equations(self):
        refs = self.refs[:4]
        formula = r"\begin{equation}x\end{equation}" + "\n"
        source = "% " + formula + formula * 3 + formula.replace("x", r"\label{" + refs[-1].label + "}y")
        vt.check_equation_source(source, refs)
        for bad in (source + formula, source.replace(refs[-1].label, "eq:wrong"),
                    source.replace("x", r"\label{eq:extra}x")):
            with self.assertRaisesRegex(ValueError, "equation labels"):
                vt.check_equation_source(bad, refs)

    def test_printed_equation_order_and_pages(self):
        layout = "\f" * 4 + "x     (1)\ny    (2)\nz     (3)\fT    (4)\n"
        vt.check_equation_pages(layout, self.refs[:4])
        for bad in (layout.replace("(4)", "(3)"), layout.replace("\fT", "\nT"), layout[:-5]):
            with self.assertRaisesRegex(ValueError, "Printed equation"):
                vt.check_equation_pages(bad, self.refs[:4])


class GuideTests(unittest.TestCase):
    def setUp(self):
        self.entry = vt.Entry("thm:matrix", "Theorem", "III.4", 8, ("A.main", "A.other"), 3)
        self.row = (f"| [Theorem III.4, p. 8]({vt.PDF}#page=8) | Risk | "
                    "[`A.main`](FormalDP/A.lean#L1)<br>[`A.other`](FormalDP/A.lean#L2) |")
        self.names = {"FormalDP.A.main", "FormalDP.A.other"}

    def test_wrong_links(self):
        anchors, order = vt.check_guide(self.row, False, [self.entry], self.names)
        self.assertEqual(anchors["FormalDP.A.other"], ("FormalDP/A.lean", 2))
        self.assertEqual(order, [self.entry.names])
        for old, new in (("#page=8", "#page=7"), ("A.main", "A.other"), ("A.other", "unknown"),
                         ("#L2", "#missing"), ("III.4", "III.5")):
            with self.subTest(link=old), self.assertRaises(ValueError):
                vt.check_guide(self.row.replace(old, new), False, [self.entry], self.names)
        with self.assertRaisesRegex(ValueError, "unaudited"):
            vt.check_guide(self.row, False, [self.entry], set())

    def test_declaration_moved_or_commented_out(self):
        anchors, _ = vt.check_guide(self.row, False, [self.entry], self.names)
        with tempfile.TemporaryDirectory() as name, patch.object(vt, "ROOT", Path(name)):
            file = Path(name) / "FormalDP/A.lean"
            file.parent.mkdir()
            src = "theorem main : True := trivial\ntheorem other : True := trivial\n"
            file.write_text(src)
            vt.check_locations(anchors)
            for change in ("-- " + src, "\n" + src, src.replace("main", "renamed")):
                file.write_text(change)
                with self.assertRaisesRegex(ValueError, "Stale Lean link"):
                    vt.check_locations(anchors)


    @patch.object(vt, "source_fingerprint", return_value="verified")
    def test_graph_checks_proofs_separately_from_signatures(self, _):
        used = ["FormalDP.IndexedProtocol.observe_posterior", "FormalDP.singleClient_matrix_zcdp_information",
                "FormalDP.RecordSample.exact_matrix_dual",
                "FormalDP.RecordSample.Likelihood.AssumptionOne.identity_risk"]
        key = "FormalDP.A.main"
        entry = replace(self.entry, names=("A.main",))
        anchors = {key: ("FormalDP/A.lean", 1)}
        node = dict(id=key, module="FormalDP.A", kind="theorem", line=1, valueDeps=[4, 5], typeDeps=[6])
        helper = dict(id="FormalDP.helper", valueDeps=[0, 1, 2, 3], typeDeps=[])
        data = dict(meta={"sourceHash": "verified"}, nodes=[node, helper],
                    papers=[dict(regime="vantrees", line=entry.line, unresolved=[entry.label],
                                 declarations=[key])],
                    symbols=used + [key, "FormalDP.helper", "FormalDP.OneRound.achieves"])
        vt.check_graph(data, [entry], anchors)
        helper.update(valueDeps=[0, 1, 2], typeDeps=[3])
        with self.assertRaisesRegex(ValueError, "identity_risk"):
            vt.check_graph(data, [entry], anchors)
        helper.update(valueDeps=[0, 1, 2, 3, 6])
        with self.assertRaisesRegex(ValueError, "estimator construction"):
            vt.check_graph(data, [entry], anchors)
        data["meta"]["sourceHash"] = "stale"
        with self.assertRaisesRegex(ValueError, "Stale proof graph"):
            vt.check_graph(data, [entry], anchors)


if __name__ == "__main__":
    unittest.main()
