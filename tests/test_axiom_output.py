"""Regression checks for the proof-audit boundary, independent of Lean builds."""
import runpy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

checker = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/check_formalization.py"))
validate = checker["validate_axiom_output"]


class AxiomOutputTests(unittest.TestCase):
    def test_primed_theorem_names_are_not_truncated(self):
        inventory = checker["source_theorems"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "FormalDP.lean").write_text(
                "namespace FormalDP\ntheorem foo : True := trivial\n"
                "theorem foo' : True := trivial\nend FormalDP\n")
            with patch.dict(inventory.__globals__, ROOT=root):
                self.assertEqual(inventory(), {"FormalDP.foo", "FormalDP.foo'"})
        body = "'FormalDP.foo'' does not depend on any axioms"
        report = checker["build_axiom_report"]("info: FormalDP/Audit/All.lean:5:0: " + body)
        validate(report, {"FormalDP.foo'"})

    def test_build_report_uses_only_the_audit_module(self):
        body = "'FormalDP.foo' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
        report = checker["build_axiom_report"](
            "info: FormalDP/Other.lean:5:0: " + body + "\n"
            "info: FormalDP/Audit/All.lean:25:0: " + body + "\n"
            "Build completed successfully.\n")
        self.assertEqual(report, body + "\n")
        validate(report, {"FormalDP.foo"})

    def test_mixed_empty_and_multiline_dependencies(self):
        validate("'FormalDP.a' does not depend on any axioms\n"
                 "'FormalDP.b' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n",
                 {"FormalDP.a", "FormalDP.b"})

    def test_unknown_axiom_rejected(self):
        with self.assertRaisesRegex(ValueError, "Unapproved axioms"):
            validate("'FormalDP.a' depends on axioms: [propext, sorryAx]", {"FormalDP.a"})

    def test_missing_record_rejected(self):
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            validate("'FormalDP.a' does not depend on any axioms", {"FormalDP.a", "FormalDP.b"})

    def test_duplicate_record_rejected(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            validate("'FormalDP.a' does not depend on any axioms\n" * 2, {"FormalDP.a"})

    def test_unrecognized_record_rejected(self):
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            validate("'FormalDP.a' depends on axioms: unknown", {"FormalDP.a"})


if __name__ == "__main__":
    unittest.main()
