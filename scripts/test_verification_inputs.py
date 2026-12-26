#!/usr/bin/env python
"""Regression tests for Lean sources, library boundaries, manuscript drift and locks."""
from pathlib import Path
import json
import tempfile
import unittest
from unittest.mock import call, patch

import check_architecture as architecture
import check_dependencies as dependencies
import check_formalization as audit
import check_manuscript_sources as sources


class LeanSourcesTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.enterContext(patch.object(audit, "ROOT", self.root))
        self.enterContext(patch.object(architecture, "ROOT", self.root))

    def test_multiline_declaration_names(self):
        (self.root / "FormalDP.lean").write_text(
            "namespace FormalDP\n"
            "theorem\n  exposed : True := trivial\n"
            "@[simp] lemma /- name follows -/\n  exposed' : True := trivial\n"
            "private\nlemma\n  helper : True := trivial\nend FormalDP\n")
        self.assertEqual(audit.source_theorems(), {"FormalDP.exposed", "FormalDP.exposed'"})

    def test_unsupported_declaration_fails_closed(self):
        (self.root / "FormalDP.lean").write_text("theorem «two words» : True := trivial\n")
        with self.assertRaisesRegex(ValueError, "Unsupported theorem layout"):
            audit.source_theorems()

    def test_import_whitespace_and_comments(self):
        (self.root / "FormalDP.lean").write_text(
            "import  FormalDP.Privacy\n  import\tFormalDP.Analysis\n"
            "import /- comment -/\n FormalDP.Probability\n"
            "-- import FormalDP.PrivateStatistics\nimport Mathlib\n")
        self.assertEqual(architecture.source_imports(),
                         {"FormalDP": {"FormalDP.Privacy", "FormalDP.Analysis", "FormalDP.Probability"}})

    def test_downstream_sources_and_strict_flags(self):
        tests = self.root / "tests"
        tests.mkdir()
        names = ["Downstream.lean", "FocusedKernel.lean", "FocusedRisk.lean"]
        for name in names:
            (tests / name).write_text("-- sorry\nexample : True := trivial\n")
        with patch.object(audit, "run") as run:
            audit.check_downstream()
            self.assertEqual(run.call_args_list, [
                call("lake", "env", "lean", "-DwarningAsError=true", "tests/" + name) for name in names])
            for name, token in zip(names, ["sorry", "admit", "axiom"]):
                path = tests / name
                path.write_text(token)
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, name):
                    audit.check_downstream()
                path.write_text("")


class ArchitectureTest(unittest.TestCase):
    def setUp(self):
        self.imports = {entry: set() for entry in architecture.ENTRYPOINTS}
        self.imports["FormalDP"] = architecture.ENTRYPOINTS - {"FormalDP"}
        self.imports["FormalDPAudit"] = {"FormalDP.Audit.All"}
        self.imports["FormalDP.Audit.All"] = {"FormalDP"}

    def test_umbrella_cannot_reach_paper_modules(self):
        name = "FormalDP.Papers.FederatedVanTrees.Records.SingleSite"
        self.imports[name] = set()
        self.imports["FormalDP.Papers.FederatedVanTrees"].add(name)
        self.imports["FormalDP.Privacy"].add("FormalDP.Probability")
        architecture.check_imports(self.imports)
        self.imports["FormalDP.Probability"].add(name)
        with self.assertRaisesRegex(ValueError, "Entrypoint reaches forbidden layer"):
            architecture.check_imports(self.imports)

    def test_shared_entrypoint_limits(self):
        for layer, target in [("Analysis", "Statistics"), ("Privacy", "Statistics"),
                              ("Statistics", "Privacy"), ("Privacy", "PrivateStatistics")]:
            with self.subTest(layer=layer, target=target):
                deps = self.imports["FormalDP." + layer]
                deps.add("FormalDP." + target)
                with self.assertRaisesRegex(ValueError, "Entrypoint reaches forbidden layer"):
                    architecture.check_imports(self.imports)
                deps.clear()

    def test_cross_paper_implementation_import(self):
        first = "FormalDP.Papers.FiniteSample"
        second = "FormalDP.Papers.FederatedVanTrees"
        for paper in (first, second):
            self.imports[paper].add(paper + ".Lemma")
            self.imports[paper + ".Lemma"] = set()
        architecture.check_imports(self.imports)
        self.imports[first + ".Lemma"].add(second + ".Lemma")
        with self.assertRaisesRegex(ValueError, "Import crosses layer boundary"):
            architecture.check_imports(self.imports)


class CompiledEnvironmentTest(unittest.TestCase):
    def setUp(self):
        self.imports = {"FormalDPAudit": {"FormalDP.Audit.All"}, "FormalDP.Audit.All": {"FormalDP"},
                        "FormalDP": {"FormalDP.Core"}, "FormalDP.Core": set()}
        self.modules = [["FormalDP", ["FormalDP.Core"]], ["FormalDP.Core", []]]
        self.theorems = [["FormalDP.test", ["propext"]], ["_private.example", []]]

    def report(self):
        return "FormalDP.environment " + json.dumps({"modules": self.modules, "theorems": self.theorems})

    def validate(self):
        return audit.validate_environment(self.report(), self.imports, {"FormalDP.test"})

    def test_compiled_superset_includes_generated_theorems(self):
        self.assertEqual(self.validate(), 2)
        self.theorems[1][1].append("sorryAx")
        with self.assertRaisesRegex(ValueError, "Unapproved axioms for _private.example"):
            self.validate()

    def test_missing_compiled_target(self):
        self.theorems.pop(0)
        with self.assertRaisesRegex(ValueError, "Missing compiled audit targets"):
            self.validate()

    def test_compiled_module_set_and_edges(self):
        self.modules[0][1].clear()
        with self.assertRaisesRegex(ValueError, "Compiled import mismatch"):
            self.validate()
        self.modules.pop()
        with self.assertRaisesRegex(ValueError, "Compiled module mismatch"):
            self.validate()

    def test_missing_or_duplicate_environment_output(self):
        for text in ("", self.report() + "\n" + self.report()):
            with self.assertRaisesRegex(ValueError, "exactly one compiled environment report"):
                audit.validate_environment(text, self.imports, {"FormalDP.test"})
        self.theorems.append(self.theorems[0])
        with self.assertRaisesRegex(ValueError, "Duplicate compiled"):
            self.validate()


class ManuscriptSourcesTest(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name).resolve()
        (self.root / "main.tex").write_text(r"\input{section}")
        (self.root / "section.tex").write_text("A mathematical statement.\n")
        self.snapshot = {"contexts": ["main.tex"], "files": [
            {"path": name, "sha256": digest}
            for name, digest in sources.active_files(self.root, ["main.tex"]).items()]}

    def compare(self):
        return sources.compare_sources(self.root, self.snapshot, ["main.tex"])

    def test_unchanged_and_changed_statement(self):
        self.assertTrue(self.compare()["matched"])
        (self.root / "section.tex").write_text("A stronger statement.\n")
        self.assertEqual(self.compare()["changed"], ["section.tex"])
        self.assertFalse(self.compare()["matched"])

    def test_added_and_removed_inputs(self):
        (self.root / "next.tex").write_text("New statement")
        (self.root / "main.tex").write_text(r"\input{next}")
        report = self.compare()
        self.assertEqual(report["added"], ["next.tex"])
        self.assertEqual(report["removed"], ["section.tex"])

    def test_comments_and_escaped_percent(self):
        (self.root / "main.tex").write_text(
            "% \\input{missing}\n\\% literal percent \\input{section}\n"
            "\\\\% real comment \\input{also-missing}\n")
        self.assertEqual(set(sources.active_files(self.root, ["main.tex"])),
                         {"main.tex", "section.tex"})

    def test_relative_include_and_repeat(self):
        (self.root / "nested").mkdir()
        (self.root / "main.tex").write_text(r"\input{nested/part}\input{section}")
        (self.root / "nested/part.tex").write_text(r"\include{child}")
        (self.root / "nested/child.tex").write_text(r"\input{section}")
        self.assertEqual(len(sources.active_files(self.root, ["main.tex"])), 4)

    def test_missing_or_dynamic_source_fails_closed(self):
        for text in (r"\input{missing}", r"\input{\chosen}", r"\input section",
                     r"\includeonly{section}", r"\import{dir}{name}"):
            with self.subTest(text=text):
                (self.root / "main.tex").write_text(text)
                with self.assertRaises((ValueError, OSError)):
                    self.compare()

    def test_cycles_and_path_escape_fail_closed(self):
        for text in (r"\input{main}", r"\input{../outside}", rf"\input{{{self.root.parent / 'outside'}}}"):
            with self.subTest(text=text):
                (self.root / "section.tex").write_text(text)
                with self.assertRaises(ValueError):
                    self.compare()

    def test_unreviewed_context_even_when_files_match(self):
        report = sources.compare_sources(self.root,
            {**self.snapshot, "contexts": ["old-main.tex"]}, ["main.tex"])
        self.assertFalse(report["matched"])
        self.assertEqual(report["unreviewed_contexts"], ["main.tex"])

    def test_legacy_snapshot_and_invalid_fingerprints(self):
        legacy = {"context": "main.tex", "files": self.snapshot["files"]}
        self.assertTrue(sources.compare_sources(self.root, legacy, ["main.tex"])["matched"])
        for entries in ([], self.snapshot["files"] * 2,
                        [{"path": "main.tex", "sha256": "bad"}]):
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                sources.compare_sources(self.root, {**legacy, "files": entries}, ["main.tex"])


class DependenciesTest(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name).resolve()
        self.rev = "a" * 40
        self.checkout = self.root / ".lake/packages/mathlib"
        self.checkout.mkdir(parents=True)
        self.toolchain = "leanprover/lean4:v4.37.1\n"
        (self.root / "lean-toolchain").write_text(self.toolchain)
        (self.checkout / "lean-toolchain").write_text(self.toolchain)
        self.config = (f'[[require]]\nname="mathlib"\n'
                       f'git="{dependencies.MATHLIB_URL}"\nrev="{self.rev}"\n')
        self.manifest = {"packagesDir": ".lake/packages", "packages": [{
            "name": "mathlib", "type": "git", "url": dependencies.MATHLIB_URL,
            "rev": self.rev, "inputRev": self.rev}]}
        self.write()
        self.head, self.dirty, self.untracked = self.rev, "", ""
        mock = patch.object(dependencies, "git", side_effect=self.git)
        mock.start()
        self.addCleanup(mock.stop)

    def write(self):
        (self.root / "lakefile.toml").write_text(self.config)
        (self.root / "lake-manifest.json").write_text(json.dumps(self.manifest))

    def git(self, path, *args):
        if args == ("rev-parse", "--show-toplevel"):
            return str(path)
        if args == ("rev-parse", "HEAD"):
            return self.head
        if args[0] == "status":
            return self.dirty
        if args[0] == "ls-files":
            return self.untracked
        raise AssertionError(args)

    def test_locked_and_clean(self):
        self.assertEqual(dependencies.check_dependencies(self.root), 1)

    def test_path_dependency_and_floating_revision_rejected(self):
        for config in ('[[require]]\nname="mathlib"\npath="/external/mathlib"\n',
                       self.config.replace(self.rev, "main")):
            with self.subTest(config=config):
                self.config = config
                self.write()
                with self.assertRaises(ValueError):
                    dependencies.check_dependencies(self.root)

    def test_manifest_and_checkout_revision_drift(self):
        self.head = "b" * 40
        with self.assertRaisesRegex(ValueError, "checkout revision"):
            dependencies.check_dependencies(self.root)
        self.head = self.rev
        self.manifest["packages"][0]["rev"] = "b" * 40
        self.write()
        with self.assertRaisesRegex(ValueError, "configuration and manifest"):
            dependencies.check_dependencies(self.root)

    def test_dirty_or_extra_source(self):
        self.dirty = " M Mathlib/Test.lean"
        with self.assertRaisesRegex(ValueError, "local changes"):
            dependencies.check_dependencies(self.root)
        self.dirty, self.untracked = "", "Mathlib/Extra.lean"
        with self.assertRaisesRegex(ValueError, "untracked Lean"):
            dependencies.check_dependencies(self.root)

    def test_toolchain_mismatch(self):
        (self.checkout / "lean-toolchain").write_text("leanprover/lean4:v0.0.0")
        with self.assertRaisesRegex(ValueError, "toolchains disagree"):
            dependencies.check_dependencies(self.root)

    def test_external_dependency_symlink_rejected(self):
        with tempfile.TemporaryDirectory() as outside:
            external = Path(outside) / "mathlib"
            self.checkout.rename(external)
            self.checkout.symlink_to(external, target_is_directory=True)
            with self.assertRaises(ValueError):
                dependencies.check_dependencies(self.root)

    def test_duplicate_or_non_git_transitive_package(self):
        self.manifest["packages"] *= 2
        self.write()
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            dependencies.check_dependencies(self.root)
        self.manifest["packages"] = [self.manifest["packages"][0],
                                     {"name": "other", "type": "path", "dir": "/external"}]
        self.write()
        with self.assertRaisesRegex(ValueError, "HTTPS Git"):
            dependencies.check_dependencies(self.root)


if __name__ == "__main__":
    unittest.main()
