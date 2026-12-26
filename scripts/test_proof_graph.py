#!/usr/bin/env python
"""Check ledger association semantics and the generated compiled-dependency snapshot."""
import json
import re
import unittest

from build_proof_graph import ROOT, paper_edges, read_papers, table_cells, regime, topic
from check_formalization import source_theorems


class LedgerTests(unittest.TestCase):
    def test_paper_tracks_do_not_misclassify_gdp_or_shared_privacy(self):
        prefix = "FormalDP.Papers.PreciseEfficiency."
        for suffix in ("UpperBounds.DP.HistogramRisk", "Setup.DPScales", "Applications.BernoulliDP",
                       "Applications.BoundedMeanDP", "Applications.GaussianDPCompact",
                       "Applications.StratifiedBinarySampling", "LowerBounds.ApproximateDP"):
            self.assertEqual(regime(prefix + suffix), "dp")
        for suffix in ("Extensions.GDP.Local", "Efficiency.Local", "Geometry.Unified.Region",
                       "Reductions.FiniteAlphabet.UnifiedSDP", "Applications.BoundedMeans"):
            self.assertEqual(regime(prefix + suffix), "zcdp")
        self.assertEqual(regime("FormalDP.Privacy.ApproximateDP"), "shared")

    def test_code_topics_and_shared_van_trees(self):
        for module, group, scope in (
            ("FormalDP.Papers.FiniteSample.CentralScalar", "FiniteSample", "finite"),
            ("FormalDP.Papers.FederatedVanTrees.Information.DominatedClient", "VanTrees", "vantrees"),
            ("FormalDP.PrivateStatistics.SingleClient", "PrivateStatistics", "shared"),
            ("FormalDP.PrivateStatistics.MatrixClient", "PrivateStatistics", "shared"),
            ("FormalDP.Statistics.VanTrees.Functional", "Statistics", "shared"),
        ):
            self.assertEqual((topic(module), regime(module)), (group, scope))

    def test_public_sections_and_missing_status(self):
        text = """## Additional examples
| 稿件对象 | 状态 | Lean 入口 | 剩余义务 |
|---|---|---|---|
| example | 已完成 | `foo` | none |
## 现行 approximate DP 稿
| 现稿位置和标签 | Lean 对应及范围 |
|---|---|
| §4 `thm:all-regime-efficiency` | `foo` |
## van Trees 下界
| 稿件对象 | 状态 | Lean 入口 | 剩余义务 |
|---|---|---|---|
| `thm:bayes` | 部分完成 | `foo` | risk |
## Other topics
| 稿件对象 | 状态 | Lean 入口 | 剩余义务 |
|---|---|---|---|
| another example | 待完成 | | none |
"""
        nodes = {"FormalDP.foo": {"module": "FormalDP.Statistics.VanTrees.Functional", "kind": "theorem"}}
        rows = read_papers(nodes, {}, text)
        self.assertEqual([(r["regime"], r["line"], r["status"]) for r in rows],
                         [("dp", 8, ""), ("vantrees", 12, "部分完成")])
        self.assertTrue(all(r["declarations"] == ["FormalDP.foo"] for r in rows))

    def test_legacy_rows_keep_scope_and_all_fields(self):
        text = """## 补充材料
| 标签 | 状态 | 类型与内容 | 模块／入口 | 对齐要点 |
|---|---|---|---|---|
| `lem:x`（DP 补充） | 已完成 | `foo` |
| `lem:y` | 待核对 | A | B | C | D |
"""
        rows = read_papers({}, {}, text)
        self.assertEqual([r["regime"] for r in rows], ["dp", "zcdp"])
        self.assertIn("foo", rows[0]["unresolved"])
        self.assertEqual(rows[1]["fields"], {"Details": "A | B | C | D"})

    def test_module_and_namespace_must_pick_one_declaration(self):
        nodes = {"FormalDP.X.foo": {"module": "FormalDP.Statistics.First"},
                 "FormalDP.Y.foo": {"module": "FormalDP.Statistics.First"},
                 "FormalDP.Z.foo": {"module": "FormalDP.Statistics.Second"}}
        modules = {d["module"]: {} for d in nodes.values()}
        text = """## 现行 approximate DP 稿
| 现稿位置和标签 | Lean 对应及范围 |
|---|---|
| §1 | `First.X.foo`, `First.foo`, `Second.foo`, `Second.X.foo` |
"""
        [row] = read_papers(nodes, modules, text)
        self.assertEqual(row["declarations"], ["FormalDP.X.foo", "FormalDP.Z.foo"])
        self.assertEqual(row["unresolved"], ["First.foo", "Second.X.foo"])

    def test_table_pipes_in_math_and_code(self):
        self.assertEqual(table_cells(r"| a | `x | y` | x \| y |"), ["a", "`x | y`", "x | y"])

    def test_contexts_statuses_and_unambiguous_associations(self):
        nodes = {
            "FormalDP.foo": {"module": "FormalDP.Probability.A", "kind": "theorem"},
            "FormalDP.X.same": {"module": "FormalDP.Probability.A", "kind": "theorem"},
            "FormalDP.Y.same": {"module": "FormalDP.Probability.B", "kind": "theorem"},
        }
        modules = {"FormalDP.Probability.A": {}, "FormalDP.Probability.B": {}}
        text = """## 主文
| 标签 | 状态 | Lean 入口 |
|---|---|---|
| `thm:a` | 部分完成 | `A.foo`、`same` |
## 补充材料
| 标签 | 状态 | Lean 入口 |
|---|---|---|
| `thm:a` | 待核对 | `Probability/B` |
"""
        rows = read_papers(nodes, modules, text)
        self.assertEqual(len(rows), 2)
        self.assertNotEqual(rows[0]["id"], rows[1]["id"])
        self.assertEqual(rows[0]["status"], "部分完成")
        self.assertEqual(rows[0]["declarations"], ["FormalDP.foo"])
        self.assertIn("same", rows[0]["unresolved"])
        self.assertEqual(rows[1]["declarations"], [])
        self.assertEqual(rows[1]["modules"], ["FormalDP.Probability.B"])

    def test_projected_edges_have_actual_paths_not_module_coincidence(self):
        nodes = {"A": {"kind": "theorem", "deps": []},
                 "helper": {"kind": "definition", "deps": ["A"]},
                 "B": {"kind": "theorem", "deps": ["helper"]}}
        rows = [{"id": "paperA", "declarations": ["A"], "modules": ["M"]},
                {"id": "paperB", "declarations": ["B"], "modules": ["M"]},
                {"id": "moduleOnly", "declarations": [], "modules": ["M"]}]
        self.assertEqual(paper_edges(rows, nodes), [{"source": "paperA", "target": "paperB",
                                                    "witness": ["A", "helper", "B"]}])

    def test_shared_entrypoint_does_not_create_false_edges(self):
        nodes = {"A": {"kind": "theorem", "deps": []}}
        rows = [{"id": "p", "declarations": ["A"]}, {"id": "q", "declarations": ["A"]}]
        self.assertEqual(paper_edges(rows, nodes), [])


def dependency_closure(root, edges):
    """Follow compiled imports or declaration dependencies, stopping at external names."""
    seen = set()
    pending = [root]
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(edges.get(name, ()))
    return seen


class SnapshotTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = ROOT / ".lake/proof-graph/data.js"
        if not path.exists():
            raise RuntimeError("Generate the graph first: python scripts/build_proof_graph.py")
        text = path.read_text()
        data = json.loads(text.removeprefix("window.PROOF_GRAPH=").rstrip(";\n"))
        for n in data["nodes"]:
            for field in ("deps", "typeDeps", "valueDeps"):
                n[field] = [data["symbols"][i] for i in n[field]]
        cls.data = data
        cls.nodes = {n["id"]: n for n in data["nodes"]}
        cls.imports = {m["id"]: m["imports"] for m in data["modules"]}

    def test_all_audited_theorems_are_present(self):
        self.assertTrue(source_theorems() <= self.nodes.keys())

    def test_metadata_omits_local_checkout_details(self):
        manifest = ROOT / ".lake/proof-graph/snapshot.json"
        self.assertEqual(self.data["meta"], json.loads(manifest.read_text()))
        self.assertNotIn("commit", self.data["meta"])
        self.assertNotIn("workingTreeDirty", self.data["meta"])
        self.assertNotIn(str(ROOT), manifest.read_text())

    def test_only_public_rows_have_source_excerpts(self):
        path = ROOT / ".lake/proof-graph/source/notes/theorem-map.md.html"
        lines = {int(i) for i in re.findall(r'<div id="L(\d+)">', path.read_text())}
        papers = self.data["papers"]
        self.assertEqual(lines, {p["line"] for p in papers})
        self.assertTrue(all(p["regime"] in {"zcdp", "dp", "vantrees"} for p in papers))
        self.assertTrue(any("thm:all-regime-efficiency" in p["label"] and p["regime"] == "dp"
                            for p in papers))
        self.assertTrue(any(p["regime"] == "vantrees" and
                            any(m.startswith("FormalDP.Statistics.VanTrees.") for m in p["modules"])
                            for p in papers))
        self.assertTrue(any(p["regime"] == "vantrees" and
                            any(m.startswith("FormalDP.Papers.FederatedVanTrees.") for m in p["modules"])
                            for p in papers))
        self.assertTrue(any(m["topic"] == "FiniteSample" and not m["aggregate"]
                            for m in self.data["modules"]))

    def test_no_dangling_dependencies(self):
        known = self.nodes.keys() | {n["id"] for n in self.data["externals"]}
        for n in self.nodes.values():
            self.assertTrue(set(n["deps"]) <= known, n["id"])
            self.assertEqual(set(n["deps"]), (set(n["typeDeps"]) | set(n["valueDeps"])) - {n["id"]})

    def test_lightweight_imports_in_compiled_graph(self):
        for module in ("FormalDP.Privacy.AdaptiveRecords", "FormalDP.Privacy.ApproximateDPComposition"):
            with self.subTest(module=module):
                self.assertIn(module, self.imports)
                self.assertFalse({"FormalDP.Privacy.Renyi", "FormalDP.Privacy.ZCDP"}
                                 & dependency_closure(module, self.imports))
        for module in ("FormalDP.PrivateStatistics.SingleClient", "FormalDP.PrivateStatistics.MatrixClient",
                       "FormalDP.PrivateStatistics.RecordTesting", "FormalDP.PrivateStatistics.SingleSiteVanTrees"):
            with self.subTest(module=module):
                self.assertIn(module, self.imports)
                self.assertFalse({"FormalDP.PrivateStatistics.RecordTranscript",
                                  "FormalDP.PrivateStatistics.FederatedProtocol",
                                  "FormalDP.Probability.LocalPosterior"} & dependency_closure(module, self.imports))

    def test_minimax_comparison_has_no_model_or_privacy_prerequisites(self):
        decision = "FormalDP.Statistics.Decision."
        private = "FormalDP.PrivateStatistics."
        for suffix in ("Minimax", "MinimaxBayes", "MinimaxApproximation"):
            module = decision + suffix
            with self.subTest(module=module):
                self.assertIn(module, self.imports)
                closure = dependency_closure(module, self.imports)
                self.assertFalse({m for m in closure if m.startswith("FormalDP.")}
                                 - {module, decision + "Minimax"})
        constrained = private + "Risk.ConstrainedMinimax"
        imports = dependency_closure(constrained, self.imports)
        self.assertTrue({decision + "QuadraticRisk", decision + "Minimax",
                         "FormalDP.Probability.RecordMap"} <= imports)
        self.assertFalse({m for m in imports if m.startswith((
            "FormalDP.Privacy.", "FormalDP.Statistics.DQM.", "FormalDP.Papers.",
            private + "Federated", private + "Mechanisms."))})
        for suffix in ("Risk.Minimax", "Risk.TVModulus", "FederatedMinimax"):
            with self.subTest(module=suffix):
                self.assertNotIn(decision + "Risk", dependency_closure(private + suffix, self.imports))

    def test_minimax_routes_share_the_compiled_proofs(self):
        proof = {name: node["valueDeps"] for name, node in self.nodes.items()}
        routes = {
            "Minimax.mul_compare": (
                "privateMinimaxRisk_embedding_le", "approxDPMinimaxRisk_embedding_le",
                "gdpMinimaxRisk_embedding_le", "scalarScaledLocationMinimaxRisk_eq_inv_mul",
                "ProfileKernel.scalarScaledLocationWindowMinimaxRisk_iSup_eq"),
            "Minimax.compareOn": (
                "federatedMinimaxRisk_submodel", "publicMinimaxRisk_preprocess",
                "federatedMinimaxRisk_preprocess", "federatedMinimaxRisk_le_pure"),
            "Minimax.valueOn_le_of_le": (
                "federatedMinimaxRisk_le_indexed", "federatedMinimaxRisk_le_stopped"),
            "Minimax.le_mul_value_add": (
                "privateMinimaxRisk_target_perturbation", "vectorSignMinimaxRisk_resampled_le"),
            "Minimax.le_liminf_of_bayes_sequences": (
                "privateMinimax_liminf_of_bayes_sequences", "approxDPMinimax_liminf_of_bayes_sequences"),
            "constrainedMinimaxRisk_antitone_feasible": (
                "privateMinimaxRisk_le_pureDPMinimaxRisk", "privateMinimaxRisk_le_gdpMinimaxRisk",
                "approxDPMinimaxRisk_le_privateMinimaxRisk"),
            "AtMostOneChange.mapRecords": (
                "Mechanism.mapRecords_isZCDP", "Mechanism.mapRecords_isGDP",
                "Mechanism.mapRecords_isApproxDP"),
            "adaptiveBlockMechanism_iid_lintegral": ("selectedSplit_iid_lintegral",),
        }
        for shared, targets in routes.items():
            for target in targets:
                with self.subTest(target=target, shared=shared):
                    self.assertIn("FormalDP." + target, proof)
                    self.assertIn("FormalDP." + shared,
                                  dependency_closure("FormalDP." + target, proof))

    def test_single_site_trace_is_independent_of_federated_van_trees(self):
        module = "FormalDP.PrivateStatistics.SingleSiteVanTrees"
        self.assertIn(module, self.imports)
        imported = dependency_closure(module, self.imports)
        self.assertFalse({m for m in imported if m.startswith("FormalDP.Papers.")})
        deps = {name: node["deps"] for name, node in self.nodes.items()}
        for theorem in ("private_trace", "private_trace_mechanism"):
            name = "FormalDP.DominatedSite." + theorem
            with self.subTest(theorem=name):
                self.assertEqual(self.nodes[name]["module"], module)
                self.assertNotIn("FormalDP.RecordSample.heterogeneousVanTrees", dependency_closure(name, deps))

    def test_iid_van_trees_combines_the_two_contractions_before_integration(self):
        base = "FormalDP.PrivateStatistics."
        ordinary = dependency_closure(base + "SingleSiteVanTrees", self.imports)
        diameter = dependency_closure(base + "Diameter.VanTrees", self.imports)
        self.assertNotIn(base + "Diameter.Information", ordinary)
        self.assertIn(base + "Diameter.Information", diameter)
        self.assertFalse({m for m in diameter if m.startswith(("FormalDP.Papers.", base + "Federated"))})
        self.assertFalse({base + "RecordTranscript", "FormalDP.Probability.LocalPosterior"} & diameter)
        proof = {name: node["valueDeps"] for name, node in self.nodes.items()}
        iid = dependency_closure("FormalDP.DominatedFamily.private_iid_trace", proof)
        site = dependency_closure("FormalDP.DominatedSite.private_trace", proof)
        precise = dependency_closure("FormalDP.DQMDensityModel.exists_privateIIDOutput_information", proof)
        for name in ("singleClient_matrix_zcdp_information", "RegularExperiment.readout_trace_bound",
                     "BayesScoreIdentity.channel_trace_bound"):
            self.assertIn("FormalDP." + name, iid & site)
        for name in ("privateFisher_exists_generator", "likelihoodRatio_pair_energy_le"):
            self.assertIn("FormalDP." + name, iid & precise)
        self.assertIn("FormalDP.privateFisher_trace_le_envelope", iid)
        self.assertIn("FormalDP.traceInformationEnvelope_le_quarter_fisher", iid)

    def test_psd_trace_controls_local_geometry_and_both_prior_integrability_bridges(self):
        proof = {name: node["valueDeps"] for name, node in self.nodes.items()}
        bound = "FormalDP.finite_dimensional_operator_norm_le_trace"
        self.assertEqual(self.nodes[bound]["module"], "FormalDP.LinearAlgebra.InformationTrace")
        for name in ("localOuterInformationRegion_subset_closedBall_of_local_trace_bound",
                     "DominatedSite.fisher_integrable_iff_trace",
                     "DominatedFamily.fisher_integrable_iff_trace"):
            with self.subTest(name=name):
                path = dependency_closure("FormalDP." + name, proof)
                self.assertIn(bound, path)
                self.assertIn("FormalDP.opNorm_le_hilbertSchmidtNorm", path)

    def test_profile_limits_use_the_shared_fiberwise_theorem(self):
        for name in ("translationAverageOutputProbabilityMeasure_tendsto",
                     "scalarFolnerOutputProbabilityMeasure_tendsto"):
            with self.subTest(name=name):
                proof = self.nodes["FormalDP.ProfileKernel." + name]
                self.assertIn("FormalDP.kernelOutputProbabilityMeasure_tendsto_of_fiberwise", proof["valueDeps"])

    def test_compiled_proof_body_and_type_are_both_extracted(self):
        n = self.nodes["FormalDP.isApproxDP_mono"]
        self.assertIn("FormalDP.IsApproxDP", n["typeDeps"])
        self.assertIn("FormalDP.IsApproxDPKernel.mono", n["valueDeps"])

    def test_source_locations_are_in_exported_files(self):
        lengths = {}
        for m in self.data["modules"]:
            path = ROOT / m["path"]
            self.assertTrue(path.exists())
            self.assertTrue((ROOT / ".lake/proof-graph/source" / (m["path"] + ".html")).exists())
            lengths[m["id"]] = len(path.read_text().splitlines())
        for n in self.nodes.values():
            if n["line"] is not None:
                self.assertTrue(1 <= n["line"] <= lengths[n["module"]], n["id"])

    def test_paper_edge_witnesses_are_real_and_correctly_directed(self):
        papers = {p["id"]: p for p in self.data["papers"]}
        for edge in self.data["paperEdges"]:
            witness = edge["witness"]
            self.assertIn(witness[0], papers[edge["source"]]["declarations"])
            self.assertIn(witness[-1], papers[edge["target"]]["declarations"])
            for dependency, user in zip(witness, witness[1:]):
                self.assertIn(dependency, self.nodes[user]["deps"])


if __name__ == "__main__":
    unittest.main()
