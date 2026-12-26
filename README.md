# FormalDP

[![Lean build status](https://github.com/Ezrnest/FormalDP/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Ezrnest/FormalDP/actions/workflows/lean.yml)

**How much accuracy does a statistical estimator lose under differential privacy?** FormalDP is a Lean 4 library for studying this question. It formalizes exact asymptotic risk constants, private estimators that attain them, and information bounds for federated experiments.

[中文说明](README.zh-CN.md) · [Build and check](#build-and-check) · [Reuse the library](#reuse-the-library) · [Papers and versions](papers/README.md) · [Theorem map](notes/theorem-map.md) · [Proof explorer](tools/proof-graph/README.md) · [Axiom report](notes/axiom-audit.txt)

## From a paper to a proof

The three papers are by **T. Tony Cai and Yicheng Li**. Choose a PDF link to read a result or a Lean link to inspect its proof. The [theorem map](notes/theorem-map.md) records the assumptions and scope of each formalization.

[zCDP efficiency](#exact-asymptotic-efficiency-under-zcdp) · [DP efficiency](#exact-asymptotic-efficiency-under-differential-privacy) · [Federated van Trees bounds](#fisher-information-contraction-and-van-trees-inequalities-for-fully-interactive-private-federated-estimation)

### Exact Asymptotic Efficiency under zCDP

*Diameter-Constrained Information Geometry* · [Paper](papers/zcdp/CDP_Cons.pdf) · [Supplement](papers/zcdp/Supp_CDP_Cons.pdf) · [arXiv:2609.16895](https://arxiv.org/abs/2609.16895)

The optimal risk depends on both the information region and the loss. A private estimator attains the local constant by adding Gaussian noise to an empirical mean and inverting a moment map.

| Paper | Result | Lean |
|---|---|---|
| [Theorem 2.8, p. 10](papers/zcdp/CDP_Cons.pdf#page=10) | Local efficiency, including both endpoints | [Minimax limit](FormalDP/Papers/PreciseEfficiency/Efficiency/Local.lean#L405) |
| [Theorem 2.12, p. 11](papers/zcdp/CDP_Cons.pdf#page=11) | Relative efficiency on compact sets | [Risk ratio](FormalDP/Papers/PreciseEfficiency/Efficiency/Compact/Minimax.lean#L95) |
| [Theorem 3.4, p. 15](papers/zcdp/CDP_Cons.pdf#page=15) | An estimator attaining the local constant | [Construction](FormalDP/Papers/PreciseEfficiency/Efficiency/Attainment.lean#L74) |

### Exact Asymptotic Efficiency under Differential Privacy

[Combined preprint](papers/dp/Efficiency_under_DP.pdf) · [Supplementary material](papers/dp/Efficiency_under_DP.pdf#page=27) · [arXiv:2612.34285](https://arxiv.org/abs/2612.34285)

For central (ε, δ)-DP, the general local lower bound holds for every admissible expanding window. The matching construction chooses a sufficiently slowly expanding window and a single sequence of private estimators.

| Paper | Result | Lean |
|---|---|---|
| [Theorem 4.1, p. 17](papers/dp/Efficiency_under_DP.pdf#page=17) | Local efficiency across privacy regimes | [Lower bound](FormalDP/Papers/PreciseEfficiency/Efficiency/DP/AllRegime.lean#L281) · [Attainment](FormalDP/Papers/PreciseEfficiency/Efficiency/DP/AllRegime.lean#L95) |
| [Theorem 4.2, p. 18](papers/dp/Efficiency_under_DP.pdf#page=18) | Uniform efficiency on compact sets | [Localization and risk](FormalDP/Papers/PreciseEfficiency/Efficiency/DP/CompactGeneralSampling.lean#L531) |
| [Theorem 5.2, p. 20](papers/dp/Efficiency_under_DP.pdf#page=20) | Estimating a bounded mean | [Global minimax limit](FormalDP/Papers/PreciseEfficiency/Applications/BoundedMeanDP.lean#L165) |

### Fisher Information Contraction and van Trees Inequalities for Fully Interactive Private Federated Estimation

[Paper and appendices](papers/van-trees/FedVanTrees_main.pdf) · [Earlier arXiv version](https://arxiv.org/abs/2605.19813v2) · [Assumptions and manuscript differences](notes/theorem-map.md#van-trees-下界)

Start with Theorem III.4. Conditional on the public transcript, the client posteriors factor. Projecting each client's score onto the transcript then gives an additive decomposition of Fisher information. A measurable allocation is fixed before the choice of estimator, including for singular information matrices and zero budgets. Theorem III.5 gives the exact dual of this optimization problem.

Privacy applies to one record at a client. Clients may speak simultaneously, reuse data and retain private state. Their private randomizations are conditionally independent. The [minimax equivalence](FormalDP/PrivateStatistics/PublicMinimax.lean#L154) connects the applications to the original protocols, including countable paths and publicly stopped records. The [pure DP consequence](FormalDP/PrivateStatistics/PureFederation.lean#L80) uses ρᵢ = εᵢ²/2.

Numbers and pages refer to the bundled PDF. The earlier arXiv version has a different title and numbering. The listed declarations belong to the `FormalDP` namespace.

<details>
<summary>Section II · Definitions and protocol examples</summary>

| Paper | Result | Lean entrypoint |
|---|---|---|
| [Definition II.1, p. 4](papers/van-trees/FedVanTrees_main.pdf#page=4) | Auxiliary inputs held fixed | [`isAuxiliaryZCDP_iff`](FormalDP/Privacy/AuxiliaryPrivacy.lean#L28) |
| [Definition II.2, p. 5](papers/van-trees/FedVanTrees_main.pdf#page=5) | Sample privacy of the complete public transcript | [`isRecordPrivate_iff_auxiliary`](FormalDP/Privacy/AuxiliaryPrivacy.lean#L82)<br>[`IndexedProtocol.direct_transcript`](FormalDP/PrivateStatistics/DirectTranscript.lean#L66) |
| [Example II.1, p. 5](papers/van-trees/FedVanTrees_main.pdf#page=5) | One transmission per client | [`IndexedProtocol.one_pass_zcdp`](FormalDP/Papers/FederatedVanTrees/Protocol/IndexedExamples.lean#L183) |
| [Example II.2, p. 6](papers/van-trees/FedVanTrees_main.pdf#page=6) | Composition across rounds | [`IndexedProtocol.roundwise_zcdp`](FormalDP/Papers/FederatedVanTrees/Protocol/IndexedExamples.lean#L144) |
| [Example II.3, p. 6](papers/van-trees/FedVanTrees_main.pdf#page=6) | Ordered and adaptive transmissions | [`IndexedProtocol.ordered_zcdp`](FormalDP/Papers/FederatedVanTrees/Protocol/IndexedExamples.lean#L160)<br>[`IndexedProtocol.adaptive_ordered_zcdp`](FormalDP/Papers/FederatedVanTrees/Protocol/IndexedSchedule.lean#L146) |

</details>

| Paper | Result | Lean entrypoint |
|---|---|---|
| [Proposition III.1, p. 6](papers/van-trees/FedVanTrees_main.pdf#page=6) | Pointwise Fisher trace for i.i.d. records | [`IndexedProtocol.iid_likelihood`](FormalDP/Papers/FederatedVanTrees/Likelihood/IidRecords.lean#L140)<br>[`IndexedProtocol.likelihood_trace_contraction`](FormalDP/Papers/FederatedVanTrees/Likelihood/LikelihoodTrace.lean#L115) |
| [Theorem III.2, p. 7](papers/van-trees/FedVanTrees_main.pdf#page=7) | Bayes risk from the integrated trace budget | [`IndexedProtocol.likelihood_trace_van_trees`](FormalDP/Papers/FederatedVanTrees/Likelihood/LikelihoodTrace.lean#L142)<br>[`DominatedFamily.iid_minimax`](FormalDP/Papers/FederatedVanTrees/Likelihood/DirectTrace.lean#L69) |
| [Theorem III.3, p. 7](papers/van-trees/FedVanTrees_main.pdf#page=7) | Client information and whitening on its range | [`IndexedProtocol.likelihood_contraction`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L225) |
| [Theorem III.4, p. 8](papers/van-trees/FedVanTrees_main.pdf#page=8) | Matrix risk over measurable allocations | [`IndexedProtocol.likelihood_matrix_van_trees`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L247)<br>[`RecordSample.matrix_minimax`](FormalDP/Papers/FederatedVanTrees/Records/RecordMinimax.lean#L50) |
| [Theorem III.5, p. 8](papers/van-trees/FedVanTrees_main.pdf#page=8) | Exact dual value and attainment | [`RecordSample.matrix_value`](FormalDP/Papers/FederatedVanTrees/Records/RecordDesign.lean#L205)<br>[`RecordSample.exact_matrix_dual`](FormalDP/Papers/FederatedVanTrees/Records/RecordDesign.lean#L117) |
| [Corollary III.6, p. 9](papers/van-trees/FedVanTrees_main.pdf#page=9) | Spectral allocation with ties | [`RecordSample.matrix_water_filling`](FormalDP/Papers/FederatedVanTrees/Records/RecordDesign.lean#L183)<br>[`RecordSample.optimal_spectral_iff`](FormalDP/Papers/FederatedVanTrees/Records/RecordDesign.lean#L154) |
| [Corollary III.7, p. 11](papers/van-trees/FedVanTrees_main.pdf#page=11) | Balanced coverage of target coordinates | [`RecordSample.balancedTarget`](FormalDP/Papers/FederatedVanTrees/Records/RecordCoverage.lean#L226)<br>[`RecordSample.balancedTarget_rate`](FormalDP/Papers/FederatedVanTrees/Records/RecordCoverage.lean#L242) |

<details>
<summary>Section IV · Statistical applications, from Gaussian means to functional data</summary>

These links cover the lower bounds. IV.2, IV.4, IV.5 and IV.8 use Gaussian noise independent of the design. IV.8 uses the inhomogeneous Sobolev–Slobodeckij norm in fixed dimension. Its three pairs of links give the general and homogeneous rates for the Sobolev–Slobodeckij norm, in-domain differences in all directions, and a maximum-frequency Fourier weight. The last two pairs give dimension-independent constants for every α > 0. For 0 < α < 1 the first two norms coincide. In IV.9 and IV.10 one private record is a whole discretely observed curve. Both designs use a Sobolev mean of radius R and a uniform pointwise ψ₂ bound C_X on the centered curve, with both radii positive. The common-design lower bound also holds for arbitrary fixed grids.

| Paper | Result | Lean entrypoint |
|---|---|---|
| [Proposition IV.1, p. 12](papers/van-trees/FedVanTrees_main.pdf#page=12) | Gaussian mean on the unit cube | [`FedGaussian.mean`](FormalDP/Papers/FederatedVanTrees/Regression/GaussianRates.lean#L44)<br>[`FedGaussian.mean_homogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/HomogeneousGaussian.lean#L94) |
| [Proposition IV.2, p. 12](papers/van-trees/FedVanTrees_main.pdf#page=12) | Regression with bounded design second moments | [`FedGaussian.regression`](FormalDP/Papers/FederatedVanTrees/Regression/GaussianRates.lean#L95)<br>[`FedGaussian.regression_homogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/HomogeneousGaussian.lean#L108) |
| [Proposition IV.3, p. 12](papers/van-trees/FedVanTrees_main.pdf#page=12) | Missing sign features under balanced coverage | [`FeatureRecords.missing_matrix_lower`](FormalDP/Papers/FederatedVanTrees/Regression/FeatureRates.lean#L126) |
| [Proposition IV.4, p. 13](papers/van-trees/FedVanTrees_main.pdf#page=13) | Heterogeneous linear regression with singular designs | [`FedGaussian.heterogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/HeterogeneousRegression.lean#L37)<br>[`FedGaussian.private_regression_null`](FormalDP/Papers/FederatedVanTrees/Regression/HeterogeneousRegression.lean#L187) |
| [Proposition IV.5, p. 13](papers/van-trees/FedVanTrees_main.pdf#page=13) | Projected loss on the closed or open unit ball | [`FedGaussian.target_ambient`](FormalDP/Papers/FederatedVanTrees/Regression/TargetRegression.lean#L241)<br>[`FedGaussian.target_open`](FormalDP/Papers/FederatedVanTrees/Regression/TargetRegression.lean#L268) |
| [Proposition IV.6, p. 13](papers/van-trees/FedVanTrees_main.pdf#page=13) | Binary regression with rank-one information | [`RankOne.linear_lower`](FormalDP/Papers/FederatedVanTrees/Design/RankOne.lean#L139)<br>[`RankOne.parameter_lower`](FormalDP/Papers/FederatedVanTrees/Design/RankOne.lean#L158) |
| [Proposition IV.7, p. 14](papers/van-trees/FedVanTrees_main.pdf#page=14) | Bradley–Terry scores on a weighted graph | [`ComparisonGraph.regularized_grouped`](FormalDP/Papers/FederatedVanTrees/Comparisons/BradleyTerry.lean#L150)<br>[`ComparisonGraph.rate_grouped_lower`](FormalDP/Papers/FederatedVanTrees/Comparisons/BradleyTerry.lean#L174)<br>[`ComparisonGraph.rate_homogeneous_lower`](FormalDP/Papers/FederatedVanTrees/Comparisons/HomogeneousGraph.lean#L134) |
| [Proposition IV.8, p. 15](papers/van-trees/FedVanTrees_main.pdf#page=15) | Sobolev regression with independent designs | [`WeakSobolevRates.regression_records`](FormalDP/Papers/FederatedVanTrees/Functional/WeakSobolevRates.lean#L62)<br>[`WeakSobolevRates.regression_records_homogeneous`](FormalDP/Papers/FederatedVanTrees/Functional/WeakSobolevRates.lean#L73)<br>[`SobolevRegression.vector_general`](FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean#L310)<br>[`SobolevRegression.vector_homogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean#L324)<br>[`SobolevRegression.maxFrequency_general`](FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean#L279)<br>[`SobolevRegression.maxFrequency_homogeneous`](FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean#L293) |
| [Proposition IV.9, p. 16](papers/van-trees/FedVanTrees_main.pdf#page=16) | Curve means at private random locations | [`SubgaussianCurves.independent_general`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L94)<br>[`SubgaussianCurves.independent_homogeneous`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L101)<br>[`SubgaussianCurves.independentRisk_eq_real`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L38) |
| [Proposition IV.10, p. 16](papers/van-trees/FedVanTrees_main.pdf#page=16) | Curve means on a shared public grid | [`SubgaussianCurves.common_general`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L173)<br>[`SubgaussianCurves.common_homogeneous`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L188)<br>[`SubgaussianCurves.commonRisk_eq_real`](FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean#L53) |

</details>

<details>
<summary>Appendices A–C · Regularity, posterior factorization and functional targets</summary>

| Paper | Result | Lean entrypoint |
|---|---|---|
| [Assumption 1, p. 17](papers/van-trees/FedVanTrees_main.pdf#page=17) | Raw scores and regularity of the observed likelihood | [`RecordSample.Likelihood.AssumptionOne.raw_identities`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L53)<br>[`RecordSample.Regularity.assumptionOne`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L194) |
| [Lemma A.1, p. 18](papers/van-trees/FedVanTrees_main.pdf#page=18) | One client's i.i.d. Fisher trace | [`singleClient_likelihood_trace`](FormalDP/Papers/FederatedVanTrees/Information/DominatedClient.lean#L51) |
| [Lemma A.2, p. 18](papers/van-trees/FedVanTrees_main.pdf#page=18) | Independent records with different laws | [`singleClient_dominated_matrix`](FormalDP/Papers/FederatedVanTrees/Information/DominatedClient.lean#L85) |
| [Lemma A.3, p. 19](papers/van-trees/FedVanTrees_main.pdf#page=19) | Posterior product law with private client state | [`IndexedProtocol.conditional_observation`](FormalDP/Probability/IndexedObservation.lean#L136)<br>[`IndexedProtocol.stopped_private_posterior`](FormalDP/Probability/StoppedPrivateState.lean#L116) |
| [Corollary A.4, p. 21](papers/van-trees/FedVanTrees_main.pdf#page=21) | Score decomposition and vanishing cross terms | [`IndexedProtocol.pointwise_decomposition`](FormalDP/Papers/FederatedVanTrees/Likelihood/PublicLikelihood.lean#L138) |
| [Lemma A.5, p. 21](papers/van-trees/FedVanTrees_main.pdf#page=21) | Trace contraction at each client | [`IndexedProtocol.likelihood_trace_contraction`](FormalDP/Papers/FederatedVanTrees/Likelihood/LikelihoodTrace.lean#L115) |
| [Theorem B.1, p. 24](papers/van-trees/FedVanTrees_main.pdf#page=24) | Matrix van Trees inequality and identity target | [`RecordSample.Likelihood.AssumptionOne.error_matrix`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L168)<br>[`RecordSample.Likelihood.AssumptionOne.contrasts`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L180)<br>[`RecordSample.Likelihood.AssumptionOne.identity_risk`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L150) |
| [Theorem B.2, p. 25](papers/van-trees/FedVanTrees_main.pdf#page=25) | Differentiable targets and the rectangular dual | [`IndexedProtocol.likelihood_functional_van_trees`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L272) |
| [Corollary B.3, p. 25](papers/van-trees/FedVanTrees_main.pdf#page=25) | Scalar targets with capped client weights | [`IndexedProtocol.likelihood_scalar_van_trees`](FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L294) |
| [Corollary C.1, p. 26](papers/van-trees/FedVanTrees_main.pdf#page=26) | Prediction with arbitrary ancillary clients | [`FeatureRecords.targetJoint_projection_lower`](FormalDP/Papers/FederatedVanTrees/Regression/FeatureRates.lean#L428)<br>[`FeatureRecords.targetJoint_lower`](FormalDP/Papers/FederatedVanTrees/Regression/FeatureRates.lean#L349) |

</details>

## Build and check

Install Lean via elan, Git and Python 3.11 or newer. Run these commands from the repository root. Elan selects [Lean 4.37.1](lean-toolchain) and Lake uses the [locked dependencies](lake-manifest.json).

```sh
lake exe cache get
python3 scripts/check_formalization.py --lean-only
```

The checker runs `lake build`, verifies dependency revisions, checks source layout and proof placeholders, and compares the audit against all public theorems and lemmas. It regenerates the [transitive axiom report](notes/axiom-audit.txt) using `#print axioms`. A [compiled environment check](scripts/CheckEnvironment.lean) compares library imports with the source graph and also checks the axioms of private and generated theorems. The permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The Lean audit runs without TeX sources. Correspondence with the papers requires a separate review.

To build only the library and its audit target, run `lake build`. After building, try these commands in a Lean file at the project root.

```lean
import FormalDP
#check FormalDP.DQMDensityModel.unifiedLocal_minimax_tendsto
#check FormalDP.CentralDQMDensityModel.exists_allRegime_efficiency_attaining_sequence
#check FormalDP.IndexedProtocol.likelihood_matrix_van_trees
#print axioms FormalDP.IndexedProtocol.likelihood_trace_contraction
```

For an interactive view of dependencies, run `python3 scripts/build_proof_graph.py --serve` and open [the local explorer](http://127.0.0.1:8765). Its edges come from compiled Lean declarations.

To look up a numbered equation in the federated paper, run `python3 scripts/check_van_trees.py --equations`. The output gives the page, equation label where available, and audited declaration. Add `--pages` to check the printed numbers with `pdftotext` or `--graph` to check proof paths after generating the explorer.

## Reuse the library

In a Lean project using the same [toolchain](lean-toolchain), pin a public FormalDP commit in `lakefile.toml`. The example below pins an earlier revision for Lean 4.37.1 that supports the privacy budget example. For the full library described here, replace `rev` with the full commit ID of the FormalDP 0.2.0 release.

```toml
[[require]]
name = "FormalDP"
git = "https://github.com/Ezrnest/FormalDP.git"
rev = "6dcf5517f43944572698bc5e8378024c5b5d2d45"
```

Run `lake update FormalDP` when adding or changing the dependency. Check that `lake-manifest.json` records the same commit, then commit both files. Ordinary builds reuse the lock.

For example, increasing either privacy budget preserves the guarantee.

```lean
import FormalDP.Privacy.ApproximateDP

open FormalDP

example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {M : Mechanism X Y n} {ε ε' δ δ' : ℝ}
    (h : IsApproxDP M ε δ) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    IsApproxDP M ε' δ' :=
  h.mono hε hδ
```

### Migrating from 0.1.0

Update the following imports under `FormalDP`. Each module keeps its file name.

| Modules | Former parent | New parent |
|---|---|---|
| `AuxiliaryPrivacy`, `ClientPrivacy` | `PrivateStatistics` | `Privacy` |
| `MatrixClient`, `SingleClient` | `Papers.FederatedVanTrees.Information` | `PrivateStatistics` |
| `Barycentric`, `Information` | `Papers.PreciseEfficiency.Contraction.PrivacyDominated` | `PrivateStatistics.Diameter` |
| `FisherBounds`, `Region` | `Papers.PreciseEfficiency.Geometry.Diameter` | `Statistics.Diameter` |

Replace `mechanismRisk_sub_le_probabilityTV` with [`mechanismRisk_sub_le_probabilityTV_of_laws`](FormalDP/Statistics/Decision/Risk.lean). Pass the two probability laws directly. For loss in $[0,B]$, the bound improves from $2B$ times total variation to $B$ times total variation.

### Choosing an interface

The [downstream examples](tests/Downstream.lean) exercise the public interfaces in 0.2.0.

| Problem | Entry point |
|---|---|
| Comparing decision problems | [`Minimax.compare` and `Minimax.compareOn`](FormalDP/Statistics/Decision/Minimax.lean) transfer a bound across candidate and parameter spaces. Choose the candidate before the parameter. See the [boundary examples](tests/FocusedMinimax.lean). |
| Approximating an unrestricted procedure | [`Minimax.compareOn_add`](FormalDP/Statistics/Decision/MinimaxApproximation.lean) transfers a uniform simulation error. `iInf_eq_of_approx` and `tendsto_of_iInf` cover the infimum and the large-budget limit. |
| Lower bounds from a prior | [`Minimax.le_valueOn_of_bayes`](FormalDP/Statistics/Decision/MinimaxBayes.lean) accepts a prior on an auxiliary space and a family of parameters. The sequence version only needs eventual support. |
| Quadratic loss under global constraints | [`constrainedMinimaxRisk_embedding_le`](FormalDP/PrivateStatistics/Risk/ConstrainedMinimax.lean) transports a lower bound through a record map and an output transformation. The two experiments can have different admissibility conditions. |
| A kernel with a custom input relation | [`IsZCDPKernel`](FormalDP/Privacy/KernelZCDP.lean) supports pre- and postprocessing. See [relation privacy](FormalDP/Privacy/RelationZCDP.lean) for independent random completion and conversions. |
| Record or client replacement | Import [record privacy](FormalDP/Privacy/RecordPrivacy.lean) or [client privacy](FormalDP/Privacy/ClientPrivacy.lean) independently of transcript and posterior theory. |
| Adaptive releases | [Finite composition](FormalDP/Privacy/Composition.lean) checks each stage almost everywhere under the actual prefix law. [Pathwise accounting](FormalDP/Privacy/PathwiseComposition.lean) allows costs to depend on the history. |
| Conditional Rényi bounds | [Joint releases and mixtures](FormalDP/Privacy/RenyiComposition.lean) require only the forward comparison on arbitrary measurable spaces. |
| Two input laws coupled at a random distance | [`RelationPrivacy.klDiv_path_coupling`](FormalDP/Privacy/PathKL.lean) bounds output KL by the budget times the second moment of the path length. |
| Squared loss for two equally likely targets | [`BinaryTesting.paired_squared_dist`](FormalDP/Statistics/Decision/BinaryTesting.lean) gives $d^2 e^{-c}/4$ for target distance $d$ and one-sided KL at most $c$. |
| Squared loss with a random path length $m$ | [`IsZCDPKernel.paired_squared_path`](FormalDP/PrivateStatistics/CoupledRisk.lean) averages $e^{-\rho m^2}$ over coupled inputs, with no second moment requirement. |
| Interactive federated estimation | [`federatedMinimaxRisk_testing_exp`](FormalDP/PrivateStatistics/FederatedTesting.lean) gives a two-point bound that recovers the exact [cube risk](FormalDP/Papers/FederatedVanTrees/Regression/GaussianRates.lean) at zero budget. |
| Few coordinates change in each neighbouring pair | [`SparseGaussian.private_release`](FormalDP/Privacy/SparseGaussian.lean) allows different sensitivities, including zero. [Parallel composition](FormalDP/Privacy/ParallelZCDP.lean) also covers independent releases and state updates on disjoint batches. |
| Fisher information at one site | [Record comparisons](FormalDP/PrivateStatistics/SingleClient.lean) and [matrix and scalar contraction](FormalDP/PrivateStatistics/MatrixClient.lean) are available independently of the federated protocols. |
| IID records at one site | Import [`FormalDP.PrivateStatistics.Diameter.VanTrees`](FormalDP/PrivateStatistics/Diameter/VanTrees.lean). `DominatedFamily.private_iid_trace` combines the sampling, operator norm and diameter bounds before prior averaging. Use `RegularExperiment.private_iid_trace_of_envelope` for a model-specific bound on Γ. |
| Independent records at one site | Import [`FormalDP.PrivateStatistics.SingleSiteVanTrees`](FormalDP/PrivateStatistics/SingleSiteVanTrees.lean). Use `DominatedSite.private_trace` for heterogeneous spaces or `private_trace_mechanism` for a common space. Both allow general measurable inputs and outputs. The [likelihood and matrix results](FormalDP/Papers/FederatedVanTrees/Likelihood/SingleSite.lean) retain the original transcript. |

The namespace is `FormalDP`. The shared libraries can be imported independently of the paper modules.

| Imports | Topics |
|---|---|
| [Analysis](FormalDP/Analysis.lean) · [LinearAlgebra](FormalDP/LinearAlgebra.lean) | Differentiation, asymptotics, positive operators and inverse information loss |
| [Probability](FormalDP/Probability.lean) · [Statistics](FormalDP/Statistics.lean) | Kernels, i.i.d. laws, scores, Fisher information and statistical experiments |
| [Privacy](FormalDP/Privacy.lean) · [PrivateStatistics](FormalDP/PrivateStatistics.lean) | Privacy definitions, composition, private releases and minimax risk |

The [full library](FormalDP.lean) also includes finite-sample results. See the [architecture guide](notes/architecture.md) for module boundaries.

## Citation and licensing

Cite the [software](CITATION.cff) with the revision you used and the relevant paper. Original code is licensed under [Apache-2.0](LICENSE). The [manuscripts](papers/README.md) and [third-party viewer assets](tools/proof-graph/README.md#third-party-assets) have separate terms.
