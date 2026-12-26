# Library architecture

The Lake package, root module and root namespace are all named `FormalDP`. Import `FormalDP` for the whole library, or import a single module for a smaller set of dependencies. The module path identifies the file. The two results below are in the root namespace.

```lean
import FormalDP.PrivateStatistics.SingleClient

#check FormalDP.singleClient_conditional_energy
#check FormalDP.singleClient_zcdp_information_min
```

## Shared libraries

| Import | Mathematical content |
|---|---|
| [FormalDP.Analysis](../FormalDP/Analysis.lean) | Differentiation, inverse maps, integration and convergence |
| [FormalDP.LinearAlgebra](../FormalDP/LinearAlgebra.lean) | Positive operators, Gram matrices, generalized inverses and singular losses |
| [FormalDP.Probability](../FormalDP/Probability.lean) | Kernels, product laws, conditional moments, noise distributions and public transcripts |
| [FormalDP.Statistics](../FormalDP/Statistics.lean) | Quadratic mean differentiability, scores, Fisher information, van Trees inequalities and statistical models |
| [FormalDP.Privacy](../FormalDP/Privacy.lean) | Neighbouring datasets, differential privacy, Rényi divergence and composition |
| [FormalDP.PrivateStatistics](../FormalDP/PrivateStatistics.lean) | Private releases, inherited regularity, decision theory and minimax risk |

The first three libraries form the foundations. Statistics and Privacy can be used separately. PrivateStatistics connects the two. None of these libraries imports a paper module.

The [Euclidean space](../FormalDP/LinearAlgebra/Euclidean.lean) `FormalDP.E p` abbreviates `EuclideanSpace ℝ (Fin p)` and uses Mathlib's measurable and Borel structures.

After `import FormalDP.Privacy` and `open FormalDP`, use dot notation on a privacy proof `h` to relax the budget.

| Lemma | Proof for the larger budget | Conditions |
|---|---|---|
| [`IsZCDP.mono`](../FormalDP/Privacy/ZCDP.lean) | `h.mono hρ` | `hρ : ρ ≤ ρ'` |
| [`IsApproxDP.mono`](../FormalDP/Privacy/ApproximateDP.lean) | `h.mono hε hδ` | `hε : ε ≤ ε'` and `hδ : δ ≤ δ'` |
| [`IsGDP.mono`](../FormalDP/Privacy/GDP/Gaussian.lean) | `h.mono hμ hμν` | `hμ : 0 ≤ μ` and `hμν : μ ≤ ν` |

### Adaptive releases

[AdaptiveRecords](../FormalDP/Privacy/AdaptiveRecords.lean) defines the transcript, its prefixes and measurable selection for all three privacy notions.
[RenyiComposition](../FormalDP/Privacy/RenyiComposition.lean) proves the one-sided inequalities for conditional laws, mixtures and complete histories.
[Composition](../FormalDP/Privacy/Composition.lean) applies them to ordered input relations and to finite replacement-private mechanisms. For each adjacent pair and Rényi order, check the conditional bound almost everywhere under the first input's prefix law. The exceptional sets may depend on the stage, pair and order.
[PathwiseComposition](../FormalDP/Privacy/PathwiseComposition.lean) uses a bound on the cumulative cost under the actual law.

For independent products, import [RenyiProduct](../FormalDP/Privacy/RenyiProduct.lean). Import [ClientPrivacy](../FormalDP/Privacy/ClientPrivacy.lean) for whole-client comparisons and [RecordTranscript](../FormalDP/PrivateStatistics/RecordTranscript.lean) for posterior assumptions.

### Relations, testing and squared loss

For a kernel `K`, [`IsZCDPKernel K R ρ`](../FormalDP/Privacy/KernelZCDP.lean) compares ordered pairs in `R`. [Record privacy](../FormalDP/Privacy/RecordPrivacy.lean) uses a separate relation at each site. [Auxiliary privacy](../FormalDP/Privacy/AuxiliaryPrivacy.lean) fixes the context before making the comparison. [Pure DP implies zCDP](../FormalDP/Privacy/RelationZCDP.lean) for a symmetric relation. The reverse conversion to approximate DP requires a failure probability strictly between zero and one. A random completion can map adjacent inputs to the same point.

The [central](../FormalDP/Privacy/RenyiKL.lean) and [federated](../FormalDP/PrivateStatistics/RecordTesting.lean) `testing_lower_exp` theorems give a lower bound of $e^{-d^2}/2$ on the sum of the two error probabilities. Here $d=n\sqrt{\rho}$ or $d=\sum_i n_i\sqrt{\rho_i}$. The bound strictly improves `testingMass d` for positive $d$. Both formulas give one half at zero.

For squared loss use [`BinaryTesting.paired_squared_direct`](../FormalDP/Statistics/Decision/BinaryTesting.lean) for real estimates or `paired_squared_dist` for distances. These apply [`separated_squared_sum`](../FormalDP/Probability/BinaryTesting.lean) to distances from the estimate to both targets. No moment assumption on the estimate is required.

For a coupling with measurable pairwise KL bound $c$, [`coupled_squared_dist`](../FormalDP/Statistics/Decision/BinaryTesting.lean) gives $\Delta^2\mathbb E[e^{-c}]/4$ for targets at distance $\Delta$. A [path of length $m$](../FormalDP/PrivateStatistics/CoupledRisk.lean) gives $c=\rho m^2$. The [federated bound](../FormalDP/PrivateStatistics/FederatedTesting.lean) uses $c=d^2$ for any pair of sitewise sampling laws. On the cube $[-a,a]^p$, opposite corners give $pa^2 e^{-d^2}$.

## Theorems and applications

- [PreciseEfficiency](../FormalDP/Papers/PreciseEfficiency.lean) contains the two efficiency papers. Start with `Setup` for risk and budget scales and `Geometry` for the limiting constants. `LowerBounds` and `UpperBounds` supply the two sides of the results in `Efficiency`. See `Applications` for concrete models.
- [FederatedVanTrees](../FormalDP/Papers/FederatedVanTrees.lean) derives information bounds for the full interactive transcript, then applies the [functional van Trees inequality](../FormalDP/Statistics/VanTrees/Functional.lean) to statistical models. Start with the [matrix inequality](../FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L247) and the [risk over the original protocols](../FormalDP/PrivateStatistics/PublicMinimax.lean#L154). The [functional mean results](../FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean) use a common centered pointwise sub-Gaussian bound under both observation designs.
- [FiniteSample](../FormalDP/Papers/FiniteSample.lean) contains additional finite-sample results for [scalar means](../FormalDP/Papers/FiniteSample/CentralScalar.lean), [vector means](../FormalDP/Papers/FiniteSample/VectorMean.lean) and [federated models](../FormalDP/Papers/FiniteSample/FederatedRates.lean).

See the [paper index](theorem-map.md) for the scope of each result and the assumptions used in Lean. The [proof explorer](../tools/proof-graph/README.md) shows declaration-level dependencies.

### Finite partitions in the DP efficiency proof

Start with the [partition profile](../FormalDP/Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition/Profile.lean) for the half-L¹ norm and score map.
[Gaussian coordinates](../FormalDP/Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition/Coordinates.lean) identify the covariance and handle unused labels.
The [isometric embedding](../FormalDP/Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition/Embedding.lean) connects the partition score to conditional expectation.
The [window bound](../FormalDP/Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition.lean) makes that approximation uniform on score balls.

### Federated van Trees modules

The single-client results are in `FormalDP/PrivateStatistics/`. The protocol and allocation arguments are in `FormalDP/Papers/FederatedVanTrees/`. To follow the lower bound from an experiment to an estimator, start with the record model in `Records` and the transcript likelihood in `Likelihood`.

| Question | Directories and entry points |
|---|---|
| How does privacy constrain the transcript? | [Protocol](../FormalDP/Papers/FederatedVanTrees/Protocol/IndexedExamples.lean) gives privacy examples. [SingleClient](../FormalDP/PrivateStatistics/SingleClient.lean) and [MatrixClient](../FormalDP/PrivateStatistics/MatrixClient.lean) bound the information from one client. |
| How does the information bound control risk? | [Allocation](../FormalDP/Papers/FederatedVanTrees/Allocation/ExactDual.lean) gives the matrix dual. [BayesianRisk](../FormalDP/Papers/FederatedVanTrees/BayesianRisk/RoundRisk.lean) bounds risk over multiple rounds. |
| Which assumptions hold at each site? | [Domination](../FormalDP/Papers/FederatedVanTrees/Domination/DominatedRisk.lean) handles fixed dominating measures. [Sites](../FormalDP/Papers/FederatedVanTrees/Sites/SiteRisk.lean) uses site information matrices. |
| How does the result apply to the original records? | [Records](../FormalDP/Papers/FederatedVanTrees/Records/DirectProtocol.lean) treats heterogeneous records. [Likelihood](../FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean) connects the transcript density to Assumption 1. |
| Which directions are estimable? | [Design](../FormalDP/Papers/FederatedVanTrees/Design/RankOne.lean) studies directional observations. [Comparisons](../FormalDP/Papers/FederatedVanTrees/Comparisons/BradleyLower.lean) treats Bradley–Terry graphs. |
| What rates follow for functions? | [Regression](../FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean) treats Sobolev regression. [Functional](../FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean) treats discretely observed random curves. |

For independent records at one site, import [`FormalDP.PrivateStatistics.SingleSiteVanTrees`](../FormalDP/PrivateStatistics/SingleSiteVanTrees.lean). Use `DominatedSite.private_trace` for record-specific spaces or `private_trace_mechanism` for a common space. Both allow nonidentical distributions and arbitrary measurable input and output spaces under the stated density and Fisher hypotheses. The proof applies [the projected Fisher trace cap](../FormalDP/PrivateStatistics/MatrixClient.lean) at each parameter and integrates the minimum in [the scalar channel inequality](../FormalDP/Statistics/VanTrees/ChannelTrace.lean). It requires no federated protocol or posterior factorization.

For iid records, [the diameter bound](../FormalDP/PrivateStatistics/Diameter/VanTrees.lean) uses the same projected score and van Trees inequality. `DominatedFamily.private_iid_trace` also bounds the output information by the trace envelope of the [unit-diameter information region](../FormalDP/Statistics/Diameter/Region.lean). The [focused examples](../tests/FocusedDiameter.lean) show how to provide a model-specific envelope and handle zero records or zero budget. The efficiency proof retains the whole information matrix for general losses.

For a matrix allocation shared by all readouts, [`record_matrix_allocation`](../FormalDP/Papers/FederatedVanTrees/Likelihood/SingleSite.lean) keeps the original, countably generated output. On finite input spaces the [mixture score](../FormalDP/Statistics/DensityModels/FiniteMixture.lean) only requires the mass derivative identity at the parameter of interest.

## Verification

The [architecture checker](../scripts/check_architecture.py) enforces import boundaries, checks cycles and verifies coverage by the public entrypoints. Audit commands are isolated in [FormalDP.Audit.All](../FormalDP/Audit/All.lean). Building the default Lake targets checks the library and `FormalDPAudit`. The [formalization checker](../scripts/check_formalization.py) compares audited declarations with the source inventory and verifies their transitive axioms. A [second check](../scripts/CheckEnvironment.lean) reads the compiled library, compares its internal imports with the source graph and checks the axioms of every theorem, including private and generated declarations.
