# Library architecture

The Lake package, root module and root namespace are all named `FormalDP`. Import `FormalDP` for the whole library, or import a single module for a smaller set of dependencies. The module path identifies the file. The two results below are in the root namespace.

```lean
import FormalDP.Papers.FederatedVanTrees.Information.SingleClient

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

## Theorems and applications

- [PreciseEfficiency](../FormalDP/Papers/PreciseEfficiency.lean) contains the two efficiency papers. Start with `Setup` for risk and budget scales and `Geometry` for the limiting constants. `LowerBounds` and `UpperBounds` supply the two sides of the results in `Efficiency`. See `Applications` for concrete models.
- [FederatedVanTrees](../FormalDP/Papers/FederatedVanTrees.lean) derives information bounds for the full interactive transcript, then applies the [functional van Trees inequality](../FormalDP/Statistics/VanTrees/Functional.lean) to statistical models. Start with the [matrix inequality](../FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean#L252) and the [risk over the original protocols](../FormalDP/PrivateStatistics/PublicMinimax.lean#L154). The [functional mean results](../FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean) use a common centered pointwise sub-Gaussian bound under both observation designs.
- [FiniteSample](../FormalDP/Papers/FiniteSample.lean) contains additional finite-sample results for [scalar means](../FormalDP/Papers/FiniteSample/CentralScalar.lean), [vector means](../FormalDP/Papers/FiniteSample/VectorMean.lean) and [federated models](../FormalDP/Papers/FiniteSample/FederatedRates.lean).

See the [paper index](theorem-map.md) for the scope of each result and the assumptions used in Lean. The [proof explorer](../tools/proof-graph/README.md) shows declaration-level dependencies.

### Finite partitions in the DP efficiency proof

Start with the [partition profile](../FormalDP/Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition/Profile.lean) for the half-L¹ norm and score map.
[Gaussian coordinates](../FormalDP/Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition/Coordinates.lean) identify the covariance and handle unused labels.
The [isometric embedding](../FormalDP/Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition/Embedding.lean) connects the partition score to conditional expectation.
The [window bound](../FormalDP/Papers/PreciseEfficiency/Efficiency/DP/ProjectivePartition.lean) makes that approximation uniform on score balls.

### Federated van Trees modules

Each link opens a representative file under `FormalDP/Papers/FederatedVanTrees/`. To follow the lower bound from an experiment to an estimator, start with the record model in `Records` and the transcript likelihood in `Likelihood`.

| Question | Directories and entry points |
|---|---|
| How does privacy constrain the transcript? | [Protocol](../FormalDP/Papers/FederatedVanTrees/Protocol/IndexedExamples.lean) gives privacy examples. [Information](../FormalDP/Papers/FederatedVanTrees/Information/SingleClient.lean) bounds the information from one client. |
| How does the information bound control risk? | [Allocation](../FormalDP/Papers/FederatedVanTrees/Allocation/ExactDual.lean) gives the matrix dual. [BayesianRisk](../FormalDP/Papers/FederatedVanTrees/BayesianRisk/RoundRisk.lean) bounds risk over multiple rounds. |
| Which assumptions hold at each site? | [Domination](../FormalDP/Papers/FederatedVanTrees/Domination/DominatedRisk.lean) handles fixed dominating measures. [Sites](../FormalDP/Papers/FederatedVanTrees/Sites/SiteRisk.lean) uses site information matrices. |
| How does the result apply to the original records? | [Records](../FormalDP/Papers/FederatedVanTrees/Records/DirectProtocol.lean) treats heterogeneous records. [Likelihood](../FormalDP/Papers/FederatedVanTrees/Likelihood/AssumptionOne.lean) connects the transcript density to Assumption 1. |
| Which directions are estimable? | [Design](../FormalDP/Papers/FederatedVanTrees/Design/RankOne.lean) studies directional observations. [Comparisons](../FormalDP/Papers/FederatedVanTrees/Comparisons/BradleyLower.lean) treats Bradley–Terry graphs. |
| What rates follow for functions? | [Regression](../FormalDP/Papers/FederatedVanTrees/Regression/SobolevRegression.lean) treats Sobolev regression. [Functional](../FormalDP/Papers/FederatedVanTrees/Functional/SubgaussianCurves.lean) treats discretely observed random curves. |

## Verification

The [architecture checker](../scripts/check_architecture.py) enforces import boundaries, checks cycles and verifies coverage by the public entrypoints. Audit commands are isolated in [FormalDP.Audit.All](../FormalDP/Audit/All.lean). Building the default Lake targets checks the library and `FormalDPAudit`. The [formalization checker](../scripts/check_formalization.py) compares audited declarations with the source inventory and verifies their transitive axioms.
