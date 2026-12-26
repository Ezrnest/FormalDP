import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectiveConstant
import FormalDP.Statistics.DensityModels.TangentL1
import FormalDP.Statistics.DensityModels.TangentL1Measurable
import FormalDP.Statistics.Experiments.FinitePartitionZeroMass
import FormalDP.Statistics.Experiments.RefiningPartition
import FormalDP.PrivateStatistics.HistogramZeroMass
import FormalDP.Statistics.Models.Categorical.CountLimits
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramBias
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramAttainmentAssembly

/-!
# Efficiency / DP / ProjectivePartition

Realization of the manuscript's projective family `𝔓₀` and of the concrete
objects `(E_k, B_𝒫, G_𝒫, V, A)` that instantiate the abstract parameters
`(ι, Ek, B, G, V, A)` of `dpProjectiveProfileConstant`
(`Efficiency/DP/ProjectiveConstant.lean`). The construction identifies
the realization of `𝔓₀` with the
manuscript’s formulas. Efficiency is a separate statement.

## The profile spaces and their norms

* `E_k = {x ∈ ℝᵏ : 1ᵀx = 0}` with `‖x‖_{E_k} = ½‖x‖₁` — **not** the Euclidean
  norm and **not** the un-rescaled `L¹` norm.  It is realized as
  `dpPartitionProfileSpace d := TangentL1 (Measure.count : Measure (Option (Fin d)))`,
  i.e. as the zero-sum cell coordinates (`dpZeroSumCells d` is `E_k` as a set).
  The type carries the library `L¹` norm, and the manuscript's `½‖·‖₁` is the
  library's `TangentL1.halfNorm`, with the conversion factor

  `‖g‖ = 2 * TangentL1.halfNorm g`,   `dist f g = 2 * TangentL1.halfNorm (f - g)`

  (`dpPartitionNorm_eq_two_mul_halfNorm`, `dpPartitionDist_eq_two_mul_halfNorm`).
* `V := E₀ = L¹₀(P₀)` with `‖f‖_{E₀} = ½ E₀|f|`, realized as `TangentL1 P₀` with
  the same conversion factor.  `A h = hᵀ s₀` is `dpAmbientScoreMap P₀ s₀ …`, and
  `dpAmbientScoreMap_norm` gives `‖A h‖ = ambientNorm P₀ (fun x => ⟪s₀ x, h⟫)`,
  i.e. the manuscript's `q₀(h) = ‖hᵀs₀‖_{E₀}` with the half norm.  The window is
  encoded as `{h : ‖A h‖ ≤ R}`.

### Factor audit: the `1/2` is inside the coordinate

Recording a conversion factor is *not* enough, because `ProfileKernel.profile`
uses the input space only through `dist x y` (`Privacy/Profile.lean`), so the
kernel class is metric-sensitive.  What makes the instantiation faithful is that
the factor is carried **inside the coordinate**, so that the metric on the image
*is* the manuscript's:

* `halfTangentCoordinate g … = (1/2) • [g]` is the `1/2`-scaled coordinate
  (`Statistics/DensityModels/TangentL1.lean`), hence
  `‖halfTangentCoordinate g …‖ = (∑ a, |g a|) / 2` — the manuscript's `E_k` norm
  (`dpPartitionHalfTangentCoordinate_norm_count`) — and, decisively,
  `dist (halfTangentCoordinate g …) (halfTangentCoordinate k …) = ½ ∑ a |g a - k a|`
  — the manuscript's `E_k` **distance**
  (`dpPartitionHalfTangentCoordinate_dist_count`).  The `E₀` counterpart is
  `dpPartitionAmbientScoreMap_dist`: `dist (A h) (A k) = ambientNorm P₀ (fun x => ⟪s₀ x, h - k⟫)`.
* `B_𝒫 = dpPartitionScoreMap` lands in that `1/2`-scaled coordinate, so
  `dpPartitionScoreMap_dist` gives
  `dist (B_𝒫 h) (B_𝒫 k) = ½ ∑ a |(B_𝒫 h)_a - (B_𝒫 k)_a|`, the manuscript's `E_k`
  distance between cell score vectors.  **No rescaling of `B` or `G` is applied
  and none is needed**; `(1/2) • B` would place the kernel class at *half* the
  manuscript's distances, a new error rather than a correction.
* The mirror-image trap is named and measured:
  `dpPartitionRawCoordinate g = 2 • halfTangentCoordinate g` and
  `dpPartitionScoreMapRaw = 2 • dpPartitionScoreMap` (on `B_𝒫`), and likewise
  `dpAmbientScoreMapRaw = 2 • dpAmbientScoreMap` (on `A`, i.e. the un-halved
  window radius), are the *un-halved* coordinates, whose distances are **twice**
  the manuscript's (`dpPartitionScoreMapRaw_dist`, `dpAmbientScoreMapRaw_dist`,
  via the reusable `dpPartitionDist_two_smul`).  They are recorded only to
  certify the factor, and must not be used as `B_𝒫` / `A`.
* For `G_𝒫` the factor lives in `T`: `dpPartitionStateLaw_map_two_smul` shows
  that doubling the coordinates of `dpPartitionStateLaw T q` recovers the raw
  (manuscript-coordinate) law, with coefficient map `2 • T`.  Hence the
  admissibility condition on `T` is that `2 • T` be the raw
  full-mass-coordinate embedding, i.e. `T` must itself be the `1/2`-scaled
  embedding.  A raw-coordinate `T` would inflate the covariance by `4` with no
  visible symptom.  This condition is **met, and proved**, by the constructed
  canonical map `T = dpPartitionGaussianEmbedding` (§9):
  `dpPartitionGaussianEmbedding_two_smul_eq_raw` gives `2 • T = dpPartitionRawGaussianEmbedding`,
  whose values are the raw classes `dpPartitionRawCoordinate (ω v)` of the
  full-mass coordinate vectors.

## `B_𝒫` (item 1)

For a finite measurable partition `f : X → Option (Fin d)` (cells `f ⁻¹' {a}`),
`B_𝒫 h` has cell coordinates
`(B_𝒫 h)_a = ∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫ ∂P₀` (`dpPartitionCellScoreFunction`).
These lie in `E_k` because `∑_a (B_𝒫 h)_a = ∫ x, ⟪s₀ x, h⟫ ∂P₀ = 0` whenever
`s₀` is `P₀`-centred (`dpPartitionCellScoreFunction_sum_zero`).  The
`B_apply`-type theorem is `dpPartitionScoreMap_apply`: it identifies the value of
the continuous linear map `dpPartitionScoreMap` with the `1/2`-scaled coordinate
of that cell vector.  `dpZeroSumCells d` is `E_k` as a set, and
`dpPartitionCellScoreVector_pairing` records the `Option (Fin d)` ↔ cell
correspondence `⟪∫ x in f ⁻¹' {a}, s₀ x, h⟫ = ∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫`.

## `G_𝒫` (item 2)

`dpPartitionCellCovariance π = diagonal π − ππᵀ` is the manuscript's
`Σ_π = diag(π) − ππᵀ`; it annihilates the all-ones direction
(`dpPartitionCellCovariance_mulVec_one_eq_zero`, i.e. it is supported on `E_k`),
and its non-baseline block is exactly the library's `categoricalCovariance`
(`dpPartitionCellCovariance_nonbaseline_block`), the `d = k − 1`
free-coordinate identification.  `dpPartitionStateLaw T q` is the push-forward
of the library's `translatedCategoricalGaussianLaw (categoricalCountCovarianceFactor q) 0`
along a continuous linear coordinate map `T : E d →L[ℝ] dpPartitionProfileSpace d`.
The canonical `T` is **constructed** in §9 as `dpPartitionGaussianEmbedding`: the
full-mass coordinate correspondence `dpPartitionFullMassCellsEquiv : (Fin d → ℝ) ≃ₗ dpZeroSumCells d`
(full-mass ↔ free coordinates), the `1/2`-scaled embedding, with the scaling
identity `2 • T = dpPartitionRawGaussianEmbedding` and the isometry
`‖T v‖ = dpPartitionFreeHalfNorm d (free v)` both proved.

## Global representatives (item 5)

Partitions are taken modulo `P₀`-null cells.  `dpPartitionMergeNullCells` is the
representative operation (`mergeNullCells`); `dpPartitionCellScoreFunction_mergeNullCells`
shows `B_𝒫` is *literally unchanged* by it (null cells contribute the zero
coordinate), while `dpPartitionMergeNullCells_map_eq` shows the induced
categorical law — hence the parameter `q` of `G_𝒫` — is unchanged.
`dpPartition_exists_categoricalParameter` is the bridge
`exists_option_categoricalParameter_map_eq` producing `q : CategoricalParameter d`
with `P₀.map f = categoricalLaw q`; §10 removes its all-fibres-positive
hypothesis by discarding the unused labels.

## Instantiation (item 6)

`dpProjectivePartitionConstant` plugs the concrete `V`, `ι`, `Ek` and `A` into
`dpProjectiveProfileConstant`, and `dpProjectivePartitionConstant_eq` is its
term-by-term (`rfl`) identification with the manuscript's
`⨆_R ⨅_𝒫 ⨅_K ⨆_{h ∈ R K₀} ∫∫`.  There is deliberately **no** second
"manuscript constant" definition with an equality proved against it: the
correspondence is the parameter instantiation together with this expansion.

The claim "the kernel class is the manuscript's" is *proved*, not asserted: it
rests on the metric identities of the factor audit above —
`dpPartitionScoreMap_dist` (on `E_k`), `dpPartitionAmbientScoreMap_dist` and
`dpAmbientScoreMap_norm` (on `E₀`, i.e. `q₀(h)` and the window `{h : ‖A h‖ ≤ R}`),
and `dpPartitionStateLaw_map_two_smul` (on `G_𝒫`'s coordinate convention).

## Coordinate identities and the scope of relabeling

* **Coordinates.** `G_𝒫`'s canonical coordinate map
  `T : E d →L[ℝ] dpPartitionProfileSpace d` is constructed in §9 as
  `dpPartitionGaussianEmbedding` (the `1/2`-scaled full-mass-coordinate
  embedding), together with the full-mass ↔ free-coordinate linear equivalence
  `dpPartitionFullMassCellsEquiv`, the scaling identity
  `dpPartitionGaussianEmbedding_two_smul_eq_raw` (`2 • T` is the raw embedding,
  i.e. the admissibility condition of `dpPartitionStateLaw_map_two_smul`, here
  instantiated), the isometry `dpPartitionGaussianEmbedding_isometry` /
  distance identity `dpPartitionGaussianEmbedding_dist_eq`, and injectivity.
  The isometry is for the transported `E_k` norm `dpPartitionFreeHalfNorm`,
  **not** for the Euclidean norm of `E d`; no Euclidean isometry is claimed.
* **Unused labels.** Discarding unused labels is done in §10.
  `dpPartitionLabelEquiv` relabels the used labels `Set.range f` by
  `Option (Fin d')`, `d' = |Set.range f| − 1`, and
  `dpPartition_exists_categoricalParameter_range` produces
  `q : CategoricalParameter d'` with
  `P₀.map f = (categoricalLaw q).map (Subtype.val ∘ e)`, so the hypothesis
  `∀ a, P₀ (f ⁻¹' {a}) ≠ 0` of `dpPartition_exists_categoricalParameter` is
  removed (the merged representative gets it with
  `mergeNullCells_positive_range`, giving
  `dpPartitionMergeNullCells_exists_categoricalParameter`).
* **Isometry.** The isometric embedding `I_𝒫 : E_k ↪ E₀` is
  constructed in §11 as `dpPartitionEmbedding`: the piecewise function
  `x ↦ g_{f x}/π_{𝒫,f x}` in the `1/2`-scaled `L¹(P₀)` coordinate.  The cell
  masses arrive as the function `dpPartitionCellMass P₀ f a = (P₀ (f ⁻¹' {a})).toReal`,
  with its agreement with the packaged `CategoricalParameter` law in
  `dpPartitionCellMass_eq_categoricalWeight` (and the `ℝ≥0∞` form
  `dpPartitionCellMass_eq_categoricalLaw_apply`); the positivity it needs is
  `dpPartitionCellMass_ne_zero_iff`, i.e. "every label is used and every used
  cell is `P₀`-non-null" — exactly the effective-alphabet normal form that §10
  produces, so **no** positivity hypothesis is smuggled in: without it `I_𝒫` is
  genuinely not an isometry (a null cell's coordinate would be lost).  The
  decisive statements are the isometry `dpPartitionEmbedding_norm`
  (`‖I_𝒫 x‖_{E₀} = ‖x‖_{E_k}`, both sides the library norm, i.e. the manuscript's
  half-`L¹` norm up to the common factor `2`; the `1/2` sits inside the
  coordinate and is not applied twice), its distance form
  `dpPartitionEmbedding_dist_eq` (the `hI` of `dpProfileKernelPrecompose`), the
  measurability `dpPartitionEmbedding_measurable` (via the continuous-linear
  `dpPartitionEmbeddingCLM`, which is `1`-Lipschitz because it is an isometry),
  and the cell-average property `dpPartitionCellFunction_setIntegral`.
* **Conditional expectation in `L¹(P₀)`.** The second assertion about
  `I_𝒫`, the identity `I_𝒫 ∘ B_𝒫 = E_{θ₀}(· | σ f)`, is proved in §12 as
  `dpPartitionEmbeddingAe_coeFn_condExp`: the `L¹(P₀)` representatives agree
  `P₀`-almost everywhere,
  `(I_𝒫 (B_𝒫 h) : L¹(P₀)) =ᵐ[P₀] (1/2)·E_{θ₀}(hᵀs₀ | σ f)`.
  No conditional-expectation **operator** on `TangentL1 P₀` is needed (and none
  exists in the library): the statement at the level of `L¹(P₀)` representatives
  is a genuine assertion, and it is derived from `dpPartitionCellFunction_setIntegral`
  through `FormalDP.cellMean_eq_condExp` (`UpperBounds/DP/HistogramBias.lean`).  The
  factor `1/2` is the one already inside `halfTangentCoordinate`
  (`dpHalfTangentCoordinate_coeFn`), the same convention as the isometry, and is
  not applied twice; note that the library's `condExp` takes the σ-algebra
  *first* (`condExp m μ f`, notation `μ[f | m]`).
  `dpPartitionEmbeddingAe_dist_ambientScoreMap` (and its literal form
  `…_eq_half_integral`) **identify** the assembly's `hApprox` quantity:
  `dist (I_𝒫 (B_𝒫 h)) (A h) = ambientNorm P₀ (E_{θ₀}(hᵀs₀|σ f) − hᵀs₀)
  = ½ ∫ |E_{θ₀}(hᵀs₀|σ f) − hᵀs₀| dP₀`.
* **Score approximation (`lem:score-approximating-partitions`) at the
  `L²(P₀)` level.**  The quantitative bound behind `δ = c_R‖s₀ − s_𝒫‖_{L²(P₀)}` is
  supplied in §13.  The objects are the cellwise sheet
  `dpPartitionEmbeddingAe_scoreSheet` (`s_𝒫 = P₀[s₀ | σ f]`, with
  `…_scoreSheet_memLp` from `MemLp.condExp`; a score `s₀ : Score P₀ p` supplies the
  hypothesis through `Score.memLp`, see `…_scoreSheet_memLp_of_score`), the **vector**
  identity `dpPartitionEmbeddingAe_inner_scoreSheet`
  (`E_{θ₀}(hᵀs₀ | σ f) = hᵀs_𝒫`, an instance of
  `ContinuousLinearMap.comp_condExp_comm` with `T = innerSL ℝ h`) together with its
  interface to §12, `dpPartitionEmbeddingAe_coeFn_condExp_scoreSheet`, and the
  honest `L²(P₀)` elements `dpPartitionEmbeddingAe_scoreResidual` /
  `…_scoreResidualDirection` (`Lp (E p) 2 P₀`, `Lp ℝ 2 P₀`).  The window constant is
  `dpPartitionEmbeddingAe_windowRadius K = sup_{h∈K}‖h‖`, whose only input is `K`,
  hence *no* partition datum; the uniform control is
  `…_norm_scoreResidualDirection_le_windowRadius`, and the `hApprox` shape
  `dist (I_𝒫 (B_𝒫 h)) (A h) ≤ (c_R/2)·‖s₀ − s_𝒫‖_{L²(P₀)}` is
  `dpPartitionEmbeddingAe_dist_le_windowRadius_mul`, with the
  `½∫|·| ≤ ½‖·‖_{L¹} ≤ ½‖·‖_{L²}` step isolated in
  `…_integral_abs_le_norm_scoreResidualDirection` (`L²(P₀) ⊆ L¹(P₀)`, a probability
  measure).  **Caveat, not assumed away.**  The window is encoded by `‖A h‖ ≤ R`,
  which does not bound `‖h‖` on its own (`A` may have a kernel); each window-uniform
  statement therefore carries the explicit hypothesis `BddAbove (‖·‖ '' RK₀)`, the
  formal content of the compactness of the manuscript's `K₀`.  Where it is missing,
  nothing is substituted: no bound is claimed.  §13b adds the **explicit-constant**
  route, `δ = (C₀·R/2)·‖s₀ − s_𝒫‖_{L²(P₀)}` with the manuscript's
  `C₀ = sup_{‖A u‖ ≤ 1}‖u‖` (`dpPartitionEmbeddingAe_scoreWindowRadius`): there a
  *single*, `R`-independent hypothesis (boundedness of the **unit** score ball)
  replaces the per-`R` `hK`, and injectivity of `A` — i.e. `q₀` being a norm — is
  **derived** from it (`dpPartitionEmbeddingAe_eq_zero_of_norm_apply_eq_zero`)
  rather than assumed; the resulting statements carry no `hK` at all
  (`dpPartitionEmbeddingAe_dist_le_scoreWindowRadius_mul`).
* **Scope of relabeling.** The effective-alphabet bridge
  `dpPartitionEmbeddingAe_exists_positive_partition` (§12a) relabels any finite
  measurable partition whose *used* cells are `P₀`-non-null into one with
  `∀ a, π_{𝒫',a} ≠ 0` **and** the same cells (`f x = f x' ↔ g x = g x'`), which is
  the normal form `dpPartitionEmbedding` needs.  It does **not** transport the
  partition constant, and that must not be silently assumed: `structure
  DPFinitePartition` carries only `{d, f, measurable_f}` — **no** positivity field —
  so `dpProjectivePartitionConstant`'s `⨅_𝒫` ranges over *all* measurable finite
  partitions, while the all-positive representatives form only a *subclass*.
  Restricting the infimum to positive cells gives
  `⨅_{𝒫 with positivity} mfC_𝒫 ≥ ⨅_{𝒫} mfC_𝒫`. To justify the reverse
  inequality one must compare `mfC_𝒫(f)` and `mfC_{𝒫'}(g)` for the relabeling
  `g` of `f`. The transport of the risk under relabeling is separate from
  the existence of a positive representative.
* The full conjugation identity
  `M · categoricalCovariance (π ∘ some) · Mᵀ = Σ_π`, including the baseline row
  and column, is `dpPartitionFullMassMatrix_covariance`; it only needs
  `∑ a, π a = 1`.  The Gaussian law uses `categoricalCountCovarianceFactor`,
  whose adjoint squared norm is the covariance quadratic form, as proved by
  `charFun_categoricalCountGaussian`.  Applying the covariance operator itself
  to a standard Gaussian would instead produce the square of the covariance.
  This covariance factor is distinct from the `1/2` coordinate normalization
  used for the profile metric.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace Matrix

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {p m : ℕ}

/-! ## §1 the half-`L¹` convention on `E_k` -/

/-- The profile input space `E_k` of a finite partition with `k = d + 1` cells,
realized as the zero-mean subspace of the *counting* space on `Option (Fin d)`.

The library norm on this type is the ordinary `L¹` norm,
`‖g‖ = 2 * TangentL1.halfNorm g`; the manuscript's `‖·‖_{E_k} = ½‖·‖₁` is
`TangentL1.halfNorm` (equivalently, the norm of the `1/2`-scaled coordinate
`halfTangentCoordinate g …`, `dpPartitionHalfTangentCoordinate_norm_count`).

Decisively, the **distance** on the image of the `1/2`-scaled coordinate is the
manuscript's `E_k` distance,
`dist (halfTangentCoordinate g …) (halfTangentCoordinate k …) = ½ ∑ a |g a - k a|`
(`dpPartitionHalfTangentCoordinate_dist_count`); since `ProfileKernel.profile`
uses the input space only through `dist`, the kernel class
`ProfileKernel κ (dpPartitionProfileSpace d) (E m)` is the manuscript's. -/
abbrev dpPartitionProfileSpace (d : ℕ) : Type _ :=
  TangentL1 (Measure.count : Measure (Option (Fin d)))

theorem dpPartitionHalfNorm_eq {μ : Measure X} (f : TangentL1 μ) :
    TangentL1.halfNorm f = ‖f‖ / 2 := rfl

/-- Norm conversion for the reused `TangentL1` type: the library norm is the
ordinary `L¹` norm, i.e. **twice** the manuscript's half norm on `E_k`/`E₀`. -/
theorem dpPartitionNorm_eq_two_mul_halfNorm {μ : Measure X} (f : TangentL1 μ) :
    ‖f‖ = 2 * TangentL1.halfNorm f := by
  rw [dpPartitionHalfNorm_eq]; ring

theorem dpPartitionDist_eq_two_mul_halfNorm {μ : Measure X} (f g : TangentL1 μ) :
    dist f g = 2 * TangentL1.halfNorm (f - g) := by
  rw [dist_eq_norm, dpPartitionNorm_eq_two_mul_halfNorm]

/-- Doubling the *coordinate* doubles the library distance: the reusable form of
"the un-halved object sits at twice the manuscript's distance". -/
theorem dpPartitionDist_two_smul {μ : Measure X} (x y : TangentL1 μ) :
    dist ((2 : ℝ) • x) ((2 : ℝ) • y) = 2 * dist x y := by
  rw [dpPartitionDist_eq_two_mul_halfNorm, dpPartitionDist_eq_two_mul_halfNorm]
  erw [← smul_sub, TangentL1.halfNorm_smul]
  norm_num

/-- The manuscript's half norm `½E_0|g|` coincides with the library norm of the
`1/2`-scaled tangent coordinate. -/
theorem dpPartitionHalfTangentCoordinate_norm (g : X → ℝ) (hg : Integrable g μ)
    (hm : ∫ x, g x ∂μ = 0) :
    ‖halfTangentCoordinate g hg hm‖ = (∫ x, ‖g x‖ ∂μ) / 2 :=
  halfTangentCoordinate_norm g hg hm

/-- The manuscript's `E_k` norm on cell coordinates: `½‖·‖₁`. -/
def dpPartitionCellHalfNorm {d : ℕ} (g : Option (Fin d) → ℝ) : ℝ :=
  (∑ a, |g a|) / 2

theorem dpPartitionIntegrableCount {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Y] (g : Y → ℝ) : Integrable g (Measure.count : Measure Y) := by
  refine Integrable.of_bound (measurable_of_finite g).aestronglyMeasurable (∑ a, ‖g a‖) ?_
  filter_upwards with a
  exact Finset.single_le_sum (fun b _ => norm_nonneg (g b)) (Finset.mem_univ a)

/-- `½‖·‖₁` on `Option (Fin d)` is exactly the library norm of the half-scaled
tangent coordinate; no other norm is used for `E_k`. -/
theorem dpPartitionHalfTangentCoordinate_norm_count {d : ℕ} (g : Option (Fin d) → ℝ)
    (hg : Integrable g (Measure.count : Measure (Option (Fin d))))
    (hm : ∫ a, g a ∂(Measure.count : Measure (Option (Fin d))) = 0) :
    ‖halfTangentCoordinate g hg hm‖ = dpPartitionCellHalfNorm g := by
  rw [dpPartitionHalfTangentCoordinate_norm, dpPartitionCellHalfNorm]
  congr 1
  rw [integral_count]
  exact Finset.sum_congr rfl fun a _ => Real.norm_eq_abs (g a)

/-- **The `E_k` distance identity on cell coordinates.**  The library distance
between two half-scaled coordinates is the manuscript's `E_k` distance
`½∑_a |g a - k a|`.  Since `ProfileKernel.profile` enters the input space only
through `dist`, this is what makes the kernel class the manuscript's. -/
theorem dpPartitionHalfTangentCoordinate_dist_count {d : ℕ} (g k : Option (Fin d) → ℝ)
    (hg : Integrable g (Measure.count : Measure (Option (Fin d))))
    (hk : Integrable k (Measure.count : Measure (Option (Fin d))))
    (hgm : ∫ a, g a ∂(Measure.count : Measure (Option (Fin d))) = 0)
    (hkm : ∫ a, k a ∂(Measure.count : Measure (Option (Fin d))) = 0) :
    dist (halfTangentCoordinate g hg hgm) (halfTangentCoordinate k hk hkm) =
      dpPartitionCellHalfNorm (g - k) := by
  simp only [halfTangentCoordinate_dist, dpPartitionCellHalfNorm, integral_count,
    Pi.sub_apply, Real.norm_eq_abs]

/-- The *raw* (un-halved) coordinate `g ↦ [g]` of a zero-mean integrable
function, i.e. `2 • halfTangentCoordinate g`.  Its metric is **twice** the
manuscript's `½‖·‖₁` metric (`dpPartitionRawCoordinate_dist`), so it is *not*
the manuscript's `E_k`/`E₀` coordinate; it is recorded only to certify the
factor `1/2` that `halfTangentCoordinate` carries inside the coordinate. -/
def dpPartitionRawCoordinate (g : X → ℝ) (hg : Integrable g μ)
    (hm : ∫ x, g x ∂μ = 0) : TangentL1 μ :=
  (2 : ℝ) • halfTangentCoordinate g hg hm

/-- The raw coordinate is the un-halved `L¹` class of `g`. -/
theorem dpPartitionRawCoordinate_coe (g : X → ℝ) (hg : Integrable g μ)
    (hm : ∫ x, g x ∂μ = 0) :
    ((dpPartitionRawCoordinate g hg hm : TangentL1 μ) : Lp ℝ 1 μ) = hg.toL1 g := by
  rw [dpPartitionRawCoordinate, halfTangentCoordinate, smul_smul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  rfl

/-- The raw coordinate is exactly `2` times the manuscript's half-scaled one. -/
theorem dpPartitionRawCoordinate_eq_two_smul (g : X → ℝ) (hg : Integrable g μ)
    (hm : ∫ x, g x ∂μ = 0) :
    dpPartitionRawCoordinate g hg hm = (2 : ℝ) • halfTangentCoordinate g hg hm := rfl

/-- The raw coordinate sits at **twice** the manuscript's `E_k` distance. -/
theorem dpPartitionRawCoordinate_dist (g k : X → ℝ) (hg : Integrable g μ)
    (hk : Integrable k μ) (hgm : ∫ x, g x ∂μ = 0) (hkm : ∫ x, k x ∂μ = 0) :
    dist (dpPartitionRawCoordinate g hg hgm) (dpPartitionRawCoordinate k hk hkm) =
      2 * dist (halfTangentCoordinate g hg hgm) (halfTangentCoordinate k hk hkm) := by
  rw [dpPartitionRawCoordinate_eq_two_smul, dpPartitionRawCoordinate_eq_two_smul,
    dpPartitionDist_two_smul]

/-! ## §2 additivity and homogeneity of the half-scaled coordinate -/

theorem dpHalfTangentCoordinate_add (g k : X → ℝ) (hg : Integrable g μ) (hk : Integrable k μ)
    (hgm : ∫ x, g x ∂μ = 0) (hkm : ∫ x, k x ∂μ = 0)
    (hgkm : ∫ x, (g + k) x ∂μ = 0) :
    halfTangentCoordinate (g + k) (hg.add hk) hgkm =
      halfTangentCoordinate g hg hgm + halfTangentCoordinate k hk hkm := by
  refine Subtype.ext ?_
  simp only [halfTangentCoordinate, TangentL1.ofDerivative_coe, Submodule.coe_add,
    Submodule.coe_smul]
  rw [Integrable.toL1_add, smul_add]

/-- Pointwise-sum form of the additivity of the half-coordinate. -/
theorem dpHalfTangentCoordinate_add_apply (g k : X → ℝ) (hg : Integrable g μ)
    (hk : Integrable k μ) (hgm : ∫ x, g x ∂μ = 0) (hkm : ∫ x, k x ∂μ = 0)
    (hgkm : ∫ x, g x + k x ∂μ = 0) :
    halfTangentCoordinate (fun x => g x + k x) (hg.add hk) hgkm =
      halfTangentCoordinate g hg hgm + halfTangentCoordinate k hk hkm :=
  dpHalfTangentCoordinate_add g k hg hk hgm hkm hgkm

theorem dpHalfTangentCoordinate_mul (g : X → ℝ) (hg : Integrable g μ)
    (hm : ∫ x, g x ∂μ = 0) (c : ℝ)
    (hcm : ∫ x, c * g x ∂μ = 0) :
    halfTangentCoordinate (fun x => c * g x) (hg.const_mul c) hcm =
      c • halfTangentCoordinate g hg hm :=
  halfTangentCoordinate_const_mul g hg hm c

/-- Transport of the half-coordinate along an equality of integrands (the
integrability and zero-mean proofs are proof-irrelevant). -/
theorem dpHalfTangentCoordinate_congr {g k : X → ℝ} (hg : Integrable g μ) (hk : Integrable k μ)
    (hgm : ∫ x, g x ∂μ = 0) (hkm : ∫ x, k x ∂μ = 0) (h : g = k) :
    halfTangentCoordinate g hg hgm = halfTangentCoordinate k hk hkm := by
  subst h
  rfl

/-! ## §3 the cell score vector of a finite partition -/

/-- The `a`-th cell score vector `∫ x in f ⁻¹' {a}, s₀ x ∂P₀`. -/
def dpPartitionCellScoreVector (P₀ : Measure X) (s₀ : X → E p) {d : ℕ}
    (f : X → Option (Fin d)) (a : Option (Fin d)) : E p :=
  ∫ x in f ⁻¹' {a}, s₀ x ∂P₀

/-- `Option (Fin d)`-coordinate ↔ cell correspondence for the score vector. -/
theorem dpPartitionCellScoreVector_pairing (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) {d : ℕ} (f : X → Option (Fin d)) (a : Option (Fin d))
    (h : E p) :
    ⟪dpPartitionCellScoreVector P₀ s₀ f a, h⟫ = ∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫ ∂P₀ := by
  unfold dpPartitionCellScoreVector
  rw [show (∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫ ∂P₀) =
      ∫ x, ⟪h, s₀ x⟫ ∂(P₀.restrict (f ⁻¹' {a})) from
    integral_congr_ae (Filter.Eventually.of_forall fun x => (real_inner_comm (s₀ x) h).symm)]
  exact ((integral_inner hs₀.integrableOn h).trans (real_inner_comm _ h)).symm

/-- `eq:partition-information-convergence`: the existing raw cell score
vectors give the actual conditional Fisher matrix. The half-L¹ coordinate
scaling of `dpPartitionScoreMap` does not enter this raw matrix identity. -/
theorem dpPartitionCellScoreVector_information (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (s : Score P₀ p) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ a, P₀ (f ⁻¹' {a}) ≠ 0) :
    let B : Matrix (Option (Fin d)) (Fin p) ℝ :=
      fun a i => dpPartitionCellScoreVector P₀ s.toFun f a i
    B.transpose * Matrix.diagonal (fun a => (P₀.real (f ⁻¹' {a}))⁻¹) * B =
      operatorMatrix p (fisherInformation (finitePartitionScore s f hf hp)) := by
  dsimp only
  rw [finitePartitionScore_fisherMatrix]
  simp only [finitePartitionInformationMatrix, dpPartitionCellScoreVector]
  congr 2
  ext a b
  by_cases h : a = b <;> simp [Matrix.diagonal, h]

/-- The raw cell-coordinate function of `B_𝒫 h`. -/
def dpPartitionCellScoreFunction (P₀ : Measure X) (s₀ : X → E p) {d : ℕ}
    (f : X → Option (Fin d)) (h : E p) : Option (Fin d) → ℝ :=
  fun a => ∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫ ∂P₀

/-- `B_𝒫 h` lies in the zero-sum subspace `E_k`: the cell coordinates add up to
`∫ x, ⟪s₀ x, h⟫ ∂P₀ = 0` for `P₀`-centred `s₀`. -/
theorem dpPartitionCellScoreFunction_sum_zero (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f) (h : E p) :
    (∑ a : Option (Fin d), dpPartitionCellScoreFunction P₀ s₀ f h a) = 0 := by
  have hsum : (∑ a : Option (Fin d), dpPartitionCellScoreFunction P₀ s₀ f h a) =
      ∫ x, ⟪s₀ x, h⟫ ∂P₀ := by
    have h := setIntegral_finite_fibers f hf (fun x => ⟪s₀ x, h⟫) (hs₀.inner_const h)
      (P := P₀) Set.univ
    simp only [Set.mem_univ, Finset.filter_true, Set.preimage_univ, setIntegral_univ] at h
    simpa only [dpPartitionCellScoreFunction] using h.symm
  have h2 : (∫ x, ⟪s₀ x, h⟫ ∂P₀) = ⟪∫ x, s₀ x ∂P₀, h⟫ := by
    rw [show (fun x => ⟪s₀ x, h⟫) = (fun x => ⟪h, s₀ x⟫) from by
      funext x; exact (real_inner_comm (s₀ x) h).symm]
    exact (integral_inner hs₀ h).trans (real_inner_comm _ h)
  rw [hsum, h2, hcenter]
  simp

/-! ## §4 `B_𝒫` as a continuous linear map -/

theorem dpPartitionCellScoreFunction_add (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) {d : ℕ} (f : X → Option (Fin d)) (h k : E p) :
    dpPartitionCellScoreFunction P₀ s₀ f (h + k) =
      dpPartitionCellScoreFunction P₀ s₀ f h + dpPartitionCellScoreFunction P₀ s₀ f k := by
  funext a
  have h1 : (∫ x in f ⁻¹' {a}, (⟪s₀ x, h⟫ + ⟪s₀ x, k⟫) ∂P₀) =
      (∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫ ∂P₀) + (∫ x in f ⁻¹' {a}, ⟪s₀ x, k⟫ ∂P₀) :=
    integral_add (hs₀.inner_const h).integrableOn (hs₀.inner_const k).integrableOn
  rw [dpPartitionCellScoreFunction, Pi.add_apply, dpPartitionCellScoreFunction,
    dpPartitionCellScoreFunction, ← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [inner_add_right]

theorem dpPartitionCellScoreFunction_smul (P₀ : Measure X) (s₀ : X → E p)
    {d : ℕ} (f : X → Option (Fin d)) (c : ℝ) (h : E p) :
    dpPartitionCellScoreFunction P₀ s₀ f (c • h) =
      c • dpPartitionCellScoreFunction P₀ s₀ f h := by
  funext a
  have h1 : (∫ x in f ⁻¹' {a}, c * ⟪s₀ x, h⟫ ∂P₀) =
      c * (∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫ ∂P₀) := by
    simpa only [smul_eq_mul] using
      (integral_smul (μ := P₀.restrict (f ⁻¹' {a})) c (fun x => ⟪s₀ x, h⟫))
  rw [dpPartitionCellScoreFunction, Pi.smul_apply, dpPartitionCellScoreFunction,
    smul_eq_mul, ← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [real_inner_smul_right]

/-- The cell-sum functional `g ↦ ∑_a g a`. -/
def dpCellSumLinearMap (d : ℕ) : (Option (Fin d) → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ a, g a
  map_add' g k := by
    simpa only [Pi.add_apply] using
      (Finset.sum_add_distrib (s := (Finset.univ : Finset (Option (Fin d)))) (f := g) (g := k))
  map_smul' c g := by
    simpa only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] using
      (Finset.mul_sum (s := (Finset.univ : Finset (Option (Fin d)))) (f := g) (a := c)).symm

/-- Zero-sum cell-coordinate vectors, i.e. the manuscript's `E_k` as a set. -/
def dpZeroSumCells (d : ℕ) : Submodule ℝ (Option (Fin d) → ℝ) :=
  LinearMap.ker (dpCellSumLinearMap d)

theorem dpZeroSumCells_mem {d : ℕ} {g : Option (Fin d) → ℝ} :
    g ∈ dpZeroSumCells d ↔ ∑ a, g a = 0 := by
  simp [dpZeroSumCells, dpCellSumLinearMap]

theorem dpPartitionCellScoreFunction_mem (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f) (h : E p) :
    dpPartitionCellScoreFunction P₀ s₀ f h ∈ dpZeroSumCells d := by
  rw [dpZeroSumCells_mem]
  exact dpPartitionCellScoreFunction_sum_zero P₀ s₀ hs₀ hcenter f hf h

/-- The cell-coordinate linear map `h ↦ ((B_𝒫 h)_a)_a`. -/
def dpPartitionCellScoreLinearMap (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    {d : ℕ} (f : X → Option (Fin d)) : E p →ₗ[ℝ] (Option (Fin d) → ℝ) where
  toFun h := dpPartitionCellScoreFunction P₀ s₀ f h
  map_add' h k := dpPartitionCellScoreFunction_add P₀ s₀ hs₀ f h k
  map_smul' c h := dpPartitionCellScoreFunction_smul P₀ s₀ f c h

/-- The half-`L¹` coordinate of a zero-sum cell vector, as a linear map. -/
def dpZeroSumCellsToTangent (d : ℕ) :
    dpZeroSumCells d →ₗ[ℝ] dpPartitionProfileSpace d where
  toFun g := halfTangentCoordinate g.1 (dpPartitionIntegrableCount g.1)
    (by rw [integral_count]; exact (dpZeroSumCells_mem.mp g.2))
  map_add' g k :=
    dpHalfTangentCoordinate_add g.1 k.1 (dpPartitionIntegrableCount g.1)
      (dpPartitionIntegrableCount k.1)
      (by rw [integral_count]; exact (dpZeroSumCells_mem.mp g.2))
      (by rw [integral_count]; exact (dpZeroSumCells_mem.mp k.2))
      (by rw [integral_count]; exact (dpZeroSumCells_mem.mp (g + k).2))
  map_smul' c g :=
    dpHalfTangentCoordinate_mul g.1 (dpPartitionIntegrableCount g.1)
      (by rw [integral_count]; exact (dpZeroSumCells_mem.mp g.2)) c
      (by rw [integral_count]; exact (dpZeroSumCells_mem.mp (c • g).2))

/-- `B_𝒫` as a linear map. -/
def dpPartitionScoreCore (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f) :
    E p →ₗ[ℝ] dpPartitionProfileSpace d :=
  (dpZeroSumCellsToTangent d).comp
    ((dpPartitionCellScoreLinearMap P₀ s₀ hs₀ f).codRestrict (dpZeroSumCells d)
      (dpPartitionCellScoreFunction_mem P₀ s₀ hs₀ hcenter f hf))

theorem dpPartitionScoreCore_apply (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (h : E p) :
    dpPartitionScoreCore P₀ s₀ hs₀ hcenter f hf h =
      halfTangentCoordinate (dpPartitionCellScoreFunction P₀ s₀ f h)
        (dpPartitionIntegrableCount _)
        (by rw [integral_count]
            exact dpPartitionCellScoreFunction_sum_zero P₀ s₀ hs₀ hcenter f hf h) := rfl

theorem dpPartitionScoreCore_norm_le (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (h : E p) :
    ‖dpPartitionScoreCore P₀ s₀ hs₀ hcenter f hf h‖ ≤
      ((∑ a : Option (Fin d), ‖dpPartitionCellScoreVector P₀ s₀ f a‖) / 2) * ‖h‖ := by
  rw [dpPartitionScoreCore_apply, dpPartitionHalfTangentCoordinate_norm_count,
    dpPartitionCellHalfNorm]
  have hsum : (∑ a : Option (Fin d), |dpPartitionCellScoreFunction P₀ s₀ f h a|) =
      ∑ a : Option (Fin d), |⟪dpPartitionCellScoreVector P₀ s₀ f a, h⟫| := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [dpPartitionCellScoreFunction]
    rw [dpPartitionCellScoreVector_pairing P₀ s₀ hs₀ f a h]
  rw [hsum]
  have hle : (∑ a : Option (Fin d), |⟪dpPartitionCellScoreVector P₀ s₀ f a, h⟫|) ≤
      (∑ a : Option (Fin d), ‖dpPartitionCellScoreVector P₀ s₀ f a‖) * ‖h‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => abs_real_inner_le_norm _ _
  calc (∑ a : Option (Fin d), |⟪dpPartitionCellScoreVector P₀ s₀ f a, h⟫|) / 2
      ≤ ((∑ a : Option (Fin d), ‖dpPartitionCellScoreVector P₀ s₀ f a‖) * ‖h‖) / 2 :=
        div_le_div_of_nonneg_right hle (by norm_num)
    _ = ((∑ a : Option (Fin d), ‖dpPartitionCellScoreVector P₀ s₀ f a‖) / 2) * ‖h‖ := by
        ring

/-- `B_𝒫`: the cell score map as a continuous linear map into `E_k`. -/
def dpPartitionScoreMap (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f) :
    E p →L[ℝ] dpPartitionProfileSpace d :=
  (dpPartitionScoreCore P₀ s₀ hs₀ hcenter f hf).mkContinuous
    ((∑ a : Option (Fin d), ‖dpPartitionCellScoreVector P₀ s₀ f a‖) / 2)
    (dpPartitionScoreCore_norm_le P₀ s₀ hs₀ hcenter f hf)

/-- **`B_apply`**: the value of `B_𝒫` at `h` is the `1/2`-scaled coordinate of the
cell score vector `((∫ x in f ⁻¹' {a}, ⟪s₀ x, h⟫ ∂P₀))_a` — the defining formula
of the manuscript. -/
theorem dpPartitionScoreMap_apply (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (h : E p) :
    dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h =
      halfTangentCoordinate (dpPartitionCellScoreFunction P₀ s₀ f h)
        (dpPartitionIntegrableCount _)
        (by rw [integral_count]
            exact dpPartitionCellScoreFunction_sum_zero P₀ s₀ hs₀ hcenter f hf h) := by
  rw [dpPartitionScoreMap, LinearMap.mkContinuous_apply, dpPartitionScoreCore_apply]

/-- **The `E_k` distance identity for `B_𝒫`.**  `dist (B_𝒫 h) (B_𝒫 k)` is the
manuscript's `E_k` distance `½∑_a |(B_𝒫 h)_a - (B_𝒫 k)_a|` between the cell
score vectors.  Because `ProfileKernel.profile` uses the input space only
through `dist`, this certifies that the installed kernel class
`ProfileKernel κ (dpPartitionProfileSpace d) (E m)` is the manuscript's, with no
hidden factor of `2`. -/
theorem dpPartitionScoreMap_dist (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (h k : E p) :
    dist (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h)
        (dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf k) =
      dpPartitionCellHalfNorm (dpPartitionCellScoreFunction P₀ s₀ f h -
        dpPartitionCellScoreFunction P₀ s₀ f k) := by
  rw [dpPartitionScoreMap_apply, dpPartitionScoreMap_apply,
    dpPartitionHalfTangentCoordinate_dist_count]

/-- The *un-halved* cell score map `2 • B_𝒫`, i.e. the map obtained by omitting
the factor `1/2` of the manuscript's `E_k` coordinate.  It is **not** the
manuscript's `B_𝒫`: its distances are twice the manuscript's `E_k` distances
(`dpPartitionScoreMapRaw_dist`), hence its kernel class sits at `2d`.  Recorded
only to certify the factor. -/
def dpPartitionScoreMapRaw (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f) :
    E p →L[ℝ] dpPartitionProfileSpace d :=
  (2 : ℝ) • dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf

theorem dpPartitionScoreMapRaw_eq_two_smul (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f) :
    dpPartitionScoreMapRaw P₀ s₀ hs₀ hcenter f hf =
      (2 : ℝ) • dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf := rfl

theorem dpPartitionScoreMapRaw_apply (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ}
    (f : X → Option (Fin d)) (hf : Measurable f) (h : E p) :
    dpPartitionScoreMapRaw P₀ s₀ hs₀ hcenter f hf h =
      dpPartitionRawCoordinate (dpPartitionCellScoreFunction P₀ s₀ f h)
        (dpPartitionIntegrableCount _)
        (by rw [integral_count]
            exact dpPartitionCellScoreFunction_sum_zero P₀ s₀ hs₀ hcenter f hf h) := by
  rw [dpPartitionScoreMapRaw_eq_two_smul, smul_apply, dpPartitionScoreMap_apply]
  rfl

/-- `dist (2 • B_𝒫 h) (2 • B_𝒫 k) = 2 * dist (B_𝒫 h) (B_𝒫 k)`: the raw map is
**exactly twice** the manuscript's `E_k` distance, hence the wider/looser
kernel class. -/
theorem dpPartitionScoreMapRaw_dist (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (h k : E p) :
    dist (dpPartitionScoreMapRaw P₀ s₀ hs₀ hcenter f hf h)
        (dpPartitionScoreMapRaw P₀ s₀ hs₀ hcenter f hf k) =
      2 * dpPartitionCellHalfNorm (dpPartitionCellScoreFunction P₀ s₀ f h -
        dpPartitionCellScoreFunction P₀ s₀ f k) := by
  rw [dpPartitionScoreMapRaw_apply, dpPartitionScoreMapRaw_apply,
    dpPartitionRawCoordinate_dist, dpPartitionHalfTangentCoordinate_dist_count]

/-! ## §5 `V = E₀` and `A h = hᵀ s₀` -/

theorem dpAmbientScoreDirection_integral_zero (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) (h : E p) :
    ∫ x, ⟪s₀ x, h⟫ ∂P₀ = 0 := by
  rw [show (fun x => ⟪s₀ x, h⟫) = (fun x => ⟪h, s₀ x⟫) from by
    funext x; exact (real_inner_comm (s₀ x) h).symm]
  rw [integral_inner hs₀ h, real_inner_comm, hcenter]
  simp

/-- `A` as a linear map into `E₀ = L¹₀(P₀)`. -/
def dpAmbientScoreCore (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) : E p →ₗ[ℝ] TangentL1 P₀ where
  toFun h := halfTangentCoordinate (fun x => ⟪s₀ x, h⟫) (hs₀.inner_const h)
    (dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter h)
  map_add' h k := by
    have key := dpHalfTangentCoordinate_add_apply (μ := P₀) (fun x => ⟪s₀ x, h⟫) (fun x => ⟪s₀ x, k⟫)
      (hs₀.inner_const h) (hs₀.inner_const k)
      (dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter h)
      (dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter k)
      (by
        rw [integral_add (f := fun x => ⟪s₀ x, h⟫) (g := fun x => ⟪s₀ x, k⟫)
          (hs₀.inner_const h) (hs₀.inner_const k),
          dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter h,
          dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter k, add_zero])
    simpa only [inner_add_right] using! key
  map_smul' c h := by
    have key := dpHalfTangentCoordinate_mul (fun x => ⟪s₀ x, h⟫) (hs₀.inner_const h)
      (dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter h) c
      (by
        rw [integral_const_mul, dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter h]
        simp)
    simpa only [real_inner_smul_right, RingHom.id_apply] using key

/-- `A h = hᵀ s₀` in `E₀`, with the manuscript's half-`L¹` norm on the target. -/
def dpAmbientScoreMap (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) : E p →L[ℝ] TangentL1 P₀ :=
  (dpAmbientScoreCore P₀ s₀ hs₀ hcenter).mkContinuous ((∫ x, ‖s₀ x‖ ∂P₀) / 2) (by
    intro h
    have hval : dpAmbientScoreCore P₀ s₀ hs₀ hcenter h =
        halfTangentCoordinate (fun x => ⟪s₀ x, h⟫) (hs₀.inner_const h)
          (dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter h) := rfl
    rw [hval, dpPartitionHalfTangentCoordinate_norm]
    have hbound : (∫ x, ‖⟪s₀ x, h⟫‖ ∂P₀) ≤ ∫ x, ‖h‖ * ‖s₀ x‖ ∂P₀ := by
      refine integral_mono_ae ((hs₀.inner_const h).norm) (hs₀.norm.const_mul ‖h‖) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, mul_comm]
      exact abs_real_inner_le_norm _ _
    rw [integral_const_mul] at hbound
    calc (∫ x, ‖⟪s₀ x, h⟫‖ ∂P₀) / 2 ≤ (‖h‖ * ∫ x, ‖s₀ x‖ ∂P₀) / 2 :=
          div_le_div_of_nonneg_right hbound (by norm_num)
      _ = ((∫ x, ‖s₀ x‖ ∂P₀) / 2) * ‖h‖ := by ring)

/-- `q₀(h) = ‖hᵀs₀‖_{E₀}` is the ambient half-`L¹` norm of the score direction. -/
theorem dpAmbientScoreMap_norm (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) (h : E p) :
    ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ = ambientNorm P₀ (fun x => ⟪s₀ x, h⟫) := by
  have hval : dpAmbientScoreMap P₀ s₀ hs₀ hcenter h =
      halfTangentCoordinate (fun x => ⟪s₀ x, h⟫) (hs₀.inner_const h)
        (dpAmbientScoreDirection_integral_zero P₀ s₀ hs₀ hcenter h) := by
    rw [dpAmbientScoreMap, LinearMap.mkContinuous_apply]; rfl
  rw [hval, dpPartitionHalfTangentCoordinate_norm, ambientNorm]
  simp only [Real.norm_eq_abs]

/-- **The `E₀` distance identity for `A`.**  `dist (A h) (A k)` is the
manuscript's half-`L¹` distance `q₀(h - k)`, so the window
`{h : ‖A h‖ ≤ R}` is expressed in the manuscript's `E₀` metric (this identity
plus `dpAmbientScoreMap_norm`). -/
theorem dpPartitionAmbientScoreMap_dist (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) (h k : E p) :
    dist (dpAmbientScoreMap P₀ s₀ hs₀ hcenter h)
        (dpAmbientScoreMap P₀ s₀ hs₀ hcenter k) =
      ambientNorm P₀ (fun x => ⟪s₀ x, h - k⟫) := by
  rw [dist_eq_norm, ← map_sub, dpAmbientScoreMap_norm]

/-- The *un-halved* ambient score map `2 • A`, i.e. the map obtained by omitting
the factor `1/2` of `E₀`.  Its distances are **twice** the manuscript's
(`dpAmbientScoreMapRaw_dist`), so the window `{h : ‖dpAmbientScoreMapRaw … h‖ ≤ R}`
is **not** the manuscript's `R K₀`.  Named so that an un-scaled-radius variant
can be stated without reusing `dpAmbientScoreMap` / `dpProjectiveProfileConstant`. -/
def dpAmbientScoreMapRaw (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) : E p →L[ℝ] TangentL1 P₀ :=
  (2 : ℝ) • dpAmbientScoreMap P₀ s₀ hs₀ hcenter

theorem dpAmbientScoreMapRaw_eq_two_smul (P₀ : Measure X) (s₀ : X → E p)
    (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0) :
    dpAmbientScoreMapRaw P₀ s₀ hs₀ hcenter =
      (2 : ℝ) • dpAmbientScoreMap P₀ s₀ hs₀ hcenter := rfl

/-- The un-halved window sits at **twice** the half-`L¹` radius. -/
theorem dpAmbientScoreMapRaw_dist (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) (h k : E p) :
    dist (dpAmbientScoreMapRaw P₀ s₀ hs₀ hcenter h)
        (dpAmbientScoreMapRaw P₀ s₀ hs₀ hcenter k) =
      2 * ambientNorm P₀ (fun x => ⟪s₀ x, h - k⟫) := by
  rw [dpAmbientScoreMapRaw_eq_two_smul, smul_apply, smul_apply, dpPartitionDist_two_smul,
    dpPartitionAmbientScoreMap_dist]

/-! ## §6 `Σ_𝒫` and `G_𝒫` -/

/-- The manuscript's `Σ_π = diag(π) − ππᵀ` in the full cell coordinates. -/
def dpPartitionCellCovariance {d : ℕ} (π : Option (Fin d) → ℝ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℝ :=
  Matrix.diagonal π - Matrix.vecMulVec π π

theorem dpPartitionCellCovariance_apply {d : ℕ} (π : Option (Fin d) → ℝ)
    (a b : Option (Fin d)) :
    dpPartitionCellCovariance π a b = (if a = b then π a else 0) - π a * π b := by
  simp [dpPartitionCellCovariance, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply]

/-- `Σ_π · 1 = 0`: the full cell covariance is singular on `ℝ^k`, its kernel
contains the all-ones direction, i.e. it is supported on `E_k`. -/
theorem dpPartitionCellCovariance_mulVec_one_eq_zero {d : ℕ} (π : Option (Fin d) → ℝ)
    (hπ : ∑ a, π a = 1) :
    dpPartitionCellCovariance π *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one]
  have hsplit : (∑ x : Option (Fin d), dpPartitionCellCovariance π a x) =
      (∑ x : Option (Fin d), (if a = x then π a else 0)) -
        ∑ x : Option (Fin d), π a * π x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => dpPartitionCellCovariance_apply π a x
  rw [hsplit]
  have h1 : (∑ x : Option (Fin d), (if a = x then π a else 0)) = π a := by simp
  have h2 : (∑ x : Option (Fin d), π a * π x) = π a := by
    rw [← Finset.mul_sum, hπ, mul_one]
  rw [h1, h2, sub_self]

/-- The non-baseline block of `Σ_π` is exactly the library's
`categoricalCovariance`: the `d = k−1` free-coordinate identification. -/
theorem dpPartitionCellCovariance_nonbaseline_block {d : ℕ} (π : Option (Fin d) → ℝ)
    (i j : Fin d) :
    dpPartitionCellCovariance π (some i) (some j) =
      categoricalCovariance (fun i => π (some i)) i j := by
  simp [dpPartitionCellCovariance, categoricalCovariance, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `G_𝒫` on the half-`L¹` profile space: the library's categorical Gaussian
pushed forward along a continuous linear coordinate map `T` from the `d = k−1`
free coordinates into the full cell coordinates.

**Scaling obligation on `T`.**  The profile space stores the manuscript's
`1/2`-scaled cell coordinates (see the factor audit in the module docstring), so
`T` must be the `1/2`-scaled embedding: `dpPartitionStateLaw_map_two_smul` shows
that doubling the coordinates of `dpPartitionStateLaw T q` recovers the raw
(manuscript-coordinate) law with coefficient map `2 • T`.  Equivalently
`2 • T` is the raw full-mass-coordinate embedding. Supplying
a raw-coordinate `T` would inflate the covariance by `4` with no visible
symptom.  The canonical choice satisfying this condition is constructed in §9
(`dpPartitionGaussianEmbedding`), with
`dpPartitionGaussianEmbedding_two_smul_eq_raw` verifying `2 • T =
dpPartitionRawGaussianEmbedding`; `dpPartitionStateLaw` itself keeps `T` as a
parameter so that the convention is visible at every use site. -/
def dpPartitionStateLaw {d : ℕ} (T : E d →L[ℝ] dpPartitionProfileSpace d)
    (q : CategoricalParameter d) : Measure (dpPartitionProfileSpace d) :=
  (((translatedCategoricalGaussianLaw (categoricalCountCovarianceFactor q) 0 :
      ProbabilityMeasure (E d)) : Measure (E d))).map T

instance dpPartitionStateLaw_isProbabilityMeasure {d : ℕ}
    (T : E d →L[ℝ] dpPartitionProfileSpace d) (q : CategoricalParameter d) :
    IsProbabilityMeasure (dpPartitionStateLaw T q) :=
  (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr inferInstance

theorem dpPartitionStateLaw_coe {d : ℕ} (T : E d →L[ℝ] dpPartitionProfileSpace d)
    (q : CategoricalParameter d) :
    dpPartitionStateLaw T q =
      ((((stdGaussian (E d)).map (categoricalCountCovarianceFactor q) : Measure (E d)).map
        (0 + ·)).map T) := by
  rw [dpPartitionStateLaw, translatedCategoricalGaussianLaw_coe]

/-- **`G_𝒫`'s coordinate convention.**  Doubling the coordinates of the state law
recovers the raw (manuscript-coordinate) law, whose coefficient map is
`2 • T`.  Hence `T`'s admissibility condition is that `2 • T` be the raw
full-mass-coordinate embedding. -/
theorem dpPartitionStateLaw_map_two_smul {d : ℕ} (T : E d →L[ℝ] dpPartitionProfileSpace d)
    (q : CategoricalParameter d) :
    (dpPartitionStateLaw T q).map
        (⇑((2 : ℝ) • ContinuousLinearMap.id ℝ (dpPartitionProfileSpace d))) =
      (((translatedCategoricalGaussianLaw (categoricalCountCovarianceFactor q) 0 :
        ProbabilityMeasure (E d)) : Measure (E d))).map ((2 : ℝ) • T) := by
  rw [dpPartitionStateLaw, Measure.map_map (ContinuousLinearMap.measurable _)
    T.continuous.measurable]
  congr 1

/-- Norm conversion on `G_𝒫`'s carrier: the library norm is twice the half norm. -/
theorem dpPartitionProfileSpace_norm_conversion {d : ℕ} (g : dpPartitionProfileSpace d) :
    ‖g‖ = 2 * TangentL1.halfNorm g :=
  dpPartitionNorm_eq_two_mul_halfNorm g

/-! ## §7 instantiation entry point -/

/-- A finite measurable partition of `X` into the `k = d+1` cells
`{none} ∪ {some i}`. -/
structure DPFinitePartition (X : Type*) [MeasurableSpace X] where
  d : ℕ
  f : X → Option (Fin d)
  measurable_f : Measurable f

/-- The concrete `B_𝒫` indexed by the partition, using the cell score map. -/
def dpPartitionScoreMapIndex (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0) (par : DPFinitePartition X) :
    E p →L[ℝ] dpPartitionProfileSpace par.d :=
  dpPartitionScoreMap P₀ s₀ hs₀ hcenter par.f par.measurable_f

/-- The projective constant with the concrete `𝔓₀`-indexed geometry: `V = E₀`
(half-`L¹`), `ι = 𝔓₀` (finite measurable partitions of `X`), `Ek = E_k` and
`A = hᵀs₀`.  The remaining `B`/`G` slots receive the concrete `B_𝒫`
(`dpPartitionScoreMapIndex`) and `G_𝒫` (`dpPartitionStateLaw T q`).

**The kernel class is the manuscript's, and this is certified.**  The metric on
`Ek` that `ProfileKernel κ Ek (E m)` sees is the manuscript's `E_k` metric
(`½‖·‖₁`), because the `1/2` is carried inside the coordinate:
`dpPartitionScoreMap_dist` gives
`dist (B_𝒫 h) (B_𝒫 k) = ½∑_a |(B_𝒫 h)_a - (B_𝒫 k)_a|`, and on the `E₀` side
`dpAmbientScoreMap_norm` / `dpPartitionAmbientScoreMap_dist` give `‖A h‖ = q₀(h)`
and the half-`L¹` distance.  In particular **no rescaling of `B` or `G` is
applied**: the `2`-scaled mirror object (`dpPartitionScoreMapRaw`, distances
twice the manuscript's) is the wrong one.  See the factor audit in the module
docstring. -/
def dpProjectivePartitionConstant (κ : ℝ) (lam : ℝ≥0)
    (P₀ : Measure X) [IsProbabilityMeasure P₀] (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (B : ∀ par : DPFinitePartition X, E p →L[ℝ] dpPartitionProfileSpace par.d)
    (G : ∀ par : DPFinitePartition X, Measure (dpPartitionProfileSpace par.d))
    [∀ par, IsProbabilityMeasure (G par)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) : ℝ≥0∞ :=
  dpProjectiveProfileConstant κ lam (V := TangentL1 P₀)
    (ι := DPFinitePartition X) (Ek := fun par => dpPartitionProfileSpace par.d)
    (dpAmbientScoreMap P₀ s₀ hs₀ hcenter) B G J W

/-- Term-by-term identification with the manuscript's
`C_proj^{(κ,λ)}(J;W) = ⨆_{R<∞} ⨅_{𝒫 ∈ 𝔓₀} ⨅_{K} ⨆_{h ∈ R K₀} ∫∫`,
with `R K₀ = {h : ‖A h‖ ≤ R}` under the half-`L¹` norm on `E₀`.  This is a
`rfl`-expansion of `dpProjectiveProfileConstant`, not an equality against a
second "manuscript constant". -/
theorem dpProjectivePartitionConstant_eq (κ : ℝ) (lam : ℝ≥0)
    (P₀ : Measure X) [IsProbabilityMeasure P₀] (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (B : ∀ par : DPFinitePartition X, E p →L[ℝ] dpPartitionProfileSpace par.d)
    (G : ∀ par : DPFinitePartition X, Measure (dpPartitionProfileSpace par.d))
    [∀ par, IsProbabilityMeasure (G par)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectivePartitionConstant κ lam P₀ s₀ hs₀ hcenter B G J W =
      ⨆ R : ℝ≥0, ⨅ par : DPFinitePartition X,
        ⨅ K : ProfileKernel κ (dpPartitionProfileSpace par.d) (E m),
          ⨆ h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ (R : ℝ)},
            ∫⁻ g, ∫⁻ z, quadraticLoss W (J h.1) z
              ∂K.kernel (Real.sqrt (1 + (lam : ℝ)) • B par h.1 + Real.sqrt (lam : ℝ) • g)
              ∂(G par) := rfl

/-- The same expansion with the concrete `B_𝒫 = dpPartitionScoreMapIndex` slotted
into the risk term. -/
theorem dpProjectivePartitionConstant_concreteScore (κ : ℝ) (lam : ℝ≥0)
    (P₀ : Measure X) [IsProbabilityMeasure P₀] (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (G : ∀ par : DPFinitePartition X, Measure (dpPartitionProfileSpace par.d))
    [∀ par, IsProbabilityMeasure (G par)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    dpProjectivePartitionConstant κ lam P₀ s₀ hs₀ hcenter
        (dpPartitionScoreMapIndex P₀ s₀ hs₀ hcenter) G J W =
      ⨆ R : ℝ≥0, ⨅ par : DPFinitePartition X,
        ⨅ K : ProfileKernel κ (dpPartitionProfileSpace par.d) (E m),
          ⨆ h : {h : E p // ‖dpAmbientScoreMap P₀ s₀ hs₀ hcenter h‖ ≤ (R : ℝ)},
            ∫⁻ g, ∫⁻ z, quadraticLoss W (J h.1) z
              ∂K.kernel (Real.sqrt (1 + (lam : ℝ)) •
                  dpPartitionScoreMapIndex P₀ s₀ hs₀ hcenter par h.1 +
                Real.sqrt (lam : ℝ) • g)
              ∂(G par) := rfl

/-- Finite-stage lower bounds transfer to the projective constant, in the
concrete `𝔓₀` geometry. -/
theorem dpProjectivePartitionConstant_le_liminf (κ : ℝ) (lam : ℝ≥0) {d : ℕ}
    (P₀ : Measure X) (s₀ : X → E p) (hs₀ : Integrable s₀ P₀)
    (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    (B : ℕ → E p →L[ℝ] dpPartitionProfileSpace d)
    (G : ℕ → Measure (dpPartitionProfileSpace d)) [∀ n, IsProbabilityMeasure (G n)]
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (risk : ℕ → ℝ≥0∞)
    (hstage : ∀ R j, dpPartitionProfileConstant κ lam (dpAmbientScoreMap P₀ s₀ hs₀ hcenter)
      (B j) (G j) J W R ≤ liminf risk atTop) :
    dpProjectiveProfileConstant κ lam (ι := ℕ) (Ek := fun _ => dpPartitionProfileSpace d)
      (dpAmbientScoreMap P₀ s₀ hs₀ hcenter) B G J W ≤ liminf risk atTop :=
  dpProjectiveProfileConstant_le_liminf_of_finite_stage_lower κ lam _ B G J W risk hstage

/-! ## §8 global representatives: merging `P₀`-null cells -/

/-- `B_𝒫` is unchanged by the null-cell representative convention: null cells
contribute the zero coordinate, so the cell score vector is literally the same. -/
theorem dpPartitionCellScoreFunction_mergeNullCells (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (s₀ : X → E p) {d : ℕ} (f : X → Option (Fin d)) (c₀ : Option (Fin d)) (h : E p) :
    dpPartitionCellScoreFunction P₀ s₀ (mergeNullCells (P := P₀) f c₀) h =
      dpPartitionCellScoreFunction P₀ s₀ f h := by
  funext a
  have hae : mergeNullCells (P := P₀) f c₀ ⁻¹' {a} =ᵐ[P₀] f ⁻¹' {a} := by
    filter_upwards [mergeNullCells_ae_eq (P := P₀) f c₀] with x hx
    show (mergeNullCells (P := P₀) f c₀ x ∈ ({a} : Set (Option (Fin d)))) ↔
      (f x ∈ ({a} : Set (Option (Fin d))))
    simp only [Set.mem_singleton_iff, hx]
  simp only [dpPartitionCellScoreFunction]
  rw [Measure.restrict_congr_set hae]

/-- Consequently the continuous linear map `B_𝒫` itself is unchanged. -/
theorem dpPartitionScoreMap_mergeNullCells (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (s₀ : X → E p) (hs₀ : Integrable s₀ P₀) (hcenter : ∫ x, s₀ x ∂P₀ = 0)
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f) (c₀ : Option (Fin d))
    (hf' : Measurable (mergeNullCells (P := P₀) f c₀)) (h : E p) :
    dpPartitionScoreMap P₀ s₀ hs₀ hcenter (mergeNullCells (P := P₀) f c₀) hf' h =
      dpPartitionScoreMap P₀ s₀ hs₀ hcenter f hf h := by
  rw [dpPartitionScoreMap_apply, dpPartitionScoreMap_apply]
  exact dpHalfTangentCoordinate_congr _ _ _ _
    (dpPartitionCellScoreFunction_mergeNullCells P₀ s₀ f c₀ h)

/-- The merged representative of a partition. -/
def dpPartitionMergeNullCells (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (par : DPFinitePartition X) (c₀ : Option (Fin par.d)) : DPFinitePartition X where
  d := par.d
  f := mergeNullCells (P := P₀) par.f c₀
  measurable_f := mergeNullCells_measurable (P := P₀) par.f c₀ par.measurable_f

/-- Merging null cells does not change the induced categorical law, hence not the
parameter `q` of `G_𝒫`: the constant is well defined on the representative class. -/
theorem dpPartitionMergeNullCells_map_eq (P₀ : Measure X) [IsProbabilityMeasure P₀]
    (par : DPFinitePartition X) (c₀ : Option (Fin par.d)) :
    P₀.map (dpPartitionMergeNullCells P₀ par c₀).f = P₀.map par.f :=
  mergeNullCells_map_eq (P := P₀) par.f c₀

/-- The bridge from a positive finite partition to the categorical model:
`exists_option_categoricalParameter_map_eq`.  Assumes positivity of **all**
`Option (Fin d)` fibers.  For the merged representative, whose unused labels have
empty fibers, use §10 instead:
`dpPartition_exists_categoricalParameter_range` (positivity only on
`Set.range f`, at the cost of relabeling to the effective alphabet) or
`dpPartitionMergeNullCells_exists_categoricalParameter`. -/
theorem dpPartition_exists_categoricalParameter (P₀ : Measure X) [IsProbabilityMeasure P₀]
    {d : ℕ} (f : X → Option (Fin d)) (hf : Measurable f)
    (hpos : ∀ a, P₀ (f ⁻¹' {a}) ≠ 0) :
    ∃ q : CategoricalParameter d, P₀.map f = categoricalLaw q :=
  exists_option_categoricalParameter_map_eq f hf hpos

end FormalDP
