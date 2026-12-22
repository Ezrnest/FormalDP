import FormalDP.Statistics.Experiments.FinitePartition
import FormalDP.Statistics.DensityModels.TangentL1
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramBias

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramFrechet

Discharges the cell expansion and remainder bound consumed by
`UpperBounds.DP.HistogramBias`. The `CentralL1DensityModel` section derives
both from central L¹ regularity alone, retaining center-density zero sets.
It transfers the original density remainder's cell integrals to piecewise
constant functions under the center law. One model-selected modulus controls
every positive-mass partition and every valid scaled window.

The earlier `C1DensityScoreModel` section remains a separate, stronger
interface using a pointwise density ratio. Its additional positivity and
neighborhood assumptions are not needed by the central construction.

Recall the two obligations recorded in `HistogramBias`'s docstring:

1. the **cell Fréchet expansion** `eq:local-l1-frechet-expansion`
   (“Histogram approximation and
   concentration”), used as
   `∀ c, Pθ(B_c) − P₀(B_c) = ∫_{B_c} (⟪s₀,t⟫ + r) dP₀`;
2. the **remainder modulus** `ω` with `∫|r| dP₀ ≤ ‖t‖ ω ‖t‖`, monotone and
   nonnegative.

## What is proved here

* `C1DensityScoreModel.frechetRemainder`: the `L¹(μ)` Fréchet remainder
  `densityMap (θ₀+t) − densityMap θ₀ − fderiv ℝ densityMap θ₀ t`;
  `frechetRemainder_isLittleO` proves it is `=o[𝓝 0] (·)`, i.e. the defining
  property of the manuscript's `eq:local-l1-frechet-expansion`.
* `C1DensityScoreModel.frechetResidualDensity`: a ratio representation of
  the remainder, available when the centre density is positive a.e.
* `C1DensityScoreModel.derivative_apply_ae`: the derivative in direction `t` is
  a.e. the density-weighted score direction `p₀ · ⟪s₀,t⟫`.
* `C1DensityScoreModel.setIntegral_score_eq`,
  `setIntegral_frechetResidualDensity`: the change-of-density identities that
  convert `∫` w.r.t. `dP₀` into `∫` w.r.t. `dμ`, with no factor depending on how
  small `p₀` is.
* `C1DensityScoreModel.integral_abs_frechetResidualDensity`: the exact identity
  `∫ |r_t| dP₀ = ‖frechetRemainder‖_{L¹(μ)}`.
* `C1DensityScoreModel.cellMass_frechetExpansion` gives the cell-integrated
  Fréchet expansion, in exactly the shape of `HistogramBias`'s `hfr`, with
  `Pθ = μ.withDensity (density (θ₀+t))`, `s₀ = (score θ₀).toFun` and
  `r = frechetResidualDensity θ₀ t`.
* `C1DensityScoreModel.frechetRemainderModulus` and its
  `_bddAbove`, `_nonneg`, `_mono`, `_tendsto`, `_bound`,
  `integral_abs_frechetResidualDensity_le_modulus`: the explicit modulus
  `ω u = sSup {‖rem t‖ / ‖t‖ ; 0 < ‖t‖ ≤ min u ρ}` is monotone, nonnegative,
  tends to `0` at `0⁺`, and gives the `hrem` estimate.
* `C1DensityScoreModel.ambientHistogramBias_le_of_model` gives the
  manuscript bound `eq:ambient-histogram-bias` with `hfr` and `hrem`
  **eliminated**: they are derived from the model.

## Extra hypotheses of the older ratio representation

* `ht : θ₀ + t ∈ U` (resp. `hρU : ‖t‖ ≤ ρ → θ₀ + t ∈ U`).  The library's
  `C1DensityScoreModel` constrains `density`/`densityMap` only on the open
  domain `U` (`densityMap_eq` is indexed by `U`), so the perturbed parameter
  has to lie in `U`.  This is the local regime `t = h/τ → 0` of the manuscript.
* `hp₀ : ∀ᵐ x ∂μ, density θ₀ x ≠ 0`.  The residual `r_t = rem_t / p₀` is a
  Radon–Nikodym ratio, so the centre density must not vanish `μ`-a.e.; without
  it this particular ratio can lose mass created on `{p₀ = 0}`. Positivity
  is not implied by domination. The central cell-transfer construction below
  preserves the full cell masses without this assumption. No bound in
  this file degrades as `p₀ → 0⁺`: the identities are exact and the modulus
  estimate is `∫|r_t| dP₀ = ‖rem_t‖ ≤ ‖t‖ ω ‖t‖`.
* `hρpos`/`hρU` for the modulus: the sup is taken inside a ball contained in
  `U`, because `densityMap` is only required to be well behaved on `U`.


-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}

/-- For an `L¹(μ)` function the norm is the integral of the absolute value. -/
theorem integral_abs_Lp_eq_norm (u : Lp ℝ 1 μ) : (∫ x, |u x| ∂μ) = ‖u‖ := by
  have hg : Integrable (fun x => u x) μ := memLp_one_iff_integrable.mp (Lp.memLp u)
  have h : (∫ x, ‖u x‖ ∂μ) = ‖hg.toL1 (fun x => u x)‖ :=
    integral_norm_eq_toL1_norm (fun x => u x) hg
  simp only [Real.norm_eq_abs] at h
  rw [h, Integrable.toL1_coeFn u hg]

namespace C1DensityScoreModel

variable (M : C1DensityScoreModel μ U)

/-! ## The `L¹(μ)` Fréchet remainder and its little-`o` property -/

/-- The `L¹(μ)` Fréchet remainder of the density map at `θ₀` in direction `t`:
`densityMap (θ₀+t) − densityMap θ₀ − fderiv ℝ densityMap θ₀ t`.  The manuscript's
`eq:local-l1-frechet-expansion` asserts exactly that this is `o(‖t‖)`. -/
def frechetRemainder (θ₀ : U) (t : E p) : Lp ℝ 1 μ :=
  M.densityMap (θ₀.val + t) - M.densityMap θ₀.val - fderiv ℝ M.densityMap θ₀.val t

/-- `eq:local-l1-frechet-expansion`: the density map is Fréchet differentiable at
`θ₀` inside the open domain, so the remainder is `o(‖t‖)`.  This is derived from
`C1DensityScoreModel.smooth`, not assumed. -/
theorem frechetRemainder_isLittleO (θ₀ : U) :
    (fun t : E p => M.frechetRemainder θ₀ t) =o[𝓝 0] (fun t : E p => t) := by
  have hd : DifferentiableAt ℝ M.densityMap θ₀.val :=
    ((M.smooth.differentiableOn (by norm_num)) θ₀.val θ₀.property).differentiableAt
      (M.open_domain.mem_nhds θ₀.property)
  have h := hasFDerivAt_iff_isLittleO_nhds_zero.mp hd.hasFDerivAt
  simpa only [frechetRemainder] using h

/-- Quantitative form of `frechetRemainder_isLittleO`. -/
theorem frechetRemainder_bound (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : E p), ‖M.frechetRemainder θ₀ t‖ ≤ ε * ‖t‖ :=
  (M.frechetRemainder_isLittleO θ₀).bound hε

/-- The Fréchet remainder is an `L¹(μ)` function. -/
theorem integrable_frechetRemainder (θ₀ : U) (t : E p) :
    Integrable (fun x => M.frechetRemainder θ₀ t x) μ :=
  memLp_one_iff_integrable.mp (Lp.memLp (M.frechetRemainder θ₀ t))

/-! ## The centre density, its `L¹` representative and the derivative direction -/

/-- The density at a valid parameter is an `L¹(μ)` function. -/
theorem integrable_density (θ : U) : Integrable (fun x => (M.density θ.val x : ℝ)) μ :=
  probabilityDensity_integrable (M.density θ.val) (M.measurable_density θ)

/-- The derivative direction is a.e. the density-weighted score direction
`p₀ · ⟪s₀,t⟫`, which is the first term of `eq:local-l1-frechet-expansion`.  This
is the `L¹`-valued form of `C1DensityScoreModel.derivative_eq`. -/
theorem derivative_apply_ae (θ : U) (t : E p) :
    (fderiv ℝ M.densityMap θ.val t : X → ℝ) =ᵐ[μ]
      fun x => ⟪densityWeightedScore (M.density θ.val) (M.score θ) x, t⟫ :=
  l1Derivative_apply_ae (fderiv ℝ M.densityMap θ.val)
    (densityWeightedScore (M.density θ.val) (M.score θ)) (M.derivative_eq θ) t

/-- The density-weighted score direction is the centre-density multiple of the
score direction. -/
theorem densityWeightedScore_inner (θ : U) (t : E p) :
    (fun x => ⟪densityWeightedScore (M.density θ.val) (M.score θ) x, t⟫) =
      fun x => (M.density θ.val x : ℝ) * ⟪(M.score θ).toFun x, t⟫ := by
  funext x
  simp only [densityWeightedScore, real_inner_smul_left]

/-- The inner-product form of the density-weighted score is `L¹(μ)`. -/
theorem integrable_densityWeightedScore_inner (θ : U) (t : E p) :
    Integrable (fun x => (M.density θ.val x : ℝ) * ⟪(M.score θ).toFun x, t⟫) μ :=
  ((densityWeightedScore_integrable (M.density θ.val) (M.measurable_density θ)
    (M.score θ)).inner_const (𝕜 := ℝ) t).congr
      (Filter.Eventually.of_forall fun x =>
        congrFun (M.densityWeightedScore_inner θ t) x)

/-! ## The residual `r_t` and its two change-of-density identities -/

/-- The manuscript's `r_t` of `eq:local-l1-frechet-expansion`: the Fréchet
remainder divided by the centre density.  When `p₀ > 0` this is exactly
`dP_{θ₀+t}/dP₀ − 1 − ⟪s₀,t⟫`. -/
def frechetResidualDensity (θ₀ : U) (t : E p) : X → ℝ :=
  fun x => M.frechetRemainder θ₀ t x / (M.density θ₀.val x : ℝ)

/-- Pointwise cancellation of the centre density: `p₀ · (y / p₀) = y` wherever
`p₀ ≠ 0`. -/
theorem density_mul_frechetResidualDensity (θ₀ : U) (t : E p) {x : X}
    (hx : M.density θ₀.val x ≠ 0) :
    (M.density θ₀.val x) • M.frechetResidualDensity θ₀ t x =
      M.frechetRemainder θ₀ t x := by
  have hx' : (M.density θ₀.val x : ℝ) ≠ 0 := by exact_mod_cast hx
  simp only [frechetResidualDensity, NNReal.smul_def, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hx', mul_one]

/-- `∫_{B} ⟪s₀,t⟫ dP₀ = ∫_{B} p₀ · ⟪s₀,t⟫ dμ`: the change of measure that
produces the first Fréchet term. -/
theorem setIntegral_score_eq (θ₀ : U) (t : E p) {B : Set X} (hB : MeasurableSet B) :
    ∫ x in B, ⟪(M.score θ₀).toFun x, t⟫ ∂(μ.withDensity fun x => M.density θ₀.val x) =
      ∫ x in B, (M.density θ₀.val x : ℝ) * ⟪(M.score θ₀).toFun x, t⟫ ∂μ := by
  rw [setIntegral_withDensity_eq_setIntegral_smul₀ (M.measurable_density θ₀).restrict _ hB]
  apply setIntegral_congr_fun hB
  intro x _
  simp only [NNReal.smul_def, smul_eq_mul]

/-- **The key cancellation.**  Dividing by `p₀` and integrating against `dP₀`
recovers the `L¹(μ)` integral of the remainder,
`∫_{B} r_t dP₀ = ∫_{B} rem_t dμ`, with no factor depending on the size of `p₀`.
This is where the a.e. positivity of the centre density is used. -/
theorem setIntegral_frechetResidualDensity (θ₀ : U) {t : E p}
    (hp₀ : ∀ᵐ x ∂μ, M.density θ₀.val x ≠ 0) {B : Set X} (hB : MeasurableSet B) :
    ∫ x in B, M.frechetResidualDensity θ₀ t x
        ∂(μ.withDensity fun x => M.density θ₀.val x) =
      ∫ x in B, M.frechetRemainder θ₀ t x ∂μ := by
  rw [setIntegral_withDensity_eq_setIntegral_smul₀ (M.measurable_density θ₀).restrict _ hB]
  apply setIntegral_congr_ae hB
  filter_upwards [hp₀] with x hx _
  exact M.density_mul_frechetResidualDensity θ₀ t hx

/-- The residual is `P₀`-integrable whenever the centre density is positive
`μ`-a.e.  Proved by the change of measure `P₀ ↦ μ` rather than by a pointwise
bound, so no `1/p₀` factor appears. -/
theorem integrable_frechetResidualDensity (θ₀ : U) {t : E p}
    (hp₀ : ∀ᵐ x ∂μ, M.density θ₀.val x ≠ 0) :
    Integrable (M.frechetResidualDensity θ₀ t)
      (μ.withDensity fun x => M.density θ₀.val x) := by
  refine (integrable_withDensity_iff_integrable_coe_smul₀
    (M.measurable_density θ₀)).mpr ?_
  refine (M.integrable_frechetRemainder θ₀ t).congr ?_
  filter_upwards [hp₀] with x hx
  exact (M.density_mul_frechetResidualDensity θ₀ t hx).symm

/-- **The exact `L¹` identity of `eq:local-l1-frechet-expansion`.**  The `L¹(P₀)`
norm of the residual equals the `L¹(μ)` norm of the Fréchet remainder:
`∫ |r_t| dP₀ = ‖rem_t‖`.  This is the modulus-free form of `hrem`. -/
theorem integral_abs_frechetResidualDensity (θ₀ : U) {t : E p}
    (hp₀ : ∀ᵐ x ∂μ, M.density θ₀.val x ≠ 0) :
    ∫ x, |M.frechetResidualDensity θ₀ t x|
        ∂(μ.withDensity fun x => M.density θ₀.val x) =
      ‖M.frechetRemainder θ₀ t‖ := by
  rw [integral_withDensity_eq_integral_smul₀ (M.measurable_density θ₀)]
  have hcongr : ∫ x, (M.density θ₀.val x) • |M.frechetResidualDensity θ₀ t x| ∂μ =
      ∫ x, |M.frechetRemainder θ₀ t x| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hp₀] with x hx
    have hx' : (M.density θ₀.val x : ℝ) ≠ 0 := by exact_mod_cast hx
    simp only [frechetResidualDensity, NNReal.smul_def, smul_eq_mul, abs_div,
      abs_of_nonneg (M.density θ₀.val x).coe_nonneg]
    rw [div_eq_mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hx', mul_one]
  rw [hcongr, integral_abs_Lp_eq_norm]

/-! ## The cell-integrated Fréchet expansion -/

/-- **The cell Fréchet expansion of `eq:local-l1-frechet-expansion`, in the
exact shape consumed by `HistogramBias`'s `hfr`.**

For the perturbed law `Pθ = μ.withDensity (density (θ₀+t))`, the centre law
`P₀ = μ.withDensity (density θ₀)`, the centre score `s₀ = (score θ₀).toFun` and
the derived residual `r = frechetResidualDensity θ₀ t`, every cell `B_c` of the
partition satisfies

  `Pθ(B_c) − P₀(B_c) = ∫_{B_c} (⟪s₀,t⟫ + r) dP₀`.

Both `Pθ` and `r` are *constructed* from the model; nothing of this shape is
assumed. -/
theorem cellMass_frechetExpansion (θ₀ : U) {t : E p} (ht : θ₀.val + t ∈ U)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp₀ : ∀ᵐ x ∂μ, M.density θ₀.val x ≠ 0) (c : Option (Fin d)) :
    ((μ.withDensity fun x => M.density (θ₀.val + t) x) (f ⁻¹' {c})).toReal -
        ((μ.withDensity fun x => M.density θ₀.val x) (f ⁻¹' {c})).toReal =
      ∫ x in f ⁻¹' {c}, (⟪(M.score θ₀).toFun x, t⟫ + M.frechetResidualDensity θ₀ t x)
        ∂(μ.withDensity fun x => M.density θ₀.val x) := by
  classical
  have hB : MeasurableSet (f ⁻¹' {c}) := hf (measurableSet_singleton c)
  have hA := M.integrable_density ⟨θ₀.val + t, ht⟩
  have hB₀ := M.integrable_density θ₀
  have hrem := M.integrable_frechetRemainder θ₀ t
  have hr := M.integrable_frechetResidualDensity (t := t) θ₀ hp₀
  have hs : Integrable (fun x => ⟪(M.score θ₀).toFun x, t⟫)
      (μ.withDensity fun x => M.density θ₀.val x) :=
    ((M.score θ₀).memLp.integrable (by norm_num)).inner_const t
  -- the mass difference is the integral of the density increment
  have hmass :
      ((μ.withDensity fun x => M.density (θ₀.val + t) x) (f ⁻¹' {c})).toReal -
          ((μ.withDensity fun x => M.density θ₀.val x) (f ⁻¹' {c})).toReal =
        ∫ x in f ⁻¹' {c},
          ((M.density (θ₀.val + t) x : ℝ) - (M.density θ₀.val x : ℝ)) ∂μ := by
    show (μ.withDensity fun x => M.density (θ₀.val + t) x).real (f ⁻¹' {c}) -
        (μ.withDensity fun x => M.density θ₀.val x).real (f ⁻¹' {c}) = _
    rw [measureReal_withDensity_eq_setIntegral _ (M.measurable_density ⟨θ₀.val + t, ht⟩) hB,
      measureReal_withDensity_eq_setIntegral _ (M.measurable_density θ₀) hB,
      ← integral_sub hA.integrableOn hB₀.integrableOn]
  -- the density increment is the derivative direction plus the Fréchet remainder
  have hincr :
      ∫ x in f ⁻¹' {c},
          ((M.density (θ₀.val + t) x : ℝ) - (M.density θ₀.val x : ℝ)) ∂μ =
        ∫ x in f ⁻¹' {c},
          ((M.density θ₀.val x : ℝ) * ⟪(M.score θ₀).toFun x, t⟫
            + M.frechetRemainder θ₀ t x) ∂μ := by
    apply setIntegral_congr_ae hB
    filter_upwards [Lp.coeFn_sub (M.densityMap (θ₀.val + t)) (M.densityMap θ₀.val),
      Lp.coeFn_add (fderiv ℝ M.densityMap θ₀.val t) (M.frechetRemainder θ₀ t),
      M.densityMap_eq ⟨θ₀.val + t, ht⟩, M.densityMap_eq θ₀,
      M.derivative_apply_ae θ₀ t] with x hsub hadd hd₁ hd₀ hder hxB
    have hkey : (M.densityMap (θ₀.val + t) - M.densityMap θ₀.val : Lp ℝ 1 μ) =
        fderiv ℝ M.densityMap θ₀.val t + M.frechetRemainder θ₀ t := by
      rw [frechetRemainder]
      abel
    simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    nth_rewrite 1 [← hd₁]
    nth_rewrite 1 [← hd₀]
    rw [← hsub, hkey, hadd, hder]
    simp only [densityWeightedScore, real_inner_smul_left]
  -- the right-hand side splits into the two converted integrals
  have hrhs :
      ∫ x in f ⁻¹' {c},
          (⟪(M.score θ₀).toFun x, t⟫ + M.frechetResidualDensity θ₀ t x)
            ∂(μ.withDensity fun x => M.density θ₀.val x) =
        ∫ x in f ⁻¹' {c},
          ((M.density θ₀.val x : ℝ) * ⟪(M.score θ₀).toFun x, t⟫
            + M.frechetRemainder θ₀ t x) ∂μ := by
    rw [integral_add hs.integrableOn hr.integrableOn,
      M.setIntegral_score_eq θ₀ t hB, M.setIntegral_frechetResidualDensity θ₀ hp₀ hB,
      ← integral_add (M.integrable_densityWeightedScore_inner θ₀ t).integrableOn
        hrem.integrableOn]
  rw [hmass, hincr, ← hrhs]

/-! ## The remainder modulus `ω`

The manuscript's `ω` is an `L¹`-Fréchet remainder modulus: monotone, nonnegative
and `→ 0` at `0⁺`, with `∫|r_t| dP₀ ≤ ‖t‖ ω ‖t‖`.  It is realised here as the
running supremum of the normalized remainder `‖rem_t‖/‖t‖`, capped at a radius
`ρ` contained in the open parameter domain. -/

/-- The set of normalized remainders `‖rem_t‖/‖t‖` over `0 < ‖t‖ ≤ min u ρ`. -/
def frechetRemainderRatioSet (θ₀ : U) (ρ u : ℝ) : Set ℝ :=
  {c : ℝ | ∃ t : E p, 0 < ‖t‖ ∧ ‖t‖ ≤ min u ρ ∧
    c = ‖M.frechetRemainder θ₀ t‖ / ‖t‖}

/-- The explicit `L¹`-Fréchet remainder modulus `ω` of
`eq:ambient-histogram-bias`: the running supremum of the normalized remainder
`‖rem_t‖/‖t‖` over `‖t‖ ≤ min u ρ`.  The cap `ρ` keeps the supremum inside the
open domain `U`, where `densityMap` is known to be regular; it only makes `ω`
constant for `u ≥ ρ` and leaves its behaviour at `0⁺` — the only regime the
manuscript's slow-diagonal condition uses — unchanged.  `sSup ∅ = 0` for `ℝ`,
so `ω 0 = 0` automatically. -/
def frechetRemainderModulus (θ₀ : U) (ρ : ℝ) : ℝ → ℝ :=
  fun u => sSup (M.frechetRemainderRatioSet θ₀ ρ u)

/-- `eq:local-l1-frechet-expansion` in radius form: there is `δ > 0` with
`‖rem_t‖ ≤ ‖t‖` for `‖t‖ < δ`. -/
theorem exists_frechetRemainder_le (θ₀ : U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : E p, ‖t‖ < δ → ‖M.frechetRemainder θ₀ t‖ ≤ ‖t‖ := by
  have h : ∀ᶠ t in 𝓝 (0 : E p), ‖M.frechetRemainder θ₀ t‖ ≤ 1 * ‖t‖ :=
    (M.frechetRemainder_isLittleO θ₀).bound (by norm_num)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  simpa using hδ (by simpa [Metric.mem_ball, dist_eq_norm] using ht)

/-- The `L¹(μ)` density map is bounded on the ball of radius `ρ` inside `U`. -/
theorem exists_norm_densityMap_le (θ₀ : U) {ρ : ℝ} (_hρpos : 0 < ρ)
    (hρU : ∀ t : E p, ‖t‖ ≤ ρ → θ₀.val + t ∈ U) :
    ∃ B : ℝ, ∀ t : E p, ‖t‖ ≤ ρ → ‖M.densityMap (θ₀.val + t)‖ ≤ B := by
  have hcont : ContinuousOn (fun t : E p => ‖M.densityMap (θ₀.val + t)‖)
      (Metric.closedBall (0 : E p) ρ) :=
    (M.smooth.continuousOn.comp ((continuous_const.add continuous_id).continuousOn)
      (fun t ht => hρU t (by simpa [Metric.mem_closedBall, dist_eq_norm] using ht))).norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E p) ρ).bddAbove_image hcont
  exact ⟨B, fun t ht =>
    hB ⟨t, by simpa [Metric.mem_closedBall, dist_eq_norm] using ht, rfl⟩⟩

/-- The normalized remainder ratios are bounded above on every capped ball.  Two
regimes: below the little-`o` radius the ratio is `≤ 1`; above it the ratio is
controlled by the boundedness of the density map on the ball. -/
theorem frechetRemainderRatioSet_bddAbove (θ₀ : U) {ρ : ℝ} (hρpos : 0 < ρ)
    (hρU : ∀ t : E p, ‖t‖ ≤ ρ → θ₀.val + t ∈ U) (u : ℝ) :
    BddAbove (M.frechetRemainderRatioSet θ₀ ρ u) := by
  obtain ⟨δ, hδpos, hδ⟩ := M.exists_frechetRemainder_le θ₀
  obtain ⟨B, hB⟩ := M.exists_norm_densityMap_le θ₀ hρpos hρU
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (by simpa using hB 0 (by simpa using hρpos.le))
  refine ⟨max 1 ((B + ‖M.densityMap θ₀.val‖ +
    ‖fderiv ℝ M.densityMap θ₀.val‖ * ρ) / δ), ?_⟩
  rintro c ⟨t, htpos, htle, rfl⟩
  have htρ : ‖t‖ ≤ ρ := le_trans htle (min_le_right _ _)
  rcases lt_or_ge ‖t‖ δ with hsmall | hbig
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_iff₀ htpos]
    simpa using hδ t hsmall
  · refine le_trans ?_ (le_max_right _ _)
    have hnum : ‖M.frechetRemainder θ₀ t‖ ≤
        B + ‖M.densityMap θ₀.val‖ + ‖fderiv ℝ M.densityMap θ₀.val‖ * ρ := by
      have h1 : ‖M.frechetRemainder θ₀ t‖ ≤
          ‖M.densityMap (θ₀.val + t) - M.densityMap θ₀.val‖ +
            ‖fderiv ℝ M.densityMap θ₀.val t‖ := by
        rw [frechetRemainder]
        exact norm_sub_le _ _
      have h2 : ‖M.densityMap (θ₀.val + t) - M.densityMap θ₀.val‖ ≤
          ‖M.densityMap (θ₀.val + t)‖ + ‖M.densityMap θ₀.val‖ := norm_sub_le _ _
      have h3 : ‖fderiv ℝ M.densityMap θ₀.val t‖ ≤
          ‖fderiv ℝ M.densityMap θ₀.val‖ * ‖t‖ :=
        (fderiv ℝ M.densityMap θ₀.val).le_opNorm t
      have h4 : ‖M.densityMap (θ₀.val + t)‖ ≤ B := hB t htρ
      have h5 : ‖fderiv ℝ M.densityMap θ₀.val‖ * ‖t‖ ≤
          ‖fderiv ℝ M.densityMap θ₀.val‖ * ρ :=
        mul_le_mul_of_nonneg_left htρ (norm_nonneg _)
      linarith
    have hXnn : 0 ≤ B + ‖M.densityMap θ₀.val‖ + ‖fderiv ℝ M.densityMap θ₀.val‖ * ρ :=
      add_nonneg (add_nonneg hB0 (norm_nonneg _)) (mul_nonneg (norm_nonneg _) hρpos.le)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hnum ((inv_le_inv₀ htpos hδpos).mpr hbig)
      (inv_nonneg.mpr (norm_nonneg _)) hXnn

/-- `ω` is nonnegative. -/
theorem frechetRemainderModulus_nonneg (θ₀ : U) {ρ : ℝ} (hρpos : 0 < ρ)
    (hρU : ∀ t : E p, ‖t‖ ≤ ρ → θ₀.val + t ∈ U) (u : ℝ) :
    0 ≤ M.frechetRemainderModulus θ₀ ρ u := by
  simp only [frechetRemainderModulus]
  rcases eq_empty_or_nonempty (M.frechetRemainderRatioSet θ₀ ρ u) with hemp | hne
  · rw [hemp, Real.sSup_empty]
  · obtain ⟨c, t, htpos, htle, rfl⟩ := hne
    exact le_trans (div_nonneg (norm_nonneg _) htpos.le)
      (le_csSup (M.frechetRemainderRatioSet_bddAbove θ₀ hρpos hρU u) ⟨t, htpos, htle, rfl⟩)

/-- `ω` is monotone. -/
theorem frechetRemainderModulus_mono (θ₀ : U) {ρ : ℝ} (hρpos : 0 < ρ)
    (hρU : ∀ t : E p, ‖t‖ ≤ ρ → θ₀.val + t ∈ U) :
    Monotone (M.frechetRemainderModulus θ₀ ρ) := by
  intro u₁ u₂ h12
  simp only [frechetRemainderModulus]
  rcases eq_empty_or_nonempty (M.frechetRemainderRatioSet θ₀ ρ u₁) with hemp | hne
  · rw [hemp, Real.sSup_empty]
    exact M.frechetRemainderModulus_nonneg θ₀ hρpos hρU u₂
  · refine csSup_le_csSup (M.frechetRemainderRatioSet_bddAbove θ₀ hρpos hρU u₂) hne ?_
    rintro c ⟨t, htpos, htle, rfl⟩
    exact ⟨t, htpos, le_trans htle (min_le_min h12 le_rfl), rfl⟩

/-- `ω → 0` at `0⁺`.  This is exactly the content of the `=o[𝓝 0]` field: below
the little-`o` radius every normalized remainder is `< ε`. -/
theorem frechetRemainderModulus_tendsto (θ₀ : U) {ρ : ℝ} (hρpos : 0 < ρ)
    (hρU : ∀ t : E p, ‖t‖ ≤ ρ → θ₀.val + t ∈ U) :
    Tendsto (M.frechetRemainderModulus θ₀ ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact Filter.Eventually.of_forall fun u =>
      lt_of_lt_of_le hb (M.frechetRemainderModulus_nonneg θ₀ hρpos hρU u)
  · have hb2 : 0 < b / 2 := by linarith
    have hδ := (M.frechetRemainder_isLittleO θ₀).bound hb2
    obtain ⟨δ, hδpos, hδle⟩ := Metric.mem_nhds_iff.mp hδ
    have hball : ∀ t : E p, ‖t‖ < δ → ‖M.frechetRemainder θ₀ t‖ ≤ (b / 2) * ‖t‖ :=
      fun t ht => hδle (by simpa [Metric.mem_ball, dist_eq_norm] using ht)
    have hlt : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < min δ ρ :=
      (eventually_lt_nhds (lt_min hδpos hρpos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt] with u hu
    have hsup : M.frechetRemainderModulus θ₀ ρ u ≤ b / 2 := by
      simp only [frechetRemainderModulus]
      rcases eq_empty_or_nonempty (M.frechetRemainderRatioSet θ₀ ρ u) with hemp | hne
      · rw [hemp, Real.sSup_empty]
        positivity
      · refine csSup_le hne ?_
        rintro c ⟨t, htpos, htle, rfl⟩
        have htδ : ‖t‖ < δ :=
          lt_of_le_of_lt (le_trans htle (min_le_left u ρ)) (lt_of_lt_of_le hu (min_le_left δ ρ))
        have ht2 := hball t htδ
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc ‖M.frechetRemainder θ₀ t‖ * ‖t‖⁻¹
            ≤ ((b / 2) * ‖t‖) * ‖t‖⁻¹ :=
              mul_le_mul_of_nonneg_right ht2 (inv_nonneg.mpr (norm_nonneg _))
          _ = b / 2 := by
              rw [mul_assoc, mul_inv_cancel₀ htpos.ne', mul_one]
    linarith

/-- The modulus estimate of `hrem`: `‖rem_t‖ ≤ ‖t‖ ω ‖t‖` for `‖t‖ ≤ ρ`. -/
theorem frechetRemainderModulus_bound (θ₀ : U) {ρ : ℝ} (hρpos : 0 < ρ)
    (hρU : ∀ t : E p, ‖t‖ ≤ ρ → θ₀.val + t ∈ U) {t : E p} (htρ : ‖t‖ ≤ ρ) :
    ‖M.frechetRemainder θ₀ t‖ ≤ ‖t‖ * M.frechetRemainderModulus θ₀ ρ ‖t‖ := by
  rcases eq_or_lt_of_le (norm_nonneg t) with hzero | hpos
  · have ht0 : t = 0 := norm_eq_zero.mp hzero.symm
    subst ht0
    simp [frechetRemainder]
  · have hmem : ‖M.frechetRemainder θ₀ t‖ / ‖t‖ ∈ M.frechetRemainderRatioSet θ₀ ρ ‖t‖ :=
      ⟨t, hpos, by rw [min_eq_left htρ], rfl⟩
    have hle := le_csSup (M.frechetRemainderRatioSet_bddAbove θ₀ hρpos hρU ‖t‖) hmem
    simp only [frechetRemainderModulus] at hle ⊢
    rw [div_le_iff₀ hpos] at hle
    exact hle.trans_eq (mul_comm _ _)

/-- **The `hrem` estimate with this modulus.** For every
direction with `‖t‖ ≤ ρ`,

  `∫ |r_t| dP₀ ≤ ‖t‖ ω ‖t‖`,  `ω = frechetRemainderModulus θ₀ ρ`,

with `ω` monotone, nonnegative and `→ 0` at `0⁺`
(`frechetRemainderModulus_mono`, `_nonneg`, `_tendsto`). -/
theorem integral_abs_frechetResidualDensity_le_modulus (θ₀ : U) {ρ : ℝ} (hρpos : 0 < ρ)
    (hρU : ∀ t : E p, ‖t‖ ≤ ρ → θ₀.val + t ∈ U)
    (hp₀ : ∀ᵐ x ∂μ, M.density θ₀.val x ≠ 0) {t : E p} (htρ : ‖t‖ ≤ ρ) :
    ∫ x, |M.frechetResidualDensity θ₀ t x|
        ∂(μ.withDensity fun x => M.density θ₀.val x) ≤
      ‖t‖ * M.frechetRemainderModulus θ₀ ρ ‖t‖ := by
  rw [M.integral_abs_frechetResidualDensity θ₀ hp₀]
  exact M.frechetRemainderModulus_bound θ₀ hρpos hρU htρ

/-! ## `eq:ambient-histogram-bias` with both hypotheses eliminated -/

/-- **`eq:ambient-histogram-bias` with `hfr` and `hrem` derived from the
model.**

This is `HistogramBias.ambientHistogramBias_le` with the perturbed law
`Pθ = μ.withDensity (density (θ₀+t))`, the score `s = (score θ₀).toFun`, the
residual `r = frechetResidualDensity θ₀ t` and the modulus
`ω = frechetRemainderModulus θ₀ ρ` all *built from* the `C¹` density-score
model.  Only four modelling hypotheses remain:

* `hp₀`, the `μ`-a.e. positivity of the centre density (needed to form the
  Radon–Nikodym ratio `r_t = rem_t / p₀`, see the module docstring);
* `hpos`, the positivity of the finitely many cell masses of the partition
  (already required by `ambientHistogramBias_le`; the manuscript's partition
  `eq:ambient-partition` has `p_{m,j} > 0` by construction);
* `hρpos`/`hρU`, a ball of radius `ρ` around `θ₀` inside the open domain `U`;
  the direction satisfies `‖t‖ ≤ ρ`;
* the window hypotheses `hC₀`/`hwin` on the score profile, unchanged. -/
theorem ambientHistogramBias_le_of_model
    (M : C1DensityScoreModel μ U) (θ₀ : U)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp₀ : ∀ᵐ x ∂μ, M.density θ₀.val x ≠ 0)
    {ρ : ℝ} (hρpos : 0 < ρ) (hρU : ∀ u : E p, ‖u‖ ≤ ρ → θ₀.val + u ∈ U)
    {n : ℕ}
    (hpos : ∀ c, (μ.withDensity fun x => M.density θ₀.val x) (f ⁻¹' {c}) ≠ 0)
    {τ γ : ℝ} (hτpos : 0 < τ) (hγτ : τ = (n : ℝ) * γ)
    {h t : E p} (hht : h = τ • t) (htρ : ‖t‖ ≤ ρ)
    {C₀ R : ℝ} (hC₀nn : 0 ≤ C₀) (hRnn : 0 ≤ R)
    (hC₀ : ∀ u : E p, ‖u‖ ≤ C₀ * ambientWindowProfile
      (μ.withDensity fun x => M.density θ₀.val x) (M.score θ₀).toFun u)
    (hwin : ambientWindowProfile (μ.withDensity fun x => M.density θ₀.val x)
      (M.score θ₀).toFun h ≤ R) :
    ambientNorm (μ.withDensity fun x => M.density θ₀.val x)
        (fun x => histogramMeanFunction (μ.withDensity fun x => M.density θ₀.val x)
            (μ.withDensity fun x => M.density (θ₀.val + t) x) f n γ x -
          ambientScoreDirection (M.score θ₀).toFun h x) ≤
      (C₀ * R / 2) * (partitionScoreDeviation (μ.withDensity fun x => M.density θ₀.val x)
        (M.score θ₀).toFun f + M.frechetRemainderModulus θ₀ ρ (C₀ * R / τ)) := by
  have ht : θ₀.val + t ∈ U := hρU t htρ
  haveI : IsProbabilityMeasure (μ.withDensity fun x => M.density θ₀.val x) := M.probability θ₀
  haveI : IsProbabilityMeasure (μ.withDensity fun x => M.density (θ₀.val + t) x) :=
    M.probability ⟨θ₀.val + t, ht⟩
  exact ambientHistogramBias_le f hf hpos (M.score θ₀).toFun
    ((M.score θ₀).memLp.integrable (by norm_num)) hτpos hγτ hht
    (M.frechetResidualDensity θ₀ t) (M.integrable_frechetResidualDensity (t := t) θ₀ hp₀)
    (fun c => M.cellMass_frechetExpansion θ₀ ht f hf hp₀ c)
    (M.frechetRemainderModulus θ₀ ρ)
    (M.integral_abs_frechetResidualDensity_le_modulus θ₀ hρpos hρU hp₀ htρ)
    (M.frechetRemainderModulus_mono θ₀ hρpos hρU)
    (M.frechetRemainderModulus_nonneg θ₀ hρpos hρU)
    hC₀nn hRnn hC₀ hwin

end C1DensityScoreModel

end FormalDP

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace BigOperators
namespace FormalDP
namespace CentralL1DensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
  (M : CentralL1DensityModel μ U)

/-- Cell-integrated central density remainder, represented under the center law. -/
def histogramCellRemainder (f : X → Option (Fin d)) (t : E p) (x : X) : ℝ :=
  finiteCellTransfer M.centerLaw μ f (M.frechetRemainder t) (f x)

theorem histogramCellRemainder_integrable (f : X → Option (Fin d)) (hf : Measurable f)
    (t : E p) : Integrable (M.histogramCellRemainder f t) M.centerLaw :=
  integrable_finiteCellTransfer_comp f hf _

theorem integral_abs_histogramCellRemainder_le (f : X → Option (Fin d))
    (hf : Measurable f) (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0) (t : E p) :
    (∫ x, |M.histogramCellRemainder f t x| ∂M.centerLaw) ≤ ‖M.frechetRemainder t‖ := by
  simpa only [histogramCellRemainder, integral_abs_Lp_eq_norm] using
    integral_abs_finiteCellTransfer_comp_le f hf hp (M.frechetRemainder t)
      (memLp_one_iff_integrable.mp (Lp.memLp _))

theorem cellMass_frechetExpansion (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0) {t : E p} (ht : M.center + t ∈ U)
    (c : Option (Fin d)) :
    (M.modelLaw ⟨M.center + t, ht⟩ (f ⁻¹' {c})).toReal -
      (M.centerLaw (f ⁻¹' {c})).toReal =
      ∫ x in f ⁻¹' {c}, (⟪M.score x, t⟫ + M.histogramCellRemainder f t x) ∂M.centerLaw := by
  have hs : Integrable M.score M.centerLaw := M.score_integrable.integrable (by norm_num)
  have hsi : Integrable (fun x => ⟪M.score x, t⟫) M.centerLaw := hs.inner_const t
  rw [integral_add hsi.integrableOn
    (M.histogramCellRemainder_integrable f hf t).integrableOn]
  simp only [histogramCellRemainder]
  rw [setIntegral_finiteCellTransfer_comp f hf hp]
  exact M.cellMass_frechetExpansion_integral ht _ (hf (measurableSet_singleton c))


/-- The actual histogram bias under central L¹ regularity. The cell transfer
absorbs the density remainder even where the center density vanishes. -/
theorem ambientHistogramBias_le_of_centralL1
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    {n : ℕ} {τ γ : ℝ} (hτ : 0 < τ) (hscale : τ = (n : ℝ) * γ)
    {h t : E p} (hht : h = τ • t) (ht : M.center + t ∈ U)
    (ω : ℝ → ℝ) (hrem : ‖M.frechetRemainder t‖ ≤ ‖t‖ * ω ‖t‖)
    (hmono : Monotone ω) (hnn : ∀ u, 0 ≤ ω u)
    {C₀ R : ℝ} (hC₀nn : 0 ≤ C₀) (hR : 0 ≤ R)
    (hC₀ : ∀ u : E p, ‖u‖ ≤ C₀ * ambientWindowProfile M.centerLaw M.score u)
    (hwin : ambientWindowProfile M.centerLaw M.score h ≤ R) :
    ambientNorm M.centerLaw
      (fun x => histogramMeanFunction M.centerLaw (M.modelLaw ⟨M.center + t, ht⟩)
        f n γ x - ambientScoreDirection M.score h x) ≤
      (C₀ * R / 2) * (partitionScoreDeviation M.centerLaw M.score f + ω (C₀ * R / τ)) := by
  exact ambientHistogramBias_le f hf hp M.score
    (M.score_integrable.integrable (by norm_num)) hτ hscale hht
    (M.histogramCellRemainder f t) (M.histogramCellRemainder_integrable f hf t)
    (M.cellMass_frechetExpansion f hf hp ht) ω
    ((M.integral_abs_histogramCellRemainder_le f hf hp t).trans hrem)
    hmono hnn hC₀nn hR hC₀ hwin

/-- One model-selected modulus controls every finite positive-mass histogram
and every valid scaled score window. No error certificate is supplied. -/
theorem exists_ambientHistogramBias_modulus :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ω : ℝ → ℝ, Monotone ω ∧ (∀ u, 0 ≤ ω u) ∧
      Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ t : E p, ‖t‖ ≤ ρ → ∃ ht : M.center + t ∈ U,
      ∀ (d n : ℕ) (f : X → Option (Fin d)), Measurable f →
        (∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0) →
      ∀ (τ γ : ℝ), 0 < τ → τ = (n : ℝ) * γ →
      ∀ (C₀ R : ℝ), 0 ≤ C₀ → 0 ≤ R →
        (∀ u : E p, ‖u‖ ≤ C₀ * ambientWindowProfile M.centerLaw M.score u) →
        ambientWindowProfile M.centerLaw M.score (τ • t) ≤ R →
        ambientNorm M.centerLaw
          (fun x => histogramMeanFunction M.centerLaw (M.modelLaw ⟨M.center + t, ht⟩)
            f n γ x - ambientScoreDirection M.score (τ • t) x) ≤
          (C₀ * R / 2) *
            (partitionScoreDeviation M.centerLaw M.score f + ω (C₀ * R / τ)) := by
  obtain ⟨ρ, hρ, hU, ω, hm, hn, hl, hb⟩ := M.exists_frechetRemainder_modulus
  refine ⟨ρ, hρ, ω, hm, hn, hl, ?_⟩
  intro t ht
  refine ⟨hU t ht, ?_⟩
  intro d n f hf hp τ γ hτ hscale C₀ R hC₀nn hR hC₀ hwin
  exact M.ambientHistogramBias_le_of_centralL1 f hf hp hτ hscale rfl (hU t ht)
    ω (hb t ht) hm hn hC₀nn hR hC₀ hwin


/-- Fixed-partition histogram means approach the conditional score, rather
than the full score. The error is only the original central L¹ remainder. -/
theorem histogramMean_conditional_error_le
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    {n : ℕ} {τ γ : ℝ} (hτ : 0 ≤ τ) (hscale : τ = (n : ℝ) * γ)
    {h t : E p} (hht : h = τ • t) (ht : M.center + t ∈ U) :
    ambientNorm M.centerLaw (fun x =>
      histogramMeanFunction M.centerLaw (M.modelLaw ⟨M.center + t, ht⟩) f n γ x -
        cellMean M.centerLaw f (ambientScoreDirection M.score h) (f x)) ≤
      τ * (‖M.frechetRemainder t‖ / 2) := by
  have hs := M.score_integrable.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hdec := histogramBias_decomposition f M.score hs hscale hht
    (M.histogramCellRemainder f t) (M.histogramCellRemainder_integrable f hf t)
    (M.cellMass_frechetExpansion f hf hp ht)
  have he (x : X) :
      histogramMeanFunction M.centerLaw (M.modelLaw ⟨M.center + t, ht⟩) f n γ x -
        cellMean M.centerLaw f (ambientScoreDirection M.score h) (f x) =
      τ * cellMean M.centerLaw f (M.histogramCellRemainder f t) (f x) := by
    rw [show ambientScoreDirection M.score h = (fun y => ⟪M.score y, h⟫) by rfl,
      cellMean_inner M.centerLaw f M.score h (f x) hs.integrableOn]
    have hh := hdec x
    simp only [ambientScoreDirection, inner_sub_left] at hh
    dsimp only [centerLaw] at *
    linarith
  have hb := (integral_abs_cellMean_comp_le f hf hp (M.histogramCellRemainder f t)
    (M.histogramCellRemainder_integrable f hf t)).trans
      (M.integral_abs_histogramCellRemainder_le f hf hp t)
  simp only [ambientNorm, he, abs_mul, abs_of_nonneg hτ, integral_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left hb hτ]

/-- The fixed-partition statement in DP main S4, before partition refinement.
The actual perturbed probability law is used; its totalization outside the
parameter domain disappears eventually by openness at the center. -/
theorem histogramMean_conditional_tendsto
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    (h : E p) (τ γ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hscale : ∀ᶠ n in atTop, τ n = (n : ℝ) * γ n) :
    Tendsto (fun n => ambientNorm M.centerLaw (fun x =>
      histogramMeanFunction M.centerLaw
        (M.modelProbability (M.center + (τ n)⁻¹ • h) : Measure X) f n (γ n) x -
          cellMean M.centerLaw f (ambientScoreDirection M.score h) (f x)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hτ
  have ht : Tendsto (fun n => (τ n)⁻¹ • h) atTop (𝓝 0) := by
    simpa using hinv.smul_const h
  have hinside : ∀ᶠ n in atTop, M.center + (τ n)⁻¹ • h ∈ U := by
    have hh : Tendsto (fun n => M.center + (τ n)⁻¹ • h) atTop (𝓝 M.center) := by
      simpa using tendsto_const_nhds.add ht
    exact hh.eventually (M.open_domain.mem_nhds M.center_mem)
  have hline := hinv.eventually (M.parameterLine_eventually_eq h)
  have hrem : Tendsto (fun n => τ n * (‖M.frechetRemainder ((τ n)⁻¹ • h)‖ / 2))
      atTop (𝓝 0) := by
    have hh := M.densityMap_affine_comparison_scaled h (M.derivative h) τ hτ
    simp only [sub_self, norm_zero, zero_div] at hh
    apply hh.congr'
    filter_upwards [hline] with n hn
    rw [hn]
    simp only [frechetRemainder, map_smul, sub_add_eq_sub_sub]
  apply squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (integral_nonneg fun x => abs_nonneg _) (by norm_num)) ?_ hrem
  filter_upwards [hinside, hscale, hτ.eventually_ge_atTop 0,
    hτ.eventually_gt_atTop 0] with n ht hn hτn hτpos
  rw [M.modelProbability_coe_of_mem ht]
  apply M.histogramMean_conditional_error_le f hf hp hτn hn (ht := ht)
  rw [smul_smul, mul_inv_cancel₀ hτpos.ne', one_smul]

/-- The same actual fixed-partition mean limit, with the manuscript's literal
conditional expectation of the scalar score direction. -/
theorem histogramMean_condExp_tendsto
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    (h : E p) (τ γ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hscale : ∀ᶠ n in atTop, τ n = (n : ℝ) * γ n) :
    Tendsto (fun n => ambientNorm M.centerLaw (fun x =>
      histogramMeanFunction M.centerLaw
        (M.modelProbability (M.center + (τ n)⁻¹ • h) : Measure X) f n (γ n) x -
          M.centerLaw[ambientScoreDirection M.score h | MeasurableSpace.comap f inferInstance] x))
      atTop (𝓝 0) := by
  apply (M.histogramMean_conditional_tendsto f hf hp h τ γ hτ hscale).congr
  intro n
  apply congrArg (fun z : ℝ => z / 2)
  apply integral_congr_ae
  filter_upwards [cellMean_eq_condExp f hf hp (ambientScoreDirection M.score h)
    ((M.score_integrable.integrable (by norm_num)).inner_const h)] with x hx
  rw [hx]

end CentralL1DensityModel
end FormalDP
end
