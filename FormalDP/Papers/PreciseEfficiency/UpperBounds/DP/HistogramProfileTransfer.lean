import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramBias
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramFluctuation
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramFrechet
import FormalDP.Privacy.DPProfile
import FormalDP.PrivateStatistics.ProfileRisk

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramProfileTransfer

The *Histogram-to-profile transfer* and *Profile error control* steps
in the privacy-attainment argument follow
`eq:ambient-histogram-mgf`.

## The manuscript's display

The histogram input `H_{n,m}` deviates from the ambient score direction `A h` by
at most the bias bound plus the sampling fluctuation,

  `D_{n,m,h} = r_n · ‖H_{n,m} − A h‖_{E₀} ≤ r_n · (b_{n,m,R} + F_{n,m})`,

with `b_{n,m,R}` the deterministic bias bound of `eq:ambient-histogram-bias`
(`UpperBounds.DP.HistogramBias.ambientHistogramBias_le`) and `F_{n,m}` the
sampling fluctuation of `eq:ambient-histogram-mgf`
(`UpperBounds.DP.HistogramFluctuation.histogramFluctuation`).  For the profile
parameter `κ ∈ [0,1]` the manuscript then sets

  `x_{n,m,R} = κ r_n b_{n,m,R} + (κ r_n γ_n / 2) √(d_m n) + κ² n r_n² γ_n² / 8`

and proves, uniformly over the window `q₀(h) ≤ R`,

1. `E e^{κ D_{n,m,h}} ≤ e^{x_{n,m,R}}` for `0 < κ ≤ 1`;
2. for `0 < κ < 1`, `E Δ_κ(D_{n,m,h}) = ((1−κ)/κ)(E e^{κ D} − 1) ≤ ((1−κ)/κ)(e^{x} − 1)`;
3. `E Δ_1(D_{n,m,h}) = 0`;
4. `E Δ_0(D_{n,m,h}) = E D_{n,m,h} ≤ r_n b_{n,m,R} + (r_n γ_n / 2) √(d_m n)`.

Here `Δ_κ(d) = (1−κ) φ_κ(d)` and `φ_κ(d) = ∫₀^d e^{κ s} ds` are the profile and
its defect from `Privacy.DPProfile`.

## What is proved here

* `histogramFluctuation_nonneg`, `measurable_histogramProfileDeviation`,
  `integrable_exp_histogramFluctuation`,
  `integrable_exp_histogramProfileDeviation`: the measurability and
  integrability side conditions for the exponential moments, obtained from the
  a priori bound `abs_histogramFluctuation_le`.
* **`mgf_histogramFluctuation_le`** — the reusable `mgf` form of
  `eq:ambient-histogram-mgf`:
  `E e^{t F_{n,m}} ≤ exp(t (γ/2) √(d_m n) + t² n γ²/8)` for `t ≥ 0`.  It is the
  `cgf` bound `HistogramFluctuation.cgf_histogramFluctuation` combined with the
  mean bound `HistogramFluctuation.integral_histogramFluctuation_le` through the
  exact factorisation `e^{tF} = e^{t·EF} · e^{t(F − EF)}`.
* `histogramProfileErrorBound` — the manuscript's `x_{n,m,R}`.
* `histogramProfileDeviation` — the manuscript's `r_n (b_{n,m,R} + F_{n,m})`.
* **`mgf_histogramProfileDeviation_le`** — goal 1 for the transfer functional.
* **`histogramProfileErrorControl_mgf_le_of_le`** — goal 1 for an *arbitrary*
  deviation `D` that satisfies the transfer inequality `D ≤ r (b + F)` only
  a.e.  This is the literal "profile error control" statement: it consumes the
  transfer inequality of the preceding paragraph instead of rebuilding it.
* **`integral_dpProfileDelta_histogramProfileDeviation_le`** — goal 2.
* **`integral_dpProfileDelta_one_histogramProfileDeviation_eq_zero`** — goal 3.
* **`integral_dpProfileDelta_zero_histogramProfileDeviation_eq`** and
  `..._le` — goal 4, in equality and in bounded form.
* The transfer inequality for the genuine deviation, see the section below:
  `ambientNorm_add_le`, `ambientNorm_histogramInput_sub_mean_eq_fluctuation`,
  `ambientNorm_histogramInput_sub_scoreDirection_le`,
  `measurable_histogramCellProfile_comp_fst`, `measurable_histogramInput_comp`,
  `measurable_ambientScoreDirection_comp_snd`,
  `measurable_ambientNorm_histogramInput_sub_scoreDirection` and
  **`histogramProfileErrorControl_mgf_of_histogramInput`**.
* The bias slot at the manuscript's `b_{n,m,R}`:
  `histogramProfileErrorBound_mono_b`,
  `histogramProfileErrorControl_mgf_of_bias_le`, `ambientHistogramBiasBound` and
  **`histogramProfileErrorControl_mgf_of_model`**.
* The abstract core, stated on an arbitrary probability space so that it can be
  reused with a different fluctuation functional:
  `mgf_le_exp_of_deviation_le`, `integral_dpProfileDelta_le_of_mgf_le`,
  `integral_dpProfileDelta_one_eq_zero`,
  `integral_dpProfileDelta_zero_le_of_integral_le`.
* The slow-diagonal corollary: `exp_sub_one_le_mul_exp`,
  `tendsto_sq_mul_exp_sub_one_of_tendsto_mul`,
  `tendsto_histogramProfileErrorBound_of_summands`,
  `tendsto_sq_mul_exp_histogramProfileErrorBound_sub_one` — along an index
  sequence whose three `x` summands vanish one gets `x_{n,m,R} → 0` and
  `r_n² (e^{x_{n,m,R}} − 1) → 0`.

## The pointwise transfer inequality

The first half of the transfer display — the *pointwise in the sample* bound

  `‖H_{n,m}(S) − A h‖_{E₀} ≤ b_{n,m,R} + F_{n,m}(S)`  for every dataset `S`

is proved here, split into its two halves:

* `ambientNorm_histogramInput_sub_mean_eq_fluctuation` is the purely algebraic
  identity
  `‖H_n(S) − E_θ H_n‖_{E₀} = F_{n,m}(S)`, where `E_θ H_n =
  histogramMeanFunction P₀ Pθ f n γ` is the `Pθ^n`-mean of the histogram input
  and the fluctuation is taken at the **perturbed** cell probabilities
  `p_{θ,c} = Pθ(B_c)`.  On each cell the difference is
  `γ (N_c(S) − n p_{θ,c})/p_{0,c} · 1_{B_c}`; evaluating `‖·‖_{E₀} = ½ ∫ |·| dP₀`
  multiplies it by the cell mass `p_{0,c} = P₀(B_c)`, which cancels the
  denominator.
* `ambientNorm_histogramInput_sub_scoreDirection_le` is the triangle inequality
  in `‖·‖_{E₀}` (`ambientNorm_add_le`), which splits off the deterministic bias
  `ambientNorm P₀ (E_θ H_n − A h)`.

The resulting side conditions — measurability of `D_{n,m,h}` and of the
score — are `measurable_histogramCellProfile_comp_fst`,
`measurable_histogramInput_comp`, `measurable_ambientScoreDirection_comp_snd`
and `measurable_ambientNorm_histogramInput_sub_scoreDirection`.  With those,
**`histogramProfileErrorControl_mgf_of_histogramInput`** is goal 1 for the
genuine deviation `D_{n,m,h} := r_n ‖H_n(S) − A h‖_{E₀}`, with *no* transfer
hypothesis: the bias slot of `x_{n,m,R}` is the deterministic
`ambientNorm P₀ (E_θ H_n − A h)`, which
`HistogramBias.ambientHistogramBias_le` (resp.
`HistogramFrechet.ambientHistogramBias_le_of_model`) further bounds by the
manuscript's `b_{n,m,R}`.

## The manuscript's `b_{n,m,R}` in the exponent

`ambientHistogramBiasBound` names the model-calibrated
`b_{n,m,R} = (C₀ R / 2)·[a_m + ω(C₀ R / τ)]`, and the composition of the model's
bias bound with goal 1 is done in two steps so that the model-free part stays
reusable:

* `histogramProfileErrorBound_mono_b` — `x_{n,m,R}` is monotone in its bias
  slot;
* `histogramProfileErrorControl_mgf_of_bias_le` — goal 1 for `D_{n,m,h}` with
  any bias bound `b` dominating the deterministic bias;
* **`histogramProfileErrorControl_mgf_of_model`** — `E e^{κ D_{n,m,h}} ≤
  e^{x_{n,m,R}}` with `x_{n,m,R}` built from `ambientHistogramBiasBound`, i.e.
  the manuscript's `b_{n,m,R}` itself, with the *entire* hypothesis list of
  `C1DensityScoreModel.ambientHistogramBias_le_of_model` (plus the score's
  pointwise measurability, which the model only supplies a.e.).

The transfer inequality is also available in the two consumable forms it had
before:

* for the concrete functional `histogramProfileDeviation = r (b + F)` it is
  *definitional*, so `mgf_histogramProfileDeviation_le` needs no extra
  hypothesis — but it is a statement about that functional, not about
  `D_{n,m,h}`;
* for an arbitrary random `D`, `histogramProfileErrorControl_mgf_le_of_le`
  takes `D ≤ᵐ r (b + F)` as an explicit hypothesis and proves goal 1 for it.



-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n d : ℕ}

/-! ## The abstract profile error-control core

On an arbitrary probability space, `D` is the (random) deviation to be
controlled, `F` the fluctuation, `b` the deterministic bias bound, `r` the
calibration radius and `x` the exponent `x_{n,m,R} - κ r b` contributed by the
concentration inequality for `F`. -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Profile error control, step 1 (abstract).**

If `D ≤ r (b + F)` everywhere and the `κ r`-exponential moment of the
fluctuation is at most `e^{x}`, then the `κ`-exponential moment of `D` is at
most `e^{κ r b + x}`.  This is the pointwise bound
`e^{κ D} ≤ e^{κ r b} · e^{κ r F}` integrated against `μ`; the two integrability
hypotheses are what makes the comparison of the integrals legitimate.

When `F` is the histogram fluctuation one takes `x = (κ r γ/2) √(d_m n) +
κ² n r² γ²/8` (see `mgf_histogramFluctuation_le`), and the conclusion is
`E e^{κ D} ≤ e^{κ r b + x}`, the manuscript's display 1. -/
theorem mgf_le_exp_of_deviation_le
    [IsProbabilityMeasure μ]
    {D F : Ω → ℝ} {b r κ x : ℝ} (hκ : 0 ≤ κ)
    (hDle : D ≤ᵐ[μ] fun ω => r * (b + F ω))
    (hmgf : mgf F μ (κ * r) ≤ Real.exp x)
    (hDint : Integrable (fun ω => Real.exp (κ * D ω)) μ)
    (hFint : Integrable (fun ω => Real.exp ((κ * r) * F ω)) μ) :
    ∫ ω, Real.exp (κ * D ω) ∂μ ≤ Real.exp (κ * r * b + x) := by
  have hpt : ∀ᵐ ω ∂μ, Real.exp (κ * D ω) ≤
      Real.exp (κ * r * b) * Real.exp ((κ * r) * F ω) := by
    filter_upwards [hDle] with ω hω
    calc Real.exp (κ * D ω) ≤ Real.exp (κ * (r * (b + F ω))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hκ)
      _ = Real.exp (κ * r * b) * Real.exp ((κ * r) * F ω) := by
          rw [← Real.exp_add]
          congr 1
          ring
  calc ∫ ω, Real.exp (κ * D ω) ∂μ
      ≤ ∫ ω, Real.exp (κ * r * b) * Real.exp ((κ * r) * F ω) ∂μ :=
        integral_mono_ae hDint (hFint.const_mul _) hpt
    _ = Real.exp (κ * r * b) * ∫ ω, Real.exp ((κ * r) * F ω) ∂μ :=
        integral_const_mul _ _
    _ = Real.exp (κ * r * b) * mgf F μ (κ * r) := rfl
    _ ≤ Real.exp (κ * r * b) * Real.exp x :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (κ * r * b + x) := (Real.exp_add _ _).symm

/-- **Profile error control, step 2 (abstract).**

The additive defect identity `E Δ_κ(D) = ((1−κ)/κ)(E e^{κ D} − 1)` for
`0 < κ < 1`, combined with an `mgf` bound `E e^{κ D} ≤ e^{x}`.  The identity is
`φ_κ(d) = (e^{κ d} − 1)/κ` (`dpProfilePhi_eq_exp_sub_one_div`) inserted into
`Δ_κ(d) = (1−κ) φ_κ(d)`. -/
theorem integral_dpProfileDelta_le_of_mgf_le
    [IsProbabilityMeasure μ]
    {D : Ω → ℝ} {κ x : ℝ} (hκpos : 0 < κ) (hκ1 : κ < 1)
    (hDint : Integrable (fun ω => Real.exp (κ * D ω)) μ)
    (hmgf : ∫ ω, Real.exp (κ * D ω) ∂μ ≤ Real.exp x) :
    ∫ ω, dpProfileDelta κ (D ω) ∂μ ≤ (1 - κ) / κ * (Real.exp x - 1) := by
  have hpt : ∀ ω : Ω, dpProfileDelta κ (D ω) =
      (1 - κ) / κ * (Real.exp (κ * D ω) - 1) := by
    intro ω
    rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκpos]
    ring_nf
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
  have hint1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have hsub : (∫ ω, (Real.exp (κ * D ω) - 1) ∂μ) =
      (∫ ω, Real.exp (κ * D ω) ∂μ) - (∫ _ : Ω, (1 : ℝ) ∂μ) :=
    integral_sub hDint hint1
  rw [hsub, integral_const, probReal_univ, one_smul]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right hmgf 1)
    (div_nonneg (by linarith) hκpos.le)

/-- **Profile error control, goal 3 (abstract).**  `Δ_1` vanishes identically,
so its expectation is `0` with no hypothesis at all. -/
theorem integral_dpProfileDelta_one_eq_zero (μ : Measure Ω) (D : Ω → ℝ) :
    ∫ ω, dpProfileDelta 1 (D ω) ∂μ = 0 := by
  simp

/-- **Profile error control, goal 4 (abstract).**  For a nonnegative deviation,
`Δ_0(d) = d` (on `d ≥ 0`) turns the `κ = 0` defect into the mean deviation. -/
theorem integral_dpProfileDelta_zero_le_of_integral_le
    {D : Ω → ℝ} {c : ℝ}
    (hDnn : 0 ≤ᵐ[μ] D) (hDle : (∫ ω, D ω ∂μ) ≤ c) :
    ∫ ω, dpProfileDelta 0 (D ω) ∂μ ≤ c := by
  rw [integral_congr_ae (hDnn.mono fun ω hω => dpProfileDelta_zero hω)]
  exact hDle

/-- **Profile error control, goal 4 (abstract), equality form.** -/
theorem integral_dpProfileDelta_zero_eq_integral
    {D : Ω → ℝ} (hDnn : 0 ≤ᵐ[μ] D) :
    (∫ ω, dpProfileDelta 0 (D ω) ∂μ) = ∫ ω, D ω ∂μ :=
  integral_congr_ae (hDnn.mono fun _ hω => dpProfileDelta_zero hω)

end Abstract

/-! ## The histogram transfer functional

`D_{n,m,h}` is replaced by the right-hand side of the transfer display.  This is
the object for which the profile error control of the manuscript is proved; for
a genuinely random `D_{n,m,h}` the transfer inequality `D ≤ᵐ r (b + F)` is
consumed as an explicit hypothesis in `histogramProfileErrorControl_mgf_le_of_le`.
-/

/-- The manuscript's `x_{n,m,R}` — the exponent of the profile error control
display,
`x_{n,m,R} = κ r b + (κ r γ / 2) √(d_m n) + κ² n r² γ² / 8`,
with `d_m` the number of cells and `n` the sample size. -/
def histogramProfileErrorBound (b r γ : ℝ) (dm n : ℕ) (κ : ℝ) : ℝ :=
  κ * r * b + (κ * r * γ / 2) * Real.sqrt ((dm : ℝ) * (n : ℝ)) +
    κ ^ 2 * (n : ℝ) * r ^ 2 * γ ^ 2 / 8

/-- The right-hand side `r_n (b_{n,m,R} + F_{n,m})` of the histogram-to-profile
transfer display, with `F_{n,m}` the finite-histogram sampling fluctuation of
`UpperBounds.DP.HistogramFluctuation`. -/
def histogramProfileDeviation {X : Type*} [MeasurableSpace X] {d : ℕ}
    (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ) (γ b r : ℝ) (n : ℕ) :
    Dataset X n → ℝ :=
  fun S => r * (b + histogramFluctuation f p γ S)

omit [MeasurableSpace X] in
/-- The fluctuation is nonnegative: it is `(γ/2)` times a sum of absolute values. -/
theorem histogramFluctuation_nonneg (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (S : Dataset X n) :
    0 ≤ histogramFluctuation f p γ S := by
  rw [histogramFluctuation]
  exact mul_nonneg (by linarith) (Finset.sum_nonneg fun c _ => abs_nonneg _)

/-- The transfer functional is measurable in the dataset. -/
theorem measurable_histogramProfileDeviation (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) (γ b r : ℝ) :
    Measurable (histogramProfileDeviation f p γ b r n) :=
  ((measurable_histogramFluctuation f hf p γ).const_add b).const_mul r

/-- The exponential of `t F_{n,m}` is integrable: `F_{n,m}` is bounded by
`abs_histogramFluctuation_le`. -/
theorem integrable_exp_histogramFluctuation (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    {γ t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun S : Dataset X n => Real.exp (t * histogramFluctuation f p γ S))
      (iidLaw P n) := by
  refine Integrable.of_bound
    (((measurable_histogramFluctuation f hf p γ).const_mul t).exp).aestronglyMeasurable
    (Real.exp (t * (|γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|)))) ?_
  filter_upwards with S
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_histogramFluctuation_le f p γ S)) ht

/-- The exponential of `κ D_{n,m}` is integrable, again from the a priori bound
on the fluctuation. -/
theorem integrable_exp_histogramProfileDeviation (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    {γ b r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ) :
    Integrable (fun S : Dataset X n =>
        Real.exp (κ * histogramProfileDeviation f p γ b r n S)) (iidLaw P n) := by
  refine Integrable.of_bound
    (((measurable_histogramProfileDeviation f hf p γ b r).const_mul κ).exp).aestronglyMeasurable
    (Real.exp (κ * r * (b + |γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|)))) ?_
  filter_upwards with S
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hB : histogramFluctuation f p γ S ≤
      |γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|) :=
    (le_abs_self _).trans (abs_histogramFluctuation_le f p γ S)
  have h2 : r * (b + histogramFluctuation f p γ S) ≤
      r * (b + |γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|)) :=
    mul_le_mul_of_nonneg_left (by linarith) hr
  calc κ * histogramProfileDeviation f p γ b r n S
      = κ * (r * (b + histogramFluctuation f p γ S)) := rfl
    _ ≤ κ * (r * (b + |γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|))) :=
        mul_le_mul_of_nonneg_left h2 hκ
    _ = κ * r * (b + |γ| / 2 * ((n : ℝ) + (n : ℝ) * ∑ c : Option (Fin d), |p c|)) := by
        ring

/-! ## The `mgf` form of `eq:ambient-histogram-mgf` -/

/-- **`eq:ambient-histogram-mgf`, moment-generating-function form.**

For `t ≥ 0`, `E e^{t F_{n,m}} ≤ exp(t (γ/2) √(d_m n) + t² n γ²/8)`.

This is the reusable lemma sitting between the `cgf` bound
(`HistogramFluctuation.cgf_histogramFluctuation`) and the profile transfer: the
centred exponential moment is bounded by `exp(t² n γ²/8)`, and the exact
factorisation `e^{tF} = e^{t · E F} · e^{t (F − E F)}` together with the mean
bound `E F ≤ (γ/2) √(d_m n)` gives the claim.  Unlike the `cgf` form it needs
the cell-probability identification `hp` that makes the mean bound apply. -/
theorem mgf_histogramFluctuation_le (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) {γ : ℝ} (hγ : 0 ≤ γ)
    {t : ℝ} (ht : 0 ≤ t) :
    mgf (histogramFluctuation f p γ) (iidLaw P n) t ≤
      Real.exp (t * (γ / 2 * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ))) +
        t ^ 2 * (n : ℝ) * γ ^ 2 / 8) := by
  have hmle : (∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n)) ≤
      γ / 2 * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ)) :=
    integral_histogramFluctuation_le f hf p hp hγ
  have hpt : ∀ S : Dataset X n,
      Real.exp (t * histogramFluctuation f p γ S) =
        Real.exp (t * (∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n))) *
          Real.exp (t * (histogramFluctuation f p γ S -
            ∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n))) := by
    intro S
    rw [← Real.exp_add]
    congr 1
    ring
  calc mgf (histogramFluctuation f p γ) (iidLaw P n) t
      = ∫ S, Real.exp (t * histogramFluctuation f p γ S) ∂(iidLaw P n) := rfl
    _ = ∫ S, Real.exp (t * (∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n))) *
          Real.exp (t * (histogramFluctuation f p γ S -
            ∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n))) ∂(iidLaw P n) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = Real.exp (t * (∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n))) *
          ∫ S, Real.exp (t * (histogramFluctuation f p γ S -
            ∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n))) ∂(iidLaw P n) :=
        integral_const_mul _ _
    _ ≤ Real.exp (t * (∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n))) *
          Real.exp (t ^ 2 * (n : ℝ) * γ ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (mcdiarmid_histogramFluctuation f hf p hγ ht)
          (Real.exp_pos _).le
    _ = Real.exp (t * (∫ S', histogramFluctuation f p γ S' ∂(iidLaw P n)) +
          t ^ 2 * (n : ℝ) * γ ^ 2 / 8) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (t * (γ / 2 * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ))) +
          t ^ 2 * (n : ℝ) * γ ^ 2 / 8) := by
        refine Real.exp_le_exp.mpr ?_
        linarith [mul_le_mul_of_nonneg_left hmle ht]

/-! ## Goal 1: the exponential moment of the transfer functional -/

/-- **Profile error control, goal 1.**

For `κ ≥ 0` the deviation `D_{n,m,h}` of the transfer display satisfies
`E e^{κ D} ≤ e^{x_{n,m,R}}`.  The manuscript's regime is `0 < κ ≤ 1`; the
argument only uses `κ ≥ 0`. -/
theorem mgf_histogramProfileDeviation_le (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal)
    {γ b r κ : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ) :
    mgf (histogramProfileDeviation f p γ b r n) (iidLaw P n) κ ≤
      Real.exp (histogramProfileErrorBound b r γ (Fintype.card (Option (Fin d))) n κ) := by
  have hmgfF : mgf (histogramFluctuation f p γ) (iidLaw P n) (κ * r) ≤
      Real.exp ((κ * r) * (γ / 2 * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ))) +
        (κ * r) ^ 2 * (n : ℝ) * γ ^ 2 / 8) :=
    mgf_histogramFluctuation_le f hf p hp hγ (t := κ * r) (mul_nonneg hκ hr)
  have hkey : ∀ S : Dataset X n,
      Real.exp (κ * histogramProfileDeviation f p γ b r n S) =
        Real.exp (κ * r * b) * Real.exp ((κ * r) * histogramFluctuation f p γ S) := by
    intro S
    simp only [histogramProfileDeviation]
    rw [← Real.exp_add]
    congr 1
    ring
  calc mgf (histogramProfileDeviation f p γ b r n) (iidLaw P n) κ
      = ∫ S, Real.exp (κ * histogramProfileDeviation f p γ b r n S) ∂(iidLaw P n) := rfl
    _ = ∫ S, Real.exp (κ * r * b) *
          Real.exp ((κ * r) * histogramFluctuation f p γ S) ∂(iidLaw P n) :=
        integral_congr_ae (Filter.Eventually.of_forall hkey)
    _ = Real.exp (κ * r * b) *
          ∫ S, Real.exp ((κ * r) * histogramFluctuation f p γ S) ∂(iidLaw P n) :=
        integral_const_mul _ _
    _ = Real.exp (κ * r * b) * mgf (histogramFluctuation f p γ) (iidLaw P n) (κ * r) := rfl
    _ ≤ Real.exp (κ * r * b) *
          Real.exp ((κ * r) * (γ / 2 *
            Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ))) +
            (κ * r) ^ 2 * (n : ℝ) * γ ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hmgfF (Real.exp_pos _).le
    _ = Real.exp (histogramProfileErrorBound b r γ (Fintype.card (Option (Fin d))) n κ) := by
        rw [← Real.exp_add, histogramProfileErrorBound]
        congr 1
        ring

/-- The exponent identity connecting `mgf_histogramFluctuation_le`'s exponent to
`histogramProfileErrorBound`. -/
theorem histogramProfileErrorBound_eq (b r γ : ℝ) (dm n : ℕ) (κ : ℝ) :
    κ * r * b + ((κ * r) * (γ / 2 * Real.sqrt ((dm : ℝ) * (n : ℝ))) +
        (κ * r) ^ 2 * (n : ℝ) * γ ^ 2 / 8) =
      histogramProfileErrorBound b r γ dm n κ := by
  rw [histogramProfileErrorBound]
  ring

/-- **Profile error control, goal 1, for a genuinely random deviation.**

This is the literal statement of the manuscript's display 1 for a deviation `D`
that is only known to satisfy the *transfer inequality* `D ≤ r_n (b + F_{n,m})`
almost surely — the content of the preceding "Histogram-to-profile transfer"
paragraph, which is discharged for the genuine `D_{n,m,h}` by
`histogramProfileErrorControl_mgf_of_histogramInput` (and, with the model's
`b_{n,m,R}` in the exponent, by `histogramProfileErrorControl_mgf_of_model`).
The remaining hypotheses are the a.s. nonnegativity needed to have a genuine
deviation and the integrability of the exponential moment. -/
theorem histogramProfileErrorControl_mgf_le_of_le (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal)
    {γ b r κ : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    {D : Dataset X n → ℝ}
    (hDle : D ≤ᵐ[iidLaw P n] histogramProfileDeviation f p γ b r n)
    (hDint : Integrable (fun S => Real.exp (κ * D S)) (iidLaw P n)) :
    ∫ S, Real.exp (κ * D S) ∂(iidLaw P n) ≤
      Real.exp (histogramProfileErrorBound b r γ (Fintype.card (Option (Fin d))) n κ) := by
  have h1 := mgf_le_exp_of_deviation_le (μ := iidLaw P n) (D := D)
    (F := histogramFluctuation f p γ) hκ hDle
    (mgf_histogramFluctuation_le f hf p hp hγ (t := κ * r) (mul_nonneg hκ hr))
    hDint
    (integrable_exp_histogramFluctuation f hf p (mul_nonneg hκ hr))
  rwa [histogramProfileErrorBound_eq b r γ (Fintype.card (Option (Fin d))) n κ] at h1

/-! ## Goal 2: the additive defect for `0 < κ < 1` -/

/-- **Profile error control, goal 2.**

For `0 < κ < 1`,
`E Δ_κ(D_{n,m,h}) = ((1−κ)/κ)(E e^{κ D} − 1) ≤ ((1−κ)/κ)(e^{x_{n,m,R}} − 1)`.  The
equality is the profile identity `φ_κ(d) = (e^{κ d} − 1)/κ`; the inequality is
goal 1 (`mgf_histogramProfileDeviation_le`). -/
theorem integral_dpProfileDelta_histogramProfileDeviation_le
    (f : X → Option (Fin d)) (hf : Measurable f) (p : Option (Fin d) → ℝ)
    {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal)
    {γ b r κ : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκpos : 0 < κ) (hκ1 : κ < 1) :
    ∫ S, dpProfileDelta κ (histogramProfileDeviation f p γ b r n S) ∂(iidLaw P n) ≤
      (1 - κ) / κ *
        (Real.exp (histogramProfileErrorBound b r γ (Fintype.card (Option (Fin d))) n κ) - 1) := by
  have h1 : (∫ S, Real.exp (κ * histogramProfileDeviation f p γ b r n S) ∂(iidLaw P n)) ≤
      Real.exp (histogramProfileErrorBound b r γ (Fintype.card (Option (Fin d))) n κ) :=
    mgf_histogramProfileDeviation_le f hf p hp hγ hr hκpos.le
  exact integral_dpProfileDelta_le_of_mgf_le hκpos hκ1
    (integrable_exp_histogramProfileDeviation f hf p hr hκpos.le) h1

/-! ## Goal 3: the `κ = 1` defect vanishes -/

/-- **Profile error control, goal 3.**  `Δ_1 ≡ 0`, so `E Δ_1(D_{n,m,h}) = 0`
with no hypothesis whatsoever. -/
theorem integral_dpProfileDelta_one_histogramProfileDeviation_eq_zero
    (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ) (γ b r : ℝ)
    {P : Measure X} :
    ∫ S, dpProfileDelta 1 (histogramProfileDeviation f p γ b r n S) ∂(iidLaw P n) = 0 :=
  integral_dpProfileDelta_one_eq_zero _ _

/-! ## Goal 4: the `κ = 0` defect is the mean deviation -/

/-- The `κ = 0` defect of the transfer functional is the functional itself:
`Δ_0(d) = d` on nonnegative distances and `r (b + F)` is nonnegative. -/
theorem integral_dpProfileDelta_zero_histogramProfileDeviation_eq
    (f : X → Option (Fin d)) (p : Option (Fin d) → ℝ) {γ b r : ℝ}
    {P : Measure X} (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (∫ S, dpProfileDelta 0 (histogramProfileDeviation f p γ b r n S) ∂(iidLaw P n)) =
      ∫ S, histogramProfileDeviation f p γ b r n S ∂(iidLaw P n) := by
  refine integral_dpProfileDelta_zero_eq_integral ?_
  filter_upwards with S
  exact mul_nonneg hr (add_nonneg hb (histogramFluctuation_nonneg f p hγ S))

/-- The mean of the transfer functional is the calibration radius times the bias
bound plus the mean fluctuation, bounded by the manuscript's
`r b + (r γ/2) √(d_m n)`. -/
theorem integral_histogramProfileDeviation_le (f : X → Option (Fin d)) (hf : Measurable f)
    (p : Option (Fin d) → ℝ) {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal) {γ b r : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) :
    (∫ S, histogramProfileDeviation f p γ b r n S ∂(iidLaw P n)) ≤
      r * b + (r * γ / 2) * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ)) := by
  have hmle : (∫ S, histogramFluctuation f p γ S ∂(iidLaw P n)) ≤
      γ / 2 * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ)) :=
    integral_histogramFluctuation_le f hf p hp hγ
  have hintF : Integrable (histogramFluctuation f p γ) (iidLaw P n) :=
    integrable_histogramFluctuation f hf p γ
  have hsplit : (∫ S, (b + histogramFluctuation f p γ S) ∂(iidLaw P n)) =
      b + ∫ S, histogramFluctuation f p γ S ∂(iidLaw P n) := by
    rw [integral_add (integrable_const b) hintF, integral_const, probReal_univ, one_smul]
  calc ∫ S, histogramProfileDeviation f p γ b r n S ∂(iidLaw P n)
      = r * ∫ S, (b + histogramFluctuation f p γ S) ∂(iidLaw P n) :=
        integral_const_mul r _
    _ = r * (b + ∫ S, histogramFluctuation f p γ S ∂(iidLaw P n)) := by rw [hsplit]
    _ ≤ r * (b + γ / 2 * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hmle) hr
    _ = r * b + (r * γ / 2) *
          Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ)) := by ring

/-- **Profile error control, goal 4.**

`E Δ_0(D_{n,m,h}) = E D_{n,m,h} ≤ r_n b_{n,m,R} + (r_n γ_n / 2) √(d_m n)`. -/
theorem integral_dpProfileDelta_zero_histogramProfileDeviation_le
    (f : X → Option (Fin d)) (hf : Measurable f) (p : Option (Fin d) → ℝ)
    {P : Measure X} [IsProbabilityMeasure P]
    (hp : ∀ c, p c = (P (f ⁻¹' {c})).toReal)
    {γ b r : ℝ} (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∫ S, dpProfileDelta 0 (histogramProfileDeviation f p γ b r n S) ∂(iidLaw P n) ≤
      r * b + (r * γ / 2) * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ)) :=
  integral_dpProfileDelta_zero_le_of_integral_le
    (by
      filter_upwards with S
      simp only [histogramProfileDeviation]
      exact mul_nonneg hr (add_nonneg hb (histogramFluctuation_nonneg f p hγ S)))
    (integral_histogramProfileDeviation_le f hf p hp hγ hr)

/-! ## Goal 1 for the genuine histogram deviation `D_{n,m,h}`

This section discharges the transfer inequality
`‖H_n(S) − A h‖_{E₀} ≤ b + F_{n,m}(S)` of the preceding paragraph, so that
goal 1 no longer needs it as an external hypothesis.

Writing `p_{0,c} = P₀(B_c)`, `p_{θ,c} = Pθ(B_c)` and `N_c(S)` for the cell count,

  `H_n(S)(x) = γ Σ_c (N_c(S) − n p_{0,c})/p_{0,c} · 1_{B_c}(x)`,
  `E_{θ}H_n(x) = γ Σ_c (p_{θ,c} − p_{0,c})/p_{0,c} · 1_{B_c}(x)`

(`E_{θ}H_n = histogramMeanFunction P₀ Pθ f n γ`, by
`HistogramBias.integral_histogramInput_iidLaw`), so

  `H_n(S) − E_{θ}H_n = γ Σ_c (N_c(S) − n p_{θ,c})/p_{0,c} · 1_{B_c}`.

Evaluating `‖·‖_{E₀} = ½ ∫ |·| dP₀`, the cell masses `P₀(B_c) = p_{0,c} ≠ 0`
cancel and leave `(γ/2) Σ_c |N_c(S) − n p_{θ,c}|`, which is exactly
`histogramFluctuation` at the **perturbed** cell probabilities `p_{θ,c}`.  The
triangle inequality in `‖·‖_{E₀}` then splits off the deterministic bias
`ambientNorm P₀ (E_{θ}H_n − A h)`. -/

/-- The `E₀` norm is subadditive: `|g₁ + g₂| ≤ |g₁| + |g₂|` integrated against
`P₀`. -/
theorem ambientNorm_add_le {P₀ : Measure X} {g₁ g₂ : X → ℝ}
    (h₁ : Integrable g₁ P₀) (h₂ : Integrable g₂ P₀) :
    ambientNorm P₀ (fun x => g₁ x + g₂ x) ≤ ambientNorm P₀ g₁ + ambientNorm P₀ g₂ := by
  have hm : (∫ x, |g₁ x + g₂ x| ∂P₀) ≤ (∫ x, |g₁ x| ∂P₀) + ∫ x, |g₂ x| ∂P₀ := by
    have hiii : Integrable (fun x => |g₁ x + g₂ x|) P₀ := by
      simpa only [Real.norm_eq_abs, Pi.add_apply] using (h₁.add h₂).norm
    have hjjj : Integrable (fun x => |g₁ x| + |g₂ x|) P₀ :=
      (h₁.norm.add h₂.norm).congr (Eventually.of_forall fun x => by
        simp only [Pi.add_apply, Real.norm_eq_abs])
    have hadd : (∫ x, (|g₁ x| + |g₂ x|) ∂P₀) =
        (∫ x, |g₁ x| ∂P₀) + ∫ x, |g₂ x| ∂P₀ := by
      rw [show (fun x : X => |g₁ x| + |g₂ x|) =
          (fun x => |g₁ x|) + (fun x => |g₂ x|) from rfl]
      exact integral_add h₁.norm h₂.norm
    calc (∫ x, |g₁ x + g₂ x| ∂P₀) ≤ ∫ x, (|g₁ x| + |g₂ x|) ∂P₀ :=
          integral_mono hiii hjjj fun x => abs_add_le _ _
      _ = (∫ x, |g₁ x| ∂P₀) + ∫ x, |g₂ x| ∂P₀ := hadd
  rw [ambientNorm, ambientNorm, ambientNorm]
  linarith

/-- **The histogram-to-profile transfer, algebraic half.**
The `E₀` deviation of the histogram input from its `Pθ^n`-mean is exactly the
sampling fluctuation at the perturbed cell probabilities. -/
theorem ambientNorm_histogramInput_sub_mean_eq_fluctuation
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {p₀ : Option (Fin d) → ℝ} (hp₀ : ∀ c, p₀ c = (P₀ (f ⁻¹' {c})).toReal)
    (hpos : ∀ c, 0 < p₀ c)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    {pθ : Option (Fin d) → ℝ} (hpθ : ∀ c, pθ c = (Pθ (f ⁻¹' {c})).toReal)
    {γ : ℝ} (hγ : 0 ≤ γ) (S : Dataset X n) :
    ambientNorm P₀ (fun x => histogramInput f p₀ γ S x -
        histogramMeanFunction P₀ Pθ f n γ x) =
      histogramFluctuation f pθ γ S := by
  have hmm : ∀ x : X, histogramMeanFunction P₀ Pθ f n γ x =
      γ * (n : ℝ) * ((pθ (f x) - p₀ (f x)) / p₀ (f x)) := by
    intro x
    rw [histogramMeanFunction, ← hp₀ (f x), ← hpθ (f x)]
  have hpoint : ∀ x : X,
      histogramInput f p₀ γ S x - histogramMeanFunction P₀ Pθ f n γ x =
        γ * (p₀ (f x))⁻¹ * ((histogramCellCount f S (f x) : ℝ) - (n : ℝ) * pθ (f x)) := by
    intro x
    rw [hmm x, histogramInput, histogramCellProfile]
    ring
  have hterm : ∀ c : Option (Fin d),
      |γ * (p₀ c)⁻¹ * ((histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c)| *
          (P₀ (f ⁻¹' {c})).toReal =
        γ * |(histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c| := by
    intro c
    have hne : p₀ c ≠ 0 := (hpos c).ne'
    rw [← hp₀ c, abs_mul, abs_mul, abs_of_nonneg hγ,
      abs_of_pos (inv_pos.mpr (hpos c))]
    have hinner : (p₀ c)⁻¹ *
        (|(histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c| * p₀ c) =
        |(histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c| := by
      rw [mul_comm (p₀ c)⁻¹, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    calc (γ * (p₀ c)⁻¹) * |(histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c| * p₀ c
        = γ * ((p₀ c)⁻¹ *
            (|(histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c| * p₀ c)) := by
          rw [mul_assoc, mul_assoc]
      _ = γ * |(histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c| := by rw [hinner]
  have hmain : (∫ x, |histogramInput f p₀ γ S x - histogramMeanFunction P₀ Pθ f n γ x| ∂P₀) =
      ∑ c : Option (Fin d),
        γ * |(histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c| := by
    rw [show (fun x : X => |histogramInput f p₀ γ S x -
        histogramMeanFunction P₀ Pθ f n γ x|) =
        fun x => |γ * (p₀ (f x))⁻¹ *
          ((histogramCellCount f S (f x) : ℝ) - (n : ℝ) * pθ (f x))| from
      funext fun x => by rw [hpoint x]]
    rw [integral_comp_finite_fibers f hf
      (fun c : Option (Fin d) =>
        |γ * (p₀ c)⁻¹ * ((histogramCellCount f S c : ℝ) - (n : ℝ) * pθ c)|),
      Finset.sum_congr rfl fun c _ => hterm c]
  rw [ambientNorm, histogramFluctuation, hmain, ← Finset.mul_sum]
  ring

/-- **The histogram-to-profile transfer, pointwise in the sample.**

For every dataset `S`, the `E₀` deviation of the histogram input from the
ambient score direction `A h` is at most the deterministic bias
`ambientNorm P₀ (E_{θ}H_n − A h)` plus the sampling fluctuation `F_{n,m}(S)`.
This is the first half of `D_{n,m,h} ≤ r_n (b_{n,m,R} + F_{n,m})`; the second
half is `ambientHistogramBias_le`, which bounds the bias by `b_{n,m,R}`. -/
theorem ambientNorm_histogramInput_sub_scoreDirection_le
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {p₀ : Option (Fin d) → ℝ} (hp₀ : ∀ c, p₀ c = (P₀ (f ⁻¹' {c})).toReal)
    (hpos : ∀ c, 0 < p₀ c)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    {pθ : Option (Fin d) → ℝ} (hpθ : ∀ c, pθ c = (Pθ (f ⁻¹' {c})).toReal)
    {s : X → E p} (hs : Integrable s P₀) (h : E p)
    {γ : ℝ} (hγ : 0 ≤ γ) (S : Dataset X n) :
    ambientNorm P₀ (fun x => histogramInput f p₀ γ S x - ambientScoreDirection s h x) ≤
      ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
        ambientScoreDirection s h x) + histogramFluctuation f pθ γ S := by
  have hH : Integrable (histogramInput f p₀ γ S) P₀ :=
    integrable_histogramInput f hf p₀ γ S
  have hE : Integrable (histogramMeanFunction P₀ Pθ f n γ) P₀ := by
    refine (integrable_comp_finite (P := P₀) f hf
      (fun c : Option (Fin d) => γ * (n : ℝ) * ((pθ c - p₀ c) / p₀ c))).congr ?_
    filter_upwards with x
    rw [histogramMeanFunction, ← hp₀ (f x), ← hpθ (f x)]
  have hA : Integrable (ambientScoreDirection s h) P₀ := hs.inner_const h
  have htri : ambientNorm P₀ (fun x =>
        histogramInput f p₀ γ S x - ambientScoreDirection s h x) ≤
      ambientNorm P₀ (fun x =>
          histogramInput f p₀ γ S x - histogramMeanFunction P₀ Pθ f n γ x) +
        ambientNorm P₀ (fun x =>
          histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x) := by
    have hstep := ambientNorm_add_le (P₀ := P₀)
      (g₁ := fun x => histogramInput f p₀ γ S x - histogramMeanFunction P₀ Pθ f n γ x)
      (g₂ := fun x => histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x)
      (hH.sub hE) (hE.sub hA)
    have heq : (fun x => (histogramInput f p₀ γ S x -
          histogramMeanFunction P₀ Pθ f n γ x) +
        (histogramMeanFunction P₀ Pθ f n γ x - ambientScoreDirection s h x)) =
      fun x => histogramInput f p₀ γ S x - ambientScoreDirection s h x := by
      funext x
      ring
    rwa [heq] at hstep
  rw [ambientNorm_histogramInput_sub_mean_eq_fluctuation f hf hp₀ hpos hpθ hγ S] at htri
  simpa only [add_comm] using htri

/-! ## Measurability of the genuine deviation functional

`D_{n,m,h}(S) = r · ambientNorm P₀ (H_n(S) − A h)` is a random variable.  The
finite label vector makes the deviation a finite-valued measurable function
of `S`, even if the score is only almost-everywhere measurable. The earlier
joint-measurability helpers are also retained. -/

/-- The cell profile read at the cell label of `x` is jointly measurable in
`(S, x)`; this is the composition of the finite measurable cell-profile vector
with the measurable label map. -/
theorem measurable_histogramCellProfile_comp_fst
    (f : X → Option (Fin d)) (hf : Measurable f) (p : Option (Fin d) → ℝ) :
    Measurable fun q : Dataset X n × X =>
      (fun c : Option (Fin d) => histogramCellProfile f p q.1 c) (f q.2) := by
  classical
  have hrew : (fun q : Dataset X n × X =>
      (fun c : Option (Fin d) => histogramCellProfile f p q.1 c) (f q.2)) =
      fun q => ∑ c : Option (Fin d),
        histogramCellProfile f p q.1 c * (if f q.2 = c then (1 : ℝ) else 0) := by
    funext q
    rw [Finset.sum_eq_single (f q.2)]
    · simp
    · intro b _ hb
      rw [if_neg (fun hh => hb hh.symm), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ (f q.2)) hmem
  rw [hrew]
  exact Finset.measurable_sum _ fun c _ =>
    ((measurable_histogramCellProfile f hf p c).comp measurable_fst).mul
      (Measurable.ite ((measurableSet_singleton c).preimage (hf.comp measurable_snd))
        measurable_const measurable_const)

/-- The histogram input, read at the evaluation point, is jointly measurable in
the dataset and the point. -/
theorem measurable_histogramInput_comp
    (f : X → Option (Fin d)) (hf : Measurable f) (p : Option (Fin d) → ℝ) (γ : ℝ) :
    Measurable fun q : Dataset X n × X => histogramInput f p γ q.1 q.2 :=
  (measurable_histogramCellProfile_comp_fst f hf p).const_mul γ

/-- The ambient score direction is jointly measurable in the dataset and the
point (it does not depend on the dataset).  Measurability of the score itself is
what is needed. -/
theorem measurable_ambientScoreDirection_comp_snd
    {s : X → E p} (hsm : Measurable s) (h : E p) :
    Measurable fun q : Dataset X n × X => ambientScoreDirection s h q.2 :=
  Measurable.inner (hsm.comp measurable_snd) measurable_const

/-- **Measurability of the genuine deviation functional in the dataset.**  The
`E₀` deviation `S ↦ ‖H_n(S) − A h‖_{E₀}` is measurable.
Dataset measurability follows from the finite observed label vector,
without pointwise measurability of the fixed reference function. -/
theorem measurable_ambientNorm_histogramInput_sub
    (f : X → Option (Fin d)) (hf : Measurable f)
    (P : Measure X) (g : X → ℝ) (p₀ : Option (Fin d) → ℝ) (γ : ℝ) :
    Measurable (fun S : Dataset X n => ambientNorm P (fun x =>
      histogramInput f p₀ γ S x - g x)) := by
  let F : Dataset (Option (Fin d)) n → ℝ := fun T =>
    ambientNorm P (fun x => histogramInput id p₀ γ T (f x) - g x)
  have hF : Measurable F := measurable_of_finite F
  have hm : Measurable (fun S : Dataset X n => fun i : Fin n => f (S i)) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  exact hF.comp hm


/-- Every real transform of the deviation is integrable under any finite
sample measure: it is a function of the finite observed label vector. -/
theorem integrable_histogramDeviation_transform
    (f : X → Option (Fin d)) (hf : Measurable f)
    (P : Measure X) (g : X → ℝ) (p₀ : Option (Fin d) → ℝ) (γ : ℝ)
    (Φ : ℝ → ℝ) (Q : Measure (Dataset X n)) [IsFiniteMeasure Q] :
    Integrable (fun S : Dataset X n => Φ (ambientNorm P (fun x =>
      histogramInput f p₀ γ S x - g x))) Q := by
  let F : Dataset (Option (Fin d)) n → ℝ := fun T =>
    Φ (ambientNorm P (fun x => histogramInput id p₀ γ T (f x) - g x))
  have hF : Measurable F := measurable_of_finite F
  have hm : Measurable (fun S : Dataset X n => fun i : Fin n => f (S i)) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  refine Integrable.of_bound (hF.comp hm).aestronglyMeasurable
    (∑ T : Dataset (Option (Fin d)) n, |F T|) ?_
  filter_upwards with S
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun T _ => abs_nonneg (F T))
    (Finset.mem_univ (fun i => f (S i)))

theorem measurable_ambientNorm_histogramInput_sub_scoreDirection
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {s : X → E p} (hsm : Measurable s) (h : E p)
    (p₀ : Option (Fin d) → ℝ) (γ : ℝ) :
    Measurable (fun S : Dataset X n => ambientNorm P₀ (fun x =>
      histogramInput f p₀ γ S x - ambientScoreDirection s h x)) := by
  clear hsm
  exact measurable_ambientNorm_histogramInput_sub f hf P₀ (ambientScoreDirection s h) p₀ γ

/-- **Profile error control, goal 1, for the genuine deviation `D_{n,m,h}`.**

The transfer inequality is no longer a hypothesis: it is
`ambientNorm_histogramInput_sub_scoreDirection_le`.  The bias `b` is the
deterministic `ambientNorm P₀ (E_{θ}H_n − A h)`, bounded by the manuscript's
`b_{n,m,R}` through `HistogramBias.ambientHistogramBias_le`.  What remains is the
integrability condition on the score. Dataset measurability follows from
finite labels. The older `hsm` argument is retained only for compatibility.
Exponential control uses integrability of the score only. -/
theorem histogramProfileErrorControl_mgf_of_integrable
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {p₀ : Option (Fin d) → ℝ} (hp₀ : ∀ c, p₀ c = (P₀ (f ⁻¹' {c})).toReal)
    (hpos : ∀ c, 0 < p₀ c)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    {s : X → E p} (hs : Integrable s P₀) (h : E p)
    {γ r κ : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ) :
    ∫ S, Real.exp (κ * (r * ambientNorm P₀ (fun x =>
        histogramInput f p₀ γ S x - ambientScoreDirection s h x))) ∂(iidLaw Pθ n) ≤
      Real.exp (histogramProfileErrorBound
        (ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
          ambientScoreDirection s h x))
        r γ (Fintype.card (Option (Fin d))) n κ) := by
  classical
  set pθ : Option (Fin d) → ℝ := fun c => (Pθ (f ⁻¹' {c})).toReal with hpθ
  have hpθ' : ∀ c, pθ c = (Pθ (f ⁻¹' {c})).toReal := fun c => rfl
  have hDle : (fun S : Dataset X n => r * ambientNorm P₀ (fun x =>
        histogramInput f p₀ γ S x - ambientScoreDirection s h x)) ≤ᵐ[iidLaw Pθ n]
      histogramProfileDeviation f pθ γ
        (ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
          ambientScoreDirection s h x)) r n := by
    filter_upwards with S
    rw [histogramProfileDeviation]
    exact mul_le_mul_of_nonneg_left
      (ambientNorm_histogramInput_sub_scoreDirection_le f hf hp₀ hpos hpθ' hs h hγ S) hr
  have hInt := integrable_histogramDeviation_transform f hf P₀ (ambientScoreDirection s h)
    p₀ γ (fun z => Real.exp (κ * (r * z))) (iidLaw Pθ n)
  exact histogramProfileErrorControl_mgf_le_of_le f hf pθ hpθ' hγ hr hκ hDle hInt

theorem histogramProfileErrorControl_mgf_of_histogramInput
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {p₀ : Option (Fin d) → ℝ} (hp₀ : ∀ c, p₀ c = (P₀ (f ⁻¹' {c})).toReal)
    (hpos : ∀ c, 0 < p₀ c)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    {s : X → E p} (hsm : Measurable s) (hs : Integrable s P₀) (h : E p)
    {γ r κ : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ) :
    ∫ S, Real.exp (κ * (r * ambientNorm P₀ (fun x =>
        histogramInput f p₀ γ S x - ambientScoreDirection s h x))) ∂(iidLaw Pθ n) ≤
      Real.exp (histogramProfileErrorBound
        (ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
          ambientScoreDirection s h x))
        r γ (Fintype.card (Option (Fin d))) n κ) := by
  clear hsm
  exact histogramProfileErrorControl_mgf_of_integrable f hf hp₀ hpos hs h hγ hr hκ

/-! ## The bias slot at the manuscript's `b_{n,m,R}`

The theorem above keeps the deterministic bias
`ambientNorm P₀ (E_{θ}H_n − A h)` as a whole.  `HistogramFrechet` bounds exactly
that quantity by the manuscript's calibrated bias

  `b_{n,m,R} = (C₀ R / 2) · [a_m + ω(C₀ R / τ)]`,

where `a_m` is `partitionScoreDeviation` and `ω = M.frechetRemainderModulus`, so
composing the two statements puts `b_{n,m,R}` itself into the exponent
`x_{n,m,R}`: no transfer hypothesis and no undetermined bias slot remains.

The composition is split so that the model-free part stays reusable:
`histogramProfileErrorBound_mono_b` (monotonicity of `x_{n,m,R}` in the bias
slot) and `histogramProfileErrorControl_mgf_of_bias_le` (the transfer inequality
with an abstract bias bound `b`).  `ambientHistogramBiasBound` names the
model-calibrated `b_{n,m,R}`.

The dataset deviation depends only on the finite observed label vector. Its
measurability and every real transform's integrability therefore require no
pointwise measurability of the score. The integrable-score interfaces below
are used by the central L¹ model; earlier measurable-score signatures remain
as compatibility wrappers. -/

/-- Monotonicity of the manuscript's `x_{n,m,R}` in its bias slot `b`: the other
two summands are unchanged. -/
theorem histogramProfileErrorBound_mono_b {b₁ b₂ r γ : ℝ} {dm n : ℕ} {κ : ℝ}
    (hb : b₁ ≤ b₂) (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    histogramProfileErrorBound b₁ r γ dm n κ ≤ histogramProfileErrorBound b₂ r γ dm n κ := by
  simp only [histogramProfileErrorBound]
  have h : κ * r * b₁ ≤ κ * r * b₂ := mul_le_mul_of_nonneg_left hb (mul_nonneg hκ hr)
  linarith

/-- **Profile error control, goal 1, with an abstract bias bound `b`.**

This is `histogramProfileErrorControl_mgf_of_histogramInput` with the bias slot
replaced by any `b` dominating the deterministic bias; the exponent is
`x_{n,m,R}` with that `b`.  It is the reusable, model-free half of the
manuscript's `b_{n,m,R}` bookkeeping.
Insert a deterministic bias bound without pointwise score measurability. -/
theorem histogramProfileErrorControl_mgf_of_bias_le_integrable
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {p₀ : Option (Fin d) → ℝ} (hp₀ : ∀ c, p₀ c = (P₀ (f ⁻¹' {c})).toReal)
    (hpos : ∀ c, 0 < p₀ c)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    {s : X → E p} (hs : Integrable s P₀) (h : E p)
    {b γ r κ : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hb : ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
      ambientScoreDirection s h x) ≤ b) :
    ∫ S, Real.exp (κ * (r * ambientNorm P₀ (fun x =>
        histogramInput f p₀ γ S x - ambientScoreDirection s h x))) ∂(iidLaw Pθ n) ≤
      Real.exp (histogramProfileErrorBound b r γ (Fintype.card (Option (Fin d))) n κ) :=
  (histogramProfileErrorControl_mgf_of_integrable f hf hp₀ hpos hs h hγ hr hκ).trans
    (Real.exp_le_exp.mpr (histogramProfileErrorBound_mono_b hb hκ hr))



theorem histogramProfileErrorControl_mgf_of_bias_le
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {p₀ : Option (Fin d) → ℝ} (hp₀ : ∀ c, p₀ c = (P₀ (f ⁻¹' {c})).toReal)
    (hpos : ∀ c, 0 < p₀ c)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    {s : X → E p} (hsm : Measurable s) (hs : Integrable s P₀) (h : E p)
    {b γ r κ : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hb : ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
      ambientScoreDirection s h x) ≤ b) :
    ∫ S, Real.exp (κ * (r * ambientNorm P₀ (fun x =>
        histogramInput f p₀ γ S x - ambientScoreDirection s h x))) ∂(iidLaw Pθ n) ≤
      Real.exp (histogramProfileErrorBound b r γ (Fintype.card (Option (Fin d))) n κ) := by
  clear hsm
  exact histogramProfileErrorControl_mgf_of_bias_le_integrable f hf hp₀ hpos hs h hγ hr hκ hb

/-- The manuscript's calibrated histogram bias `b_{n,m,R}` of the model `M` at
`θ₀`, with `a_m = partitionScoreDeviation` and `ω = M.frechetRemainderModulus`:

  `b_{n,m,R} = (C₀ R / 2) · [a_m + ω(C₀ R / τ)]`. -/
def ambientHistogramBiasBound {μ : Measure X} {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U) (f : X → Option (Fin d)) (ρ τ C₀ R : ℝ) : ℝ :=
  (C₀ * R / 2) * (partitionScoreDeviation (μ.withDensity fun x => M.density θ₀.val x)
      (M.score θ₀).toFun f + M.frechetRemainderModulus θ₀ ρ (C₀ * R / τ))

/-- **Profile error control, goal 1, for the genuine deviation `D_{n,m,h}` with
the manuscript's `b_{n,m,R}` in the exponent.**

`E e^{κ D_{n,m,h}} ≤ e^{x_{n,m,R}}` for

  `D_{n,m,h} = r_n ‖H_{n,m}(S) − A h‖_{E₀}`,
  `x_{n,m,R} = κ r_n b_{n,m,R} + (κ r_n γ_n/2) √(d_m n) + κ² n r_n² γ_n²/8`

and `b_{n,m,R} = ambientHistogramBiasBound M θ₀ f ρ τ C₀ R` the manuscript's
calibrated bias, obtained from `ambientHistogramBias_le_of_model`.  The sample
law is `Pθ^n` with `Pθ = M.density (θ₀ + t)`, and the ambient law is
`P₀ = M.density θ₀`; the window hypothesis is
`ambientWindowProfile P₀ (M.score θ₀) (τ • t) ≤ R`, i.e. `q₀(h) ≤ R`.

The remaining hypotheses beyond the model interface are the pointwise
measurability of the score (`hsm`, see the section docstring) and the
nonnegativity calibration `0 ≤ κ, r, γ` needed for `x_{n,m,R} ≥ 0`. -/
theorem histogramProfileErrorControl_mgf_of_model
    {μ : Measure X} {U : Set (E p)}
    (M : C1DensityScoreModel μ U) (θ₀ : U)
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp₀ : ∀ᵐ x ∂μ, M.density θ₀.val x ≠ 0)
    {ρ : ℝ} (hρpos : 0 < ρ) (hρU : ∀ u : E p, ‖u‖ ≤ ρ → θ₀.val + u ∈ U)
    (hpos : ∀ c, (μ.withDensity fun x => M.density θ₀.val x) (f ⁻¹' {c}) ≠ 0)
    (hsm : Measurable (M.score θ₀).toFun)
    {τ γ r κ : ℝ} (hτpos : 0 < τ) (hγτ : τ = (n : ℝ) * γ)
    {t : E p} (htρ : ‖t‖ ≤ ρ)
    {C₀ R : ℝ} (hC₀nn : 0 ≤ C₀) (hRnn : 0 ≤ R)
    (hC₀ : ∀ u : E p, ‖u‖ ≤ C₀ * ambientWindowProfile
      (μ.withDensity fun x => M.density θ₀.val x) (M.score θ₀).toFun u)
    (hwin : ambientWindowProfile (μ.withDensity fun x => M.density θ₀.val x)
      (M.score θ₀).toFun (τ • t) ≤ R)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ) :
    ∫ S, Real.exp (κ * (r * ambientNorm (μ.withDensity fun x => M.density θ₀.val x)
        (fun x => histogramInput f (fun c => ((μ.withDensity fun x => M.density θ₀.val x)
            (f ⁻¹' {c})).toReal) γ S x -
          ambientScoreDirection (M.score θ₀).toFun (τ • t) x)))
      ∂(iidLaw (μ.withDensity fun x => M.density (θ₀.val + t) x) n) ≤
      Real.exp (histogramProfileErrorBound
        (ambientHistogramBiasBound M θ₀ f ρ τ C₀ R)
        r γ (Fintype.card (Option (Fin d))) n κ) := by
  classical
  set P₀ : Measure X := μ.withDensity fun x => M.density θ₀.val x with hP₀
  set Pθ : Measure X := μ.withDensity fun x => M.density (θ₀.val + t) x with hPθ
  haveI : IsProbabilityMeasure P₀ := M.probability θ₀
  haveI : IsProbabilityMeasure Pθ := M.probability ⟨θ₀.val + t, hρU t htρ⟩
  have hs : Integrable (M.score θ₀).toFun P₀ := (M.score θ₀).memLp.integrable (by norm_num)
  have hpos' : ∀ c : Option (Fin d), 0 < (P₀ (f ⁻¹' {c})).toReal := by
    intro c
    have hle : P₀ (f ⁻¹' {c}) ≤ 1 := by
      rw [← measure_univ (μ := P₀)]
      exact measure_mono (subset_univ _)
    have htop : P₀ (f ⁻¹' {c}) < ⊤ := hle.trans_lt ENNReal.one_lt_top
    exact (ENNReal.toReal_pos_iff).mpr ⟨pos_iff_ne_zero.mpr (hpos c), htop⟩
  have hb : ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
      ambientScoreDirection (M.score θ₀).toFun (τ • t) x) ≤
      ambientHistogramBiasBound M θ₀ f ρ τ C₀ R := by
    rw [ambientHistogramBiasBound, hP₀, hPθ]
    exact C1DensityScoreModel.ambientHistogramBias_le_of_model M θ₀ f hf hp₀ hρpos hρU hpos hτpos hγτ
      rfl htρ hC₀nn hRnn hC₀ hwin
  exact histogramProfileErrorControl_mgf_of_bias_le f hf (p₀ := fun c => (P₀ (f ⁻¹' {c})).toReal)
    (fun c => rfl) hpos' hsm hs (τ • t) hγ hr hκ hb

/-! ## The slow-diagonal corollary

Along the manuscript's slow diagonal (`eq:ambient-slow-diagonal`) the three
summands of `x_{n,m,R}` vanish, so `x_{n,m,R} → 0`.  The profile error control
bound is `R_n² (e^{x_{n,m,R}} − 1)`, and since `e^{x} − 1 ≤ x e^{x}` for `x ≥ 0`
this quantity is squeezed between `0` and `R_n² x_{n,m,R} e^{x_{n,m,R}}`.  Hence
it suffices that the slow diagonal make `R_n² x_{n,m,R}` vanish — which is
exactly what the growth conditions on `R_n`, `m_n` and `γ_n` provide. -/

/-- For `x ≥ 0`, `e^x − 1 ≤ x e^x`: the increment of `exp` over `[0,x]` is at
most the length of the interval times the value at the right endpoint. -/
theorem exp_sub_one_le_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have hii : IntervalIntegrable (fun s : ℝ => Real.exp s) volume (0 : ℝ) x :=
    Real.continuous_exp.intervalIntegrable 0 x
  have hic : IntervalIntegrable (fun _ : ℝ => Real.exp x) volume (0 : ℝ) x :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hx hii hic
    (fun s hs => Real.exp_le_exp.mpr hs.2)
  have hev : (∫ s in (0 : ℝ)..x, Real.exp s) = Real.exp x - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => Real.hasDerivAt_exp s) hii,
      Real.exp_zero]
  rw [hev] at hmono
  simpa using hmono

/-- **The slow-diagonal squeezing step.**  If `x_N → 0` is eventually
nonnegative and `R_N² x_N → 0`, then `R_N² (e^{x_N} − 1) → 0`.  This is the
`R_n² (e^{x_{n,m,R}} − 1) → 0` requirement of the manuscript's slow diagonal;
all the growth hypotheses on the radius, the partition and the scale are needed
only through the vanishing of `R_N² x_N`. -/
theorem tendsto_sq_mul_exp_sub_one_of_tendsto_mul {R x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (hRx : Tendsto (fun N => R N ^ 2 * x N) atTop (𝓝 0))
    (hxnn : ∀ᶠ N in atTop, 0 ≤ x N) :
    Tendsto (fun N => R N ^ 2 * (Real.exp (x N) - 1)) atTop (𝓝 0) := by
  have hh : Tendsto (fun N => R N ^ 2 * x N * Real.exp (x N)) atTop (𝓝 0) := by
    have h1 := hRx.mul ((Real.continuous_exp.tendsto 0).comp hx)
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hxnn] with N hN
    exact mul_nonneg (sq_nonneg _) (by linarith [Real.one_le_exp hN])
  · filter_upwards [hxnn] with N hN
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp hN) (sq_nonneg (R N))

/-- The slow-diagonal hypotheses of the manuscript deliver `x_{n,m,R} → 0`: it
suffices that the calibrated bias term, the fluctuation mean term and the
sub-Gaussian variance term of `x_{n,m,R}` each vanish. -/
theorem tendsto_histogramProfileErrorBound_of_summands {b r γ : ℕ → ℝ}
    {dm n : ℕ → ℕ} {κ : ℝ}
    (hA : Tendsto (fun N => κ * r N * b N) atTop (𝓝 0))
    (hB : Tendsto (fun N => (κ * r N * γ N / 2) *
      Real.sqrt ((dm N : ℝ) * (n N : ℝ))) atTop (𝓝 0))
    (hC : Tendsto (fun N => κ ^ 2 * (n N : ℝ) * r N ^ 2 * γ N ^ 2 / 8) atTop (𝓝 0)) :
    Tendsto (fun N => histogramProfileErrorBound (b N) (r N) (γ N) (dm N) (n N) κ)
      atTop (𝓝 0) := by
  simpa [histogramProfileErrorBound] using (hA.add hB).add hC

/-- **The slow-diagonal corollary of the profile error control.**  Along an
index sequence with `x_{n,m,R} → 0`, `x_{n,m,R} ≥ 0` eventually and
`r_n² x_{n,m,R} → 0`, the profile error factor collapses:
`r_n² (e^{x_{n,m,R}} − 1) → 0`. -/
theorem tendsto_sq_mul_exp_histogramProfileErrorBound_sub_one {b r γ : ℕ → ℝ}
    {dm n : ℕ → ℕ} {κ : ℝ}
    (hx : Tendsto (fun N => histogramProfileErrorBound (b N) (r N) (γ N) (dm N) (n N) κ)
      atTop (𝓝 0))
    (hRx : Tendsto (fun N => r N ^ 2 *
      histogramProfileErrorBound (b N) (r N) (γ N) (dm N) (n N) κ) atTop (𝓝 0))
    (hxnn : ∀ᶠ N in atTop, 0 ≤ histogramProfileErrorBound (b N) (r N) (γ N) (dm N) (n N) κ) :
    Tendsto (fun N => r N ^ 2 *
      (Real.exp (histogramProfileErrorBound (b N) (r N) (γ N) (dm N) (n N) κ) - 1))
      atTop (𝓝 0) :=
  tendsto_sq_mul_exp_sub_one_of_tendsto_mul hx hRx hxnn

/-- First-moment control of the genuine histogram deviation. This is the
zero-share profile error bound, with only an integrable score. -/
theorem histogramProfileErrorControl_mean_of_bias_le
    (f : X → Option (Fin d)) (hf : Measurable f)
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {p₀ : Option (Fin d) → ℝ} (hp₀ : ∀ c, p₀ c = (P₀ (f ⁻¹' {c})).toReal)
    (hpos : ∀ c, 0 < p₀ c)
    {Pθ : Measure X} [IsProbabilityMeasure Pθ]
    {s : X → E p} (hs : Integrable s P₀) (h : E p)
    {b γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    (hb : ambientNorm P₀ (fun x => histogramMeanFunction P₀ Pθ f n γ x -
      ambientScoreDirection s h x) ≤ b) :
    ∫ S, r * ambientNorm P₀ (fun x => histogramInput f p₀ γ S x -
      ambientScoreDirection s h x) ∂iidLaw Pθ n ≤
      r * b + (r * γ / 2) * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ)) := by
  let pθ : Option (Fin d) → ℝ := fun c => (Pθ (f ⁻¹' {c})).toReal
  have hDint := integrable_histogramDeviation_transform f hf P₀ (ambientScoreDirection s h)
    p₀ γ (fun z => r * z) (iidLaw Pθ n)
  have hmajor : Integrable (histogramProfileDeviation f pθ γ b r n) (iidLaw Pθ n) :=
    ((integrable_const b).add (integrable_histogramFluctuation f hf pθ γ)).const_mul r
  have hle : ∀ S : Dataset X n,
      r * ambientNorm P₀ (fun x => histogramInput f p₀ γ S x - ambientScoreDirection s h x) ≤
        histogramProfileDeviation f pθ γ b r n S := by
    intro S
    exact mul_le_mul_of_nonneg_left
      ((ambientNorm_histogramInput_sub_scoreDirection_le (Pθ := Pθ) (pθ := pθ)
        f hf hp₀ hpos (fun c => rfl) hs h hγ S).trans (add_le_add hb le_rfl)) hr
  exact (integral_mono hDint hmajor hle).trans
    (integral_histogramProfileDeviation_le f hf pθ (fun c => rfl) hγ hr)

namespace CentralL1DensityModel
variable {μ : Measure X} {U : Set (E p)} (M : CentralL1DensityModel μ U)

/-- The genuine histogram-to-score deviation under the actual iid law obeys
the original exponential bound with only a central integrable score. -/
theorem histogramProfileErrorControl_mgf
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    {τ γ r κ : ℝ} (hτ : 0 < τ) (hscale : τ = (n : ℝ) * γ)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    {h t : E p} (hht : h = τ • t) (ht : M.center + t ∈ U)
    (ω : ℝ → ℝ) (hrem : ‖M.frechetRemainder t‖ ≤ ‖t‖ * ω ‖t‖)
    (hmono : Monotone ω) (hnn : ∀ u, 0 ≤ ω u)
    {C₀ R : ℝ} (hC₀nn : 0 ≤ C₀) (hR : 0 ≤ R)
    (hC₀ : ∀ u : E p, ‖u‖ ≤ C₀ * ambientWindowProfile M.centerLaw M.score u)
    (hwin : ambientWindowProfile M.centerLaw M.score h ≤ R) :
    ∫ S, Real.exp (κ * (r * ambientNorm M.centerLaw (fun x =>
        histogramInput f (fun c => (M.centerLaw (f ⁻¹' {c})).toReal) γ S x -
          ambientScoreDirection M.score h x))) ∂iidLaw (M.modelLaw ⟨M.center + t, ht⟩) n ≤
      Real.exp (histogramProfileErrorBound
        ((C₀ * R / 2) * (partitionScoreDeviation M.centerLaw M.score f + ω (C₀ * R / τ)))
        r γ (Fintype.card (Option (Fin d))) n κ) := by
  exact histogramProfileErrorControl_mgf_of_bias_le_integrable f hf (fun c => rfl)
    (fun c => ENNReal.toReal_pos (hp c) (measure_ne_top _ _))
    (M.score_integrable.integrable (by norm_num)) h hγ hr hκ
    (M.ambientHistogramBias_le_of_centralL1 f hf hp hτ hscale hht ht
      ω hrem hmono hnn hC₀nn hR hC₀ hwin)


/-- The actual zero-share profile defect obeys the source first-moment bound,
including density zero sets and non-pointwise-measurable integrable scores. -/
theorem histogramProfileErrorControl_zero
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    {τ γ r : ℝ} (hτ : 0 < τ) (hscale : τ = (n : ℝ) * γ)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    {h t : E p} (hht : h = τ • t) (ht : M.center + t ∈ U)
    (ω : ℝ → ℝ) (hrem : ‖M.frechetRemainder t‖ ≤ ‖t‖ * ω ‖t‖)
    (hmono : Monotone ω) (hnn : ∀ u, 0 ≤ ω u)
    {C₀ R : ℝ} (hC₀nn : 0 ≤ C₀) (hR : 0 ≤ R)
    (hC₀ : ∀ u : E p, ‖u‖ ≤ C₀ * ambientWindowProfile M.centerLaw M.score u)
    (hwin : ambientWindowProfile M.centerLaw M.score h ≤ R) :
    ∫ S, dpProfileDelta 0 (r * ambientNorm M.centerLaw (fun x =>
        histogramInput f (fun c => (M.centerLaw (f ⁻¹' {c})).toReal) γ S x -
          ambientScoreDirection M.score h x)) ∂iidLaw (M.modelLaw ⟨M.center + t, ht⟩) n ≤
      r * ((C₀ * R / 2) *
        (partitionScoreDeviation M.centerLaw M.score f + ω (C₀ * R / τ))) +
        (r * γ / 2) * Real.sqrt ((Fintype.card (Option (Fin d)) : ℝ) * (n : ℝ)) := by
  apply integral_dpProfileDelta_zero_le_of_integral_le
  · exact Eventually.of_forall fun S => mul_nonneg hr
      (div_nonneg (integral_nonneg fun x => abs_nonneg _) (by norm_num))
  · exact histogramProfileErrorControl_mean_of_bias_le f hf (fun c => rfl)
      (fun c => ENNReal.toReal_pos (hp c) (measure_ne_top _ _))
      (M.score_integrable.integrable (by norm_num)) h hγ hr
      (M.ambientHistogramBias_le_of_centralL1 f hf hp hτ hscale hht ht
        ω hrem hmono hnn hC₀nn hR hC₀ hwin)

/-- The actual central-L¹ histogram supplies both extended-integral error bounds
from one exponential envelope, uniformly over the entire κ range. -/
theorem histogramProfileErrorControl_lintegrals
    (f : X → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    {τ γ r κ : ℝ} (hτ : 0 < τ) (hscale : τ = (n : ℝ) * γ)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {h t : E p} (hht : h = τ • t) (ht : M.center + t ∈ U)
    (ω : ℝ → ℝ) (hrem : ‖M.frechetRemainder t‖ ≤ ‖t‖ * ω ‖t‖)
    (hmono : Monotone ω) (hnn : ∀ u, 0 ≤ ω u)
    {C₀ R : ℝ} (hC₀nn : 0 ≤ C₀) (hR : 0 ≤ R)
    (hC₀ : ∀ u : E p, ‖u‖ ≤ C₀ * ambientWindowProfile M.centerLaw M.score u)
    (hwin : ambientWindowProfile M.centerLaw M.score h ≤ R) :
    let x := histogramProfileErrorBound
      ((C₀ * R / 2) * (partitionScoreDeviation M.centerLaw M.score f + ω (C₀ * R / τ)))
      r γ (Fintype.card (Option (Fin d))) n 1
    let D := fun S : Dataset X n => r * ambientNorm M.centerLaw (fun y =>
      histogramInput f (fun c => (M.centerLaw (f ⁻¹' {c})).toReal) γ S y -
        ambientScoreDirection M.score h y)
    (∫⁻ S, profileFactor κ (D S) ∂iidLaw (M.modelLaw ⟨M.center + t, ht⟩) n ≤
      ENNReal.ofReal (Real.exp x)) ∧
    (∫⁻ S, profileDefect κ (D S) ∂iidLaw (M.modelLaw ⟨M.center + t, ht⟩) n ≤
      ENNReal.ofReal (Real.exp x - 1)) := by
  intro x D
  apply lintegral_profile_bounds_of_integral_exp_le hκ hκ1
  · exact Eventually.of_forall fun S => mul_nonneg hr
      (div_nonneg (integral_nonneg fun y => abs_nonneg _) (by norm_num))
  · exact integrable_histogramDeviation_transform f hf M.centerLaw
      (ambientScoreDirection M.score h) (fun c => (M.centerLaw (f ⁻¹' {c})).toReal)
      γ (fun z => Real.exp (r * z)) (iidLaw (M.modelLaw ⟨M.center + t, ht⟩) n)
  · simpa only [one_mul] using M.histogramProfileErrorControl_mgf f hf hp hτ hscale
      hγ hr (show (0 : ℝ) ≤ 1 by norm_num) hht ht ω hrem hmono hnn hC₀nn hR hC₀ hwin


end CentralL1DensityModel
end FormalDP
