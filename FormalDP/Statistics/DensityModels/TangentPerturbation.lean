import FormalDP.Statistics.DensityModels.TotalVariation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Bounded centered density perturbations

Actual affine tangent probability laws used by the DP ambient-profile
construction. Each direction has its own bound and finite-prefix fallback.
This module does not assume that the perturbations belong to a parametric model.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP

private lemma one_add_div_nonneg_of_abs_le {B a x : ℝ}
    (hB : 0 ≤ B) (hx : |x| ≤ B) (hBa : B ≤ a) : 0 ≤ 1 + x / a := by
  have ha : 0 ≤ a := hB.trans hBa
  by_cases ha0 : a = 0
  · have hB0 : B = 0 := le_antisymm (ha0 ▸ hBa) hB
    have hx0 : x = 0 := by
      apply abs_eq_zero.mp
      exact le_antisymm (hB0 ▸ hx) (abs_nonneg x)
    simp [ha0, hx0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hxlower : -B ≤ x := (abs_le.mp hx).1
    have hdiv : -B / a ≤ x / a :=
      div_le_div_of_nonneg_right hxlower ha_pos.le
    have hminus : -1 ≤ -B / a := by
      apply (le_div_iff₀ ha_pos).2
      linarith
    linarith

variable {X : Type*} [MeasurableSpace X]

/-- A bounded affine tangent density.  The `max` is only a totalization:
on the eventual validity region `B ≤ τ n` it is equal to the displayed
nonnegative affine density, while invalid finite prefixes use density one. -/
def tangentDensity (B : ℝ) (g : X → ℝ) (τ : ℕ → ℝ) (n : ℕ) : X → ℝ≥0 :=
  if B ≤ τ n then
    fun x => (⟨max 0 (1 + g x / τ n), le_max_left _ _⟩ : ℝ≥0)
  else fun _ => 1

/-- The actual dominated law associated with `tangentDensity`. -/
def tangentLaw (P₀ : Measure X) (B : ℝ) (g : X → ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    Measure X :=
  P₀.withDensity (fun x => (tangentDensity B g τ n x : ℝ≥0∞))

theorem tangentDensity_coe_of_valid {B : ℝ} {g : X → ℝ} {τ : ℕ → ℝ} {n : ℕ}
  (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B) (hτ : B ≤ τ n) (x : X) :
    (tangentDensity B g τ n x : ℝ) = 1 + g x / τ n := by
  have hd : tangentDensity B g τ n =
      fun y => (⟨max 0 (1 + g y / τ n), le_max_left _ _⟩ : ℝ≥0) := by
    simp [tangentDensity, hτ]
    rfl
  exact (congrArg (fun y : ℝ≥0 => (y : ℝ)) (congrFun hd x)).trans
    (max_eq_right (one_add_div_nonneg_of_abs_le hB (hbound x) hτ))

theorem tangentDensity_aemeasurable {P₀ : Measure X} {B : ℝ} {g : X → ℝ}
    {τ : ℕ → ℝ} {n : ℕ} (hg : Measurable g) :
    AEMeasurable (tangentDensity B g τ n) P₀ := by
  by_cases hτ : B ≤ τ n
  · simp only [tangentDensity, hτ]
    apply (measurable_coe_nnreal_real_iff.mp ?_).aemeasurable
    exact measurable_const.max (measurable_const.fun_add (hg.fun_div measurable_const))
  · simp only [tangentDensity, hτ]
    exact (measurable_const : Measurable (fun _ : X => (1 : ℝ≥0))).aemeasurable

theorem tangentLaw_isProbability {P₀ : Measure X} {B : ℝ} {g : X → ℝ}
    {τ : ℕ → ℝ} (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    (hg : Measurable g) (hgi : Integrable g P₀)
    (hmean : ∫ x, g x ∂P₀ = 0) [IsProbabilityMeasure P₀] (n : ℕ) :
    IsProbabilityMeasure (tangentLaw P₀ B g τ n) := by
  rw [isProbabilityMeasure_iff]
  by_cases hτ : B ≤ τ n
  · have hnonneg : ∀ x, 0 ≤ 1 + g x / τ n := fun x =>
      one_add_div_nonneg_of_abs_le hB (hbound x) hτ
    have hgi' : Integrable (fun x => g x / τ n) P₀ := hgi.div_const _
    have hconst : Integrable (fun _ : X => (1 : ℝ)) P₀ := integrable_const _
    have hi : Integrable (fun x => 1 + g x / τ n) P₀ := hconst.add hgi'
    have hmass : (∫ x, 1 + g x / τ n ∂P₀) = 1 := by
      rw [integral_add hconst hgi', integral_const, integral_div]
      simp [hmean]
    rw [tangentLaw, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hlin := ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall hnonneg)
    calc
      ∫⁻ (x : X), (tangentDensity B g τ n x : ℝ≥0∞) ∂P₀ =
          ∫⁻ (x : X), ENNReal.ofReal (tangentDensity B g τ n x : ℝ) ∂P₀ := by
            apply lintegral_congr
            intro x
            exact (ENNReal.ofReal_coe_nnreal).symm
      _ = ∫⁻ (x : X), ENNReal.ofReal (1 + g x / τ n) ∂P₀ := by
            apply lintegral_congr
            intro x
            rw [tangentDensity_coe_of_valid hB hbound hτ]
      _ = ENNReal.ofReal (∫ x, 1 + g x / τ n ∂P₀) := hlin.symm
      _ = 1 := by rw [hmass]; simp
  · simp [tangentLaw, tangentDensity, hτ]

/-! The probability-valued version is useful when this family is passed to
compactness and iid constructions.  The proof arguments are explicit so that
the definition does not hide any model regularity assumption. -/

def tangentProbabilityLaw (P₀ : Measure X) (B : ℝ) (g : X → ℝ)
    (τ : ℕ → ℝ) (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B)
    (hg : Measurable g) (hgi : Integrable g P₀)
    (hmean : ∫ x, g x ∂P₀ = 0) [IsProbabilityMeasure P₀] (n : ℕ) :
    ProbabilityMeasure X :=
  ⟨tangentLaw P₀ B g τ n,
    tangentLaw_isProbability hB hbound hg hgi hmean n⟩

@[simp] theorem tangentProbabilityLaw_coe (P₀ : Measure X) (B : ℝ)
    (g : X → ℝ) (τ : ℕ → ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x, |g x| ≤ B) (hg : Measurable g) (hgi : Integrable g P₀)
    (hmean : ∫ x, g x ∂P₀ = 0) [IsProbabilityMeasure P₀] (n : ℕ) :
    (tangentProbabilityLaw P₀ B g τ hB hbound hg hgi hmean n : Measure X) =
      tangentLaw P₀ B g τ n := rfl

theorem tangentLaw_eq_base_of_invalid {P₀ : Measure X} {B : ℝ}
    {g : X → ℝ} {τ : ℕ → ℝ} {n : ℕ} (hτ : ¬ B ≤ τ n) :
    tangentLaw P₀ B g τ n = P₀ := by
  simp [tangentLaw, tangentDensity, hτ]

theorem tangentProbabilityLaw_eq_base_of_invalid
    (P₀ : Measure X) (B : ℝ) (g : X → ℝ) (τ : ℕ → ℝ)
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B) (hg : Measurable g)
    (hgi : Integrable g P₀) (hmean : ∫ x, g x ∂P₀ = 0)
    [IsProbabilityMeasure P₀] {n : ℕ} (hτ : ¬ B ≤ τ n) :
    tangentProbabilityLaw P₀ B g τ hB hbound hg hgi hmean n =
      ⟨P₀, inferInstance⟩ := by
  apply Subtype.ext
  exact tangentLaw_eq_base_of_invalid hτ

/-! On the valid part of the sequence the model has the advertised affine
density exactly.  This is a finite-`n` identity, rather than an asymptotic
surrogate or a supplied TV assumption. -/

theorem tangentPair_tv_scaled_eq {P₀ : Measure X} {B B' : ℝ} {g g' : X → ℝ}
    {τ : ℕ → ℝ} {n : ℕ} (hB : 0 ≤ B)
    (hB' : 0 ≤ B') (hbound : ∀ x, |g x| ≤ B)
    (hbound' : ∀ x, |g' x| ≤ B')
    (hg : Measurable g) (hg' : Measurable g')
    (hgi : Integrable g P₀) (hgi' : Integrable g' P₀)
    (hmean : ∫ x, g x ∂P₀ = 0) (hmean' : ∫ x, g' x ∂P₀ = 0)
    [IsProbabilityMeasure P₀] (hτ : max B B' < τ n) :
    τ n * (probabilityTV
      (tangentProbabilityLaw P₀ B g τ hB hbound hg hgi hmean n : Measure X)
      (tangentProbabilityLaw P₀ B' g' τ hB' hbound' hg' hgi' hmean' n : Measure X)).toReal =
      (∫ x, ‖g x - g' x‖ ∂P₀) / 2 := by
  letI : IsProbabilityMeasure (tangentLaw P₀ B g τ n) :=
    tangentLaw_isProbability hB hbound hg hgi hmean n
  letI : IsProbabilityMeasure (tangentLaw P₀ B' g' τ n) :=
    tangentLaw_isProbability hB' hbound' hg' hgi' hmean' n
  letI : IsProbabilityMeasure
      (P₀.withDensity fun x => (tangentDensity B g τ n x : ℝ≥0∞)) :=
    tangentLaw_isProbability hB hbound hg hgi hmean n
  letI : IsProbabilityMeasure
      (P₀.withDensity fun x => (tangentDensity B' g' τ n x : ℝ≥0∞)) :=
    tangentLaw_isProbability hB' hbound' hg' hgi' hmean' n
  have hτg : B ≤ τ n := (le_max_left B B').trans hτ.le
  have hτg' : B' ≤ τ n := (le_max_right B B').trans hτ.le
  have htpos : 0 < τ n := hB.trans_lt ((le_max_left B B').trans_lt hτ)
  have htv :
      (probabilityTV
        (tangentProbabilityLaw P₀ B g τ hB hbound hg hgi hmean n : Measure X)
        (tangentProbabilityLaw P₀ B' g' τ hB' hbound' hg' hgi' hmean' n : Measure X)).toReal =
        densityHalfL1 (fun x => (tangentDensity B g τ n x : ℝ))
          (fun x => (tangentDensity B' g' τ n x : ℝ)) P₀ := by
    change (probabilityTV
      (P₀.withDensity fun x => (tangentDensity B g τ n x : ℝ≥0∞))
      (P₀.withDensity fun x => (tangentDensity B' g' τ n x : ℝ≥0∞))).toReal = _
    exact probabilityTV_withDensity_toReal
      (μ := P₀) (tangentDensity B g τ n) (tangentDensity B' g' τ n)
      (tangentDensity_aemeasurable hg)
      (tangentDensity_aemeasurable hg')
  have hpoint : ∀ x : X,
      ‖(tangentDensity B g τ n x : ℝ) -
          (tangentDensity B' g' τ n x : ℝ)‖ =
        (1 / τ n) * ‖g x - g' x‖ := by
    intro x
    rw [tangentDensity_coe_of_valid hB hbound hτg,
      tangentDensity_coe_of_valid hB' hbound' hτg']
    have hdiff :
        (1 + g x / τ n) - (1 + g' x / τ n) =
          (g x - g' x) / τ n := by ring
    rw [hdiff]
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos htpos]
    ring
  rw [htv, densityHalfL1]
  simp_rw [hpoint]
  rw [integral_const_mul]
  field_simp [htpos.ne']

/-! Invalid finite prefixes are automatically harmless: once `τ` diverges,
the common affine formula is valid for every pair from some index onward. -/

theorem tangentPair_tv_scaled_tendsto {P₀ : Measure X} {B B' : ℝ}
    {g g' : X → ℝ} {τ : ℕ → ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hbound : ∀ x, |g x| ≤ B) (hbound' : ∀ x, |g' x| ≤ B')
    (hg : Measurable g) (hg' : Measurable g')
    (hgi : Integrable g P₀) (hgi' : Integrable g' P₀)
    (hmean : ∫ x, g x ∂P₀ = 0) (hmean' : ∫ x, g' x ∂P₀ = 0)
    [IsProbabilityMeasure P₀] (hτ : Tendsto τ atTop atTop) :
    Tendsto
      (fun n => τ n * (probabilityTV
        (tangentProbabilityLaw P₀ B g τ hB hbound hg hgi hmean n : Measure X)
        (tangentProbabilityLaw P₀ B' g' τ hB' hbound' hg' hgi' hmean' n : Measure X)).toReal)
      atTop (𝓝 ((∫ x, ‖g x - g' x‖ ∂P₀) / 2)) := by
  have hev : ∀ᶠ n in atTop, max B B' < τ n :=
    hτ.eventually (eventually_gt_atTop (max B B'))
  apply (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => (∫ x, ‖g x - g' x‖ ∂P₀) / 2)
      atTop (𝓝 ((∫ x, ‖g x - g' x‖ ∂P₀) / 2))).congr'
  filter_upwards [hev] with n hn
  exact (tangentPair_tv_scaled_eq hB hB' hbound hbound' hg hg' hgi hgi'
    hmean hmean' hn).symm

end FormalDP

namespace FormalDP

variable {X : Type*} [MeasurableSpace X]

/-- The tangent density is measurable whenever its direction is measurable;
this is a pointwise fact, so no measurability of the base density is needed. -/
theorem tangentDensity_measurable {B : ℝ} {g : X → ℝ} {τ : ℕ → ℝ} {n : ℕ}
    (hg : Measurable g) : Measurable (tangentDensity B g τ n) := by
  by_cases hτ : B ≤ τ n
  · simp only [tangentDensity, hτ]
    apply measurable_coe_nnreal_real_iff.mp
    exact measurable_const.max (measurable_const.fun_add (hg.fun_div measurable_const))
  · simp only [tangentDensity, hτ]
    exact measurable_const

/-- Composition of two dominated densities, in the a.e.-measurable form used
by central L¹ models. -/
theorem withDensity_withDensity_eq_mul_nnreal
    {μ : Measure X} {ρ : X → ℝ≥0} {f : X → ℝ≥0}
    (hρ : AEMeasurable ρ μ) (hf : AEMeasurable f μ) :
    (μ.withDensity (fun x => (ρ x : ℝ≥0∞))).withDensity
        (fun x => (f x : ℝ≥0∞)) =
      μ.withDensity (fun x => (ρ x : ℝ≥0∞) * (f x : ℝ≥0∞)) := by
  ext A hA
  calc
    ((μ.withDensity (fun x => (ρ x : ℝ≥0∞))).withDensity
        (fun x => (f x : ℝ≥0∞))) A =
        ∫⁻ x in A, (f x : ℝ≥0∞) ∂μ.withDensity
          (fun x => (ρ x : ℝ≥0∞)) := withDensity_apply _ hA
    _ = ∫⁻ x in A, ((ρ x : ℝ≥0∞) * (f x : ℝ≥0∞)) ∂μ := by
      simpa only [Pi.mul_apply] using
        (setLIntegral_withDensity_eq_lintegral_mul₀
          hρ.coe_nnreal_ennreal hf.coe_nnreal_ennreal (s := A) hA)
    _ = (μ.withDensity (fun x => (ρ x : ℝ≥0∞) *
        (f x : ℝ≥0∞))) A := (withDensity_apply _ hA).symm

/-- The actual tangent law, when its base law has density ρ with respect to μ,
has density ρ·tangentDensity with respect to the same μ. -/
theorem tangentLaw_eq_withDensity_mul_nnreal
    {μ : Measure X} {ρ : X → ℝ≥0} {B : ℝ} {g : X → ℝ}
    {τ : ℕ → ℝ} {n : ℕ} (hρ : AEMeasurable ρ μ) (hg : Measurable g) :
    tangentLaw (μ.withDensity (fun x => (ρ x : ℝ≥0∞))) B g τ n =
      μ.withDensity (fun x => (ρ x : ℝ≥0∞) *
        (tangentDensity B g τ n x : ℝ≥0∞)) := by
  unfold tangentLaw
  exact withDensity_withDensity_eq_mul_nnreal hρ
    (tangentDensity_measurable hg).aemeasurable

/-- On a valid index, the preceding product density is the literal affine
formula `(1 + g/τ)ρ`, expressed in `ENNReal`. -/
theorem tangentLaw_eq_withDensity_affine
    {μ : Measure X} {ρ : X → ℝ≥0} {B : ℝ} {g : X → ℝ}
    {τ : ℕ → ℝ} {n : ℕ} (hρ : AEMeasurable ρ μ)
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B) (hg : Measurable g)
    (hτ : B ≤ τ n) :
    tangentLaw (μ.withDensity (fun x => (ρ x : ℝ≥0∞))) B g τ n =
      μ.withDensity (fun x => (ρ x : ℝ≥0∞) *
        ENNReal.ofReal (1 + g x / τ n)) := by
  rw [tangentLaw_eq_withDensity_mul_nnreal hρ hg]
  apply congrArg (fun f : X → ℝ≥0∞ => μ.withDensity f)
  funext x
  have htd : (tangentDensity B g τ n x : ℝ≥0∞) =
      ENNReal.ofReal (1 + g x / τ n) := by
    rw [ENNReal.coe_nnreal_eq,
      tangentDensity_coe_of_valid hB hbound hτ]
  rw [htd]

/-- Multiplying a P₀-integrable tangent by its base density gives an
integrable L¹ representative under the dominating measure μ. -/
theorem tangentWeighted_integrable
    {μ : Measure X} {ρ : X → ℝ≥0} {g : X → ℝ}
    (hρ : AEMeasurable ρ μ)
    (hg : Integrable g (μ.withDensity (fun x => (ρ x : ℝ≥0∞)))) :
    Integrable (fun x => (ρ x : ℝ) * g x) μ := by
  have h := (integrable_withDensity_iff_integrable_coe_smul₀ hρ).mp hg
  simpa only [NNReal.smul_def, smul_eq_mul] using h

/-- The weighted tangent represented in the ambient L¹(μ) space. -/
def tangentWeightedL1
    {μ : Measure X} {ρ : X → ℝ≥0} {g : X → ℝ}
    (hρ : AEMeasurable ρ μ)
    (hg : Integrable g (μ.withDensity (fun x => (ρ x : ℝ≥0∞)))) :
    Lp ℝ 1 μ :=
  (tangentWeighted_integrable hρ hg).toL1
    (fun x => (ρ x : ℝ) * g x)

@[simp] theorem tangentWeightedL1_coeFn
    {μ : Measure X} {ρ : X → ℝ≥0} {g : X → ℝ}
    (hρ : AEMeasurable ρ μ)
    (hg : Integrable g (μ.withDensity (fun x => (ρ x : ℝ≥0∞)))) :
    (tangentWeightedL1 hρ hg : X → ℝ) =ᵐ[μ]
      (fun x => (ρ x : ℝ) * g x) := by
  exact (tangentWeighted_integrable hρ hg).coeFn_toL1

end FormalDP
