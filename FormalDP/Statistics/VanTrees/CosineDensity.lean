import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.L2Space

/-!
# One-dimensional cosine-squared prior

The density is extended by zero at and beyond both endpoints. The
density and its derivative vanish at the endpoints. The logarithmic
derivative can be unbounded, but has exact finite second moment.
-/

noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace CosinePrior

def frequency (a : ℝ) : ℝ := π / (2 * a)

def scalar (a : ℝ) : ℝ → ℝ :=
  (Ioo (-a) a).indicator (fun x => a⁻¹ * cos (frequency a * x) ^ 2)

def slope (a : ℝ) : ℝ → ℝ :=
  (Ioo (-a) a).indicator
    (fun x => -(π / a) * a⁻¹ * cos (frequency a * x) * sin (frequency a * x))

def score (a x : ℝ) : ℝ := -(π / a) * (sin (frequency a * x) / cos (frequency a * x))

def information (a : ℝ) : ℝ := π ^ 2 / a ^ 2

def law (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (scalar a x))

theorem measurable_score (a : ℝ) : Measurable (score a) := by
  unfold score
  fun_prop

variable {a : ℝ} (ha : 0 < a)
include ha

theorem information_pos : 0 < information a := by unfold information; positivity

theorem frequency_pos : 0 < frequency a := by unfold frequency; positivity

theorem frequency_mul : frequency a * a = π / 2 := by
  unfold frequency
  field_simp

theorem nonneg (x : ℝ) : 0 ≤ scalar a x := by
  unfold scalar
  apply Set.indicator_nonneg
  intro y _
  positivity

theorem cos_pos {x : ℝ} (hx : x ∈ Ioo (-a) a) : 0 < cos (frequency a * x) := by
  have h := frequency_pos ha
  apply Real.cos_pos_of_mem_Ioo
  rw [← frequency_mul ha, ← mul_neg]
  exact ⟨mul_lt_mul_of_pos_left hx.1 h,mul_lt_mul_of_pos_left hx.2 h⟩

theorem scalar_pos_iff (x : ℝ) : 0 < scalar a x ↔ x ∈ Ioo (-a) a := by
  by_cases hx : x ∈ Ioo (-a) a
  · rw [scalar, indicator_of_mem hx]
    exact iff_of_true (mul_pos (inv_pos.mpr ha) (sq_pos_of_pos (cos_pos ha hx))) hx
  · simp [scalar, hx]

private theorem vanish {x : ℝ} (hx : x ∈ frontier (Ioo (-a) a)) :
    cos (frequency a * x) = 0 := by
  rw [frontier_Ioo (by linarith : -a < a)] at hx
  rcases hx with rfl | hx
  · rw [mul_neg, frequency_mul ha, Real.cos_neg, Real.cos_pi_div_two]
  · rw [mem_singleton_iff] at hx
    rw [hx, frequency_mul ha, Real.cos_pi_div_two]

omit ha in
private theorem smooth_deriv (x : ℝ) :
    HasDerivAt (fun y => a⁻¹ * cos (frequency a * y) ^ 2)
      (-(π / a) * a⁻¹ * cos (frequency a * x) * sin (frequency a * x)) x := by
  convert! (((((hasDerivAt_id' x).const_mul (frequency a)).cos).pow 2).const_mul a⁻¹) using 1
  unfold frequency
  ring

theorem scalar_deriv (x : ℝ) : HasDerivAt (scalar a) (slope a x) x := by
  by_cases hx : x ∈ Ioo (-a) a
  · rw [slope, indicator_of_mem hx]
    refine (smooth_deriv (a := a) x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  rw [slope, indicator_of_notMem hx]
  by_cases hc : x ∈ closure (Ioo (-a) a)
  · have hf : x ∈ frontier (Ioo (-a) a) := ⟨hc,fun h => hx (interior_subset h)⟩
    have h := smooth_deriv (a := a) x
    rw [vanish ha hf, mul_zero, zero_mul] at h
    rw [← hasDerivWithinAt_univ, ← union_compl_self (Ioo (-a) a)]
    refine HasDerivWithinAt.union
      (h.hasDerivWithinAt.congr (fun _ hy => indicator_of_mem hy _) ?_)
      ((hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hy => indicator_of_notMem hy _) (indicator_of_notMem hx _))
    simp [scalar, hx, vanish ha hf]
  · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    exact indicator_of_notMem (fun h => hy (subset_closure h)) _

theorem scalar_c1 : ContDiff ℝ 1 (scalar a) := by
  rw [contDiff_one_iff_deriv, show deriv (scalar a) = slope a from
    funext fun x => (scalar_deriv ha x).deriv]
  refine ⟨fun x => (scalar_deriv ha x).differentiableAt, ?_⟩
  exact Continuous.indicator (fun x hx => by simp [vanish ha hx]) (by fun_prop)

theorem scalar_hasDerivAt (x : ℝ) : HasDerivAt (scalar a) (scalar a x * score a x) x := by
  convert! scalar_deriv ha x using 1
  by_cases hx : x ∈ Ioo (-a) a
  · rw [scalar, slope, indicator_of_mem hx, indicator_of_mem hx, score]
    field_simp [(cos_pos ha hx).ne']
  · simp [scalar, slope, hx]

private theorem integral_scalar_form (f : ℝ → ℝ)
    (h : (∫ x in -(π/2)..π/2, f x) = π/2) :
    (∫ x, (Ioo (-a) a).indicator (fun y => a⁻¹ * f (frequency a * y)) x) = 1 := by
  rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left f (frequency_pos ha).ne', mul_neg,
    frequency_mul ha, h, smul_eq_mul, frequency]
  field_simp

theorem scalar_integral : (∫ x, scalar a x) = 1 := by
  apply integral_scalar_form ha (fun y => cos y ^ 2)
  rw [integral_cos_sq, Real.cos_neg, Real.cos_pi_div_two]
  ring

theorem law_probability : IsProbabilityMeasure (law a) := by
  have hi : Integrable (scalar a) volume := by
    by_contra h
    have e := scalar_integral ha
    rw [integral_undef h] at e
    exact zero_ne_one e
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (nonneg ha)),
    scalar_integral ha, ENNReal.ofReal_one]

theorem integral_law (f : ℝ → ℝ) :
    (∫ x, f x ∂law a) = ∫ x, scalar a x * f x := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (scalar_c1 ha).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (nonneg ha _)]

theorem score_centered : (∫ x, score a x ∂law a) = 0 := by
  rw [integral_law ha]
  let f := fun x => scalar a x * score a x
  have he : (fun x => f (-x)) = fun x => -f x := by
    funext x
    have h : -x ∈ Ioo (-a) a ↔ x ∈ Ioo (-a) a := by
      simp only [mem_Ioo]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1,hx.2]
    simp only [f, scalar, indicator, h, score, mul_neg, Real.cos_neg, Real.sin_neg, neg_div,
      neg_mul, neg_neg]
  have h := integral_neg_eq_self f volume
  rw [he, integral_neg] at h
  change (∫ x, f x) = 0
  linarith

theorem score_second : (∫ x, score a x ^ 2 ∂law a) = information a := by
  have hs : (∫ x in -(π/2)..π/2, sin x ^ 2) = π/2 := by
    rw [integral_sin_sq, Real.cos_neg, Real.cos_pi_div_two]
    ring
  rw [integral_law ha]
  calc
    _ = ∫ x, information a *
        (Ioo (-a) a).indicator (fun y => a⁻¹ * sin (frequency a * y) ^ 2) x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Ioo (-a) a
      · rw [scalar, indicator_of_mem hx, indicator_of_mem hx, score, information]
        field_simp [(cos_pos ha hx).ne']
      · simp [scalar,hx]
    _ = _ := by
      rw [integral_const_mul, integral_scalar_form ha (fun y => sin y ^ 2) hs, mul_one]

theorem score_memLp : MemLp (score a) 2 (law a) := by
  rw [memLp_two_iff_integrable_sq (measurable_score a).aestronglyMeasurable]
  by_contra h
  have he := score_second ha
  rw [integral_undef h] at he
  exact (information_pos ha).ne he


end CosinePrior
end FormalDP
end
