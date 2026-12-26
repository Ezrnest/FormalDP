import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact

/-! Finite likelihood comparison for maximum-likelihood estimators. -/

noncomputable section
open Set Classical MeasureTheory Filter

namespace FormalDP

/-- A compact parameter set and continuous likelihood give a maximizer for
each output. Finite output samples require no measurable selection theorem. -/
theorem exists_finiteMLE {Y : Type*} {I : Set ℝ} (hI : IsCompact I) (hne : I.Nonempty)
    (p : ℝ → Y → ℝ) (hc : ∀ y, ContinuousOn (fun u => p u y) I) :
    ∃ f : Y → ℝ, (∀ y, f y ∈ I) ∧ ∀ y u, u ∈ I → p u y ≤ p (f y) y := by
  choose f hf hmax using fun y => hI.exists_isMaxOn hne (hc y)
  exact ⟨f, hf, fun y u hu => (isMaxOn_iff.mp (hmax y)) u hu⟩

/-- If the comparison point lies between the true parameter and a maximum
likelihood estimate, concavity bounds the probability of that event by the
finite affinity with the comparison parameter. -/
theorem finiteMLE_between_tail_le_affinity {Y : Type*} [Fintype Y] {I : Set ℝ}
    (p : ℝ → Y → ℝ) (hp : ∀ u ∈ I, ∀ y, 0 < p u y)
    (hc : ∀ y, ConcaveOn ℝ I (fun u => Real.log (p u y)))
    (f : Y → ℝ) (hf : ∀ y, f y ∈ I) (hm : ∀ y u, u ∈ I → p u y ≤ p (f y) y)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    (∑ y, p u y * (if v ∈ uIcc u (f y) then 1 else 0)) ≤ ∑ y, Real.sqrt (p u y * p v y) := by
  apply Finset.sum_le_sum
  intro y _
  split_ifs with hy
  · have hseg : v ∈ segment ℝ u (f y) := by rwa [segment_eq_uIcc]
    have hlog := (hc y).min_le_of_mem_segment hu (hf y) hseg
    rw [min_eq_left (Real.log_le_log (hp u hu y) (hm y u hu))] at hlog
    have hlik := (Real.log_le_log_iff (hp u hu y) (hp v hv y)).mp hlog
    have hs : p u y * p u y ≤ p u y * p v y := mul_le_mul_of_nonneg_left hlik (hp u hu y).le
    calc
      _ = Real.sqrt (p u y * p u y) := by rw [mul_one, ← pow_two, Real.sqrt_sq (hp u hu y).le]
      _ ≤ _ := Real.sqrt_le_sqrt hs
  · simpa only [mul_zero] using Real.sqrt_nonneg (p u y * p v y)

/-- Uniform affinity separation yields a two-sided error tail on the whole
closed interval. Comparison points outside the interval give empty events. -/
theorem finiteMLE_abs_tail_le {Y : Type*} [Fintype Y] {a b : ℝ}
    (p : ℝ → Y → ℝ) (hp : ∀ u ∈ Icc a b, ∀ y, 0 < p u y)
    (hc : ∀ y, ConcaveOn ℝ (Icc a b) (fun u => Real.log (p u y)))
    (f : Y → ℝ) (hf : ∀ y, f y ∈ Icc a b)
    (hm : ∀ y u, u ∈ Icc a b → p u y ≤ p (f y) y)
    (g : ℝ → ℝ) (hg : ∀ t > 0, 0 ≤ g t)
    (haff : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      (∑ y, Real.sqrt (p u y * p v y)) ≤ g (|v-u|))
    {u : ℝ} (hu : u ∈ Icc a b) {t : ℝ} (ht : 0 < t) :
    (∑ y, p u y * (if t ≤ |f y-u| then 1 else 0)) ≤ 2 * g t := by
  have hz (v : ℝ) (hv : v ∉ Icc a b) : ∀ y, v ∉ uIcc u (f y) := by
    intro y hy
    apply hv
    exact (convex_Icc a b).segment_subset hu (hf y) (by rwa [segment_eq_uIcc])
  have bound (v : ℝ) (hv : |v-u| = t) :
      (∑ y, p u y * (if v ∈ uIcc u (f y) then 1 else 0)) ≤ g t := by
    by_cases hv' : v ∈ Icc a b
    · exact (finiteMLE_between_tail_le_affinity p hp hc f hf hm hu hv').trans (hv ▸ haff u hu v hv')
    · simp only [ite_eq_right (hz v hv' _), mul_zero, Finset.sum_const_zero]
      exact hg t ht
  have hright : |u+t-u| = t := by rw [show u+t-u = t by ring, abs_of_pos ht]
  have hleft : |u-t-u| = t := by rw [show u-t-u = -t by ring, abs_neg, abs_of_pos ht]
  calc
    _ ≤ (∑ y, p u y * (if u+t ∈ uIcc u (f y) then 1 else 0)) +
        ∑ y, p u y * (if u-t ∈ uIcc u (f y) then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : t ≤ |f y-u|
      · rw [ite_eq_left hy, mul_one]
        rcases (le_abs.mp hy) with h | h
        · have hr : u+t ≤ f y := by linarith only [h]
          have hr' : u ≤ u+t := by linarith only [ht]
          rw [uIcc_of_le (hr'.trans hr)]
          have he : u+t ∈ Icc u (f y) := ⟨hr', hr⟩
          rw [ite_eq_left he, mul_one]
          exact le_add_of_nonneg_right (mul_nonneg (hp u hu y).le (by split_ifs <;> norm_num))
        · have hl : f y ≤ u-t := by linarith only [h]
          have hl' : u-t ≤ u := by linarith only [ht]
          rw [uIcc_of_ge (hl.trans hl')]
          have he : u-t ∈ Icc (f y) u := ⟨hl, hl'⟩
          rw [ite_eq_left he, mul_one]
          exact le_add_of_nonneg_left (mul_nonneg (hp u hu y).le (by split_ifs <;> norm_num))
      · rw [ite_eq_right hy, mul_zero]
        exact add_nonneg
          (mul_nonneg (hp u hu y).le (by split_ifs <;> norm_num))
          (mul_nonneg (hp u hu y).le (by split_ifs <;> norm_num))
    _ ≤ g t + g t := add_le_add (bound (u+t) hright) (bound (u-t) hleft)
    _ = _ := (two_mul _).symm

/-- A finite weighted sum with an exponential absolute tail has a bounded
second moment. This formulation integrates the tail without an output-space
measure or a choice of sample representation. -/
theorem finiteSecondMoment_le_exp_tail {Y : Type*} [Fintype Y]
    (w x : Y → ℝ) {C r : ℝ} (hr : 0 < r)
    (htail : ∀ t > 0, (∑ y, w y * (if t ≤ |x y| then 1 else 0)) ≤ C * Real.exp (-r*t)) :
    (∑ y, w y * (x y)^2) ≤ 2 * C * (1/r)^2 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f (y : Y) (t : ℝ) := (if t ≤ |x y| then 2*t else 0)
  have he (y : Y) : f y = Set.indicator (Iic |x y|) (fun t => 2*t) := by
    funext t
    simp only [f, Set.indicator, mem_Iic]
  have hm (y : Y) : μ.restrict (Iic |x y|) = volume.restrict (Ioc 0 |x y|) := by
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  have hi (y : Y) : Integrable (f y) μ := by
    rw [he, integrable_indicator_iff measurableSet_Iic]
    change Integrable (fun t : ℝ => 2*t) (μ.restrict _)
    rw [hm]
    exact ((continuous_const.mul continuous_id).intervalIntegrable 0 |x y|).1
  have hint (y : Y) : (∫ t, f y t ∂μ) = (x y)^2 := by
    rw [he, integral_indicator measurableSet_Iic, hm, ← intervalIntegral.integral_of_le (abs_nonneg _),
      intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero, sq_abs]
    ring
  let g (t : ℝ) := t * Real.exp (-(r*t))
  have hg : Integrable g μ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := r)
      (by norm_num) (by norm_num) hr
    simpa only [Real.rpow_one, g, μ, IntegrableOn, neg_mul] using h
  have hgi : (∫ t, g t ∂μ) = (1/r)^2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
    have hΓ : Real.Gamma 2 = 1 := by simp
    norm_num [Real.rpow_natCast, hΓ] at h
    simpa [g, μ, one_div] using h
  have hmaj : Integrable (fun t => (2*C) * g t) μ := hg.const_mul _
  have hsum : Integrable (fun t => ∑ y, w y * f y t) μ := by
    exact integrable_finsetSum _ (fun y _ => (hi y).const_mul _)
  have hle : (fun t => ∑ y, w y * f y t) ≤ᵐ[μ] (fun t => (2*C) * g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have ht'' := mul_le_mul_of_nonneg_left (htail t ht') (show 0 ≤ 2*t by positivity)
    have hs : (∑ y, w y * f y t) = (2*t) * (∑ y, w y * (if t ≤ |x y| then 1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      dsimp [f]
      split_ifs <;> ring
    rw [hs, show 2*C*g t = 2*t*(C * Real.exp (-r*t)) by
      dsimp [g]
      rw [neg_mul]
      ring]
    exact ht''
  calc
    _ = ∑ y, ∫ t, w y * f y t ∂μ := by simp only [integral_const_mul, hint]
    _ = ∫ t, ∑ y, w y * f y t ∂μ := (integral_finsetSum _ (fun y _ => (hi y).const_mul _)).symm
    _ ≤ ∫ t, (2*C) * g t ∂μ := integral_mono_ae hsum hmaj hle
    _ = _ := by rw [integral_const_mul, hgi]

/-- At a positive separation scale, an affinity profile growing at least
linearly past that scale yields quadratic risk for the concave finite MLE. -/
theorem finiteMLE_secondMoment_le_profile {Y : Type*} [Fintype Y] {a b : ℝ}
    (p : ℝ → Y → ℝ) (hp : ∀ u ∈ Icc a b, ∀ y, 0 < p u y)
    (hpSum : ∀ u ∈ Icc a b, ∑ y, p u y = 1)
    (hc : ∀ y, ConcaveOn ℝ (Icc a b) (fun u => Real.log (p u y)))
    (f : Y → ℝ) (hf : ∀ y, f y ∈ Icc a b)
    (hm : ∀ y u, u ∈ Icc a b → p u y ≤ p (f y) y)
    (F : ℝ → ℝ) {c s : ℝ} (hc₀ : 0 < c) (hs₀ : 0 < s)
    (hgrowth : ∀ t, s ≤ t → t/s ≤ F t)
    (haff : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      (∑ y, Real.sqrt (p u y * p v y)) ≤ Real.exp (-c*F (|v-u|)))
    {u : ℝ} (hu : u ∈ Icc a b) :
    (∑ y, p u y * (f y - u)^2) ≤ (4*Real.exp c / c^2) * s^2 := by
  let r := c/s
  have hr : 0 < r := div_pos hc₀ hs₀
  let g := fun t : ℝ => Real.exp (-c*F t)
  have htail (t : ℝ) (ht : 0 < t) :
      (∑ y, p u y * (if t ≤ |f y-u| then 1 else 0)) ≤ (2 * Real.exp c) * Real.exp (-r*t) := by
    by_cases hts : s ≤ t
    · have h := finiteMLE_abs_tail_le p hp hc f hf hm g (fun t _ => Real.exp_nonneg _) haff hu ht
      have hrt : -c * F t ≤ -r*t := by
        have h' := mul_le_mul_of_nonneg_left (hgrowth t hts) hc₀.le
        dsimp [r]
        linarith only [h', show c*(t/s) = c/s*t by ring]
      calc
        _ ≤ 2 * Real.exp (-c*F t) := h
        _ ≤ 2 * Real.exp (-r*t) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrt) (by norm_num)
        _ ≤ _ := by
          have hc₁ : 1 ≤ Real.exp c := Real.one_le_exp hc₀.le
          gcongr
          linarith only [hc₁]
    · have hrle : r*t ≤ c := calc
        _ ≤ r*s := mul_le_mul_of_nonneg_left (le_of_not_ge hts) hr.le
        _ = _ := by dsimp [r]; field_simp
      calc
        _ ≤ ∑ y, p u y := by
          apply Finset.sum_le_sum
          intro y _
          split_ifs <;> simp [(hp u hu y).le]
        _ = 1 := hpSum u hu
        _ ≤ 2 * Real.exp (c + -r*t) := by
          have h := Real.one_le_exp (show 0 ≤ c+-r*t by linarith only [hrle])
          linarith only [h]
        _ = _ := by rw [Real.exp_add]; ring
  have hM := finiteSecondMoment_le_exp_tail (p u) (fun y => f y-u) hr htail
  convert hM using 1
  dsimp [r]
  field_simp
  ring

end FormalDP
end
