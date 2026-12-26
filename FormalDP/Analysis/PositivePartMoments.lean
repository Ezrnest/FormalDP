import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Positive-part integral representations of power moments

The exponent may be any real number greater than one, including (1,2),
where the weight has an integrable singularity at zero.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FormalDP

/-- The scalar power identity behind the positive-part moment comparison. -/
theorem integral_rpow_mul_sub (a x : ℝ) (ha : 1 < a) (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, t ^ (a - 2) * (x - t)) = x ^ a / (a * (a - 1)) := by
  have h₁ : IntervalIntegrable (fun t : ℝ => t ^ (a - 2)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h₂ : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have he : (fun t : ℝ => t ^ (a - 2) * (x - t)) =ᵐ[volume.restrict (Ioc 0 x)]
      (fun t : ℝ => x * t ^ (a - 2) - t ^ (a - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp : t ^ (a - 2) * t = t ^ (a - 1) := by
      rw [← Real.rpow_add_one ht.1.ne']
      congr 1
      ring
    nlinarith
  rw [intervalIntegral.integral_congr_ae_restrict (by simpa [uIoc_of_le hx] using he),
    intervalIntegral.integral_sub (h₁.const_mul x) h₂, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < a - 2)),
    integral_rpow (Or.inl (by linarith : -1 < a - 1))]
  have he₁ : a - 2 + 1 = a - 1 := by ring
  have he₂ : a - 1 + 1 = a := by ring
  rw [he₁, he₂, Real.zero_rpow (by linarith : a - 1 ≠ 0), Real.zero_rpow (by linarith : a ≠ 0)]
  have hp : x * x ^ (a - 1) = x ^ a := by
    rw [mul_comm, ← Real.rpow_add_one' hx (by linarith : a - 1 + 1 ≠ 0), sub_add_cancel]
  simp only [sub_zero]
  rw [← mul_div_assoc, hp]
  field_simp [show a ≠ 0 by linarith, show a - 1 ≠ 0 by linarith]
  ring

/-- Nonnegative integral form of the power identity on the positive half-line. -/
theorem lintegral_rpow_positivePart (a x : ℝ) (ha : 1 < a) (hx : 0 ≤ x) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 2)) *
      (ENNReal.ofReal x - ENNReal.ofReal t)) = ENNReal.ofReal (x ^ a / (a * (a - 1))) := by
  let f := fun t : ℝ => ENNReal.ofReal (t ^ (a - 2)) * (ENNReal.ofReal x - ENNReal.ofReal t)
  have hs : Function.support f ⊆ Iic x := by
    intro t ht
    by_contra h
    have hxt : x ≤ t := (not_le.mp h).le
    exact ht (by simp [f, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hxt)])
  have he : Iic x ∩ Ioi (0 : ℝ) = Ioc 0 x := by ext t; simp [and_comm]
  rw [← setLIntegral_eq_of_support_subset hs, Measure.restrict_restrict measurableSet_Iic, he]
  have h₁ : IntervalIntegrable (fun t : ℝ => t ^ (a - 2)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi : IntegrableOn (fun t : ℝ => t ^ (a - 2) * (x - t)) (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (h₁.mul_continuousOn (by fun_prop))
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] (fun t : ℝ => t ^ (a - 2) * (x - t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2)
  calc
    _ = ∫⁻ t in Ioc 0 x, ENNReal.ofReal (t ^ (a - 2) * (x - t)) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only [f]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ENNReal.ofReal_sub _ ht.1.le]
    _ = ENNReal.ofReal (∫ t in Ioc 0 x, t ^ (a - 2) * (x - t)) :=
      (ofReal_integral_eq_lintegral_ofReal hi hn).symm
    _ = _ := by rw [← intervalIntegral.integral_of_le hx, integral_rpow_mul_sub a x ha hx]

/-- Power as a nonnegative mixture of positive parts, without bounding x. -/
theorem rpow_eq_lintegral_positivePart (a : ℝ) (ha : 1 < a)
    (x : ℝ≥0∞) (hx : x ≠ ⊤) :
    x ^ a = ENNReal.ofReal (a * (a - 1)) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 2)) * (x - ENNReal.ofReal t) := by
  have he := lintegral_rpow_positivePart a x.toReal ha ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal hx] at he
  rw [he, ← ENNReal.ofReal_mul (by positivity : 0 ≤ a * (a - 1))]
  have hc : a * (a - 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hc, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
    ENNReal.ofReal_toReal hx]

/-- Tonelli representation of arbitrary nonnegative power moments. Infinite
moments are retained; only pointwise finiteness almost everywhere is required. -/
theorem lintegral_rpow_eq_positivePart_mixture {X : Type*} [MeasurableSpace X]
    (P : Measure X) [SFinite P] (f : X → ℝ≥0∞) (hf : Measurable f)
    (hfin : ∀ᵐ x ∂P, f x ≠ ⊤) (a : ℝ) (ha : 1 < a) :
    (∫⁻ x, f x ^ a ∂P) = ENNReal.ofReal (a * (a - 1)) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 2)) * (∫⁻ x, f x - ENNReal.ofReal t ∂P) := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (a * (a - 1)) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 2)) * (f x - ENNReal.ofReal t)) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with x hx using rpow_eq_lintegral_positivePart a ha (f x) hx
    _ = ENNReal.ofReal (a * (a - 1)) *
        ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 2)) * (f x - ENNReal.ofReal t)) ∂P := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (a * (a - 1)) *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (t ^ (a - 2)) * (f x - ENNReal.ofReal t) ∂P := by
      congr 1
      exact lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro t
      rw [lintegral_const_mul _ (hf.fun_sub measurable_const)]

/-- Positive-part integral order implies every real power-moment order a>1. -/
theorem lintegral_rpow_le_of_positivePart_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [SFinite P] [SFinite Q]
    (f : X → ℝ≥0∞) (g : Y → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hf_fin : ∀ᵐ x ∂P, f x ≠ ⊤) (hg_fin : ∀ᵐ y ∂Q, g y ≠ ⊤)
    (h : ∀ t : ℝ, 0 < t → (∫⁻ x, f x - ENNReal.ofReal t ∂P) ≤ ∫⁻ y, g y - ENNReal.ofReal t ∂Q)
    (a : ℝ) (ha : 1 < a) : (∫⁻ x, f x ^ a ∂P) ≤ ∫⁻ y, g y ^ a ∂Q := by
  rw [lintegral_rpow_eq_positivePart_mixture P f hf hf_fin a ha,
    lintegral_rpow_eq_positivePart_mixture Q g hg hg_fin a ha]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_le_mul_right (h t ht) _

/-- Positive-part integral order is preserved by any finite nonnegative scaling. -/
theorem lintegral_mul_sub_le_of_sub_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X) (Q : Measure Y)
    (f : X → ℝ≥0∞) (g : Y → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ t : ℝ≥0∞, t ≠ ⊤ → (∫⁻ x, f x - t ∂P) ≤ ∫⁻ y, g y - t ∂Q)
    (c t : ℝ≥0∞) (hc : c ≠ ⊤) (ht : t ≠ ⊤) :
    (∫⁻ x, c * f x - t ∂P) ≤ ∫⁻ y, c * g y - t ∂Q := by
  by_cases hc0 : c = 0
  · simp [hc0]
  have he (z : ℝ≥0∞) : c * z - t = c * (z - t / c) := by
    rw [ENNReal.mul_sub (fun _ _ => hc), ENNReal.mul_div_cancel hc0 hc]
  simp_rw [he]
  rw [lintegral_const_mul c (by fun_prop), lintegral_const_mul c (by fun_prop)]
  exact mul_le_mul_right (h (t / c) (ENNReal.div_ne_top ht hc0)) c

end FormalDP
end
