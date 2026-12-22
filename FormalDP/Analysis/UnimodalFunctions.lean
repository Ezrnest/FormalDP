import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! Locally absolutely continuous unimodal functions: derivative signs,
finite and improper integrals, and behavior at density zeros. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace FormalDP

/-- A left-monotone function has nonnegative ordinary derivative away from its mode. -/
theorem unimodal_deriv_nonneg_left {f : ℝ → ℝ}
    (hm : MonotoneOn f (Iic 0)) {x : ℝ} (hx : x < 0) : 0 ≤ deriv f x := by
  rw [← derivWithin_of_mem_nhds (Iic_mem_nhds hx)]
  exact hm.derivWithin_nonneg

/-- A right-antitone function has nonpositive ordinary derivative away from its mode. -/
theorem unimodal_deriv_nonpos_right {f : ℝ → ℝ}
    (hm : AntitoneOn f (Ici 0)) {x : ℝ} (hx : 0 < x) : deriv f x ≤ 0 := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
  exact hm.derivWithin_nonpos

/-- Absolute derivative mass on an interval straddling the mode. Local
absolute continuity permits corners and derivative failures on null sets. -/
theorem unimodal_intervalIntegral_abs_deriv {f : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hl : MonotoneOn f (Iic 0)) (hr : AntitoneOn f (Ici 0))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∫ x in a..b, |deriv f x|) = 2 * f 0 - f a - f b := by
  have hleft : (∫ x in a..0, |deriv f x|) = f 0 - f a := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ha (g := deriv f) (by
      intro x hx
      exact abs_of_nonneg (unimodal_deriv_nonneg_left hl hx.2))]
    exact (hf a 0).integral_deriv_eq_sub
  have hright : (∫ x in 0..b, |deriv f x|) = f 0 - f b := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hb (g := fun x => -deriv f x) (by
      intro x hx
      exact abs_of_nonpos (unimodal_deriv_nonpos_right hr hx.1)),
      intervalIntegral.integral_neg, (hf 0 b).integral_deriv_eq_sub]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf a 0).intervalIntegrable_deriv.abs (hf 0 b).intervalIntegrable_deriv.abs,
    hleft, hright]
  ring

/-- A locally absolutely continuous unimodal function vanishing at both tails
has an integrable derivative; no integrability of the derivative is supplied. -/
theorem unimodal_integrable_deriv {f : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hl : MonotoneOn f (Iic 0)) (hr : AntitoneOn f (Ici 0))
    (hminus : Tendsto f atBot (𝓝 0)) (hplus : Tendsto f atTop (𝓝 0)) :
    Integrable (deriv f) := by
  apply integrable_of_intervalIntegral_norm_tendsto (2 * f 0)
    (a := fun t : ℝ => -t) (b := id)
    (fun t => (hf (-t) t).intervalIntegrable_deriv.1)
    tendsto_neg_atTop_atBot tendsto_id
  have ht : Tendsto (fun t : ℝ => 2 * f 0 - f (-t) - f t) atTop (𝓝 (2 * f 0)) := by
    simpa using (tendsto_const_nhds.sub (hminus.comp tendsto_neg_atTop_atBot)).sub hplus
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [id_eq, Real.norm_eq_abs]
  exact (unimodal_intervalIntegral_abs_deriv hf hl hr (neg_nonpos.mpr ht) ht).symm

/-- The total absolute derivative mass is exactly twice the mode height. -/
theorem unimodal_integral_abs_deriv {f : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hl : MonotoneOn f (Iic 0)) (hr : AntitoneOn f (Ici 0))
    (hminus : Tendsto f atBot (𝓝 0)) (hplus : Tendsto f atTop (𝓝 0)) :
    (∫ x, |deriv f x|) = 2 * f 0 := by
  have hi := unimodal_integrable_deriv hf hl hr hminus hplus
  have hlim := intervalIntegral_tendsto_integral hi.abs
    (a := fun t : ℝ => -t) (b := id) tendsto_neg_atTop_atBot tendsto_id
  apply tendsto_nhds_unique hlim
  have ht : Tendsto (fun t : ℝ => 2 * f 0 - f (-t) - f t) atTop (𝓝 (2 * f 0)) := by
    simpa using (tendsto_const_nhds.sub (hminus.comp tendsto_neg_atTop_atBot)).sub hplus
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (unimodal_intervalIntegral_abs_deriv hf hl hr (neg_nonpos.mpr ht) ht).symm

/-- The signed derivative integrates to zero when the two tail heights vanish. -/
theorem unimodal_integral_deriv_zero {f : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hl : MonotoneOn f (Iic 0)) (hr : AntitoneOn f (Ici 0))
    (hminus : Tendsto f atBot (𝓝 0)) (hplus : Tendsto f atTop (𝓝 0)) :
    (∫ x, deriv f x) = 0 := by
  have hi := unimodal_integrable_deriv hf hl hr hminus hplus
  have hlim := intervalIntegral_tendsto_integral hi
    (a := fun t : ℝ => -t) (b := id) tendsto_neg_atTop_atBot tendsto_id
  apply tendsto_nhds_unique hlim
  simp_rw [(hf _ _).integral_deriv_eq_sub]
  simpa using hplus.sub (hminus.comp tendsto_neg_atTop_atBot)

/-- Absolute continuity on every compact interval gives global continuity. -/
theorem locallyAbsolutelyContinuous_continuous {f : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hcont := (hf (x - 1) (x + 1)).continuousOn
  rw [uIcc_of_le (by linarith : x - 1 ≤ x + 1)] at hcont
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Local absolute continuity gives one global almost-everywhere derivative statement. -/
theorem locallyAbsolutelyContinuous_ae_differentiableAt {f : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x, DifferentiableAt ℝ f x := by
  have h : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ uIcc (-(n : ℝ)) (n : ℝ) →
      DifferentiableAt ℝ f x := ae_all_iff.mpr (fun n => (hf (-(n : ℝ)) n).ae_differentiableAt)
  filter_upwards [h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  apply hx n
  rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n : ℝ) ≤ n)]
  constructor <;> nlinarith [le_abs_self x, neg_abs_le x]

/-- The totalized derivative vanishes at every zero of a nonnegative function. -/
theorem nonnegative_deriv_eq_zero_of_zero {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) {x : ℝ} (hx : f x = 0) : deriv f x = 0 := by
  have hm : IsLocalMin f x := Eventually.of_forall (fun y => by simpa only [hx] using hn y)
  exact hm.deriv_eq_zero

end FormalDP
