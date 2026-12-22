import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Clipping and its quadratic dual potential

Analytic ingredients for interval-constrained moment optimization. These results
are independent of scores, privacy, and the manuscript's efficiency constants.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace FormalDP

/-- Projection onto the unit interval. -/
def unitClip (z : ℝ) : ℝ := min (max z 0) 1

theorem unitClip_bounds (z : ℝ) : 0 ≤ unitClip z ∧ unitClip z ≤ 1 :=
  ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

theorem continuous_unitClip : Continuous unitClip :=
  (continuous_id.max continuous_const).min continuous_const

/-- The squared positive part is differentiable even at its join. -/
theorem hasDerivAt_positivePart_sq (z : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0)^2) (2 * max z 0) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [max_eq_right hz.le, mul_zero]
    apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hz] with x hx
    simp [max_eq_right hx.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have he (t : ℝ) : t⁻¹ * (max t 0)^2 = max t 0 := by
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht]
        by_cases h0 : t = 0
        · simp [h0]
        · field_simp
      · simp [max_eq_right (le_of_not_ge ht)]
    simp only [zero_add, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero,
      smul_eq_mul, mul_zero, he]
    simpa only [max_self] using ((show Continuous (fun t : ℝ => max t 0) from continuous_id.max continuous_const).tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  · rw [max_eq_left hz.le]
    have hh := (hasDerivAt_id z).pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with x hx
    simp [max_eq_left hx.le]

/-- The conjugate of the squared norm restricted to [0,1], with a factor two
in the pairing: H(z)=sup_{0≤y≤1}(2*z*y-y²). -/
def clippingPotential (z : ℝ) : ℝ := (max z 0)^2 - (max (z-1) 0)^2

theorem clippingPotential_of_nonpos {z : ℝ} (hz : z ≤ 0) : clippingPotential z = 0 := by
  simp [clippingPotential, max_eq_right hz, max_eq_right (by linarith : z-1 ≤ 0)]

theorem clippingPotential_of_unitInterval {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) :
    clippingPotential z = z^2 := by
  simp [clippingPotential, max_eq_left hz.1, max_eq_right (by linarith : z-1 ≤ 0)]

theorem clippingPotential_of_one_le {z : ℝ} (hz : 1 ≤ z) : clippingPotential z = 2*z-1 := by
  rw [clippingPotential, max_eq_left (by linarith : 0 ≤ z), max_eq_left (sub_nonneg.mpr hz)]
  ring

theorem hasDerivAt_clippingPotential (z : ℝ) :
    HasDerivAt clippingPotential (2 * unitClip z) z := by
  have hh := (hasDerivAt_positivePart_sq z).sub
    ((hasDerivAt_positivePart_sq (z-1)).comp z ((hasDerivAt_id z).sub_const 1))
  have he : 2 * max z 0 - 2 * max (z-1) 0 * 1 = 2 * unitClip z := by
    rcases le_total z 0 with hz | hz
    · simp [unitClip, max_eq_right hz, max_eq_right (by linarith : z-1 ≤ 0)]
    · rcases le_total z 1 with h1 | h1
      · simp [unitClip, max_eq_left hz, min_eq_left h1,
          max_eq_right (by linarith : z-1 ≤ 0)]
      · rw [unitClip, max_eq_left hz, min_eq_right h1, max_eq_left (sub_nonneg.mpr h1)]
        ring
  exact hh.congr_deriv he

theorem continuous_clippingPotential : Continuous clippingPotential :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_clippingPotential z).continuousAt

/-- The actual unit-interval projection attains the defining quadratic supremum. -/
theorem clippingPotential_eq_projection (z : ℝ) :
    clippingPotential z = 2*z*unitClip z - (unitClip z)^2 := by
  rcases le_total z 0 with hz | hz
  · rw [clippingPotential_of_nonpos hz]
    simp [unitClip, max_eq_right hz]
  · rcases le_total z 1 with h1 | h1
    · rw [clippingPotential_of_unitInterval ⟨hz, h1⟩]
      simp only [unitClip, max_eq_left hz, min_eq_left h1]
      ring
    · rw [clippingPotential_of_one_le h1]
      simp [unitClip, max_eq_left hz, min_eq_right h1]

/-- Every feasible scalar value is bounded by the dual potential. -/
theorem clippingPotential_ge_quadratic (z : ℝ) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) :
    2*z*y-y^2 ≤ clippingPotential z := by
  rcases le_total z 0 with hz | hz
  · rw [clippingPotential_of_nonpos hz]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hz hy.1, sq_nonneg y]
  · rcases le_total z 1 with h1 | h1
    · rw [clippingPotential_of_unitInterval ⟨hz, h1⟩]
      nlinarith [sq_nonneg (z-y)]
    · rw [clippingPotential_of_one_le h1]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hy.2), sq_nonneg (y-1)]

/-- Linear growth makes the potential integrable under a first-moment assumption. -/
theorem clippingPotential_norm_le (z : ℝ) : ‖clippingPotential z‖ ≤ 2*|z| := by
  have hn : 0 ≤ clippingPotential z := by simpa using clippingPotential_ge_quadratic z (y := 0) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  rcases le_total z 0 with hz | hz
  · rw [clippingPotential_of_nonpos hz]; positivity
  · rw [abs_of_nonneg hz]
    rcases le_total z 1 with h1 | h1
    · rw [clippingPotential_of_unitInterval ⟨hz, h1⟩]; nlinarith
    · rw [clippingPotential_of_one_le h1]; linarith

/-- A uniformly interior feasible value yields the coercive pointwise bound
needed to construct finite dual parameters, rather than assume them. -/
theorem clippingPotential_interior_lower {δ y : ℝ}
    (hy : δ ≤ y ∧ y ≤ 1-δ) (z : ℝ) :
    2*δ*|z|-1 ≤ clippingPotential z - 2*z*y := by
  rcases le_total z 0 with hz | hz
  · rw [abs_of_nonpos hz, clippingPotential_of_nonpos hz]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hy.1)]
  · rw [abs_of_nonneg hz]
    have hh := clippingPotential_ge_quadratic z (y := 1) (by norm_num)
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hy.2)]

end FormalDP
end
