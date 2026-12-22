import FormalDP.Papers.FederatedVanTrees.Functional.SparseRate
import FormalDP.Statistics.Models.SobolevDifferences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Independent-design rates under spatial L² control alone

In this comparison model, matching the four terms in
the introductory table, even with arbitrary fixed powers of log n,
would require additional assumptions on the distribution of paths.
Here one client measures each curve once at a uniform private location.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open TrigonometricSystem Sobolev
namespace CurveRates
variable {α L B R x : ℝ} {S : Set (RegressionFunction (uniform 1))}

/-- The independent-design row of `tab:known-rates-full-transcript`. -/
def independentTable (α m k n ρ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (m*n))⁻¹ + (ENNReal.ofReal (m*k*n)) ^ (-(2*α/(2*α+1))) +
    (ENNReal.ofReal (ρ*m*k*n^2)) ^ (-(α/(α+1))) + (ENNReal.ofReal (ρ*m*n^2))⁻¹

theorem table_single (α : ℝ) (hx : 1 ≤ x) :
    independentTable α 1 1 x x⁻¹ =
      ENNReal.ofReal (x⁻¹ + x^(-(2*α/(2*α+1))) + x^(-(α/(α+1))) + x⁻¹) := by
  have hx' := zero_lt_one.trans_le hx
  simp only [independentTable, one_mul, mul_one, show x⁻¹*x^2=x by field_simp,
    ENNReal.ofReal_rpow_of_pos hx', ← ENNReal.ofReal_inv_of_pos hx']
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

theorem table_upper (hα : 0 < α) (hx : 1 ≤ x) :
    independentTable α 1 1 x x⁻¹ ≤ ENNReal.ofReal (4*x^(-(α/(α+1)))) := by
  rw [table_single α hx]
  have hi : x⁻¹ ≤ x^(-(α/(α+1))) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg
      ((div_le_iff₀ (by positivity)).mpr (by linarith)))
  have ht := Real.rpow_le_rpow_of_exponent_le hx
    (neg_le_neg (show α/(α+1) ≤ 2*α/(2*α+1) by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith))
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem exponent_gap (hα : 1/2 < α) : 2*α/(4*α+1) < α/(α+1) := by
  have ha : 0 < α := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos ha (show 0 < 2*α-1 by linarith)]

theorem table_eventually_lt (hα : 1/2 < α) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      independentTable α 1 1 n (n:ℝ)⁻¹ < ENNReal.ofReal (c * (n:ℝ)^(-(2*α/(4*α+1)))) := by
  have h := ((isLittleO_log_rpow_rpow_atTop r (sub_pos.mpr (exponent_gap hα))).comp_tendsto
    tendsto_natCast_atTop_atTop).def (show 0 < c / (8*C) by positivity)
  filter_upwards [h, eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn0 := zero_lt_one.trans_le hn1
  have hl := Real.log_nonneg hn1
  change ‖(Real.log n)^r‖ ≤ c/(8*C) * ‖(n:ℝ)^(α/(α+1)-2*α/(4*α+1))‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  refine lt_of_le_of_lt (mul_le_mul_right (table_upper (by linarith : 0 < α) hn1) _) ?_
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  calc
    _ ≤ C*(c/(8*C) * (n:ℝ)^(α/(α+1)-2*α/(4*α+1))) * (4*(n:ℝ)^(-(α/(α+1)))) := by
      gcongr
    _ = c/2 * (n:ℝ)^(-(2*α/(4*α+1))) := by
      rw [Real.rpow_sub hn0, Real.rpow_neg hn0.le, Real.rpow_neg hn0.le]
      field_simp
      ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)

/-- The asserted rate fails even after multiplying by any fixed power of log n. -/
theorem no_independent_match (hS : HasSpectralBlocks S (2*α) L)
    (hα : 1/2 < α) (hL : 0 < L) (hB : 0 < B)
    (Q : Measure (Box 1)) [IsProbabilityMeasure Q] {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      independentTable α 1 1 n (n:ℝ)⁻¹ < singleRisk S B Q n := by
  filter_upwards [table_eventually_lt hα (sparseConstant_pos α hL hB) hC r,
    eventually_gt_atTop (0:ℕ)] with n hn h
  exact hn.trans_le (sparse_single hS hα hL hB Q h)

theorem fourier_no_match {q : ℕ} (hq : 0 < q)
    (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B) {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      independentTable α 1 1 n (n:ℝ)⁻¹ < singleRisk (ball 1 q α R) B (uniform 1) n :=
  no_independent_match (interval_blocks hq (by linarith) R) hα
    (div_pos (pow_pos hR _) (constant_pos 1 α)) hB _ hC r

theorem intrinsic_no_match (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)
    {C : ℝ} (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      independentTable α 1 1 n (n:ℝ)⁻¹ < singleRisk (intrinsicBall 1 α R) B (uniform 1) n := by
  have ha : 0 < α := by linarith
  have hs := intrinsic_interval ha R
  rw [one_div, inv_div] at hs
  exact no_independent_match hs hα (div_pos (pow_pos hR _) (intrinsicConstant_pos 1 ha))
    hB _ hC r

end CurveRates

namespace WeakSobolevRates
open CurveRates

/-- Uniform design, ordinary in-domain Sobolev ball and positive fixed radii. -/
theorem independent_no_match {α R B C : ℝ} (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)
    (hC : 0 < C) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (C * (Real.log n)^r) *
      independentTable α 1 1 n (n:ℝ)⁻¹ < singleRisk (weakBall 1 α R) B (uniform 1) n := by
  have ha : 0 ≤ α := by linarith
  have hs := weak_interval ha R
  rw [one_div, inv_div] at hs
  exact no_independent_match hs hα (div_pos (pow_pos hR _) (weakConstant_pos 1 ha)) hB _ hC r

end WeakSobolevRates
end FormalDP
end
