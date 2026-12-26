import FormalDP.Analysis.TrigonometricDerivatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Translation modulus for trigonometric blocks

The L² cost of translating by a vector h is at most the smaller of
4 and (4πN‖h‖)², times the original squared L² norm. The Euclidean
length in this estimate allows radial integration without a dependence
on the direction of the shift.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {d p : ℕ}

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def point (x : Box d) : Point d := WithLp.toLp 2 (embed x)

theorem point_continuous (d : ℕ) : Continuous (point (d := d)) :=
  (PiLp.continuous_toLp _ _).comp (continuous_embed d)

def translatePhase (φ : Fin d → ℕ → ℝ) (h : Point d) (i : Fin d) (n : ℕ) : ℝ :=
  omega n * h i + φ i n

theorem polynomial_add (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ)
    (a : Fin p → ℝ) (x : Box d) (h : Point d) :
    polynomial j φ a (point x + h) = series j (translatePhase φ h) a x := by
  rw [← polynomial_embed]
  simp only [polynomial, carrier, Pi.add_apply, point, WithLp.ofLp_toLp,
    translatePhase, mul_add, add_assoc]

private theorem cos_prod_le (u : Fin d → ℝ) (s : Finset (Fin d)) :
    |∏ i ∈ s, Real.cos (u i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _

theorem cos_product_distance (u : Fin d → ℝ) (s : Finset (Fin d)) :
    2 * (1 - ∏ i ∈ s, Real.cos (u i)) ≤ ∑ i ∈ s, (u i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := (abs_le.mp (cos_prod_le u s)).2
    have hc := Real.one_sub_sq_div_two_le_cos (x := u i)
    nlinarith [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (u i))) (sub_nonneg.mpr h)]

theorem cosine_modulus {N : ℝ} (h : Point d) (k : Fin d → ℕ)
    (hk : ∀ i, (k i : ℝ) + 1 ≤ 2 * N) :
    2 * (1 - ∏ i, Real.cos (omega (k i) * h i)) ≤ min 4 ((4 * Real.pi * N * ‖h‖)^2) := by
  let u := fun i => omega (k i) * h i
  refine le_min ?_ ((cos_product_distance u Finset.univ).trans ?_)
  · change 2 * (1 - ∏ i, Real.cos (u i)) ≤ 4
    linarith [(abs_le.mp (cos_prod_le u Finset.univ)).1]
  rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [u,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (omega_le (hk i)) 2) (sq_nonneg _)

theorem translation_norm_sq {N : ℝ} (j : Fin p ↪ (Fin d → ℕ))
    (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N) (φ : Fin d → ℕ → ℝ) (a : Fin p → ℝ) (h : Point d) :
    (∫ x, (polynomial j φ a (point x + h) - series j φ a x)^2 ∂uniform d) ≤
      min 4 ((4 * Real.pi * N * ‖h‖)^2) * ∑ r, (a r)^2 := by
  simp_rw [polynomial_add]
  rw [series_distance_sq, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [translatePhase, add_sub_cancel_right]
  exact cosine_modulus h _ (hj r)

theorem translation_energy {N : ℝ} (j : Fin p ↪ (Fin d → ℕ))
    (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N) (φ : Fin d → ℕ → ℝ) (a : Fin p → ℝ) (h : Point d) :
    (∫⁻ x, ENNReal.ofReal ((polynomial j φ a (point x + h) - series j φ a x)^2) ∂uniform d) ≤
      ENNReal.ofReal (min 4 ((4 * Real.pi * N * ‖h‖)^2) * ∑ r, (a r)^2) := by
  have hc := (polynomial_continuous j φ a).comp ((PiLp.continuous_ofLp _ _).comp
    ((point_continuous d).add (continuous_const (y := h))))
  have hi := ((hc.sub (series_continuous j φ a)).pow 2).integrable_of_hasCompactSupport
    (μ := uniform d) (HasCompactSupport.of_compactSpace _)
  erw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (translation_norm_sq j hj φ a h)

end TrigonometricSystem
end FormalDP
end
