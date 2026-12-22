import FormalDP.Papers.FederatedVanTrees.Regression.Resolution

/-!
# Optimizing over positive integer resolutions

These bounds retain the cap before converting from extended quantities.
The information may be zero. For positive information, round up the
continuous optimum and bound the price of rounding by `2^s + 1`.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate

namespace Resolution

variable {s b t v M K : ℝ} {D : ℕ → ℝ} {r : ℝ≥0∞}

/-- One term in a homogeneous rate, with the extended quotient convention. -/
def term (s b t v M : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal t) ^ (b / (s + b)) *
    (ENNReal.ofReal v / ENNReal.ofReal M) ^ (s / (s + b))

theorem term_zero (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 < t) (hv : 0 < v) :
    term s b t v 0 = ∞ := by
  rw [term, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hv).ne',
    ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top]
  rw [ENNReal.ofReal_rpow_of_nonneg ht.le (by positivity)]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem term_parametric (hs : 0 < s) (M : ℝ) :
    term s 0 1 1 M = (ENNReal.ofReal M)⁻¹ := by simp [term, div_self hs.ne']

theorem term_unit (s b M : ℝ) :
    term s b 1 1 M = (ENNReal.ofReal M) ^ (-(s / (s + b))) := by
  simp [term, ENNReal.rpow_neg, ENNReal.inv_rpow]

def rounding (s : ℝ) := (2 : ℝ)^s + 1

theorem rounding_pos (s : ℝ) : 0 < rounding s := by unfold rounding; positivity

theorem term_eq (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 < t) (hv : 0 < v) (hM : 0 < M) :
    term s b t v M = ENNReal.ofReal (t / ((t * M / v) ^ (1 / (s + b))) ^ s) := by
  rw [term, ← ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_rpow_of_nonneg ht.le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_mul (by positivity), show 1 / (s + b) * s = s / (s + b) by ring, ← div_div_eq_mul_div,
    Real.div_rpow ht.le (by positivity),
    show b / (s + b) = 1 - s / (s + b) by field_simp; ring,
    Real.rpow_sub ht, Real.rpow_one, div_div_eq_mul_div]
  ring

theorem round (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 < t) (hv : 0 < v) (hM : 0 ≤ M) :
    ∃ p : ℕ, 0 < p ∧ min (ENNReal.ofReal t) (term s b t v M) ≤
      ENNReal.ofReal (rounding s * ((p : ℝ)^s / t + M / (p : ℝ)^b / v)⁻¹) := by
  rcases le_or_gt (t * M / v) 1 with hl | hh
  · refine ⟨1, Nat.one_pos, (min_le_left _ _).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [Nat.cast_one, Real.one_rpow, Real.one_rpow, div_one, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_add, mul_one_div, div_self ht.ne', ← mul_div_assoc]
    have h2 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hs.le
    unfold rounding
    linarith
  have hM' : 0 < M := lt_of_le_of_ne hM (by rintro rfl; norm_num at hh)
  let x := (t * M / v) ^ (1 / (s + b))
  have hx : 1 ≤ x := Real.one_le_rpow hh.le (by positivity)
  have hx' : 0 < x := by linarith
  have hxe : x^s * x^b = t * M / v := by
    rw [← Real.rpow_add hx']
    unfold x
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by positivity), Real.rpow_one]
  let p := ⌈x⌉₊
  have hl : x ≤ (p : ℝ) := Nat.le_ceil x
  have hu : (p : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one hx'.le
    unfold p
    linarith
  have hp : (0 : ℝ) < p := hx'.trans_le hl
  refine ⟨p, by exact_mod_cast hp, (min_le_right _ _).trans ?_⟩
  rw [term_eq hs hb ht hv hM']
  apply ENNReal.ofReal_le_ofReal
  change t / x^s ≤ _
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    mul_add, mul_div_cancel₀ _ ht.ne', rounding, add_mul, one_mul]
  apply add_le_add
  · simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx'.le] using
      Real.rpow_le_rpow hp.le hu hs.le
  · calc
      _ ≤ t * (M / x ^ b / v) := by
        gcongr
      _ = x ^ s := by
        have h : 0 < x ^ b := by positivity
        rw [show t * (M / x ^ b / v) = (t * M / v) / x ^ b by ring,
          ← hxe, mul_div_cancel_right₀ _ h.ne']

/-- Pull a positive factor out of the denominator without requiring finite risk. -/
theorem rescale {x : ℝ} (hK : 0 < K) (h : ENNReal.ofReal (x / K) ≤ r) :
    ENNReal.ofReal x ≤ ENNReal.ofReal K * r := by
  rw [ENNReal.ofReal_div_of_pos hK, ENNReal.div_le_iff
    (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top, mul_comm] at h
  exact h

theorem balance (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 < t) (hv : 0 < v) (hM : 0 ≤ M)
    (hK : 0 < K) (hD : ∀ p : ℕ, 0 < p → 0 ≤ D p)
    (hle : ∀ p : ℕ, 0 < p → D p ≤ M / (p : ℝ) ^ b)
    (h : ∀ p : ℕ, 0 < p → ENNReal.ofReal (((p : ℝ)^s / t + D p / v)⁻¹ / K) ≤ r) :
    min (ENNReal.ofReal t) (term s b t v M) ≤
      ENNReal.ofReal (rounding s * K) * r := by
  obtain ⟨p,hp,hp'⟩ := round hs hb ht hv hM
  have hr := rounding_pos s
  rw [ENNReal.ofReal_mul hr.le] at hp'
  rw [ENNReal.ofReal_mul hr.le, mul_assoc]
  refine hp'.trans (mul_le_mul_right (le_trans (ENNReal.ofReal_le_ofReal ?_) (rescale hK (h p hp))) _)
  have := hD p hp
  exact (inv_anti₀ (by positivity) (add_le_add_right
    (div_le_div_of_nonneg_right (hle p hp) hv.le) _))

/-- The first coordinate alone controls a low-frequency term, even if the
information bound for this term grows with the resolution. -/
theorem first {x : ℝ} (hx : 0 ≤ x) (hM : x ≤ M) (hK : 0 < K)
    (h : ENNReal.ofReal ((1 + x)⁻¹ / K) ≤ r) :
    min 1 (ENNReal.ofReal M)⁻¹ ≤ ENNReal.ofReal (2 * K) * r := by
  have he : min 1 (ENNReal.ofReal M)⁻¹ ≤ ENNReal.ofReal (2 * (1 + x)⁻¹) := by
    rcases le_total x 1 with h' | h'
    · apply (min_le_left _ _).trans
      rw [← ENNReal.ofReal_one] at *
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have hm : 0 < M := by linarith
    apply (min_le_right _ _).trans
    rw [← ENNReal.ofReal_inv_of_pos hm]
    apply ENNReal.ofReal_le_ofReal
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hm (by positivity)]
    linarith
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at he
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact he.trans (mul_le_mul_right (rescale hK h) _)

theorem balance_unit (hs : 0 < s) (hb : 0 ≤ b) (hM : 0 ≤ M) (hK : 0 < K)
    (hD : ∀ p : ℕ, 0 < p → 0 ≤ D p)
    (hle : ∀ p : ℕ, 0 < p → D p ≤ M / (p : ℝ) ^ b)
    (h : ∀ p : ℕ, 0 < p → ENNReal.ofReal (((p : ℝ)^s + D p)⁻¹ / K) ≤ r) :
    min 1 ((ENNReal.ofReal M) ^ (-(s / (s + b)))) ≤
      ENNReal.ofReal (rounding s * K) * r := by
  simpa only [ENNReal.ofReal_one, term_unit] using balance hs hb zero_lt_one zero_lt_one
    hM hK hD hle (r := r) (fun p hp => by simpa only [div_one] using h p hp)


theorem cap_add (t x y : ℝ≥0∞) : min t (x + y) ≤ min t x + min t y := by
  rcases le_total t x with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans le_self_add
  rw [min_eq_right h]
  rcases le_total t y with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans le_add_self
  rw [min_eq_right h']
  exact min_le_right _ _

theorem combine {u x y : ℝ≥0∞} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : min u x ≤ ENNReal.ofReal A * r) (hy : min u y ≤ ENNReal.ofReal B * r) :
    min u (x + y) ≤ ENNReal.ofReal (A + B) * r := by
  rw [ENNReal.ofReal_add hA hB, add_mul]
  exact (cap_add _ _ _).trans (add_le_add hx hy)

end Resolution
end FormalDP
end
