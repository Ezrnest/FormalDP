import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import FormalDP.Analysis.WeakSobolev

/-!
# Dimension dependence of the Sobolev estimates on a cube

The radial factor for fractional differences is bounded by the value
in dimension seven. Only the integer derivatives in the inhomogeneous
norm require an explicit dimension factor.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem
variable {d m : ℕ} {s : ℝ}

/-- The factor in Euclidean polar integration, with its zero-dimensional
value chosen to agree with the formula in `FractionalKernel.cost`. -/
def radialFactor (d : ℕ) : ℝ :=
  (d : ℝ) * volume.real (Metric.ball (0 : Point d) 1)

theorem radialFactor_nonneg (d : ℕ) : 0 ≤ radialFactor d := by
  unfold radialFactor
  positivity

private theorem radialFactor_formula (hd : 0 < d) :
    radialFactor d = 2 * Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2) := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hp := Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)
  rw [radialFactor, Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
    Real.Gamma_add_one (by positivity), ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem radialFactor_step (hd : 0 < d) :
    radialFactor (d + 2) = 2 * Real.pi / d * radialFactor d := by
  rw [radialFactor_formula (by omega), radialFactor_formula hd, Nat.cast_add, Nat.cast_ofNat,
    show ((d : ℝ) + 2) / 2 = d / 2 + 1 by ring, Real.Gamma_add_one (by positivity),
    pow_add, Real.sq_sqrt Real.pi_pos.le]
  ring

private theorem radialFactor_one : radialFactor 1 = 2 := by
  rw [radialFactor_formula Nat.one_pos, Nat.cast_one, Real.Gamma_one_half_eq, pow_one]
  exact mul_div_cancel_right₀ _ (by positivity)

private theorem radialFactor_two : radialFactor 2 = 2 * Real.pi := by
  rw [radialFactor_formula (by decide), Real.sq_sqrt Real.pi_pos.le]
  norm_num [Real.Gamma_one]

theorem radialFactor_seven : radialFactor 7 = 16 * Real.pi^3 / 15 := by
  rw [radialFactor_step (by decide : 0 < 5), radialFactor_step (by decide : 0 < 3),
    radialFactor_step Nat.one_pos, radialFactor_one]
  push_cast
  ring

private theorem radialFactor_eight : radialFactor 8 ≤ radialFactor 7 := by
  rw [radialFactor_seven, radialFactor_step (by decide : 0 < 6),
    radialFactor_step (by decide : 0 < 4), radialFactor_step (by decide : 0 < 2), radialFactor_two]
  push_cast
  have h : Real.pi ≤ 16 / 5 := by linarith [Real.pi_lt_d2]
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg Real.pi_pos.le 3)]

/-- The polar area factor increases along each parity up to dimension
seven or eight and decreases thereafter. -/
theorem radialFactor_peak (d : ℕ) : radialFactor d ≤ radialFactor 7 := by
  have small : ∀ k : ℕ, ∀ j : ℕ, 0 < j → j ≤ 8 → 8 ≤ j + k →
      radialFactor j ≤ radialFactor 7 := by
    intro k
    induction k with
    | zero =>
      intro j hj hu hl
      rw [show j = 8 by omega]
      exact radialFactor_eight
    | succ k ih =>
      intro j hj hu hl
      by_cases h : j ≤ 6
      · refine le_trans ?_ (ih (j+2) (by omega) (by omega) (by omega))
        rw [radialFactor_step hj]
        exact le_mul_of_one_le_left (radialFactor_nonneg _) ((one_le_div (by positivity)).mpr
          (by linarith [Real.pi_gt_three,show (j : ℝ) ≤ 6 by exact_mod_cast h]))
      have : j = 7 ∨ j = 8 := by omega
      rcases this with rfl | rfl
      · exact le_rfl
      · exact radialFactor_eight
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [radialFactor]
    by_cases h : d ≤ 8
    · exact small 8 d hd h (by omega)
    obtain ⟨j,rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2,by omega⟩
    rw [radialFactor_step (by omega : 0 < j)]
    refine (mul_le_of_le_one_left (radialFactor_nonneg _) ?_).trans (ih j (by omega))
    exact (div_le_one (by exact_mod_cast (show 0 < j by omega) : (0 : ℝ) < j)).mpr
      (by linarith [Real.pi_lt_d2,show (7 : ℝ) ≤ j by exact_mod_cast (show 7 ≤ j by omega)])

private theorem radialFactor_shift (hd : 0 < d) (k : ℕ) :
    radialFactor (d + 2*k) * (d : ℝ)^k ≤ radialFactor d * (2 * Real.pi)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j := d + 2*k
    have hj : 0 < j := by unfold j; omega
    have hdj : (d : ℝ) ≤ j := by exact_mod_cast (show d ≤ j by unfold j; omega)
    rw [show d + 2*(k+1) = j + 2 by unfold j; omega, radialFactor_step hj, pow_succ,
      pow_succ (2 * Real.pi)]
    calc
      _ ≤ 2 * Real.pi / (j : ℝ) * radialFactor j * (d^k * (j : ℝ)) := by
        have := radialFactor_nonneg j
        gcongr
      _ = radialFactor j * (d : ℝ)^k * (2 * Real.pi) := by
        have hj' : (j : ℝ) ≠ 0 := by positivity
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right ih (by positivity)).trans_eq (mul_assoc _ _ _)

/-- At large dimension, k downward steps of size two absorb the factor
d^k. In the remaining dimensions, d is at most 4k. -/
def radialBound (k : ℕ) : ℝ :=
  radialFactor 7 * (max (4 * (k : ℝ)) (4 * Real.pi))^k

theorem radialBound_nonneg (k : ℕ) : 0 ≤ radialBound k := by
  have := radialFactor_nonneg 7
  unfold radialBound
  positivity

theorem radialFactor_mul_pow_le (d k : ℕ) :
    radialFactor d * (d : ℝ)^k ≤ radialBound k := by
  have h₇ := radialFactor_nonneg 7
  by_cases h : d ≤ 4*k
  · exact mul_le_mul (radialFactor_peak d) (pow_le_pow_left₀ (by positivity)
      (le_max_of_le_left (by exact_mod_cast h)) k) (by positivity) h₇
  let j := d - 2*k
  have hj : 0 < j := by unfold j; omega
  have hd : (d : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (show d ≤ 2*j by unfold j; omega)
  calc
    _ ≤ radialFactor d * (2 * (j : ℝ))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (radialFactor_nonneg d)
    _ = radialFactor (j + 2*k) * (j : ℝ)^k * 2^k := by
      rw [show j + 2*k = d by unfold j; omega, mul_pow]
      ring
    _ ≤ radialFactor j * (2 * Real.pi)^k * 2^k :=
      mul_le_mul_of_nonneg_right (radialFactor_shift hj k) (by positivity)
    _ = radialFactor j * (4 * Real.pi)^k := by
      rw [mul_assoc, ← mul_pow, show 2 * Real.pi * 2 = 4 * Real.pi by ring]
    _ ≤ _ := mul_le_mul (radialFactor_peak j)
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity) h₇

/-- Dimension-independent integral cost of a squared mth difference
weighted by the fractional kernel of exponent d+2s. -/
def vectorCost (m : ℕ) (s : ℝ) : ℝ :=
  radialBound m * (4 * Real.pi)^(2*m) / ((2*m : ℝ) - 2*s) +
    radialFactor 7 * 2^(2*m) / (2*s)

theorem vectorCost_nonneg (hs : 0 < s) (hm : s < m) : 0 ≤ vectorCost m s := by
  have := radialBound_nonneg m
  have := radialFactor_nonneg 7
  have : 0 < 2*(m : ℝ) - 2*s := by linarith
  unfold vectorCost
  positivity

theorem powerCost_le_vectorCost (d : ℕ) (hs : 0 < s) (hm : s < m) :
    FractionalKernel.powerCost (volume : Measure (Point d)) (2*m)
      (√(d : ℝ) * (4 * Real.pi)) (2*s) ≤ vectorCost m s := by
  unfold FractionalKernel.powerCost FractionalKernel.powerFactor vectorCost
  rw [show Module.finrank ℝ (Point d) = d from finrank_euclideanSpace_fin,
    mul_pow,pow_mul (√(d : ℝ)),Real.sq_sqrt (by positivity),Nat.cast_mul,Nat.cast_ofNat,
    mul_add,← mul_div_assoc,← mul_div_assoc,← mul_assoc]
  have h : 0 ≤ 2*(m : ℝ) - 2*s := by linarith
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (radialFactor_mul_pow_le d m) (by positivity)) h)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (radialFactor_peak d)
      (by positivity)) (by positivity))

/-- A bound for the fractional contribution independent of the
dimension, with zero fractional cost at integer orders. -/
def fractionalBound (s : ℝ) :=
  if s = 0 then 0 else radialFactor 7 * FractionalKernel.factor (4 * Real.pi) (2 * s)

theorem fractionalCost_le (d : ℕ) (hs : 0 ≤ s) (hs' : s < 1) :
    fractionalCost d s ≤ fractionalBound s := by
  unfold fractionalCost fractionalBound
  split_ifs with hz
  · exact le_rfl
  have hf := FractionalKernel.factor_pos (4 * Real.pi)
    (show 0 < 2 * s by linarith [hs.lt_of_ne (Ne.symm hz)]) (by linarith)
  unfold gagliardoCost FractionalKernel.cost
  rw [show Module.finrank ℝ (Point d) = d from finrank_euclideanSpace_fin]
  exact mul_le_mul_of_nonneg_right (radialFactor_peak d) hf.le

def weakBound (m : ℕ) (s : ℝ) :=
  ∑ r ∈ Finset.range (m+1), (1 + fractionalBound s) * ((4 * Real.pi)^2)^r

theorem weakCost_le (hd : 0 < d) (m : ℕ) (hs : 0 ≤ s) (hs' : s < 1) :
    weakCost d m s ≤ (d : ℝ)^m * weakBound m s := by
  rw [weakCost,weakBound,Finset.mul_sum]
  have hc := fractionalCost_nonneg d hs hs'
  refine Finset.sum_le_sum fun r hr => mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact pow_le_pow_right₀ (by exact_mod_cast hd : (1:ℝ) ≤ d)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  · exact mul_le_mul_of_nonneg_right
      (add_le_add_right (fractionalCost_le d hs hs') _) (by positivity)

theorem weakBound_pos (m : ℕ) (hs : 0 ≤ s) (hs' : s < 1) : 0 < weakBound m s := by
  simpa using (weakCost_pos 1 m hs hs').trans_le (weakCost_le Nat.one_pos m hs hs')

theorem weakCost_uniform (d : ℕ) (hs : 0 ≤ s) (hs' : s < 1) :
    weakCost d 0 s ≤ 1 + fractionalBound s := by
  simpa [weakCost] using fractionalCost_le d hs hs'

end TrigonometricSystem
end FormalDP
end
