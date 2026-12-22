import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Covering finitely many amplitudes by a common list of thresholds

A mean square bound is enough. Each coordinate uses one threshold
and the selected thresholds have a comparable mean square. All
thresholds are fixed by the bound and the number of coordinates.
-/

noncomputable section
namespace FormalDP
namespace DyadicCover

def depth (p : ℕ) := Nat.log 2 p + 2

def scale (p : ℕ) (T : ℝ) (i : Fin (depth p)) := T * 2^i.val

theorem depth_pos (p : ℕ) : 0 < depth p := Nat.succ_pos _

theorem scale_pos (p : ℕ) {T : ℝ} (ht : 0 < T) (i : Fin (depth p)) :
    0 < scale p T i := by unfold scale; positivity

variable {p : ℕ} {a T : ℝ}

theorem depth_le (hp : 0 < p) : depth p ≤ 2*p := by
  have := Nat.log_lt_self 2 hp.ne'
  unfold depth
  omega

theorem depth_log (hp : 0 < p) : (depth p : ℝ) ≤ 2 * (1 + Real.log p) := by
  have hh : (2:ℝ)^(Nat.log 2 p) ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hl
  have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  unfold depth
  push_cast
  norm_num at ht
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Nat.log 2 p))]

theorem cover_one (ht : 0 < T) (ha : a ≤ T * p) :
    ∃ i : Fin (depth p), a ≤ scale p T i ∧ (scale p T i)^2 ≤ T^2 + 4*a^2 := by
  classical
  have hu : a ≤ T * 2^(Nat.log 2 p + 1) := by
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have hh : ∃ n : ℕ, a ≤ T * 2^n := ⟨_,hu⟩
  have hb : Nat.find hh < depth p := Nat.lt_succ_of_le (Nat.find_min' hh hu)
  refine ⟨⟨Nat.find hh,hb⟩,Nat.find_spec hh,?_⟩
  change (T * 2^(Nat.find hh))^2 ≤ _
  cases he : Nat.find hh with
  | zero => simp [sq_nonneg]
  | succ n =>
    have hl : T * 2^n < a := lt_of_not_ge (Nat.find_min hh (show n < Nat.find hh by omega))
    rw [pow_succ (2:ℝ) n,← mul_assoc,mul_pow]
    nlinarith [pow_le_pow_left₀ (by positivity) hl.le 2,sq_nonneg T]

theorem cover (hp : 0 < p) (ht : 0 < T) (x : Fin p → ℝ)
    (hx : ∑ j, (x j)^2 ≤ p * T^2) :
    ∃ i : Fin p → Fin (depth p), (∀ j, x j ≤ scale p T (i j)) ∧
      ∑ j, (scale p T (i j))^2 ≤ 5 * p * T^2 := by
  have hh (j : Fin p) : x j ≤ T*p := by
    have hu := (Finset.single_le_sum (f := fun k => (x k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hx
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    have h : (x j)^2 ≤ (T*p)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ (p:ℝ)^2 by nlinarith) (sq_nonneg T)]
    exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_pos (by positivity)))
  choose i hi hk using fun j => cover_one ht (hh j)
  refine ⟨i,hi,(Finset.sum_le_sum (s := Finset.univ) (fun j _ => hk j)).trans ?_⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum]
  linarith

end DyadicCover
end FormalDP
end
