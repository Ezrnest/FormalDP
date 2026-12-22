import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Rev
import FormalDP.Statistics.Models.BernoulliSample

/-!
# Weighted binomial Hardy–coarea inequality

The binomial flux and an upper-tail moment bound control the positive
suffix sums of a linearized square-over-mass expression. Discrete summation
by parts therefore bounds the expression by positive increments on the path.

-/

noncomputable section

open scoped BigOperators
open Finset

namespace FormalDP

private theorem countMass_nonneg (n k : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ bernoulliCountMass n p k := by
  unfold bernoulliCountMass
  positivity

private theorem countMass_zero_of_lt {n k : ℕ} (h : n < k) (p : ℝ) :
    bernoulliCountMass n p k = 0 := by
  simp [bernoulliCountMass, Nat.choose_eq_zero_of_lt h]

/-- The binomial flux across the edge joining counts `k` and `k + 1`. -/
theorem bernoulliCountMass_flux_succ (n k : ℕ) (p : ℝ) (hk : k < n) :
    ((k : ℝ) + 1) * (1 - p) * bernoulliCountMass n p (k + 1) =
      p * ((n : ℝ) - k) * bernoulliCountMass n p k := by
  have hchoose := Nat.choose_succ_right_eq n k
  have hchooseR :
      (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (n.choose k : ℝ) * ((n : ℝ) - k) := by
    rw [← Nat.cast_sub (Nat.le_of_lt hk)]
    exact_mod_cast hchoose
  have hsub : n - k = n - (k + 1) + 1 := by omega
  unfold bernoulliCountMass
  rw [pow_succ p k, show (1 - p) ^ (n - k) = (1 - p) ^ (n - (k + 1)) * (1 - p) by
    rw [hsub, pow_succ]]
  calc
    _ = ((n.choose (k + 1) : ℝ) * (↑k + 1)) *
        (p ^ k * p) * ((1 - p) ^ (n - (k + 1)) * (1 - p)) := by ring
    _ = _ := by rw [hchooseR]; ring

private def countTail (n : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ k ∈ Ico r (n + 1), f k

private theorem countTail_succ (n r : ℕ) (f : ℕ → ℝ) (hr : r ≤ n) :
    countTail n f r = f r + countTail n f (r + 1) := by
  unfold countTail
  rw [← insert_Ico_succ_left_eq_Ico (a := r) (b := n + 1) (by omega),
    sum_insert (by simp)]
  rfl

private def leftFlux (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * (1 - p) * bernoulliCountMass n p k

private theorem centeredCountTail (n r : ℕ) (p : ℝ) (hr : r ≤ n + 1) :
    countTail n (fun k => bernoulliCountMass n p k * ((k : ℝ) - n * p)) r =
      leftFlux n p r := by
  have hflux (k : ℕ) (hk : k ≤ n) :
      leftFlux n p k - leftFlux n p (k + 1) =
        bernoulliCountMass n p k * ((k : ℝ) - n * p) := by
    by_cases hkn : k < n
    · unfold leftFlux
      rw [Nat.cast_add, Nat.cast_one, bernoulliCountMass_flux_succ n k p hkn]
      ring
    · have he : k = n := by omega
      subst k
      simp [leftFlux, countMass_zero_of_lt (Nat.lt_succ_self n)]
      ring
  have hlast : leftFlux n p (n + 1) = 0 := by
    simp [leftFlux, countMass_zero_of_lt (Nat.lt_succ_self n)]
  unfold countTail
  calc
    _ = ∑ k ∈ Ico r (n + 1), (leftFlux n p k - leftFlux n p (k + 1)) := by
      apply sum_congr rfl
      exact fun k hk => (hflux k (Nat.le_of_lt_succ (mem_Ico.mp hk).2)).symm
    _ = _ := by
      rw [sum_Ico_eq_sub _ hr, sum_range_sub', sum_range_sub', hlast]
      ring

private theorem countTail_ratio (n r k : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hn : 0 < n)
    (hrk : r ≤ k) (hk : k < n) (hmean : (n : ℝ) * p ≤ r) :
    bernoulliCountMass n p (k + 1) ≤
      (1 - ((r : ℝ) - n * p) / n) * bernoulliCountMass n p k := by
  let x := bernoulliCountMass n p k
  let y := bernoulliCountMass n p (k + 1)
  let b := ((k : ℝ) + 1) * (1 - p)
  let z := (r : ℝ) - n * p
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < b := by dsimp [b]; positivity
  have hbn : b ≤ n := by
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 - p ≤ 1) (by positivity)).trans
      (by simpa using hkn)
  have hx : 0 ≤ x := countMass_nonneg n k hp₀ hp₁.le
  have hz : 0 ≤ z := sub_nonneg.mpr hmean
  have hdiff : b * (x - y) = ((k : ℝ) - n * p + (1 - p)) * x := by
    have hf := bernoulliCountMass_flux_succ n k p hk
    change b * y = p * ((n : ℝ) - k) * x at hf
    dsimp [b] at *
    linarith only [hf]
  have hprod : z * x ≤ b * (x - y) := by
    have hrkR : (r : ℝ) ≤ k := by exact_mod_cast hrk
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right (by dsimp [z]; linarith) hx
  have hxy : 0 ≤ x - y := nonneg_of_mul_nonneg_right
    ((mul_nonneg hz hx).trans hprod) hb
  have hbound : z * x ≤ (n : ℝ) * (x - y) :=
    hprod.trans (mul_le_mul_of_nonneg_right hbn hxy)
  have hdiv : z / n * x ≤ x - y := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hnR).mpr (by simpa only [mul_comm (x - y)] using hbound)
  change y ≤ (1 - z / n) * x
  linarith only [hdiv]

private theorem countTail_excess_le (n r : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hn : 0 < n) (hr : r ≤ n) (hfar : Real.sqrt n ≤ (r : ℝ) - n * p) :
    countTail n (fun k => bernoulliCountMass n p k * ((k : ℝ) - r)) r ≤
      Real.sqrt n * countTail n (bernoulliCountMass n p) r := by
  let m := bernoulliCountMass n p
  let z := (r : ℝ) - n * p
  let a := 1 - z / n
  let f (k : ℕ) := m k * ((k : ℝ) - r)
  let S := countTail n f r
  let D := countTail n m r
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hz : 0 ≤ z := hroot.le.trans hfar
  have ha : 0 ≤ a := by
    have hrR : (r : ℝ) ≤ n := by exact_mod_cast hr
    exact sub_nonneg.mpr ((div_le_iff₀ hnR).mpr (by
      dsimp [z]
      nlinarith [mul_nonneg hnR.le hp₀]))
  have ha1 : a ≤ 1 := sub_le_self _ (div_nonneg hz hnR.le)
  have hm (k : ℕ) : 0 ≤ m k := countMass_nonneg _ _ hp₀ hp₁.le
  have hD : 0 ≤ D := sum_nonneg fun k _ => hm k
  have hS : 0 ≤ S := by
    refine sum_nonneg fun k hk => mul_nonneg (hm k) (sub_nonneg.mpr ?_)
    exact_mod_cast (mem_Ico.mp hk).1
  have hrec : S ≤ a * (S + D) := by
    have hshift : S = ∑ j ∈ Ico r n, f (j + 1) := by
      have hone := (sum_Ico_add f r n 1).symm
      rw [show S = countTail n f r from rfl, countTail_succ n r f hr]
      simp only [f, sub_self, mul_zero, zero_add, countTail]
      simpa only [Nat.add_comm 1] using hone
    have hnneg {k : ℕ} (hk : r ≤ k) : 0 ≤ (k : ℝ) + 1 - r := by
      have h : (r : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    calc
      S = ∑ j ∈ Ico r n, f (j + 1) := hshift
      _ ≤ ∑ j ∈ Ico r n, a * (m j * ((j : ℝ) + 1 - r)) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_Ico.mp hj
        have h := mul_le_mul_of_nonneg_right
          (countTail_ratio n r j hp₀ hp₁ hn hj'.1 hj'.2 (sub_nonneg.mp hz)) (hnneg hj'.1)
        simpa [f, a, z, m, mul_assoc] using h
      _ ≤ ∑ j ∈ Ico r (n + 1), a * (m j * ((j : ℝ) + 1 - r)) := by
        apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.le_succ n))
        exact fun j hj _ => mul_nonneg ha (mul_nonneg (hm j) (hnneg (mem_Ico.mp hj).1))
      _ = a * (S + D) := by
        rw [← mul_sum]
        congr 1
        simp only [S, D, countTail, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        dsimp [f]
        ring
  have hzS : (z / n) * S ≤ D := by
    have h := mul_le_mul_of_nonneg_right ha1 hD
    dsimp [a] at hrec
    linarith only [hrec, h]
  have hsS : (Real.sqrt n / n) * S ≤ D :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfar hnR.le) hS).trans hzS
  have hclear : Real.sqrt n * S ≤ D * n := by
    rw [div_mul_eq_mul_div] at hsS
    exact (div_le_iff₀ hnR).mp hsS
  have hscale : Real.sqrt n * S ≤ Real.sqrt n * (Real.sqrt n * D) := by
    rw [← mul_assoc, Real.mul_self_sqrt hnR.le, mul_comm (n : ℝ)]
    exact hclear
  exact le_of_mul_le_mul_left hscale hroot

private theorem centeredCountTail_far_le (n r : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hn : 0 < n) (hr : r ≤ n) (hfar : Real.sqrt n ≤ (r : ℝ) - n * p) :
    countTail n (fun k => bernoulliCountMass n p k * ((k : ℝ) - n * p)) r ≤
      ((r : ℝ) - n * p + Real.sqrt n) * countTail n (bernoulliCountMass n p) r := by
  have h := countTail_excess_le n r hp₀ hp₁ hn hr hfar
  let m := bernoulliCountMass n p
  have heq : countTail n (fun k => m k * ((k : ℝ) - n * p)) r =
      countTail n (fun k => m k * ((k : ℝ) - r)) r +
        ((r : ℝ) - n * p) * countTail n m r := by
    simp only [countTail, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  change countTail n (fun k => m k * ((k : ℝ) - n * p)) r ≤
    ((r : ℝ) - n * p + Real.sqrt n) * countTail n m r
  rw [heq, add_mul]
  linarith

private theorem centeredCountTail_le (n i : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hn : 0 < n) (hi : i < n) :
    countTail n (fun k => bernoulliCountMass n p k * ((k : ℝ) - n * p)) (i + 1) ≤
      (4 * (Real.sqrt n + |(i : ℝ) - n * p|)) *
        countTail n (bernoulliCountMass n p) (i + 1) := by
  let m := bernoulliCountMass n p
  let μ := (n : ℝ) * p
  let s := Real.sqrt n
  let r := i + 1
  have hr : r ≤ n := Nat.succ_le_of_lt hi
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne')
  have hm (k : ℕ) : 0 ≤ m k := countMass_nonneg _ _ hp₀ hp₁.le
  have hmass (j : ℕ) : 0 ≤ countTail n m j := sum_nonneg fun k _ => hm k
  change countTail n (fun k => m k * ((k : ℝ) - μ)) r ≤
    (4 * (s + |(i : ℝ) - μ|)) * countTail n m r
  by_cases hfar : s ≤ (r : ℝ) - μ
  · have hrR : (r : ℝ) = (i : ℝ) + 1 := by simp [r]
    have hcoef : (r : ℝ) - μ + s ≤ 4 * (s + |(i : ℝ) - μ|) := by
      rw [hrR]
      linarith [le_abs_self ((i : ℝ) - μ), abs_nonneg ((i : ℝ) - μ)]
    exact (centeredCountTail_far_le n r hp₀ hp₁ hn hr hfar).trans
      (mul_le_mul_of_nonneg_right hcoef (hmass r))
  · have hsmall : (r : ℝ) ≤ μ + s := by linarith
    suffices hnear : countTail n (fun k => m k * ((k : ℝ) - μ)) r ≤
        3 * s * countTail n m r by
      exact hnear.trans (mul_le_mul_of_nonneg_right
        (by linarith [abs_nonneg ((i : ℝ) - μ)]) (hmass r))
    by_cases hncut : (n : ℝ) < μ + s
    · simp only [countTail, mul_sum]
      apply sum_le_sum
      intro k hk
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_Ico.mp hk).2
      rw [mul_comm (3 * s)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hm k)
    · let c := ⌈μ + s⌉₊
      have hcn : c ≤ n := Nat.ceil_le.mpr (le_of_not_gt hncut)
      have hrc : r ≤ c := by
        exact_mod_cast hsmall.trans (Nat.le_ceil (μ + s))
      have hcL : s ≤ (c : ℝ) - μ := by linarith [Nat.le_ceil (μ + s)]
      have hμs : 0 ≤ μ + s := by dsimp [μ, s]; positivity
      have hcU : (c : ℝ) < μ + s + 1 := Nat.ceil_lt_add_one hμs
      have htail := (centeredCountTail_far_le n c hp₀ hp₁ hn hcn hcL).trans
        (mul_le_mul_of_nonneg_right (show (c : ℝ) - μ + s ≤ 3 * s by linarith) (hmass c))
      have hseg : (∑ k ∈ Ico r c, m k * ((k : ℝ) - μ)) ≤
          3 * s * ∑ k ∈ Ico r c, m k := by
        rw [mul_sum]
        apply sum_le_sum
        intro k hk
        have hkc : (k : ℝ) ≤ c := by exact_mod_cast (mem_Ico.mp hk).2.le
        rw [mul_comm (3 * s)]
        exact mul_le_mul_of_nonneg_left (by linarith) (hm k)
      simp only [countTail] at htail ⊢
      rw [← sum_Ico_consecutive _ hrc (Nat.le_succ_of_le hcn),
        ← sum_Ico_consecutive _ hrc (Nat.le_succ_of_le hcn), mul_add]
      exact add_le_add hseg htail

private theorem binomialHardyCoarea_linear (n : ℕ) (hn : 0 < n) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (f : Fin (n + 1) → ℝ) (hf : ∀ k, 0 ≤ f k)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ k : Fin (n + 1),
      f k * (bernoulliCountMass n p k * (2 * t * ((k : ℝ) - n * p) - t ^ 2))) ≤
      4 * ∑ i : Fin n, (p * ((n : ℝ) - i) * bernoulliCountMass n p i) *
        (Real.sqrt n + |(i : ℝ) - n * p|) * max (f i.succ - f i.castSucc) 0 := by
  let m := bernoulliCountMass n p
  let μ := (n : ℝ) * p
  let w (k : ℕ) := m k * (2 * t * ((k : ℝ) - μ) - t ^ 2)
  let A (r : ℕ) := max (countTail n w r) 0
  have hm (k : ℕ) : 0 ≤ m k := countMass_nonneg _ _ hp₀ hp₁.le
  have hmass (r : ℕ) : 0 ≤ countTail n m r := sum_nonneg fun k _ => hm k
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hA (r : ℕ) : 0 ≤ A r := le_max_right _ _
  have hform (r : ℕ) (hr : r ≤ n + 1) :
      countTail n w r = 2 * t * leftFlux n p r - t ^ 2 * countTail n m r := by
    rw [← centeredCountTail n r p hr]
    simp only [countTail, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    dsimp [w, m, μ]
    ring
  have hzero : A 0 = 0 := by
    dsimp [A]
    rw [hform _ (by omega)]
    have h0 : leftFlux n p 0 = 0 := by simp [leftFlux]
    rw [h0, mul_zero, zero_sub]
    exact max_eq_right (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (hmass 0)))
  have hlast : A (n + 1) = 0 := by simp [A, countTail]
  have hdiff (k : ℕ) (hk : k ≤ n) : w k ≤ A k - A (k + 1) := by
    dsimp only [A]
    rw [countTail_succ n k w hk]
    by_cases hpos : 0 ≤ 2 * t * ((k : ℝ) - μ) - t ^ 2
    · have hw : 0 ≤ w k := mul_nonneg (hm k) hpos
      have htail : 0 ≤ countTail n w (k + 1) := by
        apply sum_nonneg
        intro j hj
        have hjR : (k : ℝ) ≤ j := by
          exact_mod_cast (Nat.le_succ k).trans (mem_Ico.mp hj).1
        exact mul_nonneg (hm j) (by
          have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hjR μ)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht)
          linarith only [h, hpos])
      rw [max_eq_left (add_nonneg hw htail), max_eq_left htail]
      linarith
    · have hw : w k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hm k) (le_of_not_ge hpos)
      by_cases htail : 0 ≤ countTail n w (k + 1)
      · rw [max_eq_left htail]
        linarith only [le_max_left (w k + countTail n w (k + 1)) (0 : ℝ)]
      · rw [max_eq_right (le_of_not_ge htail)]
        linarith only [hw, le_max_right (w k + countTail n w (k + 1)) (0 : ℝ)]
  have hedge (i : Fin n) :
      A ((i : ℕ) + 1) ≤
        4 * (Real.sqrt n + |(i : ℝ) - μ|) * (p * ((n : ℝ) - i) * m i) := by
    let B := 4 * (Real.sqrt n + |(i : ℝ) - μ|)
    let D := countTail n m ((i : ℕ) + 1)
    let J := leftFlux n p ((i : ℕ) + 1)
    have hB : 0 < B := by dsimp [B]; positivity
    have hJ : 0 ≤ J := by
      dsimp [J, leftFlux]
      exact mul_nonneg (by positivity) (hm ((i : ℕ) + 1))
    have hJ' : J = p * ((n : ℝ) - i) * m i := by
      dsimp [J, leftFlux, m]
      rw [Nat.cast_add, Nat.cast_one]
      exact bernoulliCountMass_flux_succ n i p i.isLt
    have hJD : J ≤ B * D := by
      have h := centeredCountTail_le n i hp₀ hp₁ hn i.isLt
      rw [centeredCountTail n (i + 1) p (by omega)] at h
      exact h
    rw [← hJ']
    dsimp only [A]
    rw [hform _ (by omega)]
    change max (2 * t * J - t ^ 2 * D) 0 ≤ B * J
    apply max_le _ (mul_nonneg hB.le hJ)
    apply (mul_le_mul_iff_right₀ hB).mp
    have hq := mul_le_mul_of_nonneg_right hJD (sq_nonneg t)
    have hs := mul_nonneg hJ (sq_nonneg (t - B))
    nlinarith only [hq, hs]
  have hparts :
      (∑ k : Fin (n + 1), f k * (A k - A ((k : ℕ) + 1))) =
        ∑ i : Fin n, (f i.succ - f i.castSucc) * A ((i : ℕ) + 1) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [Fin.sum_univ_succ (fun k : Fin (n + 1) => f k * A k),
      Fin.sum_univ_castSucc (fun k : Fin (n + 1) => f k * A ((k : ℕ) + 1))]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, hzero, hlast,
      mul_zero, zero_add, add_zero]
    simp only [sub_mul, sum_sub_distrib]
  change (∑ k : Fin (n + 1), f k * w k) ≤ _
  calc
    _ ≤ ∑ k : Fin (n + 1), f k * (A k - A ((k : ℕ) + 1)) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hdiff k (by omega)) (hf k)
    _ = ∑ i : Fin n, (f i.succ - f i.castSucc) * A ((i : ℕ) + 1) := hparts
    _ ≤ ∑ i : Fin n, (4 * (Real.sqrt n + |(i : ℝ) - μ|) * (p * ((n : ℝ) - i) * m i)) *
        max (f i.succ - f i.castSucc) 0 := by
      apply sum_le_sum
      intro i _
      rw [mul_comm (f i.succ - f i.castSucc)]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hA _)).trans
        (mul_le_mul_of_nonneg_right (hedge i) (le_max_right _ _))
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring

private theorem binomialHardyCoarea_upper_four (n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (f : Fin (n + 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (max (∑ k : Fin (n + 1), bernoulliCountMass n p k * ((k : ℝ) - n * p) * f k) 0) ^ 2 /
        (∑ k : Fin (n + 1), bernoulliCountMass n p k * f k) ≤
      4 * ∑ i : Fin n, (p * ((n : ℝ) - i) * bernoulliCountMass n p i) *
        (Real.sqrt n + |(i : ℝ) - n * p|) * max (f i.succ - f i.castSucc) 0 := by
  let B := ∑ k : Fin (n + 1), bernoulliCountMass n p k * ((k : ℝ) - n * p) * f k
  let D := ∑ k : Fin (n + 1), bernoulliCountMass n p k * f k
  let U := ∑ i : Fin n, (p * ((n : ℝ) - i) * bernoulliCountMass n p i) *
    (Real.sqrt n + |(i : ℝ) - n * p|) * max (f i.succ - f i.castSucc) 0
  change (max B 0) ^ 2 / D ≤ 4 * U
  have hD : 0 ≤ D := sum_nonneg fun k _ =>
    mul_nonneg (countMass_nonneg n k hp₀.le hp₁.le) (hf k)
  have hU : 0 ≤ U := by
    apply sum_nonneg
    intro i _
    have hi : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    have hm := countMass_nonneg n i hp₀.le hp₁.le
    positivity
  by_cases hB : B ≤ 0
  · rw [max_eq_right hB]
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hU
  · rcases hD.eq_or_lt with hD | hD
    · rw [← hD, div_zero]
      positivity
    rw [max_eq_left (le_of_not_ge hB)]
    let t := B / D
    have ht : 0 ≤ t := div_nonneg (le_of_not_ge hB) hD.le
    have hL := binomialHardyCoarea_linear n hn hp₀.le hp₁ f hf t ht
    have heq :
        (∑ k : Fin (n + 1),
          f k * (bernoulliCountMass n p k * (2 * t * ((k : ℝ) - n * p) - t ^ 2))) =
          2 * t * B - t ^ 2 * D := by
      simp only [B, D, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      ring
    rw [heq] at hL
    have hx : B ^ 2 / D = 2 * t * B - t ^ 2 * D := by
      dsimp [t]
      field_simp [hD.ne']
      ring
    rw [hx]
    exact hL

/-- The upper-direction weighted binomial Hardy–coarea inequality.
The constant is uniform over all interior binomial parameters. -/
theorem binomialHardyCoarea_upper (n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (f : Fin (n + 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (max (∑ k : Fin (n + 1), bernoulliCountMass n p k * ((k : ℝ) - n * p) * f k) 0) ^ 2 /
        (∑ k : Fin (n + 1), bernoulliCountMass n p k * f k) ≤
      12 * ∑ i : Fin n, (p * ((n : ℝ) - i) * bernoulliCountMass n p i) *
        (Real.sqrt n + |(i : ℝ) - n * p|) * max (f i.succ - f i.castSucc) 0 := by
  refine (binomialHardyCoarea_upper_four n hn p hp₀ hp₁ f hf).trans ?_
  apply mul_le_mul_of_nonneg_right (by norm_num)
  apply sum_nonneg
  intro i _
  have hi : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have hm := countMass_nonneg n i hp₀.le hp₁.le
  positivity

private theorem countMass_reversed (n : ℕ) (p : ℝ) (k : Fin (n + 1)) :
    bernoulliCountMass n (1 - p) k.rev = bernoulliCountMass n p k := by
  have hle : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  have hrev : (k.rev : ℕ) = n - k := by
    rw [Fin.val_rev]
    omega
  rw [hrev]
  unfold bernoulliCountMass
  rw [Nat.choose_symm hle, Nat.sub_sub_self hle, sub_sub_cancel]
  ring

private theorem finCount_rev_real (n : ℕ) (k : Fin (n + 1)) :
    (k.rev : ℝ) = n - (k : ℝ) := by
  have hrev : (k.rev : ℕ) = n - k := by
    rw [Fin.val_rev]
    omega
  exact_mod_cast (calc
    ((k.rev : ℕ) : ℝ) = ((n - (k : ℕ) : ℕ) : ℝ) := by rw [hrev]
    _ = (n : ℝ) - (k : ℕ) := Nat.cast_sub (Nat.le_of_lt_succ k.isLt))

/-- The lower-direction weighted binomial Hardy–coarea inequality, with the
same right-edge weights as the upper direction. -/
theorem binomialHardyCoarea_lower (n : ℕ) (hn : 0 < n) (p : ℝ)
    (hp₀ : 0 < p) (hp₁ : p < 1) (f : Fin (n + 1) → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (max (-(∑ k : Fin (n + 1), bernoulliCountMass n p k * ((k : ℝ) - n * p) * f k)) 0) ^ 2 /
        (∑ k : Fin (n + 1), bernoulliCountMass n p k * f k) ≤
      12 * ∑ i : Fin n, (p * ((n : ℝ) - i) * bernoulliCountMass n p i) *
        (Real.sqrt n + |(i : ℝ) - n * p|) * max (f i.castSucc - f i.succ) 0 := by
  let g (k : Fin (n + 1)) := f k.rev
  let P (k : Fin (n + 1)) := bernoulliCountMass n (1 - p) k
  let Q (k : Fin (n + 1)) := bernoulliCountMass n p k
  let E (i : Fin n) := ((1 - p) * ((n : ℝ) - i) * bernoulliCountMass n (1 - p) i) *
    (Real.sqrt n + |(i : ℝ) - n * (1 - p)|) * max (g i.succ - g i.castSucc) 0
  let V (i : Fin n) := (p * ((n : ℝ) - i) * bernoulliCountMass n p i) *
    (Real.sqrt n + |(i : ℝ) - n * p|) * max (f i.castSucc - f i.succ) 0
  have hden : (∑ k, P k * g k) = ∑ k, Q k * f k := by
    calc
      _ = ∑ k : Fin (n + 1), P k.rev * g k.rev :=
        (Equiv.sum_comp Fin.revPerm (fun k => P k * g k)).symm
      _ = _ := by
        apply sum_congr rfl
        intro k _
        simp only [P, Q, g, countMass_reversed, Fin.rev_rev]
  have hnum : (∑ k, P k * ((k : ℝ) - n * (1 - p)) * g k) =
      -(∑ k, Q k * ((k : ℝ) - n * p) * f k) := by
    calc
      _ = ∑ k : Fin (n + 1), P k.rev * ((k.rev : ℝ) - n * (1 - p)) * g k.rev :=
        (Equiv.sum_comp Fin.revPerm (fun k => P k * ((k : ℝ) - n * (1 - p)) * g k)).symm
      _ = _ := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro k _
        simp only [P, Q, g, countMass_reversed, finCount_rev_real, Fin.rev_rev]
        ring
  have hE : (∑ i, E i) = ∑ i : Fin n, E i.rev := (Equiv.sum_comp Fin.revPerm E).symm
  have hroot : 1 ≤ Real.sqrt n :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne')
  have hV (i : Fin n) : 0 ≤ V i := by
    have hi : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    have hm := countMass_nonneg n i hp₀.le hp₁.le
    dsimp [V]
    positivity
  have hpoint (i : Fin n) : E i.rev ≤ 2 * V i := by
    have hrev : (i.rev : ℝ) = n - ((i : ℝ) + 1) := by
      rw [Fin.val_rev, Nat.cast_sub i.isLt, Nat.cast_succ]
    have hmass : bernoulliCountMass n (1 - p) i.rev =
        bernoulliCountMass n p i.succ := by
      have heq : (i.rev : ℕ) = (i.succ.rev : ℕ) := by simp [Fin.rev_succ]
      rw [heq, countMass_reversed n p i.succ]
    have hflux :
        (1 - p) * ((n : ℝ) - (i.rev : ℝ)) * bernoulliCountMass n (1 - p) i.rev =
        p * ((n : ℝ) - (i : ℝ)) * bernoulliCountMass n p i := by
      rw [hrev, hmass, ← bernoulliCountMass_flux_succ n i p i.isLt]
      simp only [Fin.val_succ]
      ring
    have hweight : Real.sqrt n + |(i.rev : ℝ) - n * (1 - p)| ≤
        2 * (Real.sqrt n + |(i : ℝ) - n * p|) := by
      have heq : (i.rev : ℝ) - n * (1 - p) = -(((i : ℝ) - n * p) + 1) := by
        rw [hrev]
        ring
      rw [heq, abs_neg]
      have habs := abs_add_le ((i : ℝ) - n * p) (1 : ℝ)
      rw [abs_one] at habs
      linarith [abs_nonneg ((i : ℝ) - n * p)]
    have hflux_nonneg : 0 ≤ p * ((n : ℝ) - (i : ℝ)) * bernoulliCountMass n p i := by
      have hi : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
      exact mul_nonneg (mul_nonneg hp₀.le (sub_nonneg.mpr hi))
        (countMass_nonneg n i hp₀.le hp₁.le)
    dsimp only [E, g]
    rw [hflux]
    simp only [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
    calc
      _ ≤ (p * ((n : ℝ) - (i : ℝ)) * bernoulliCountMass n p i) *
          (2 * (Real.sqrt n + |(i : ℝ) - n * p|)) * max (f i.castSucc - f i.succ) 0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hflux_nonneg)
          (le_max_right _ _)
      _ = _ := by dsimp [V]; ring
  have h := binomialHardyCoarea_upper_four n hn (1 - p) (sub_pos.mpr hp₁) (by linarith) g
    (fun k => hf k.rev)
  change (max (∑ k, P k * ((k : ℝ) - n * (1 - p)) * g k) 0) ^ 2 /
    (∑ k, P k * g k) ≤ 4 * ∑ i, E i at h
  rw [hnum, hden, hE] at h
  refine h.trans ?_
  change 4 * (∑ i : Fin n, E i.rev) ≤ 12 * ∑ i : Fin n, V i
  calc
    _ ≤ 4 * ∑ i : Fin n, 2 * V i :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpoint i) (by norm_num)
    _ = 8 * ∑ i : Fin n, V i := by rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun i _ => hV i)

end FormalDP
