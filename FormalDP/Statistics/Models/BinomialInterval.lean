import FormalDP.Statistics.Models.BernoulliSample
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Concavity of the likelihood of a binomial count restricted to an interval. -/

noncomputable section
open Set

namespace FormalDP

private def intervalMask (a b k : ℕ) : ℝ := if a ≤ k ∧ k ≤ b then 1 else 0

private theorem intervalMask_nonneg (a b k : ℕ) : 0 ≤ intervalMask a b k := by
  unfold intervalMask
  split_ifs <;> norm_num

private theorem intervalMask_cross (a b i j : ℕ) (hij : i ≤ j) :
    intervalMask a b (j + 1) * intervalMask a b i ≤
      intervalMask a b (i + 1) * intervalMask a b j := by
  unfold intervalMask
  split_ifs with h₁ h₂ h₃ h₄ <;> norm_num at * <;> omega

private theorem shiftedInterval_weightedMean_le {s : ℕ} (w : Fin s → ℝ) (hw : ∀ k, 0 ≤ w k)
    (a b : ℕ) :
    (∑ k : Fin s, w k * intervalMask a b (k.val + 1) * k.val) *
      (∑ k : Fin s, w k * intervalMask a b k) ≤
    (∑ k : Fin s, w k * intervalMask a b (k.val + 1)) *
      (∑ k : Fin s, w k * intervalMask a b k * k.val) := by
  let f (k : Fin s) := w k * intervalMask a b (k.val + 1)
  let g (k : Fin s) := w k * intervalMask a b k
  have hle (k l : Fin s) (hkl : k ≤ l) : f l * g k ≤ f k * g l := by
    have h := intervalMask_cross a b k l hkl
    dsimp [f, g]
    calc
      _ = w k * w l * (intervalMask a b (l.val + 1) * intervalMask a b k) := by ring
      _ ≤ w k * w l * (intervalMask a b (k.val + 1) * intervalMask a b l) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (hw k) (hw l))
      _ = _ := by ring
  have hpoint (k l : Fin s) :
      f k * (k.val : ℝ) * g l + f l * (l.val : ℝ) * g k ≤
        f k * (g l * (l.val : ℝ)) + f l * (g k * (k.val : ℝ)) := by
    have hh : 0 ≤ (f k * g l - f l * g k) * ((l.val : ℝ) - k.val) := by
      rcases le_total k l with h | h
      · apply mul_nonneg (sub_nonneg.mpr (hle k l h))
        exact sub_nonneg.mpr (by exact_mod_cast h : (k.val : ℝ) ≤ l.val)
      · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hle l k h))
        exact sub_nonpos.mpr (by exact_mod_cast h : (l.val : ℝ) ≤ k.val)
    linarith [show (f k * g l - f l * g k) * ((l.val : ℝ) - k.val) =
      f k * (g l * (l.val : ℝ)) + f l * (g k * (k.val : ℝ)) -
        (f k * (k.val : ℝ) * g l + f l * (l.val : ℝ) * g k) by ring]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin s) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun (l : Fin s) _ => hpoint k l
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun k l => f l * (l.val : ℝ) * g k),
    Finset.sum_comm (f := fun k l => f l * (g k * (k.val : ℝ))),
    ← Fintype.sum_mul_sum, ← Fintype.sum_mul_sum] at hs
  linarith

private def binomialIntervalMoment (n a b : ℕ) (f : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), bernoulliCountMass n p k * intervalMask a b k * f k

/-- The probability of a (possibly clipped or empty) interval of counts. -/
def binomialIntervalMass (n a b : ℕ) : ℝ → ℝ :=
  binomialIntervalMoment n a b (fun _ => 1)

theorem binomialIntervalMass_eq_sum (n a b : ℕ) (p : ℝ) :
    binomialIntervalMass n a b p =
      ∑ k : Fin (n + 1), if a ≤ k.val ∧ k.val ≤ b then bernoulliCountMass n p k else 0 := by
  simp only [binomialIntervalMass, binomialIntervalMoment, mul_one, intervalMask, mul_ite, mul_zero]

private def firstMoment (n a b : ℕ) : ℝ → ℝ :=
  binomialIntervalMoment n a b (fun k => (k : ℝ))

private def factorialSecondMoment (n a b : ℕ) : ℝ → ℝ :=
  binomialIntervalMoment n a b (fun k => (k : ℝ) * ((k : ℝ) - 1))

private theorem binomialIntervalMass_pos {n a b : ℕ} (hab : a ≤ b) (han : a ≤ n)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) : 0 < binomialIntervalMass n a b p := by
  let k : Fin (n + 1) := ⟨a, by omega⟩
  have hk : 0 < bernoulliCountMass n p k * intervalMask a b k * (1 : ℝ) := by
    simpa [k, intervalMask, hab] using bernoulliCountMass_pos n hp hp' a han
  unfold binomialIntervalMass binomialIntervalMoment
  refine hk.trans_le (Finset.single_le_sum
    (f := fun j : Fin (n + 1) => bernoulliCountMass n p j * intervalMask a b j * (1 : ℝ))
    (fun j _ => ?_) (Finset.mem_univ k))
  exact mul_nonneg (mul_nonneg (bernoulliCountMass_nonneg n hp.le hp'.le j)
    (intervalMask_nonneg a b j)) zero_le_one

private theorem binomialMass_success_moment (n : ℕ) (p : ℝ) (w : ℕ → ℝ) :
    (∑ k : Fin (n + 2), (k.val : ℝ) * bernoulliCountMass (n + 1) p k * w k) =
      (n + 1 : ℝ) * p * ∑ k : Fin (n + 1), bernoulliCountMass n p k * w (k.val + 1) := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro k _
  rw [bernoulliCountMass_succ_degree]
  ring

private theorem binomialMass_failure_moment (n : ℕ) (p : ℝ) (w : ℕ → ℝ) :
    (∑ k : Fin (n + 2), ((n + 1 : ℝ) - (k.val : ℝ)) * bernoulliCountMass (n + 1) p k * w k) =
      (n + 1 : ℝ) * (1 - p) * ∑ k : Fin (n + 1), bernoulliCountMass n p k * w k := by
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one, sub_self, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [bernoulliCountMass_backward_degree n k p (Nat.le_of_lt_succ k.isLt)]
  ring

private theorem binomialInterval_factorialMoment_le (n a b : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (n + 1 : ℝ) * binomialIntervalMass (n + 1) a b p * factorialSecondMoment (n + 1) a b p ≤
      (n : ℝ) * (firstMoment (n + 1) a b p) ^ 2 := by
  let w := fun k : Fin (n + 1) => bernoulliCountMass n p k
  let A := ∑ k : Fin (n + 1), w k * intervalMask a b k
  let A' := ∑ k : Fin (n + 1), w k * intervalMask a b (k.val + 1)
  let H := ∑ k : Fin (n + 1), w k * intervalMask a b k * k.val
  let H' := ∑ k : Fin (n + 1), w k * intervalMask a b (k.val + 1) * k.val
  let M := binomialIntervalMass (n + 1) a b p
  let W := firstMoment (n + 1) a b p
  let U := factorialSecondMoment (n + 1) a b p
  have hA : W = (n + 1 : ℝ) * p * A' := by
    dsimp [W, firstMoment, binomialIntervalMoment, A', w]
    rw [← binomialMass_success_moment n p (intervalMask a b)]
    simp only [mul_comm, mul_assoc]
  have hH : U = (n + 1 : ℝ) * p * H' := by
    dsimp [U, factorialSecondMoment, binomialIntervalMoment, H', w]
    calc
      _ = ∑ k : Fin (n + 2), (k.val : ℝ) * bernoulliCountMass (n + 1) p k *
          (intervalMask a b k * ((k.val : ℝ) - 1)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [binomialMass_success_moment n p (fun k => intervalMask a b k * ((k : ℝ) - 1))]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
  have hB : (n + 1 : ℝ) * M - W = (n + 1 : ℝ) * (1 - p) * A := by
    dsimp [M, W, firstMoment, binomialIntervalMass, binomialIntervalMoment, A, w]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← binomialMass_failure_moment n p (intervalMask a b)]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hK : (n : ℝ) * W - U = (n + 1 : ℝ) * (1 - p) * H := by
    dsimp [W, U, firstMoment, factorialSecondMoment, binomialIntervalMoment, H, w]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ k : Fin (n + 2), ((n + 1 : ℝ) - (k.val : ℝ)) * bernoulliCountMass (n + 1) p k *
          (intervalMask a b k * (k.val : ℝ)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [binomialMass_failure_moment n p (fun k => intervalMask a b k * (k : ℝ))]
        simp only [mul_assoc]
  have hcross : H' * A ≤ A' * H := shiftedInterval_weightedMean_le w
    (fun k => bernoulliCountMass_nonneg n hp hp' k) a b
  have hprod : U * ((n + 1 : ℝ) * M - W) ≤ W * ((n : ℝ) * W - U) := by
    rw [hB, hK, hH, hA]
    have h := mul_le_mul_of_nonneg_left hcross
      (show 0 ≤ ((n + 1 : ℝ) * p) * ((n + 1 : ℝ) * (1 - p)) by positivity)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  change (n + 1 : ℝ) * M * U ≤ (n : ℝ) * W ^ 2
  nlinarith only [hprod]

private theorem hasDerivAt_binomialIntervalMoment (n a b : ℕ) (f : ℕ → ℝ) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) :
    HasDerivAt (binomialIntervalMoment n a b f)
      ((binomialIntervalMoment n a b (fun k => (k : ℝ) * f k) p -
        (n : ℝ) * p * binomialIntervalMoment n a b f p) / (p * (1 - p))) p := by
  have h := HasDerivAt.sum fun (k : Fin (n + 1)) (_ : k ∈ Finset.univ) =>
    (hasDerivAt_bernoulliCountMass n k hp hp' (Nat.le_of_lt_succ k.isLt)).mul_const
      (intervalMask a b k * f k)
  have he : (∑ k : Fin (n + 1), fun t => bernoulliCountMass n t k * (intervalMask a b k * f k)) =
      binomialIntervalMoment n a b f := by
    funext t
    simp only [Finset.sum_apply, binomialIntervalMoment, mul_assoc]
  rw [he] at h
  have he' : (∑ k : Fin (n + 1), bernoulliCountMass n p k *
      (((k.val : ℝ) - n * p) / (p * (1 - p))) * (intervalMask a b k * f k)) =
      (binomialIntervalMoment n a b (fun k => (k : ℝ) * f k) p -
        (n : ℝ) * p * binomialIntervalMoment n a b f p) / (p * (1 - p)) := by
    unfold binomialIntervalMoment
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact he' ▸ h

private theorem hasDerivAt_intervalMass (n a b : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    HasDerivAt (binomialIntervalMass n a b)
      ((firstMoment n a b p - (n : ℝ) * p * binomialIntervalMass n a b p) / (p * (1 - p))) p := by
  simpa [binomialIntervalMass, firstMoment] using
    hasDerivAt_binomialIntervalMoment n a b (fun _ => 1) hp hp'

private theorem hasDerivAt_firstMoment (n a b : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    HasDerivAt (firstMoment n a b)
      ((factorialSecondMoment n a b p + firstMoment n a b p - (n : ℝ) * p * firstMoment n a b p) /
        (p * (1 - p))) p := by
  have h := hasDerivAt_binomialIntervalMoment n a b (fun k => (k : ℝ)) hp hp'
  have he : binomialIntervalMoment n a b (fun k => (k : ℝ) * (k : ℝ)) p =
      factorialSecondMoment n a b p + firstMoment n a b p := by
    simp only [factorialSecondMoment, firstMoment, binomialIntervalMoment]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he] at h
  exact h

private theorem hasDerivAt_intervalMean (n a b : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hM : 0 < binomialIntervalMass n a b p) :
    HasDerivAt (fun t => firstMoment n a b t / binomialIntervalMass n a b t)
      ((factorialSecondMoment n a b p / binomialIntervalMass n a b p +
        firstMoment n a b p / binomialIntervalMass n a b p -
        (firstMoment n a b p / binomialIntervalMass n a b p) ^ 2) / (p * (1 - p))) p := by
  have h := (hasDerivAt_firstMoment n a b hp hp').div (hasDerivAt_intervalMass n a b hp hp') hM.ne'
  convert h using 1 <;> try rfl
  field_simp [hM.ne', hp.ne', (sub_pos.mpr hp').ne']
  ring

private theorem hasDerivAt_intervalLog (n a b : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hM : 0 < binomialIntervalMass n a b p) :
    HasDerivAt (fun t => Real.log (binomialIntervalMass n a b t))
      ((firstMoment n a b p / binomialIntervalMass n a b p - (n : ℝ) * p) / (p * (1 - p))) p := by
  have h := (hasDerivAt_intervalMass n a b hp hp').log hM.ne'
  convert h using 1
  field_simp [hM.ne', hp.ne', (sub_pos.mpr hp').ne']

private theorem hasDerivAt_intervalScore (n a b : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hM : 0 < binomialIntervalMass n a b p) :
    HasDerivAt (fun t => (firstMoment n a b t / binomialIntervalMass n a b t - (n : ℝ) * t) /
      (t * (1 - t)))
      ((factorialSecondMoment n a b p / binomialIntervalMass n a b p -
        (firstMoment n a b p / binomialIntervalMass n a b p) ^ 2 +
        2 * p * (firstMoment n a b p / binomialIntervalMass n a b p) - (n : ℝ) * p ^ 2) /
        (p * (1 - p)) ^ 2) p := by
  have hf : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) p := by
    simpa using (hasDerivAt_id p).const_mul (n : ℝ)
  have hg : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * p) p := by
    have hh : HasDerivAt (fun t : ℝ => 1 - t) (-1) p := by
      exact HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id p)
    have h := (hasDerivAt_id p).mul hh
    convert h using 1 <;> try rfl
    simp only [id_eq]
    ring
  have h := ((hasDerivAt_intervalMean n a b hp hp' hM).sub hf).div hg
    (mul_ne_zero hp.ne' (sub_pos.mpr hp').ne')
  convert h using 1 <;> try rfl
  simp only [Pi.sub_apply]
  field_simp [hM.ne', hp.ne', (sub_pos.mpr hp').ne']
  ring

/-- The likelihood of each feasible binomial count interval is log-concave
throughout the open domain of success probabilities. -/
theorem binomialIntervalMass_log_concave {n a b : ℕ} (hn : 0 < n) (hab : a ≤ b) (han : a ≤ n) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun p => Real.log (binomialIntervalMass n a b p)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let S := Ioo (0 : ℝ) 1
  let M := binomialIntervalMass (n + 1) a b
  let L := fun p => Real.log (M p)
  let W := firstMoment (n + 1) a b
  let U := factorialSecondMoment (n + 1) a b
  let score : ℝ → ℝ := fun p => (W p / M p - ((n + 1 : ℕ) : ℝ) * p) / (p * (1 - p))
  let dscore : ℝ → ℝ := fun p => (U p / M p - (W p / M p) ^ 2 +
    2 * p * (W p / M p) - ((n + 1 : ℕ) : ℝ) * p ^ 2) / (p * (1 - p)) ^ 2
  have hm (p : ℝ) (hp : p ∈ S) : 0 < M p := binomialIntervalMass_pos hab han hp.1 hp.2
  have hl (p : ℝ) (hp : p ∈ S) : HasDerivAt L (score p) p :=
    hasDerivAt_intervalLog (n + 1) a b hp.1 hp.2 (hm p hp)
  have hd (p : ℝ) (hp : p ∈ S) : HasDerivAt score (dscore p) p :=
    hasDerivAt_intervalScore (n + 1) a b hp.1 hp.2 (hm p hp)
  have hd₀ (p : ℝ) (hp : p ∈ S) : dscore p ≤ 0 := by
    have hM := hm p hp
    have hnR : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hU : ((n + 1 : ℕ) : ℝ) * M p * U p ≤ n * (W p) ^ 2 := by
      simpa [M, U, W] using binomialInterval_factorialMoment_le n a b hp.1.le hp.2.le
    have hV : U p / M p ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) * (W p / M p) ^ 2 := by
      field_simp [hM, hnR]
      nlinarith only [hU]
    dsimp [dscore]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hnE : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    have he : (n : ℝ) / ((n + 1 : ℕ) : ℝ) * (W p / M p) ^ 2 - (W p / M p) ^ 2 +
        2 * p * (W p / M p) - ((n + 1 : ℕ) : ℝ) * p ^ 2 =
        -((W p / M p - ((n + 1 : ℕ) : ℝ) * p) ^ 2) / ((n + 1 : ℕ) : ℝ) := by
      field_simp [hM.ne', hnR.ne']
      rw [hnE]
      ring
    linarith only [hV, he, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (sq_nonneg (W p / M p - ((n + 1 : ℕ) : ℝ) * p))) hnR.le]
  have hS : Convex ℝ S := convex_Ioo _ _
  have hi : interior S = S := isOpen_Ioo.interior_eq
  have hanti : AntitoneOn score S := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := dscore) hS
    · exact fun p hp => (hd p hp).continuousAt.continuousWithinAt
    · rw [hi]
      exact fun p hp => (hd p hp).hasDerivWithinAt
    · rw [hi]
      exact hd₀
  apply AntitoneOn.concaveOn_of_deriv hS (f := L)
  · exact fun p hp => (hl p hp).continuousAt.continuousWithinAt
  · rw [hi]
    exact fun p hp => (hl p hp).differentiableAt.differentiableWithinAt
  · rw [hi]
    intro x hx y hy hxy
    rw [(hl x hx).deriv, (hl y hy).deriv]
    exact hanti hx hy hxy

end FormalDP
end
