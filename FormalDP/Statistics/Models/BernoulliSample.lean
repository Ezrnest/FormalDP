import FormalDP.Probability.IID
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential

/-! The finite Bernoulli experiment and its polynomial count weights. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP

/-- The Bernoulli sample law with success probability `p`. -/
def bernoulliSampleLaw (n : ℕ) (p : Icc (0 : ℝ) 1) : Measure (Dataset Bool n) :=
  iidLaw (bernoulliMeasure true false p) n

instance bernoulliSampleLaw_isProbability (n : ℕ) (p : Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliSampleLaw n p) := by
  unfold bernoulliSampleLaw
  infer_instance

/-- The count of positive signs encoded by true bits. -/
def bernoulliPositiveCount {n : ℕ} (S : Dataset Bool n) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i => S i = true).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le (s := Finset.univ) (fun i => S i = true))⟩

/-- Polynomial weights of the count experiment, defined on all real parameters
so their derivative is expressed using ordinary real calculus. -/
def bernoulliCountMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

theorem bernoulliCountMass_nonneg (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    0 ≤ bernoulliCountMass n p k := by
  unfold bernoulliCountMass
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem bernoulliCountMass_pos (n : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (k : ℕ) (hk : k ≤ n) : 0 < bernoulliCountMass n p k := by
  unfold bernoulliCountMass
  exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hk) (pow_pos hp _))
    (pow_pos (sub_pos.mpr hp') _)

theorem bernoulliCountMass_sum (n : ℕ) (p : ℝ) :
    (∑ k : Fin (n + 1), bernoulliCountMass n p k) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at h
  convert h using 1
  exact Finset.sum_congr rfl fun k _ => by unfold bernoulliCountMass; ring

theorem bernoulliCountMass_succ_degree (n k : ℕ) (p : ℝ) :
    (k + 1 : ℝ) * bernoulliCountMass (n + 1) p (k + 1) =
      (n + 1 : ℝ) * p * bernoulliCountMass n p k := by
  have hc : (n + 1 : ℝ) * (n.choose k : ℝ) =
      ((n + 1).choose (k + 1) : ℝ) * (k + 1 : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold bernoulliCountMass
  rw [Nat.add_sub_add_right, pow_succ]
  calc
    _ = (((n + 1).choose (k + 1) : ℝ) * (k + 1)) *
        (p ^ k * p * (1 - p) ^ (n - k)) := by ring
    _ = _ := by rw [← hc]; ring

theorem bernoulliCountMass_firstMoment (n : ℕ) (p : ℝ) :
    (∑ k : Fin (n + 1), (k.val : ℝ) * bernoulliCountMass n p k) = n * p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one]
    simp_rw [bernoulliCountMass_succ_degree, ← Finset.mul_sum, bernoulliCountMass_sum, mul_one]

private theorem bernoulliCountMass_secondMoment (n : ℕ) (p : ℝ) :
    (∑ k : Fin (n + 1), (k.val : ℝ) ^ 2 * bernoulliCountMass n p k) =
      n * p * (1 - p) + (n * p) ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add,
      Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hk (k : Fin (n + 1)) :
        ((k.val : ℝ) + 1) ^ 2 * bernoulliCountMass (n + 1) p (k.val + 1) =
          ((n + 1 : ℝ) * p) *
            ((k.val : ℝ) * bernoulliCountMass n p k + bernoulliCountMass n p k) := by
      rw [pow_two, mul_assoc, bernoulliCountMass_succ_degree]
      ring
    simp_rw [hk, ← Finset.mul_sum, Finset.sum_add_distrib, bernoulliCountMass_firstMoment,
      bernoulliCountMass_sum]
    ring

/-- Exponential second moment of a binomial count. The tilt is itself
binomial, so the bound uses its first two moments and works at both endpoints. -/
theorem bernoulliCountMass_weightedSecondMoment_le (n : ℕ) {p z : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hz : 1 ≤ z) :
    (∑ k : Fin (n + 1), (k.val : ℝ)^2 * bernoulliCountMass n p k * z ^ k.val) ≤
      ((n : ℝ) * p * z + ((n : ℝ) * p * z)^2) * Real.exp ((n : ℝ) * p * (z - 1)) := by
  let B := 1 + p * (z - 1)
  let q := p * z / B
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg hp (sub_nonneg.mpr hz))
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hpz : 0 ≤ p * z := mul_nonneg hp (zero_le_one.trans hz)
  have hq : 0 ≤ q := div_nonneg hpz hB.le
  have ht : 1 - q = (1 - p) / B := by
    apply (eq_div_iff hB.ne').mpr
    rw [show q = p * z / B by rfl, sub_mul, one_mul, div_mul_cancel₀ _ hB.ne']
    dsimp [B]; ring
  have hq1 : q ≤ 1 := by linarith [div_nonneg (sub_nonneg.mpr hp1) hB.le]
  have htilt (k : Fin (n + 1)) :
      bernoulliCountMass n p k * z ^ k.val = B ^ n * bernoulliCountMass n q k := by
    have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    unfold bernoulliCountMass
    rw [ht, show q = p * z / B by rfl, div_pow, div_pow, mul_pow]
    have hpow : B ^ k.val * B ^ (n - k.val) = B ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [← hpow]
    field_simp [hB.ne']
  calc
    _ = B ^ n * (∑ k : Fin (n + 1), (k.val : ℝ)^2 * bernoulliCountMass n q k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc, htilt]
      ring
    _ = B ^ n * ((n : ℝ) * q * (1 - q) + ((n : ℝ) * q)^2) := by
      rw [bernoulliCountMass_secondMoment]
    _ ≤ _ := by
      have hqz : q ≤ p * z := (div_le_self hpz hB1)
      have hnq : (n : ℝ) * q ≤ (n : ℝ) * p * z := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hqz (Nat.cast_nonneg n)
      have hterm : (n : ℝ) * q * (1 - q) + ((n : ℝ) * q)^2 ≤
          (n : ℝ) * p * z + ((n : ℝ) * p * z)^2 := by
        apply add_le_add
        · exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans hnq
        · exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hnq
      have hBn : B ^ n ≤ Real.exp ((n : ℝ) * p * (z - 1)) := by
        rw [mul_assoc, Real.exp_nat_mul]
        apply pow_le_pow_left₀ hB.le _ _
        dsimp [B]
        linarith [Real.add_one_le_exp (p * (z - 1))]
      rw [mul_comm _ (Real.exp _)]
      exact mul_le_mul hBn hterm (by positivity) (by positivity)

theorem bernoulliCountMass_centered_secondMoment (n : ℕ) (p : ℝ) :
    (∑ k : Fin (n + 1), ((k.val : ℝ) - n * p) ^ 2 * bernoulliCountMass n p k) =
      n * p * (1 - p) := by
  have hk (k : Fin (n + 1)) :
      ((k.val : ℝ) - n * p) ^ 2 * bernoulliCountMass n p k =
        (k.val : ℝ) ^ 2 * bernoulliCountMass n p k -
          (2 * n * p) * ((k.val : ℝ) * bernoulliCountMass n p k) +
          (n * p) ^ 2 * bernoulliCountMass n p k := by ring
  simp_rw [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    bernoulliCountMass_secondMoment, bernoulliCountMass_firstMoment, bernoulliCountMass_sum]
  ring

/-- Lowering the number of trials in the failure part of the binomial weight. -/
theorem bernoulliCountMass_backward_degree (n k : ℕ) (p : ℝ) (hk : k ≤ n) :
    (n + 1 - (k : ℝ)) * bernoulliCountMass (n + 1) p k =
      (n + 1 : ℝ) * (1 - p) * bernoulliCountMass n p k := by
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  have hc : ((n.choose k : ℕ) : ℝ) * (n + 1 : ℝ) =
      ((n + 1).choose k : ℝ) * (n + 1 - (k : ℝ)) := by
    have hc' : (n.choose k : ℝ) * ((n + 1 : ℕ) : ℝ) =
        ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    simpa only [Nat.cast_sub (show k ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one] using hc'
  unfold bernoulliCountMass
  rw [hsub, pow_succ]
  calc
    _ = ((n + 1).choose k * (n + 1 - (k : ℝ))) * (p ^ k * (1 - p) ^ (n - k) * (1 - p)) := by ring
    _ = _ := by rw [← hc]; ring

/-- Differentiation of a weighted binomial sum reduces to first differences. -/
theorem bernoulliCountMass_weightedDerivative (n : ℕ) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (a : ℕ → ℝ) :
    (∑ k : Fin (n + 2), bernoulliCountMass (n + 1) p k *
      (((k.val : ℝ) - (n + 1) * p) / (p * (1 - p))) * a k) =
      (n + 1 : ℝ) * ∑ k : Fin (n + 1), bernoulliCountMass n p k * (a (k.val + 1) - a k) := by
  have hq : (1 - p) ≠ 0 := (sub_pos.mpr hp').ne'
  have hterm (k : Fin (n + 2)) : bernoulliCountMass (n + 1) p k *
      (((k.val : ℝ) - (n + 1) * p) / (p * (1 - p))) * a k =
      (((k.val : ℝ) * bernoulliCountMass (n + 1) p k) * a k) / p -
      (((n + 1 - (k.val : ℝ)) * bernoulliCountMass (n + 1) p k) * a k) / (1 - p) := by
    field_simp
    ring
  have hadd : (∑ k : Fin (n + 2), (((k.val : ℝ) * bernoulliCountMass (n + 1) p k) * a k) / p) =
      (n + 1 : ℝ) * ∑ k : Fin (n + 1), bernoulliCountMass n p k * a (k.val + 1) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, zero_add, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    apply Finset.sum_congr rfl
    intro k _
    rw [bernoulliCountMass_succ_degree]
    field_simp
  have hsub : (∑ k : Fin (n + 2),
        (((n + 1 - (k.val : ℝ)) * bernoulliCountMass (n + 1) p k) * a k) / (1 - p)) =
      (n + 1 : ℝ) * ∑ k : Fin (n + 1), bernoulliCountMass n p k * a k := by
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one, sub_self,
      zero_mul, zero_div, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [bernoulliCountMass_backward_degree n k p (by omega)]
    field_simp
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, hadd, hsub]
  rw [mul_sub]

private theorem degree_mul_pow_pred (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (k : ℝ) * x ^ (k - 1) = k * x ^ k / x := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ, Nat.succ_sub_one]
    field_simp

/-- Differentiation of the polynomial weights gives the Bernoulli count score. -/
theorem hasDerivAt_bernoulliCountMass (n k : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hk : k ≤ n) : HasDerivAt (fun u => bernoulliCountMass n u k)
      (bernoulliCountMass n p k * (((k : ℝ) - n * p) / (p * (1 - p)))) p := by
  have hl : HasDerivAt (fun u : ℝ => u ^ k) (k * p ^ (k - 1)) p := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id p).fun_pow k
  have hd : HasDerivAt (fun u : ℝ => 1 - u) (-1) p := by
    exact HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id p)
  have hprod := HasDerivAt.mul (HasDerivAt.const_mul (n.choose k : ℝ) hl) (hd.fun_pow (n - k))
  have he : (n.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1)) * (1 - p) ^ (n - k) +
      (n.choose k : ℝ) * p ^ k * ((n - k : ℕ) * (1 - p) ^ (n - k - 1) * -1) =
      bernoulliCountMass n p k * (((k : ℝ) - n * p) / (p * (1 - p))) := by
    rw [degree_mul_pow_pred k hp.ne', degree_mul_pow_pred (n - k) (sub_pos.mpr hp').ne',
      Nat.cast_sub hk, bernoulliCountMass]
    field_simp [hp.ne', (sub_pos.mpr hp').ne']
    ring
  rw [he] at hprod
  exact hprod

/-- With the count fixed, each data vector has exactly the same input mass. -/
theorem bernoulliSampleLaw_singleton {n : ℕ} (p : Icc (0 : ℝ) 1) (S : Dataset Bool n) :
    bernoulliSampleLaw n p {S} = ENNReal.ofReal
      ((p.val : ℝ) ^ (bernoulliPositiveCount S).val *
        (1 - p.val) ^ (n - (bernoulliPositiveCount S).val)) := by
  classical
  rw [bernoulliSampleLaw, iidLaw, Measure.pi_singleton,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => S i = true)]
  have htrue : ∀ i ∈ Finset.univ.filter (fun i => S i = true),
      bernoulliMeasure true false p {S i} = ENNReal.ofReal p.val := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  have hfalse : ∀ i ∈ Finset.univ.filter (fun i => ¬S i = true),
      bernoulliMeasure true false p {S i} = ENNReal.ofReal (1 - p.val) := by
    intro i hi
    have hb : S i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    rw [hb, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    rfl
  rw [Finset.prod_congr rfl htrue, Finset.prod_congr rfl hfalse, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => S i = true)
  have hdiff : (Finset.univ.filter (fun i => ¬ S i = true)).card =
      n - (bernoulliPositiveCount S).val := by
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    change _ = n - (Finset.univ.filter (fun i => S i = true)).card
    omega
  rw [hdiff, ← ENNReal.ofReal_pow p.property.1, ← ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2),
    ← ENNReal.ofReal_mul (pow_nonneg p.property.1 _)]
  rfl

/-- The number of sign vectors with exactly `k` positives. -/
theorem bernoulliPositiveCount_fiber_card (n : ℕ) (k : Fin (n + 1)) :
    Fintype.card {S : Dataset Bool n // bernoulliPositiveCount S = k} = n.choose k := by
  classical
  let e : {S : Dataset Bool n // bernoulliPositiveCount S = k} ≃
      {A : Finset (Fin n) // A.card = k.val} :=
    { toFun := fun S => ⟨Finset.univ.filter (fun i => S.val i = true), congrArg Fin.val S.property⟩
      invFun := fun A => ⟨fun i => decide (i ∈ A.val), by
        apply Fin.ext
        change (Finset.univ.filter (fun i => decide (i ∈ A.val) = true)).card = k.val
        rw [show Finset.univ.filter (fun i => decide (i ∈ A.val) = true) = A.val by ext i; simp]
        exact A.property⟩
      left_inv := fun S => by
        apply Subtype.ext
        funext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases S.val i <;> simp
      right_inv := fun A => by
        apply Subtype.ext
        ext i
        simp }
  exact (Fintype.card_congr e).trans (by simp)

/-- Counting positives in the actual independent sample yields the binomial
probability at each allowed count. -/
theorem bernoulliSampleLaw_map_positiveCount_singleton {n : ℕ} (p : Icc (0 : ℝ) 1)
    (k : Fin (n + 1)) :
    ((bernoulliSampleLaw n p).map bernoulliPositiveCount) {k} =
      ENNReal.ofReal (bernoulliCountMass n p k) := by
  classical
  let A : Finset (Dataset Bool n) := Finset.univ.filter fun S => bernoulliPositiveCount S = k
  have hA : bernoulliPositiveCount ⁻¹' ({k} : Set (Fin (n + 1))) = (A : Set (Dataset Bool n)) := by
    ext S
    simp [A]
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), hA,
    ← sum_measure_singleton]
  have hs : A.card = n.choose k := by
    rw [← bernoulliPositiveCount_fiber_card n k]
    simp [A, Fintype.card_subtype]
  have he (S : Dataset Bool n) (hS : S ∈ A) :
      bernoulliSampleLaw n p {S} = ENNReal.ofReal (p.val ^ k.val * (1 - p.val) ^ (n - k.val)) := by
    rw [bernoulliSampleLaw_singleton, (Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl he, Finset.sum_const, hs, nsmul_eq_mul, bernoulliCountMass,
    show ((n.choose k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n.choose k) by exact (ENNReal.ofReal_natCast _).symm,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end FormalDP
end
