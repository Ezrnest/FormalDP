import FormalDP.Statistics.Models.BinomialTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Small changes in a Bernoulli parameter admit a one-step coupling of counts. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

private theorem binomialMass_le_exp_mul (n k : ℕ) {t q : ℝ}
    (ht : 0 ≤ t) (htq : t ≤ q) (hq : q ≤ 3 / 4) :
    bernoulliCountMass n t k ≤
      Real.exp (4 * (n : ℝ) * (q - t)) * bernoulliCountMass n q k := by
  have hqt : 0 ≤ q - t := sub_nonneg.mpr htq
  have hq₀ : 0 ≤ q := ht.trans htq
  have ht₁ : 0 ≤ 1 - t := by linarith
  have hq₁ : 0 ≤ 1 - q := by linarith
  have hl : 1 - t ≤ (1 - q) * Real.exp (4 * (q - t)) := by
    have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4 * (q - t))) hq₁
    have hm := mul_nonneg (show 0 ≤ 4 * (1 - q) - 1 by linarith) hqt
    calc
      _ ≤ (1 - q) * (4 * (q - t) + 1) := by nlinarith
      _ ≤ _ := hs
  have hpow : (1 - t) ^ (n - k) ≤
      (1 - q) ^ (n - k) * Real.exp (4 * (n : ℝ) * (q - t)) := by
    calc
      _ ≤ ((1 - q) * Real.exp (4 * (q - t))) ^ (n - k) :=
        pow_le_pow_left₀ ht₁ hl _
      _ = (1 - q) ^ (n - k) * Real.exp ((↑(n - k) : ℝ) * (4 * (q - t))) := by
        rw [mul_pow, Real.exp_nat_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hq₁ _)
        have hn : (↑(n - k) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
        nlinarith only [mul_le_mul_of_nonneg_right hn hqt]
  unfold bernoulliCountMass
  calc
    _ ≤ (n.choose k : ℝ) * q ^ k *
        ((1 - q) ^ (n - k) * Real.exp (4 * (n : ℝ) * (q - t))) := by
        gcongr
    _ = _ := by ring

private theorem binomialTailMass_flow_bound (n k : ℕ) {p q : ℝ}
    (hk : k ≤ n) (hp : 1 / 4 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3 / 4)
    (hwidth : (n + 1 : ℝ) * (q - p) ≤ 1 / 16) :
    0 ≤ binomialTailMass (n + 1) (k + 1) q - binomialTailMass (n + 1) (k + 1) p ∧
      binomialTailMass (n + 1) (k + 1) q - binomialTailMass (n + 1) (k + 1) p ≤
        bernoulliCountMass (n + 1) q (k + 1) := by
  rcases hpq.eq_or_lt with rfl | hpq
  · simpa using bernoulliCountMass_nonneg (n + 1) (by linarith : 0 ≤ p)
      (by linarith : p ≤ 1) (k + 1)
  have hderiv {t : ℝ} (ht : t ∈ Icc p q) :
      HasDerivAt (binomialTailMass (n + 1) (k + 1))
        ((n + 1 : ℝ) * bernoulliCountMass n t k) t := by
    have h₁ := ht.1
    have h₂ := ht.2
    simpa using hasDerivAt_binomialTailMass n (k + 1) (by omega) (by omega)
      (p := t) (by linarith) (by linarith)
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope (binomialTailMass (n + 1) (k + 1))
    (fun t => (n + 1 : ℝ) * bernoulliCountMass n t k) hpq
    (fun t ht => (hderiv ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv (Ioo_subset_Icc_self ht))
  have hgap : 0 < q - p := sub_pos.mpr hpq
  rw [eq_div_iff hgap.ne'] at hs
  rw [← hs]
  have ht₀ : 0 ≤ t := by linarith [ht.1]
  have ht₁ : t ≤ 1 := by linarith [ht.2]
  have hmass := bernoulliCountMass_nonneg n ht₀ ht₁ k
  constructor
  · positivity
  have hexp : Real.exp (4 * (n : ℝ) * (q - t)) ≤ 3 := by
    apply le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
    have hnt : (n : ℝ) * (q - t) ≤ (n + 1 : ℝ) * (q - p) := by
      apply mul_le_mul (by linarith) (by linarith [ht.1]) (by linarith [ht.2]) (by positivity)
    linarith
  have hqmass := bernoulliCountMass_nonneg n (by linarith : 0 ≤ q) (by linarith : q ≤ 1) k
  have hmass_le : bernoulliCountMass n t k ≤ 3 * bernoulliCountMass n q k :=
    (binomialMass_le_exp_mul n k ht₀ ht.2.le hq).trans
      (mul_le_mul_of_nonneg_right hexp hqmass)
  have hcoef : (n + 1 : ℝ) * (q - p) * 3 ≤ q := by linarith
  have hkcast : (k : ℝ) ≤ n := by exact_mod_cast hk
  calc
    _ = ((n + 1 : ℝ) * (q - p)) * bernoulliCountMass n t k := by ring
    _ ≤ ((n + 1 : ℝ) * (q - p)) * (3 * bernoulliCountMass n q k) :=
      mul_le_mul_of_nonneg_left hmass_le (by positivity)
    _ = ((n + 1 : ℝ) * (q - p) * 3) * bernoulliCountMass n q k := by ring
    _ ≤ q * bernoulliCountMass n q k := mul_le_mul_of_nonneg_right hcoef hqmass
    _ ≤ _ := by
      have he := bernoulliCountMass_succ_degree n k q
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hqmass' := bernoulliCountMass_nonneg (n + 1)
        (by linarith : 0 ≤ q) (by linarith : q ≤ 1) (k + 1)
      apply le_of_mul_le_mul_left _ hn
      calc
        _ = (k + 1 : ℝ) * bernoulliCountMass (n + 1) q (k + 1) := by
          rw [he]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hqmass'

private theorem binomialTailMass_succ_add (n k : ℕ) (p : ℝ) (hk : k ≤ n) :
    binomialTailMass n (k + 1) p + bernoulliCountMass n p k = binomialTailMass n k p := by
  let ki : Fin (n + 1) := ⟨k, by omega⟩
  unfold binomialTailMass
  have h : bernoulliCountMass n p k =
      ∑ j : Fin (n + 1), (if j = ki then bernoulliCountMass n p j else 0) := by
    simp [ki]
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = ki
  · subst j
    simp [ki]
  · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
    have hle : k + 1 ≤ j.val ↔ k ≤ j.val := by omega
    simp [hle, hj]

private theorem binomialTailMass_zero (n : ℕ) (p : ℝ) : binomialTailMass n 0 p = 1 := by
  simp [binomialTailMass, bernoulliCountMass_sum]

private theorem binomialTailMass_past (n k : ℕ) (p : ℝ) (hk : n < k) :
    binomialTailMass n k p = 0 := by
  unfold binomialTailMass
  have h (j : Fin (n + 1)) : ¬ k ≤ j.val := by have := j.isLt; omega
  simp [h]

/-- For shifts at most 1/(16n), the binomial CDFs interlace with one count
of slack. The equivalent upper-tail statement bounds all the mass that needs
to travel to the next count in a monotone coupling. -/
theorem binomialTailMass_neighbor_flow (n k : ℕ) (p q : Icc (0 : ℝ) 1)
    (hp : 1 / 4 ≤ (p : ℝ)) (hpq : (p : ℝ) ≤ q) (hq : (q : ℝ) ≤ 3 / 4)
    (hwidth : (n : ℝ) * ((q : ℝ) - p) ≤ 1 / 16) :
    0 ≤ binomialTailMass n (k + 1) q - binomialTailMass n (k + 1) p ∧
      binomialTailMass n (k + 1) q - binomialTailMass n (k + 1) p ≤
        bernoulliCountMass n q (k + 1) := by
  by_cases hk : k + 1 ≤ n
  · cases n with
    | zero => omega
    | succ n =>
      exact binomialTailMass_flow_bound n k (by omega) hp hpq hq (by simpa using hwidth)
  · rw [binomialTailMass_past _ _ _ (by omega), binomialTailMass_past _ _ _ (by omega), sub_self]
    exact ⟨le_rfl, bernoulliCountMass_nonneg n q.property.1 q.property.2 (k + 1)⟩

private def binomialNeighborFlow (n : ℕ) (p q : ℝ) (k : ℕ) : ℝ :=
  binomialTailMass n (k + 1) q - binomialTailMass n (k + 1) p

private def binomialNeighborWeight (n : ℕ) (p q : ℝ) (i j : Fin (n + 1)) : ℝ :=
  (if i = j then bernoulliCountMass n p i - binomialNeighborFlow n p q i else 0) +
    (if j.val = i.val + 1 then binomialNeighborFlow n p q i else 0)

private theorem binomialNeighborWeight_nonneg (n : ℕ) (p q : Icc (0 : ℝ) 1)
    (hp : 1 / 4 ≤ (p : ℝ)) (hpq : (p : ℝ) ≤ q) (hq : (q : ℝ) ≤ 3 / 4)
    (hwidth : (n : ℝ) * ((q : ℝ) - p) ≤ 1 / 16) (i j : Fin (n + 1)) :
    0 ≤ binomialNeighborWeight n p q i j := by
  have hi : i.val ≤ n := by have := i.isLt; omega
  have h₁ := binomialTailMass_succ_add n i p hi
  have h₂ := binomialTailMass_succ_add n i q hi
  have hdiag : 0 ≤ bernoulliCountMass n p i - binomialNeighborFlow n p q i := by
    unfold binomialNeighborFlow
    by_cases hzero : i.val = 0
    · rw [hzero, binomialTailMass_zero] at h₁ h₂
      have h := bernoulliCountMass_nonneg n q.property.1 q.property.2 0
      rw [hzero]
      linarith
    · have h := (binomialTailMass_neighbor_flow n (i.val - 1) p q hp hpq hq hwidth).2
      rw [show i.val - 1 + 1 = i.val by omega] at h
      linarith
  have hoff : 0 ≤ binomialNeighborFlow n p q i :=
    (binomialTailMass_neighbor_flow n i p q hp hpq hq hwidth).1
  unfold binomialNeighborWeight
  exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

private theorem binomialNeighborWeight_sum_right (n : ℕ) (p q : ℝ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), binomialNeighborWeight n p q i j = bernoulliCountMass n p i := by
  classical
  unfold binomialNeighborWeight
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hi : i.val + 1 ≤ n
  · let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hj (a : Fin (n + 1)) : a.val = i.val + 1 ↔ a = j :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_add_cancel]
  · have hj (a : Fin (n + 1)) : a.val ≠ i.val + 1 := by have := a.isLt; omega
    have hflow : binomialNeighborFlow n p q i = 0 := by
      unfold binomialNeighborFlow
      rw [binomialTailMass_past _ _ _ (by omega), binomialTailMass_past _ _ _ (by omega), sub_self]
    simp [hj, hflow]

private theorem binomialNeighborWeight_sum_left (n : ℕ) (p q : ℝ) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), binomialNeighborWeight n p q i j = bernoulliCountMass n q j := by
  classical
  unfold binomialNeighborWeight
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hj : j.val ≤ n := by have := j.isLt; omega
  have h₁ := binomialTailMass_succ_add n j p hj
  have h₂ := binomialTailMass_succ_add n j q hj
  by_cases hzero : j.val = 0
  · have hi (a : Fin (n + 1)) : j.val ≠ a.val + 1 := by omega
    rw [hzero, binomialTailMass_zero] at h₁ h₂
    simp only [hi, if_false, Finset.sum_const_zero, add_zero]
    rw [binomialNeighborFlow, hzero]
    linarith
  · let i : Fin (n + 1) := ⟨j.val - 1, by omega⟩
    have hi (a : Fin (n + 1)) : j.val = a.val + 1 ↔ a = i := by
      constructor
      · intro ha
        apply Fin.ext
        dsimp [i]
        omega
      · rintro rfl
        dsimp [i]
        omega
    simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, binomialNeighborFlow]
    have hi' : i.val + 1 = j.val := by dsimp [i]; omega
    rw [hi']
    linarith

private theorem exists_binomialCount_neighbor_coupling_ordered (n : ℕ) (p q : Icc (0 : ℝ) 1)
    (hp : 1 / 4 ≤ (p : ℝ)) (hpq : (p : ℝ) ≤ q) (hq : (q : ℝ) ≤ 3 / 4)
    (hwidth : (n : ℝ) * ((q : ℝ) - p) ≤ 1 / 16) :
    ∃ μ : Measure (Fin (n + 1) × Fin (n + 1)), IsProbabilityMeasure μ ∧
      μ.map Prod.fst = (bernoulliSampleLaw n p).map bernoulliPositiveCount ∧
      μ.map Prod.snd = (bernoulliSampleLaw n q).map bernoulliPositiveCount ∧
      ∀ᵐ z ∂μ, z.1.val ≤ z.2.val ∧ z.2.val ≤ z.1.val + 1 := by
  classical
  let W (z : Fin (n + 1) × Fin (n + 1)) := binomialNeighborWeight n p q z.1 z.2
  have hW (z) : 0 ≤ W z := binomialNeighborWeight_nonneg n p q hp hpq hq hwidth z.1 z.2
  have hsum : ∑ z, ENNReal.ofReal (W z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hW z), Fintype.sum_prod_type]
    simp only [W, binomialNeighborWeight_sum_right, bernoulliCountMass_sum, ENNReal.ofReal_one]
  let P := PMF.ofFintype (fun z => ENNReal.ofReal (W z)) hsum
  refine ⟨P.toMeasure, inferInstance, ?_, ?_, ?_⟩
  · apply Measure.ext_of_singleton
    intro i
    rw [PMF.toMeasure_map _ _ measurable_fst, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, bernoulliSampleLaw_map_positiveCount_singleton]
    simp only [P, PMF.ofFintype_apply]
    rw [Finset.sum_comm]
    rw [← binomialNeighborWeight_sum_right n p q i, ENNReal.ofReal_sum_of_nonneg (fun j _ => hW (i, j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [W]
    · intro x _ hx
      simp [Ne.symm hx]
  · apply Measure.ext_of_singleton
    intro j
    rw [PMF.toMeasure_map _ _ measurable_snd, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right, bernoulliSampleLaw_map_positiveCount_singleton]
    simp only [P, PMF.ofFintype_apply]
    rw [Finset.sum_comm]
    rw [← binomialNeighborWeight_sum_left n p q j, ENNReal.ofReal_sum_of_nonneg (fun i _ => hW (i, j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [W]
    · intro x _ hx
      simp [Ne.symm hx]
  · rw [ae_iff]
    let bad := (Finset.univ.filter fun z : Fin (n + 1) × Fin (n + 1) =>
        ¬ (z.1.val ≤ z.2.val ∧ z.2.val ≤ z.1.val + 1))
    have hbad : {z : Fin (n + 1) × Fin (n + 1) |
        ¬ (z.1.val ≤ z.2.val ∧ z.2.val ≤ z.1.val + 1)} = (bad : Set _) := by ext z; simp [bad]
    rw [hbad, ← sum_measure_singleton]
    apply Finset.sum_eq_zero
    intro z hz
    have hz' : ¬ (z.1.val ≤ z.2.val ∧ z.2.val ≤ z.1.val + 1) :=
      (Finset.mem_filter.mp hz).2
    have hne : z.1 ≠ z.2 := by rintro h; simp [h] at hz'
    have hnext : z.2.val ≠ z.1.val + 1 := by intro h; omega
    simp [P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      W, binomialNeighborWeight, hne, hnext]

/-- The genuine binomial count laws at nearby parameters have a joint law
supported on pairs whose counts differ by at most one. -/
theorem exists_binomialCount_neighbor_coupling (n : ℕ) (p q : Icc (0 : ℝ) 1)
    (hp : (p : ℝ) ∈ Icc (1 / 4) (3 / 4)) (hq : (q : ℝ) ∈ Icc (1 / 4) (3 / 4))
    (hwidth : (n : ℝ) * |(q : ℝ) - p| ≤ 1 / 16) :
    ∃ μ : Measure (Fin (n + 1) × Fin (n + 1)), IsProbabilityMeasure μ ∧
      μ.map Prod.fst = (bernoulliSampleLaw n p).map bernoulliPositiveCount ∧
      μ.map Prod.snd = (bernoulliSampleLaw n q).map bernoulliPositiveCount ∧
      ∀ᵐ z ∂μ, z.1.val ≤ z.2.val + 1 ∧ z.2.val ≤ z.1.val + 1 := by
  rcases le_total (p : ℝ) q with hpq | hqp
  · rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at hwidth
    obtain ⟨μ, hμ, hfst, hsnd, h⟩ := exists_binomialCount_neighbor_coupling_ordered n p q
      hp.1 hpq hq.2 hwidth
    exact ⟨μ, hμ, hfst, hsnd, h.mono (fun _ h => ⟨by omega, h.2⟩)⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqp)] at hwidth
    obtain ⟨μ, hμ, hfst, hsnd, h⟩ := exists_binomialCount_neighbor_coupling_ordered n q p
      hq.1 hqp hp.2 hwidth
    refine ⟨μ.map Prod.swap, (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance, ?_, ?_, ?_⟩
    · rwa [Measure.map_map measurable_fst measurable_swap]
    · rwa [Measure.map_map measurable_snd measurable_swap]
    · apply (ae_map_iff measurable_swap.aemeasurable MeasurableSet.of_discrete).2
      exact h.mono fun z h => by
        change z.2.val ≤ z.1.val + 1 ∧ z.1.val ≤ z.2.val + 1
        exact ⟨h.2, by omega⟩

end FormalDP
