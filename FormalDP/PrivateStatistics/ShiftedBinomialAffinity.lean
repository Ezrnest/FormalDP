import FormalDP.PrivateStatistics.ShiftedBinomialLikelihood
import FormalDP.Probability.Counts

/-! The full affinity profile of the public random-offset binomial quantizer. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP

private theorem binomialEventMass_eq_countLaw (n : ℕ) (p : Icc (0:ℝ) 1)
    (E : ℕ → Prop) [DecidablePred E] :
    (iidCountLaw (bernoulliMeasure true false p) n).real {j | E (j.val true)} =
      ∑ k : Fin (n + 1), bernoulliCountMass n p k * (if E k.val then 1 else 0) := by
  classical
  have hset : {j : Fin (n + 1) | E j.val} =
      (↑(Finset.univ.filter fun j : Fin (n + 1) => E j.val) : Set (Fin (n + 1))) := by
    ext j
    simp
  have hproj (S : Dataset Bool n) :
      (datasetCountProfile S).val true = (bernoulliPositiveCount S).val := by
    simp [datasetCountProfile, datasetCounts, bernoulliPositiveCount, Fintype.card_subtype]
  have he : (iidCountLaw (bernoulliMeasure true false p) n) {j | E (j.val true)} =
      ((bernoulliSampleLaw n p).map bernoulliPositiveCount) {j | E j.val} := by
    rw [iidCountLaw, bernoulliSampleLaw, Measure.map_apply (measurable_of_countable _)
      (Set.to_countable _).measurableSet, Measure.map_apply (measurable_of_countable _)
      (Set.to_countable _).measurableSet]
    congr 1
    ext S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hproj]
  rw [measureReal_def, he, hset, ← sum_measure_singleton]
  simp_rw [bernoulliSampleLaw_map_positiveCount_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (s := Finset.univ.filter fun j : Fin (n + 1) => E j.val)
    (f := fun j : Fin (n + 1) => bernoulliCountMass n p j)
    (fun j _ => bernoulliCountMass_nonneg n p.property.1 p.property.2 j), ENNReal.toReal_ofReal,
    Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  · exact Finset.sum_nonneg (fun j _ => bernoulliCountMass_nonneg n p.property.1 p.property.2 j)

private theorem binomialEventMass_hoeffding (n : ℕ) (p : Icc (0:ℝ) 1)
    (E : ℕ → Prop) [DecidablePred E] {t : ℝ} (ht : 0 ≤ t) (dir : Bool)
    (hE : ∀ j, E j → t ≤ (if dir then (j:ℝ) - (n:ℝ) * p else (n:ℝ) * p - j)) :
    ∑ k : Fin (n + 1), bernoulliCountMass n p k * (if E k.val then 1 else 0) ≤
      Real.exp (-2 * t^2 / (n:ℝ)) := by
  let P := bernoulliMeasure true false p
  have hp : P.real {true} = p.val := by
    classical
    simp [P, bernoulliMeasure_real_apply p (measurableSet_singleton true)]
  have h := iidCountLaw_subgaussian P n true
  rw [hp] at h
  have he : -t ^ 2 / (2 * (((n : ℝ≥0) / 4 : ℝ≥0) : ℝ)) = -2 * t ^ 2 / (n : ℝ) := by
    push_cast
    ring
  rw [← binomialEventMass_eq_countLaw n p E, ← he]
  cases dir
  · refine (measureReal_mono (μ := iidCountLaw P n) (s₁ := {j | E (j.val true)}) (s₂ := {j : DatasetCountProfile Bool n |
      t ≤ -((j.val true:ℝ) - (n:ℝ)*p)}) ?_).trans (h.neg.measure_ge_le ht)
    intro j hj
    simpa [neg_sub] using hE (j.val true) hj
  · refine (measureReal_mono (μ := iidCountLaw P n) (s₁ := {j | E (j.val true)}) (s₂ := {j : DatasetCountProfile Bool n |
      t ≤ (j.val true:ℝ) - (n:ℝ)*p}) ?_).trans (h.measure_ge_le ht)
    intro j hj
    simpa only [Set.mem_ofPred_eq, if_true] using hE (j.val true) hj

private theorem exists_visible_threshold_near (v : Fin L) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : ℕ, x ≤ (k : ℝ) ∧ (k : ℝ) ≤ x + L ∧ (k + v.val) % L = 0 := by
  have hL : 0 < L := by have := v.isLt; omega
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  let b := ⌈(x + (v.val:ℝ)) / (L:ℝ)⌉₊
  have hb : x + v.val ≤ (b:ℝ) * L :=
    (div_le_iff₀ hL₀).mp (Nat.le_ceil _)
  have hb' : (b:ℝ) * L < x + v.val + L := by
    have h := Nat.ceil_lt_add_one
      (show 0 ≤ (x + (v.val:ℝ)) / (L:ℝ) from div_nonneg (by positivity) hL₀.le)
    calc
      _ < ((x + (v.val:ℝ)) / (L:ℝ) + 1) * L := mul_lt_mul_of_pos_right h hL₀
      _ = _ := by field_simp
  have hvR : (v.val:ℝ) ≤ (b:ℝ) * L := by linarith only [hx, hb]
  have hv : v.val ≤ b * L := by exact_mod_cast hvR
  refine ⟨b * L - v.val, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hv, Nat.cast_mul]; linarith only [hb]
  · rw [Nat.cast_sub hv, Nat.cast_mul]; linarith only [hb']
  · rw [Nat.sub_add_cancel hv, Nat.mul_mod_left]

private theorem finiteAffinity_le_binaryAffinity {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a)
    (hPs : ∑ a, P a = 1) (hQs : ∑ a, Q a = 1)
    (E : α → Prop) [DecidablePred E]
    (r : ℝ) (hr : 0 ≤ r)
    (hPE : (∑ a : α, P a * (if E a then 1 else 0)) ≤ r)
    (hQE : (∑ a : α, Q a * (if E a then 0 else 1)) ≤ r) :
    ∑ a : α, Real.sqrt (P a * Q a) ≤ 2 * Real.sqrt r := by
  let s := Finset.univ.filter E
  let z := Finset.univ.filter (fun a => ¬ E a)
  have he : (∑ a : α, Real.sqrt (P a * Q a)) =
      (∑ a ∈ s, Real.sqrt (P a * Q a)) + (∑ a ∈ z, Real.sqrt (P a * Q a)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ E _).symm
  have hs : (∑ a ∈ s, P a) ≤ r := by
    rw [Finset.sum_filter]
    convert hPE using 2
    rename_i a _
    split_ifs <;> simp
  have hz : (∑ a ∈ z, Q a) ≤ r := by
    rw [Finset.sum_filter]
    convert hQE using 2
    rename_i a _
    by_cases h : E a <;> simp [h]
  have hcs (S : Finset α) : (∑ a ∈ S, Real.sqrt (P a * Q a))^2 ≤
      (∑ a ∈ S, P a) * (∑ a ∈ S, Q a) := by
    simp_rw [Real.sqrt_mul (hP _)]
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun a => Real.sqrt (P a)) (fun a => Real.sqrt (Q a))
    simpa only [Real.sq_sqrt (hP _), Real.sq_sqrt (hQ _)] using h
  have hup (S : Finset α) (hPS : (∑ a ∈ S, P a) ≤ r ∨ (∑ a ∈ S, Q a) ≤ r) :
      (∑ a ∈ S, Real.sqrt (P a * Q a)) ≤ Real.sqrt r := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hr]
    apply (hcs S).trans
    have hp : (∑ a ∈ S, P a) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hP a)).trans_eq hPs
    have hq : (∑ a ∈ S, Q a) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hQ a)).trans_eq hQs
    rcases hPS with h | h
    · simpa only [mul_one] using mul_le_mul h hq (Finset.sum_nonneg (fun a _ => hQ a)) hr
    · simpa only [one_mul] using mul_le_mul hp h (Finset.sum_nonneg (fun a _ => hQ a)) (by norm_num : (0:ℝ) ≤ 1)
  rw [he, two_mul]
  exact add_le_add (hup s (Or.inl hs)) (hup z (Or.inr hz))

/-- Direct Hoeffding affinity bound once the mean count gap exceeds four bin widths. -/
theorem shiftedBinomialAffinity_large_gap {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hΔ : 4 * (L:ℝ) ≤ (n:ℝ) * (q - p)) :
    shiftedBinomialAffinity n L p q ≤ 2 * Real.exp (-(n:ℝ) * (q-p)^2 / 16) := by
  let ν := (n:ℝ) * (q-p)
  let h := (n:ℝ) * (p+q) / 2
  let t := ν / 4
  let r := Real.exp (-2 * t^2 / (n:ℝ))
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hp₁ := hpq.trans hq
  have hq₀ := hp.trans hpq
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have ht : 0 ≤ t := by dsimp [t, ν]; positivity
  have hp' : h = (n:ℝ) * p + ν / 2 := by dsimp [h, ν]; ring
  have hq' : h = (n:ℝ) * q - ν / 2 := by dsimp [h, ν]; ring
  have hv (v : Fin L) : shiftedBinomialConditionalAffinity n p q v ≤
      2 * Real.exp (-(n:ℝ) * (q-p)^2 / 16) := by
    obtain ⟨k, hk, hk', hmod⟩ := exists_visible_threshold_near v (show 0 ≤ h by
      dsimp [h]; positivity)
    let E (b : Fin (n+1)) := (k + v.val) / L ≤ b.val
    let P (b : Fin (n+1)) := shiftedBinomialBinMass n p v b
    let Q (b : Fin (n+1)) := shiftedBinomialBinMass n q v b
    have hPE : (∑ b : Fin (n+1), P b * (if E b then 1 else 0)) ≤ r := by
      dsimp only [P, E]
      rw [shiftedBinomialBinMass_visible_tail n k p v hmod]
      exact binomialEventMass_hoeffding n ⟨p, hp, hp₁⟩ (fun j => k ≤ j) ht true (by
        intro j hj
        have hj' : (k:ℝ) ≤ j := by exact_mod_cast hj
        dsimp [t, ν] at *
        linarith only [hp', hk, hj', hΔ, hL₀])
    have hQE : (∑ b : Fin (n+1), Q b * (if E b then 0 else 1)) ≤ r := by
      have hsum : (∑ b : Fin (n+1), Q b * (if E b then 0 else 1)) =
        ∑ j : Fin (n+1), bernoulliCountMass n q j * (if j.val < k then 1 else 0) := by
        have hbin : (∑ b : Fin (n+1), Q b * (if E b then 0 else 1)) +
            binomialTailMass n k q = 1 := by
          rw [← shiftedBinomialBinMass_visible_tail n k q v hmod, ← Finset.sum_add_distrib]
          calc
            _ = ∑ b : Fin (n+1), Q b := by
              apply Finset.sum_congr rfl
              intro b _
              change Q b * (if E b then 0 else 1) + Q b * (if E b then 1 else 0) = Q b
              by_cases hb : E b <;> simp [hb]
            _ = _ := shiftedBinomialBinMass_total n q v
        have hcount : (∑ j : Fin (n+1), bernoulliCountMass n q j * (if j.val < k then 1 else 0)) +
            binomialTailMass n k q = 1 := by
          rw [binomialTailMass, ← Finset.sum_add_distrib]
          calc
            _ = ∑ j : Fin (n+1), bernoulliCountMass n q j := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hj : j.val < k
              · simp [hj, Nat.not_le_of_lt hj]
              · simp [hj, Nat.le_of_not_lt hj]
            _ = _ := bernoulliCountMass_sum n q
        linarith only [hbin, hcount]
      rw [hsum]
      exact binomialEventMass_hoeffding n ⟨q, hq₀, hq⟩ (fun j => j < k) ht false (by
        intro j hj
        have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj.le
        dsimp [t, ν] at *
        linarith only [hq', hk', hj', hΔ, hL₀])
    have hcs := finiteAffinity_le_binaryAffinity P Q (fun b => shiftedBinomialBinMass_nonneg n hp hp₁ v b)
      (fun b => shiftedBinomialBinMass_nonneg n hq₀ hq v b)
      (shiftedBinomialBinMass_total n p v) (shiftedBinomialBinMass_total n q v) E r (Real.exp_nonneg _) hPE hQE
    change shiftedBinomialConditionalAffinity n p q v ≤ 2 * Real.sqrt r at hcs
    convert hcs using 1
    congr 1
    symm
    have he : r = Real.exp (-(n:ℝ) * (q-p)^2 / 16)^2 := by
      rw [pow_two, ← Real.exp_add]
      apply congrArg Real.exp
      dsimp [r, t, ν]
      field_simp
      ring
    rw [he, Real.sqrt_sq (Real.exp_nonneg _)]
  apply (div_le_iff₀ hL₀).mpr
  calc
    _ ≤ ∑ _ : Fin L, 2 * Real.exp (-(n:ℝ) * (q-p)^2 / 16) :=
      Finset.sum_le_sum (fun v _ => hv v)
    _ = _ := by simp [mul_comm]

/-- Exponential separation of the joint affinity at all positive widths. -/
theorem shiftedBinomialAffinity_profile_exponential :
    ∃ C > (0:ℝ), ∀ (n L : ℕ), 0 < n → 0 < L →
      ∀ p q : ℝ, 1/4 ≤ p → p ≤ q → q ≤ 3/4 →
        shiftedBinomialAffinity n L p q ≤ Real.exp (-C * shiftedBinomialProfile n L (q-p)) := by
  obtain ⟨c, hc, hdeficit⟩ := shiftedBinomialAffinity_profile_gap
  let C := min (c/32) (1/32)
  refine ⟨C, lt_min (by positivity) (by norm_num), ?_⟩
  intro n L hn hL p q hp hpq hq
  let x := q - p
  let ψ := shiftedBinomialProfile n L x
  have hx : 0 ≤ x := sub_nonneg.mpr hpq
  have hψ := shiftedBinomialProfile_nonneg n L hx
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hlarge : 32 ≤ ψ
  · have hw : 4 * (L:ℝ) ≤ (n:ℝ) * x := by
      have := (le_div_iff₀ hL₀).1 (hlarge.trans (min_le_right _ _))
      nlinarith only [this, hL₀]
    have hψn : ψ ≤ (n:ℝ)*x^2 := calc
      _ ≤ (n:ℝ)*min 1 (Real.sqrt (n:ℝ)/(L:ℝ))*x^2 := min_le_left _ _
      _ ≤ (n:ℝ)*1*x^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hnR.le) (sq_nonneg _)
      _ = _ := by ring
    have hE : 2 ≤ Real.exp (ψ/32) :=
      (show 2 ≤ ψ/32+1 by linarith only [hlarge]).trans (Real.add_one_le_exp _)
    calc
      _ ≤ 2 * Real.exp (-(n:ℝ)*x^2 / 16) :=
        shiftedBinomialAffinity_large_gap hn hL (by linarith only [hp]) hpq (by linarith only [hq]) hw
      _ ≤ Real.exp (ψ/32) * Real.exp (-(n:ℝ)*x^2 / 16) :=
        mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _)
      _ = Real.exp (ψ/32 + (-(n:ℝ)*x^2 / 16)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1/32) * ψ) := Real.exp_le_exp.mpr (by linarith only [hψn])
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (c/32) (1/32:ℝ)) hψ])
  · have hsmall : ψ / 32 ≤ min 1 ψ := le_min (by linarith only [le_of_not_ge hlarge])
      (by linarith only [hψ])
    have h := hdeficit n L hn hL p q hp hpq hq
    calc
      _ ≤ 1 - c * min 1 ψ := by linarith only [h]
      _ ≤ 1 - (c/32)*ψ := by nlinarith only [mul_le_mul_of_nonneg_left hsmall hc.le]
      _ ≤ Real.exp (-(c/32)*ψ) := by linarith only [Real.add_one_le_exp (-(c/32)*ψ)]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right (min_le_left (c/32) (1/32:ℝ)) hψ])

/-- The calibrated width for a positive additive budget. -/
def shiftedBinomialCeilWidth (δ : ℝ) : ℕ := ⌈1 / δ⌉₊

theorem shiftedBinomialCeilWidth_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < shiftedBinomialCeilWidth δ := by
  unfold shiftedBinomialCeilWidth
  exact Nat.ceil_pos.mpr (by positivity)

theorem shiftedBinomialCeilWidth_privacy {δ : ℝ} (hδ : 0 < δ) :
    1 / (shiftedBinomialCeilWidth δ : ℝ) ≤ δ := by
  have hL₀ : (0:ℝ) < shiftedBinomialCeilWidth δ := by exact_mod_cast shiftedBinomialCeilWidth_pos hδ
  refine (div_le_iff₀ hL₀).mpr ?_
  have h := (div_le_iff₀ hδ).mp (Nat.le_ceil (1/δ))
  simpa only [shiftedBinomialCeilWidth, mul_comm] using h

private theorem shiftedBinomialCeilWidth_efficiency {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    δ ≤ 2 / (shiftedBinomialCeilWidth δ : ℝ) := by
  have hL₀ : (0:ℝ) < shiftedBinomialCeilWidth δ := by exact_mod_cast shiftedBinomialCeilWidth_pos hδ
  apply (le_div_iff₀ hL₀).mpr
  have h := Nat.ceil_lt_add_one (show 0 ≤ 1 / δ by positivity)
  have hi : (1/δ+1)*δ = 1+δ := by field_simp
  have h' := mul_le_mul_of_nonneg_right h.le hδ.le
  unfold shiftedBinomialCeilWidth
  linarith only [h', hi, hδ']

private theorem shiftedBinomialProfile_ceilWidth {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hx : 0 ≤ x) (n : ℕ) :
    min ((n:ℝ)*min 1 (δ*Real.sqrt (n:ℝ))*x^2) ((n:ℝ)*δ*x) ≤
      2 * shiftedBinomialProfile n (shiftedBinomialCeilWidth δ) x := by
  let L := shiftedBinomialCeilWidth δ
  have hδL := shiftedBinomialCeilWidth_efficiency hδ hδ'
  have hρ := Real.sqrt_nonneg (n:ℝ)
  have ha : min 1 (δ*Real.sqrt (n:ℝ)) ≤ 2*min 1 (Real.sqrt (n:ℝ)/(L:ℝ)) := by
    by_cases h : Real.sqrt (n:ℝ)/(L:ℝ) ≤ 1
    · rw [min_eq_right h]
      apply (min_le_right _ _).trans
      have := mul_le_mul_of_nonneg_right hδL hρ
      calc
        _ ≤ (2/(L:ℝ))*Real.sqrt (n:ℝ) := this
        _ = _ := by ring
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (by norm_num)
  have hb : (n:ℝ)*δ*x ≤ 2*((n:ℝ)*x/(L:ℝ)) := calc
    _ ≤ (n:ℝ)*(2/(L:ℝ))*x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδL (by positivity)) hx
    _ = _ := by ring
  let a := (n:ℝ)*min 1 (Real.sqrt (n:ℝ)/(L:ℝ))*x^2
  let b := (n:ℝ)*x/(L:ℝ)
  change _ ≤ 2 * min a b
  by_cases h : a ≤ b
  · rw [min_eq_left h]
    apply (min_le_left _ _).trans
    calc
      _ ≤ (n:ℝ)*(2*min 1 (Real.sqrt (n:ℝ)/(L:ℝ)))*x^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (sq_nonneg _)
      _ = _ := by dsimp [a]; ring
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans hb

/-- Affinity bound for a shifted binomial quantizer, with the given
additive budget, ceiling bin width, and full parameter window. -/
theorem shiftedBinomialAffinity_neg_log :
    ∃ C > (0:ℝ), ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      ∀ p q : ℝ, p ∈ Icc (1/4:ℝ) (3/4) → q ∈ Icc (1/4:ℝ) (3/4) →
        C * min ((n:ℝ)*min 1 (δ*Real.sqrt (n:ℝ))*(p-q)^2) ((n:ℝ)*δ*|p-q|) ≤
          -Real.log (shiftedBinomialAffinity n (shiftedBinomialCeilWidth δ) p q) := by
  obtain ⟨c, hc, h⟩ := shiftedBinomialAffinity_profile_exponential
  refine ⟨c/2, by positivity, ?_⟩
  have hordered (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
      (p q : ℝ) (hp : 1/4 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3/4) :
      c/2 * min ((n:ℝ)*min 1 (δ*Real.sqrt (n:ℝ))*(p-q)^2) ((n:ℝ)*δ*|p-q|) ≤
        -Real.log (shiftedBinomialAffinity n (shiftedBinomialCeilWidth δ) p q) := by
    let L := shiftedBinomialCeilWidth δ
    have hL := shiftedBinomialCeilWidth_pos hδ
    have hA := shiftedBinomialAffinity_pos n L hL
      (p := p) (q := q) (by linarith only [hp]) (by linarith only [hpq, hq])
      (by linarith only [hpq, hp]) (by linarith only [hq])
    have hlog := Real.log_le_log hA (h n L hn hL p q hp hpq hq)
    rw [Real.log_exp] at hlog
    have he := shiftedBinomialProfile_ceilWidth hδ hδ' (sub_nonneg.mpr hpq) n
    have ha : (p-q)^2 = (q-p)^2 := by ring
    have hb : |p-q| = q-p := by rw [abs_of_nonpos (sub_nonpos.mpr hpq)]; ring
    rw [ha, hb]
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ c/2 by positivity), hlog]
  intro n hn δ hδ hδ' p q hp hq
  rcases le_total p q with h' | h'
  · exact hordered n hn δ hδ hδ' p q hp.1 h' hq.2
  · rw [shiftedBinomialAffinity_comm]
    have ha : (p-q)^2 = (q-p)^2 := by ring
    have hb : |p-q| = |q-p| := abs_sub_comm _ _
    rw [ha, hb]
    exact hordered n hn δ hδ hδ' q p hq.1 h' hp.2

end FormalDP
end
