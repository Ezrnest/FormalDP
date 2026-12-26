import FormalDP.Papers.FiniteSample.VectorPopulationTracing
import FormalDP.Statistics.Models.BernoulliSample
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Prod

/-! A finite construction of a robust fingerprinting code. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP

private def traceSign (b : Bool) : ℝ := if b then 1 else -1

private def bval (b : Bool) : ℕ := if b then 1 else 0

private theorem positiveCount_snoc {n : ℕ} (S : Dataset Bool n) (b : Bool) :
    (bernoulliPositiveCount (Fin.snoc S b)).val = (bernoulliPositiveCount S).val + bval b := by
  classical
  have hs {m : ℕ} (w : Dataset Bool m) : (bernoulliPositiveCount w).val = ∑ i : Fin m, bval (w i) := by
    unfold bernoulliPositiveCount bval
    simp
  rw [hs (Fin.snoc S b), hs S, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private def columnWeight (n : ℕ) (k : Fin (n+1)) : ℝ :=
  ((n+1 : ℝ) * (n.choose k : ℝ))⁻¹

private theorem columnWeight_pos (n : ℕ) (k : Fin (n+1)) : 0 < columnWeight n k := by
  unfold columnWeight
  have h : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  positivity

private def columnMass {n : ℕ} (S : Dataset Bool n) : ℝ :=
  columnWeight n (bernoulliPositiveCount S)

private theorem column_weight_mul_choose (n : ℕ) (k : Fin (n+1)) :
    (n.choose k : ℝ) * columnWeight n k = (n+1 : ℝ)⁻¹ := by
  have h : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  unfold columnWeight
  field_simp

private theorem sum_columnMass (n : ℕ) : (∑ S : Dataset Bool n, columnMass S) = 1 := by
  classical
  rw [← Fintype.sum_fiberwise bernoulliPositiveCount columnMass]
  have h (k : Fin (n+1)) :
      (∑ S : {s : Dataset Bool n // bernoulliPositiveCount s = k}, columnMass S.val)
        = (n+1 : ℝ)⁻¹ := by
    have he (S : {s : Dataset Bool n // bernoulliPositiveCount s = k}) :
        columnMass S.val = columnWeight n k := by unfold columnMass; rw [S.property]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      bernoulliPositiveCount_fiber_card, column_weight_mul_choose]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)]

private def codeColumnLaw (n : ℕ) : Measure (Dataset Bool n) :=
  (PMF.ofFintype (fun S : Dataset Bool n => ENNReal.ofReal (columnMass S))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => (show 0 < columnMass S from columnWeight_pos n (bernoulliPositiveCount S)).le),
      sum_columnMass, ENNReal.ofReal_one])).toMeasure

private instance (n : ℕ) : IsProbabilityMeasure (codeColumnLaw n) := by
  unfold codeColumnLaw
  infer_instance

private theorem codeColumnLaw_singleton {n : ℕ} (S : Dataset Bool n) :
    codeColumnLaw n {S} = ENNReal.ofReal (columnMass S) := by
  rw [codeColumnLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]

private def posteriorBias {n : ℕ} (S : Dataset Bool n) : Set.Icc (0 : ℝ) 1 :=
  ⟨((bernoulliPositiveCount S).val + 1) / ((n : ℝ) + 2),
    by positivity,
    (div_le_one (by positivity)).2 (by
      have hk : ((bernoulliPositiveCount S).val : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_of_lt_succ (bernoulliPositiveCount S).isLt)
      linarith)⟩

private theorem columnMass_snoc {n : ℕ} (S : Dataset Bool n) (b : Bool) :
    columnMass (Fin.snoc S b) = columnMass S * (if b then (posteriorBias S).val else 1 - (posteriorBias S).val) := by
  let k := (bernoulliPositiveCount S).val
  have hk : k ≤ n := Nat.le_of_lt_succ (bernoulliPositiveCount S).isLt
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn₂ : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hkC : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hkC' : (0 : ℝ) < ((n + 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n+1)
  have hkCs : (0 : ℝ) < ((n + 1).choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k+1 ≤ n+1)
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hfalse : (n.choose k : ℝ) * ((n : ℝ) + 1) =
      ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) := by
    have h := Nat.choose_mul_succ_eq n k
    have hh : (n.choose k : ℝ) * ((n + 1 : ℕ) : ℝ) =
        ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (show k ≤ n+1 by omega), Nat.cast_add, Nat.cast_one] using hh
  have htrue : ((n : ℝ) + 1) * (n.choose k : ℝ) =
      ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold columnMass columnWeight posteriorBias
  rw [positiveCount_snoc]
  cases b
  · simp only [bval, Bool.false_eq_true, if_false, add_zero, Nat.cast_add, Nat.cast_one]
    change (((n : ℝ) + 1 + 1) * ((n + 1).choose k : ℝ))⁻¹ =
      (((n : ℝ) + 1) * (n.choose k : ℝ))⁻¹ * (1 - ((k : ℝ) + 1) / ((n : ℝ) + 2))
    field_simp
    linear_combination ((n : ℝ) + 2) * hfalse
  · simp only [bval, if_true, Nat.cast_add, Nat.cast_one]
    change (((n : ℝ) + 1 + 1) * ((n + 1).choose (k + 1) : ℝ))⁻¹ =
      (((n : ℝ) + 1) * (n.choose k : ℝ))⁻¹ * (((k : ℝ) + 1) / ((n : ℝ) + 2))
    field_simp
    nlinarith only [htrue]

private theorem independentColumn_tail {d : ℕ} (_hd : 0 < d)
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Fin d → Measure A) [∀ j, IsProbabilityMeasure (μ j)]
    (g : Fin d → A → ℝ) (B : ℝ≥0) (_hB : 0 < B)
    (hg : ∀ j a, |g j a| ≤ B)
    (hCenter : ∀ j, (∫ a, g j a ∂μ j) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {c | t ≤ ∑ j, g j (c j)} ≤
      Real.exp (-t^2 / (2 * (d : ℝ) * (B : ℝ)^2)) := by
  have hI : iIndepFun (fun j (c : Fin d → A) => g j (c j)) (Measure.pi μ) :=
    iIndepFun_pi (fun j => (measurable_of_finite (g j)).aemeasurable)
  have hgSub (j : Fin d) : HasSubgaussianMGF (fun c : Fin d → A => g j (c j)) (B ^ 2) (Measure.pi μ) := by
    have hE : (∫ c : Fin d → A, g j (c j) ∂Measure.pi μ) = 0 := by
      rw [← integral_map (measurable_pi_apply j).aemeasurable (measurable_of_finite (g j)).aestronglyMeasurable,
        (measurePreserving_eval μ j).map_eq]
      exact hCenter j
    have hG := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := Measure.pi μ) (a := -(B : ℝ)) (b := (B : ℝ))
      (((measurable_of_finite (g j)).comp (measurable_pi_apply j)).aemeasurable)
      (ae_of_all _ (fun c => abs_le.mp (hg j (c j)))) hE
    have he : (‖(B : ℝ) - -(B : ℝ)‖₊ / 2) ^ 2 = B ^ 2 := by
      apply NNReal.eq
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat, Real.norm_eq_abs]
      rw [abs_of_nonneg (sub_nonneg.mpr (neg_nonpos.mpr B.coe_nonneg |>.trans B.coe_nonneg))]
      ring
    simpa only [Function.comp_def, he] using hG
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hI
    (s := Finset.univ) (fun j _ => hgSub j) ht
  have he : (2 * (↑(∑ _ : Fin d, B^2) : ℝ)) = 2 * (d : ℝ) * (B : ℝ)^2 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc, mul_left_comm]
  rwa [he] at h

private theorem columnProduct_split_le {X A H : Type*}
    [Fintype X] [Fintype A] [Fintype H]
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace H]
    [MeasurableSingletonClass X] [MeasurableSingletonClass A] [MeasurableSingletonClass H]
    {d : ℕ} (e : X ≃ A × H)
    (μ : Measure X) [IsProbabilityMeasure μ] (prior : Measure A) [IsProbabilityMeasure prior]
    (ν : A → Measure H) [∀ a, IsProbabilityMeasure (ν a)]
    (hMass : ∀ a h, μ {e.symm (a,h)} = prior {a} * ν a {h})
    (S : Set ((Fin d → A) × (Fin d → H))) {bound : ℝ≥0∞}
    (h : ∀ a : Fin d → A, (Measure.pi fun j => ν (a j)) (Prod.mk a ⁻¹' S) ≤ bound) :
    (Measure.pi fun _ : Fin d => μ)
        ((fun c : Fin d → X => ((fun j => (e (c j)).1), (fun j => (e (c j)).2))) ⁻¹' S) ≤ bound := by
  classical
  let F (c : Fin d → X) : (Fin d → A) × (Fin d → H) :=
    (fun j => (e (c j)).1, fun j => (e (c j)).2)
  let K : Kernel (Fin d → A) (Fin d → H) := Kernel.ofFunOfCountable (fun a => Measure.pi fun j => ν (a j))
  letI : IsMarkovKernel K := ⟨fun a =>
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun j => ν (a j)))⟩
  let base := Measure.pi fun _ : Fin d => prior
  let μd := Measure.pi fun _ : Fin d => μ
  have hMap : μd.map F = base ⊗ₘ K := by
    apply Measure.ext_of_singleton
    rintro ⟨a, v⟩
    have hpre : F ⁻¹' { (a,v) } = {fun j => e.symm (a j,v j)} := by
      ext c
      change F c = (a,v) ↔ c = _
      constructor
      · intro hh
        funext j
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext (congrFun (congrArg Prod.fst hh) j) (congrFun (congrArg Prod.snd hh) j)
      · rintro rfl
        apply Prod.ext <;> funext j <;> simp [F]
    rw [Measure.map_apply (measurable_of_finite F) (measurableSet_singleton _), hpre, Measure.pi_singleton,
      Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype]
    rw [Finset.sum_eq_single a]
    · have hslice : Prod.mk a ⁻¹' ({(a,v)} : Set ((Fin d → A) × (Fin d → H))) = {v} := by ext x; simp
      rw [hslice]
      change (∏ j, μ {e.symm (a j,v j)}) = (Measure.pi fun j => ν (a j)) {v} * base {a}
      rw [mul_comm, Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun j _ => hMass _ _)
    · intro a' _ ha'
      have hslice : Prod.mk a' ⁻¹' ({(a,v)} : Set ((Fin d → A) × (Fin d → H))) = ∅ := by
        ext x
        simp [ha']
      rw [hslice, measure_empty, zero_mul]
    · simp
  change μd (F ⁻¹' S) ≤ bound
  have hS : MeasurableSet S := (Set.toFinite _).measurableSet
  rw [← Measure.map_apply (measurable_of_finite F) hS, hMap, Measure.compProd_apply hS]
  exact (lintegral_mono h).trans_eq (by simp)

private def firstObserved {n : ℕ} (c : Dataset Bool (n+1)) : Dataset Bool n :=
  fun i => c i.castSucc

private def splitObserved (n : ℕ) : Dataset Bool (n+1) ≃ Dataset Bool n × Bool where
  toFun c := (firstObserved c, c (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv c := by
    funext i
    induction i using Fin.lastCases with
    | last => exact Fin.snoc_last _ _
    | cast j => exact Fin.snoc_castSucc _ _ _
  right_inv p := by
    apply Prod.ext
    · funext j
      change Fin.snoc (α := fun _ => Bool) p.1 p.2 j.castSucc = p.1 j
      exact Fin.snoc_castSucc _ _ _
    · change Fin.snoc (α := fun _ => Bool) p.1 p.2 (Fin.last n) = p.2
      exact Fin.snoc_last _ _

private def posteriorBitLaw {n : ℕ} (c : Dataset Bool n) : Measure Bool :=
  bernoulliMeasure true false (posteriorBias c)

private instance {n : ℕ} (c : Dataset Bool n) : IsProbabilityMeasure (posteriorBitLaw c) := by
  unfold posteriorBitLaw
  infer_instance

private theorem posteriorBitLaw_singleton {n : ℕ} (c : Dataset Bool n) (b : Bool) :
    posteriorBitLaw c {b} =
      ENNReal.ofReal (if b then (posteriorBias c).val else 1 - (posteriorBias c).val) := by
  unfold posteriorBitLaw
  cases b
  · rw [ite_eq_right Bool.false_ne_true, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    rfl
  · rw [ite_eq_left rfl, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp)]
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private theorem codeColumnLaw_splitObserved {n : ℕ} (c : Dataset Bool n) (b : Bool) :
    codeColumnLaw (n+1) {(splitObserved n).symm (c,b)} =
      codeColumnLaw n {c} * posteriorBitLaw c {b} := by
  change codeColumnLaw (n+1) {Fin.snoc c b} = _
  rw [codeColumnLaw_singleton, columnMass_snoc, codeColumnLaw_singleton, posteriorBitLaw_singleton,
    ENNReal.ofReal_mul (show 0 ≤ columnMass c from (columnWeight_pos _ _).le)]

private def columnMean {m : ℕ} (c : Dataset Bool m) : ℝ :=
  2 * (bernoulliPositiveCount c).val / (m : ℝ) - 1

private theorem columnMean_abs_le {m : ℕ} (hm : 0 < m) (c : Dataset Bool m) :
    |columnMean c| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk : ((bernoulliPositiveCount c).val : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ (bernoulliPositiveCount c).isLt
  have h : 2 * ((bernoulliPositiveCount c).val : ℝ) / (m : ℝ) ≤ 2 :=
    (div_le_iff₀ hm').2 (by linarith)
  have h0 : 0 ≤ 2 * ((bernoulliPositiveCount c).val : ℝ) / (m : ℝ) := by positivity
  exact abs_le.mpr ⟨by unfold columnMean; linarith, by unfold columnMean; linarith⟩

private theorem sum_traceSign {m : ℕ} (hm : 0 < m) (c : Dataset Bool m) :
    (∑ i, traceSign (c i)) = (m : ℝ) * columnMean c := by
  have h (b : Bool) : traceSign b = 2 * (bval b : ℝ) - 1 := by cases b <;> norm_num [traceSign, bval]
  have hs : (bernoulliPositiveCount c).val = ∑ i : Fin m, bval (c i) := by
    unfold bernoulliPositiveCount bval
    simp
  have hs' : ((bernoulliPositiveCount c).val : ℝ) = ∑ i : Fin m, (bval (c i) : ℝ) := by exact_mod_cast hs
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hs']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold columnMean
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp

private theorem posteriorBit_expect {m : ℕ} (hm : 0 < m) (c : Dataset Bool m) :
    (∫ b, traceSign b ∂posteriorBitLaw c) = ((m : ℝ) / ((m : ℝ) + 2)) * columnMean c := by
  unfold posteriorBitLaw
  rw [integral_bernoulliMeasure]
  simp [traceSign, smul_eq_mul]
  unfold columnMean posteriorBias
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp
  ring

private theorem posteriorMean_abs_le {m : ℕ} (hm : 0 < m) (c : Dataset Bool m) :
    |((m : ℝ) / ((m : ℝ) + 2)) * columnMean c| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 ≤ (m : ℝ) / ((m : ℝ) + 2) := by positivity
  rw [abs_mul, abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (columnMean_abs_le hm c) hp).trans ?_
  rw [mul_one]
  exact (div_le_one (by positivity)).2 (by linarith)

private def codeScore {d m : ℕ} (c : Fin d → Dataset Bool m) (h : Fin d → Bool)
    (y : Fin d → ℝ) (i : Fin m) : ℝ :=
  ∑ j, (traceSign (c j i) - traceSign (h j)) * y j

private theorem codeScore_sum {d m : ℕ} (hm : 0 < m) (c : Fin d → Dataset Bool m)
    (h : Fin d → Bool) (y : Fin d → ℝ) :
    (∑ i : Fin m, codeScore c h y i) =
      ∑ j, (m : ℝ) * (columnMean (c j) - traceSign (h j)) * y j := by
  unfold codeScore
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_traceSign hm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem robustCode_conditional_completeness_tail {d m : ℕ}
    (hd : 0 < d) (hm : 2 ≤ m) (c : Fin d → Dataset Bool m)
    (y : Fin d → ℝ) (hy : ∀ j, |y j| ≤ 1)
    (hAcc : (∑ j, |y j - columnMean (c j)|) ≤ (d : ℝ) / 8)
    (hGood : (d : ℝ) / 4 ≤ ∑ j, columnMean (c j)^2) :
    (Measure.pi fun j => posteriorBitLaw (c j)).real
      {h | ∀ i : Fin m, ¬ (d : ℝ) / (16 * (m : ℝ)) ≤ codeScore c h y i} ≤
        Real.exp (-(d : ℝ) / (2048 * (m : ℝ)^2)) := by
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by positivity
  have hdR : (0 : ℝ) < d := by positivity
  let p (j : Fin d) := ((m : ℝ) / ((m : ℝ) + 2)) * columnMean (c j)
  let g (j : Fin d) (b : Bool) := (m : ℝ) * (traceSign b - p j) * y j
  have hp (j : Fin d) : |p j| ≤ 1 := posteriorMean_abs_le hm₀ (c j)
  have hb (b : Bool) : |traceSign b| = 1 := by cases b <;> norm_num [traceSign]
  have hCenter (j : Fin d) : (∫ b, g j b ∂posteriorBitLaw (c j)) = 0 := by
    unfold g
    rw [integral_mul_const, integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul, posteriorBit_expect hm₀]
    change (m : ℝ) * (p j - p j) * y j = 0
    ring
  have hg (j : Fin d) (b : Bool) : |g j b| ≤ (2 : ℝ) * m := by
    unfold g
    rw [abs_mul, abs_mul, abs_of_nonneg hmR.le]
    have hSub : |traceSign b - p j| ≤ 2 := by
      calc
        _ ≤ |traceSign b - 0| + |0 - p j| := abs_sub_le _ _ _
        _ = |traceSign b| + |p j| := by simp
        _ ≤ _ := by linarith [hp j, hb b]
    calc
      _ ≤ (m : ℝ) * 2 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hSub hmR.le) (hy j) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hInner : (d : ℝ) / 8 ≤ ∑ j, columnMean (c j) * y j := by
    have hh (j : Fin d) : columnMean (c j)^2 - |y j - columnMean (c j)| ≤ columnMean (c j) * y j := by
      have h : (columnMean (c j)) * (columnMean (c j) - y j) ≤ |y j - columnMean (c j)| := by
        calc
          _ ≤ |(columnMean (c j)) * (columnMean (c j) - y j)| := le_abs_self _
          _ = |columnMean (c j)| * |y j - columnMean (c j)| := by rw [abs_mul, abs_sub_comm]
          _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (columnMean_abs_le hm₀ (c j))
      linarith only [h]
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hh j)
    rw [Finset.sum_sub_distrib] at hsum
    linarith only [hGood, hAcc, hsum]
  have hExpected : (d : ℝ) / 8 ≤ ∑ j, (m : ℝ) * (columnMean (c j) - p j) * y j := by
    have he (j : Fin d) : (m : ℝ) * (columnMean (c j) - p j) * y j =
        (2 * (m : ℝ) / ((m : ℝ) + 2)) * (columnMean (c j) * y j) := by
      unfold p
      field_simp
      ring
    simp_rw [he, ← Finset.mul_sum]
    have ht : 1 ≤ 2 * (m : ℝ) / ((m : ℝ) + 2) := (le_div_iff₀ (by positivity)).2 (by linarith)
    exact (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (d : ℝ) / 8) ht).trans
      (mul_le_mul_of_nonneg_left hInner (by positivity))
  have hEvent : {h | ∀ i : Fin m, ¬ (d : ℝ) / (16 * (m : ℝ)) ≤ codeScore c h y i} ⊆
      {h | (d : ℝ) / 16 ≤ ∑ j, g j (h j)} := by
    intro h hn
    have hUpper : (∑ i : Fin m, codeScore c h y i) ≤ (d : ℝ) / 16 := by
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => le_of_lt (lt_of_not_ge (hn i)))
      refine hsum.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [codeScore_sum hm₀] at hUpper
    have hEq : (∑ j, g j (h j)) =
        (∑ j, (m : ℝ) * (columnMean (c j) - p j) * y j) -
        (∑ j, (m : ℝ) * (columnMean (c j) - traceSign (h j)) * y j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by unfold g; ring)
    change (d : ℝ) / 16 ≤ ∑ j, g j (h j)
    linarith only [hUpper, hExpected, hEq]
  let B : ℝ≥0 := ⟨2 * (m : ℝ), by positivity⟩
  have hB : 0 < B := by change (0 : ℝ) < 2 * (m : ℝ); positivity
  have hTail := independentColumn_tail hd (fun j => posteriorBitLaw (c j)) g B hB hg hCenter
    (show (0 : ℝ) ≤ (d : ℝ) / 16 by positivity)
  refine (measureReal_mono hEvent).trans (hTail.trans_eq ?_)
  congr 1
  change -((d : ℝ) / 16) ^ 2 / (2 * (d : ℝ) * (2 * (m : ℝ)) ^ 2) = _
  field_simp
  ring

private theorem sum_real_range_id_succ (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (k : ℝ)) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_real_range_sq_succ (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ 2) =
      (m : ℝ) * (m + 1) * (2 * m + 1) / 6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact second moment of the uniform empirical sign-mean grid. -/
private theorem vectorTrace_uniformSignMean_secondMoment (m : ℕ) (hm : 0 < m) :
    (∑ k : Fin (m + 1), (2 * (k.val : ℝ) / (m : ℝ) - 1) ^ 2) / ((m : ℝ) + 1) =
      ((m : ℝ) + 2) / (3 * (m : ℝ)) := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hM1 : 0 < (m : ℝ) + 1 := by positivity
  rw [Fin.sum_univ_eq_sum_range (fun k => (2 * (k : ℝ) / (m : ℝ) - 1) ^ 2)]
  have hExpand (k : ℕ) :
      (2 * (k : ℝ) / (m : ℝ) - 1) ^ 2 =
        (4 / (m : ℝ)^2) * (k : ℝ)^2 - (4 / (m : ℝ)) * (k : ℝ) + 1 := by ring
  simp_rw [hExpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_real_range_sq_succ, sum_real_range_id_succ]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem codeColumnLaw_firstObserved (m : ℕ) :
    (codeColumnLaw (m+1)).map firstObserved = codeColumnLaw m := by
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hs : firstObserved ⁻¹' ({c} : Set (Dataset Bool m)) =
      {Fin.snoc c false} ∪ {Fin.snoc c true} := by
    ext x
    constructor
    · intro hx
      have he : firstObserved x = c := hx
      have hInv := (splitObserved m).left_inv x
      change Fin.snoc (firstObserved x) (x (Fin.last m)) = x at hInv
      rw [he] at hInv
      cases h : x (Fin.last m) <;> rw [h] at hInv
      · exact Or.inl hInv.symm
      · exact Or.inr hInv.symm
    · intro hx
      rcases hx with h | h
      · change x = Fin.snoc c false at h
        rw [h]
        change firstObserved (Fin.snoc c false) = c
        funext j
        exact Fin.snoc_castSucc _ _ _
      · change x = Fin.snoc c true at h
        rw [h]
        change firstObserved (Fin.snoc c true) = c
        funext j
        exact Fin.snoc_castSucc _ _ _
  rw [hs, measure_union (by
      apply Set.disjoint_singleton.mpr
      intro h
      have he := congrFun h (Fin.last m)
      simp at he) (measurableSet_singleton _)]
  change codeColumnLaw (m+1) {(splitObserved m).symm (c,false)} +
    codeColumnLaw (m+1) {(splitObserved m).symm (c,true)} = _
  rw [codeColumnLaw_splitObserved, codeColumnLaw_splitObserved, ← mul_add]
  have h : posteriorBitLaw c {false} + posteriorBitLaw c {true} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton _)]
    have hUnion : ({false} : Set Bool) ∪ {true} = univ := by ext b; cases b <;> simp
    rw [hUnion, measure_univ]
  rw [h, mul_one]

private theorem codeColumnMean_secondMoment {m : ℕ} (hm : 0 < m) :
    (∫ c, columnMean c ^ 2 ∂codeColumnLaw m) = ((m : ℝ) + 2) / (3 * (m : ℝ)) := by
  rw [integral_fintype Integrable.of_finite]
  let f (c : Dataset Bool m) := (codeColumnLaw m).real {c} • columnMean c ^ 2
  change (∑ c, f c) = _
  rw [← Fintype.sum_fiberwise bernoulliPositiveCount f]
  have hh (q : Fin (m+1)) :
      (∑ c : {s : Dataset Bool m // bernoulliPositiveCount s = q}, f c) =
        ((m : ℝ) + 1)⁻¹ * (2 * (q.val : ℝ) / (m : ℝ) - 1) ^ 2 := by
    have hfc (c : {s : Dataset Bool m // bernoulliPositiveCount s = q}) :
        f c.val = columnWeight m q * (2 * (q.val : ℝ) / (m : ℝ) - 1)^2 := by
      unfold f columnMean
      rw [measureReal_def, codeColumnLaw_singleton,
        ENNReal.toReal_ofReal (show 0 ≤ columnMass c.val from (columnWeight_pos _ _).le)]
      unfold columnMass
      rw [c.property, smul_eq_mul]
    simp only [hfc, Finset.sum_const, Finset.card_univ, bernoulliPositiveCount_fiber_card, nsmul_eq_mul]
    rw [← mul_assoc, column_weight_mul_choose]
  simp_rw [hh, ← Finset.mul_sum]
  rw [mul_comm, ← div_eq_mul_inv, vectorTrace_uniformSignMean_secondMoment _ hm]

private theorem columnEnergy_bad_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    (Measure.pi fun _ : Fin d => codeColumnLaw m).real
      {c | ¬ (d : ℝ) / 4 ≤ ∑ j, columnMean (c j)^2} ≤ Real.exp (-(d : ℝ)/288) := by
  let a : ℝ := ((m : ℝ) + 2) / (3 * (m : ℝ))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 1 / 3 ≤ a := (le_div_iff₀ (by positivity)).2 (by linarith)
  have ha₁ : a ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  let g (_ : Fin d) (x : Dataset Bool m) := a - columnMean x ^ 2
  have hCenter (j : Fin d) : (∫ c, g j c ∂codeColumnLaw m) = 0 := by
    unfold g
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, codeColumnMean_secondMoment hm]
    change a - a = 0
    ring
  have hg (j : Fin d) (x : Dataset Bool m) : |g j x| ≤ (1 : ℝ≥0) := by
    have hs : columnMean x ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg (columnMean x)) zero_le_one).mpr (columnMean_abs_le hm x)
      rwa [sq_abs, one_pow] at h
    apply abs_le.mpr
    change -(1 : ℝ) ≤ a - columnMean x ^ 2 ∧ a - columnMean x ^ 2 ≤ 1
    constructor <;> linarith [sq_nonneg (columnMean x)]
  have hEvent : {c : Fin d → Dataset Bool m | ¬ (d : ℝ) / 4 ≤ ∑ j, columnMean (c j)^2} ⊆
      {c | (d : ℝ) / 12 ≤ ∑ j, g j (c j)} := by
    intro c hc
    change (d : ℝ) / 12 ≤ ∑ j, g j (c j)
    unfold g
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hu : (∑ j, columnMean (c j)^2) < (d : ℝ)/4 := lt_of_not_ge hc
    nlinarith only [hu, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) d)]
  have hTail := independentColumn_tail hd (fun _ : Fin d => codeColumnLaw m) g 1 zero_lt_one hg hCenter
    (show (0 : ℝ) ≤ (d : ℝ) / 12 by positivity)
  refine (measureReal_mono hEvent).trans (hTail.trans_eq ?_)
  congr 1
  norm_num only [NNReal.coe_one, one_pow, mul_one]
  have hdR : (0 : ℝ) < d := by positivity
  field_simp
  ring

private def traceCodeOfColumns {d m : ℕ} (c : Fin d → Dataset Bool m) : VectorTraceCode d m :=
  fun i j => c j i

private theorem codeMean_coord {d m : ℕ} (hm : 0 < m)
    (c : Fin d → Dataset Bool m) (j : Fin d) :
    traceCodeMean (traceCodeOfColumns c) j = columnMean (c j) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  change (m : ℝ)⁻¹ * (∑ i, vectorSignRecordValue (traceCodeOfColumns c i)) j =
    columnMean (c j)
  have hh := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j) (fun i => vectorSignRecordValue (traceCodeOfColumns c i))
    Finset.univ
  change (∑ i, vectorSignRecordValue (traceCodeOfColumns c i)) j = ∑ i, traceSign (c j i) at hh
  rw [hh, sum_traceSign hm, ← mul_assoc, inv_mul_cancel₀ hmR.ne', one_mul]

private def augmentedTracingLaw (d m : ℕ) : Measure (Fin d → Dataset Bool (m+1)) :=
  Measure.pi fun _ => codeColumnLaw (m+1)

private instance (d m : ℕ) : IsProbabilityMeasure (augmentedTracingLaw d m) := by
  unfold augmentedTracingLaw
  infer_instance

private def observedTraceCode {d m : ℕ} (ω : Fin d → Dataset Bool (m+1)) : VectorTraceCode d m :=
  traceCodeOfColumns (fun j => firstObserved (ω j))

private def traceAccusation {d m : ℕ} (i : Fin m) :
    Set ((Fin d → Dataset Bool (m+1)) × VectorCubeRecord d) :=
  {v | (d : ℝ) / (16 * (m : ℝ)) ≤
    codeScore (fun j => firstObserved (v.1 j)) (fun j => v.1 j (Fin.last m)) (fun j => v.2.val j) i}

private theorem traceAccusation_measurable {d m : ℕ} (i : Fin m) :
    MeasurableSet (traceAccusation (d := d) i) := by
  apply measurableSet_le measurable_const
  unfold codeScore
  apply Finset.measurable_fun_sum
  intro j _
  exact ((measurable_of_finite (fun ω : Fin d → Dataset Bool (m+1) =>
      traceSign (firstObserved (ω j) i) - traceSign (ω j (Fin.last m)))).comp measurable_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (measurable_subtypeVal.comp measurable_snd))

private theorem augmentedTracingLaw_complete {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (answer : VectorTraceCode d m → VectorCubeRecord d) :
    augmentedTracingLaw d m
      {ω | vectorTraceL1 (answer (observedTraceCode ω)).val (traceCodeMean (observedTraceCode ω)) ≤ (d : ℝ)/8 ∧
        ∀ i : Fin m, (ω, answer (observedTraceCode ω)) ∉ traceAccusation i} ≤
        ENNReal.ofReal (Real.exp (-(d : ℝ)/288) + Real.exp (-(d : ℝ)/(2048*(m : ℝ)^2))) := by
  let ρ := augmentedTracingLaw d m
  have hm₀ : 0 < m := by omega
  let y (c : Fin d → Dataset Bool m) : Fin d → ℝ :=
    fun j => (answer (traceCodeOfColumns c)).val j
  let good (c : Fin d → Dataset Bool m) : Prop := (d : ℝ) / 4 ≤ ∑ j, columnMean (c j)^2
  let E : Set ((Fin d → Dataset Bool m) × (Fin d → Bool)) :=
    {v | good v.1 ∧ (∑ j, |y v.1 j - columnMean (v.1 j)|) ≤ (d : ℝ)/8 ∧
      ∀ i : Fin m, ¬ (d : ℝ)/(16*(m : ℝ)) ≤ codeScore v.1 v.2 (y v.1) i}
  let F (ω : Fin d → Dataset Bool (m+1)) := (fun j => firstObserved (ω j), fun j => ω j (Fin.last m))
  let S : Set (Fin d → Dataset Bool (m+1)) := {ω | ¬ good (F ω).1}
  have hS : ρ S ≤ ENNReal.ofReal (Real.exp (-(d : ℝ)/288)) := by
    have hmap : ρ.map (fun ω j => firstObserved (ω j)) =
        Measure.pi (fun _ : Fin d => codeColumnLaw m) := by
      unfold ρ augmentedTracingLaw
      rw [Measure.pi_map_pi]
      · simp only [codeColumnLaw_firstObserved]
      · exact fun _ => (measurable_of_finite firstObserved).aemeasurable
    have hSm : MeasurableSet {c : Fin d → Dataset Bool m | ¬ good c} := (Set.toFinite _).measurableSet
    change ρ ((fun ω j => firstObserved (ω j)) ⁻¹' {c | ¬ good c}) ≤ _
    rw [← Measure.map_apply (measurable_of_finite _) hSm, hmap]
    exact (ofReal_measureReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (columnEnergy_bad_le hd hm₀))
  have hE : ρ (F ⁻¹' E) ≤ ENNReal.ofReal (Real.exp (-(d : ℝ)/(2048*(m : ℝ)^2))) := by
    apply columnProduct_split_le (splitObserved m) (codeColumnLaw (m+1)) (codeColumnLaw m)
      posteriorBitLaw codeColumnLaw_splitObserved E
    intro c
    by_cases hg : good c
    · by_cases ha : (∑ j, |y c j - columnMean (c j)|) ≤ (d : ℝ)/8
      · have he : Prod.mk c ⁻¹' E =
          {h | ∀ i : Fin m, ¬ (d : ℝ)/(16*(m : ℝ)) ≤ codeScore c h (y c) i} := by
          ext h
          change (good c ∧ _ ∧ _) ↔ (∀ i : Fin m, ¬ (d : ℝ)/(16*(m : ℝ)) ≤ codeScore c h (y c) i)
          simp only [hg, ha, true_and]
        rw [he]
        exact (ofReal_measureReal (measure_ne_top _ _)).ge.trans
          (ENNReal.ofReal_le_ofReal (robustCode_conditional_completeness_tail hd hm c _ (fun j =>
            (answer (traceCodeOfColumns c)).property j) ha hg))
      · have he : Prod.mk c ⁻¹' E = ∅ := by
          ext h
          change (good c ∧ _ ∧ _) ↔ False
          exact ⟨fun hb => ha hb.2.1 |>.elim, False.elim⟩
        rw [he, measure_empty]
        exact bot_le
    · have he : Prod.mk c ⁻¹' E = ∅ := by
        ext h
        change (good c ∧ _ ∧ _) ↔ False
        exact ⟨fun hb => hg hb.1 |>.elim, False.elim⟩
      rw [he, measure_empty]
      exact bot_le
  have hsub :
      {ω | vectorTraceL1 (answer (observedTraceCode ω)).val (traceCodeMean (observedTraceCode ω)) ≤ (d : ℝ)/8 ∧
        ∀ i : Fin m, (ω, answer (observedTraceCode ω)) ∉ traceAccusation i} ⊆ S ∪ (F ⁻¹' E) := by
    intro ω h
    by_cases hh : good (F ω).1
    · right
      change good (F ω).1 ∧ (∑ j, |y (F ω).1 j - columnMean ((F ω).1 j)|) ≤ (d : ℝ)/8 ∧ _
      have hacc := h.1
      unfold vectorTraceL1 observedTraceCode at hacc
      simp only [codeMean_coord hm₀] at hacc
      exact ⟨hh, hacc, h.2⟩
    · exact Or.inl hh
  refine (measure_mono (μ := ρ) hsub).trans ((measure_union_le _ _).trans ((add_le_add hS hE).trans_eq ?_))
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]

private def splitTraceSound {m : ℕ} (i : Fin (m+1)) :
    Dataset Bool (m+2) ≃ Dataset Bool m × (Bool × Bool) where
  toFun x := (i.removeNth (Fin.init x), (Fin.init x i, x (Fin.last (m+1))))
  invFun z := Fin.snoc (i.insertNth z.2.1 z.1) z.2.2
  left_inv x := by simp
  right_inv z := by rcases z with ⟨a, b, c⟩; simp

private theorem traceColumn_positiveCount_insertNth {m : ℕ}
    (i : Fin (m+1)) (b : Bool) (x : Dataset Bool m) :
    (bernoulliPositiveCount (i.insertNth b x)).val =
      (bernoulliPositiveCount x).val + bval b := by
  have hs {n : ℕ} (w : Dataset Bool n) :
      (bernoulliPositiveCount w).val = ∑ j, bval (w j) := by
    classical
    unfold bernoulliPositiveCount bval
    simp
  rw [hs, hs, Fin.sum_univ_succAbove _ i]
  simp [add_comm]

private theorem traceColumn_mass_insertNth {m : ℕ}
    (i : Fin (m+1)) (b : Bool) (x : Dataset Bool m) :
    columnMass (i.insertNth b x) = columnMass (Fin.snoc x b) := by
  unfold columnMass
  congr 1
  apply Fin.ext
  rw [traceColumn_positiveCount_insertNth, positiveCount_snoc]

private def traceSoundPairLaw {m : ℕ} (x : Dataset Bool m) : Measure (Bool × Bool) :=
  posteriorBitLaw x ⊗ₘ Kernel.ofFunOfCountable (fun b => posteriorBitLaw (Fin.snoc x b))

private instance {m : ℕ} (x : Dataset Bool m) : IsProbabilityMeasure (traceSoundPairLaw x) := by
  let K : Kernel Bool Bool := Kernel.ofFunOfCountable (fun b => posteriorBitLaw (Fin.snoc x b))
  letI : IsMarkovKernel K := ⟨fun b =>
    inferInstanceAs (IsProbabilityMeasure (posteriorBitLaw (Fin.snoc x b)))⟩
  change IsProbabilityMeasure (posteriorBitLaw x ⊗ₘ K)
  infer_instance

private theorem traceSoundPairLaw_singleton {m : ℕ} (x : Dataset Bool m) (b c : Bool) :
    traceSoundPairLaw x {(b,c)} =
      ENNReal.ofReal (columnMass (Fin.snoc (Fin.snoc x b) c) / columnMass x) := by
  let K : Kernel Bool Bool := Kernel.ofFunOfCountable (fun b => posteriorBitLaw (Fin.snoc x b))
  letI : IsMarkovKernel K := ⟨fun b =>
    inferInstanceAs (IsProbabilityMeasure (posteriorBitLaw (Fin.snoc x b)))⟩
  change (posteriorBitLaw x ⊗ₘ K) {(b,c)} = _
  rw [← singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton _)
    (measurableSet_singleton _), lintegral_singleton, mul_comm]
  change posteriorBitLaw x {b} * posteriorBitLaw (Fin.snoc x b) {c} = _
  rw [posteriorBitLaw_singleton, posteriorBitLaw_singleton, columnMass_snoc, columnMass_snoc]
  have hb : 0 ≤ (if b then (posteriorBias x).val else 1 - (posteriorBias x).val) := by
    split
    · exact (posteriorBias x).property.1
    · exact sub_nonneg.mpr (posteriorBias x).property.2
  rw [← ENNReal.ofReal_mul hb]
  congr 1
  have hx : 0 < columnMass x := columnWeight_pos m (bernoulliPositiveCount x)
  field_simp

private theorem splitTraceSound_mass {m : ℕ} (i : Fin (m+1))
    (x : Dataset Bool m) (bc : Bool × Bool) :
    codeColumnLaw (m+2) {(splitTraceSound i).symm (x, bc)} =
      codeColumnLaw m {x} * traceSoundPairLaw x {bc} := by
  rcases bc with ⟨b,c⟩
  have he : columnMass ((splitTraceSound i).symm (x, (b,c))) =
      columnMass (Fin.snoc (Fin.snoc x b) c) := by
    change columnMass (Fin.snoc (i.insertNth b x) c) = _
    unfold columnMass
    congr 1
    apply Fin.ext
    rw [positiveCount_snoc, positiveCount_snoc, positiveCount_snoc, traceColumn_positiveCount_insertNth]
  have hx : 0 < columnMass x := columnWeight_pos m (bernoulliPositiveCount x)
  rw [codeColumnLaw_singleton, codeColumnLaw_singleton, traceSoundPairLaw_singleton, he,
    ← ENNReal.ofReal_mul hx.le]
  congr 1
  field_simp

private theorem traceSoundPairLaw_swap {m : ℕ} (x : Dataset Bool m) :
    (traceSoundPairLaw x).map Prod.swap = traceSoundPairLaw x := by
  apply Measure.ext_of_singleton
  rintro ⟨b,c⟩
  rw [Measure.map_apply measurable_swap (measurableSet_singleton _)]
  have he : (Prod.swap : Bool × Bool → Bool × Bool) ⁻¹' {(b,c)} = {(c,b)} := by
    ext a
    rcases a with ⟨u,v⟩
    simp [and_comm]
  rw [he, traceSoundPairLaw_singleton, traceSoundPairLaw_singleton]
  congr 2
  unfold columnMass
  congr 1
  apply Fin.ext
  simp only [positiveCount_snoc]
  omega

private theorem traceSoundPairLaw_signedMean {m : ℕ} (x : Dataset Bool m) (y : ℝ) :
    (∫ bc, (traceSign bc.1 - traceSign bc.2) * y ∂traceSoundPairLaw x) = 0 := by
  let f : Bool × Bool → ℝ := fun bc => (traceSign bc.1 - traceSign bc.2) * y
  have h := integral_map (μ := traceSoundPairLaw x) measurable_swap.aemeasurable
    (measurable_of_finite f).aestronglyMeasurable
  rw [traceSoundPairLaw_swap] at h
  have hn (bc : Bool × Bool) : f bc.swap = - f bc := by unfold f; simp only [Prod.fst_swap, Prod.snd_swap]; ring
  simp_rw [hn, integral_neg] at h
  exact (eq_neg_iff_add_eq_zero.mp h |> add_self_eq_zero.mp)



private def latentTraceCode {d m : ℕ} (v : Fin d → Dataset Bool (m+1)) : VectorTraceCode d m :=
  fun i j => v j i.castSucc

private def latentTraceScore {d m : ℕ} (v : Fin d → Dataset Bool (m+1))
    (y : VectorCubeRecord d) (i : Fin m) : ℝ :=
  ∑ j, (traceSign (v j i.castSucc) - traceSign (v j (Fin.last m))) * y.val j

private theorem latentTrace_soundness {d m : ℕ} (hd : 0 < d)
    (i : Fin (m+1)) (r : VectorSignRecord d)
    (a : VectorTraceCode d (m+1) → VectorCubeRecord d) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin d => codeColumnLaw (m+2))
      {v | t ≤ latentTraceScore v (a (Function.update (latentTraceCode v) i r)) i}
      ≤ ENNReal.ofReal (Real.exp (-t^2 / (8 * (d : ℝ)))) := by
  let e := splitTraceSound i
  let w (x : Fin d → Dataset Bool m) : VectorCubeRecord d :=
    a (fun k j => (Fin.insertNth (α := fun _ => Bool) i (r j) (x j)) k)
  let H := (Fin d → Dataset Bool m) × (Fin d → Bool × Bool)
  let S : Set H := {z | t ≤ ∑ j, (traceSign (z.2 j).1 - traceSign (z.2 j).2) * (w z.1).val j}
  have h (x : Fin d → Dataset Bool m) :
      (Measure.pi fun j => traceSoundPairLaw (x j)) (Prod.mk x ⁻¹' S) ≤
        ENNReal.ofReal (Real.exp (-t^2 / (8 * (d : ℝ)))) := by
    let g (j : Fin d) (b : Bool × Bool) := (traceSign b.1 - traceSign b.2) * (w x).val j
    have h0 (j : Fin d) : (∫ b, g j b ∂traceSoundPairLaw (x j)) = 0 :=
      traceSoundPairLaw_signedMean (x j) ((w x).val j)
    have hg (j : Fin d) (b : Bool × Bool) : |g j b| ≤ ((2 : ℝ≥0) : ℝ) := by
      have hb (v : Bool) : |traceSign v| = 1 := by cases v <;> norm_num [traceSign]
      have hs : |traceSign b.1 - traceSign b.2| ≤ 2 := (abs_sub _ _).trans (by rw [hb, hb]; norm_num)
      have hw : |(w x).val j| ≤ 1 := (w x).property j
      unfold g
      rw [abs_mul]
      exact (mul_le_mul hs hw (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have htail := independentColumn_tail hd (fun j => traceSoundPairLaw (x j)) g 2
      (by norm_num) hg h0 ht
    have hSet : Prod.mk x ⁻¹' S = {v | t ≤ ∑ j, g j (v j)} := rfl
    rw [hSet]
    have htail' := ENNReal.ofReal_le_ofReal htail
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at htail'
    convert htail' using 3; norm_num; ring
  have hP := columnProduct_split_le e (codeColumnLaw (m+2)) (codeColumnLaw m)
    traceSoundPairLaw (splitTraceSound_mass i) S h
  refine le_trans (measure_mono ?_) hP
  intro v hv
  have ha : Function.update (latentTraceCode v) i r =
      fun k j => (Fin.insertNth (α := fun _ => Bool) i (r j) ((e (v j)).1)) k := by
    funext k j
    have he : (i.insertNth (r j) ((e (v j)).1)) =
        Function.update (Fin.init (v j)) i (r j) := by
      change Fin.insertNth (α := fun _ => Bool) i (r j) (i.removeNth (Fin.init (v j))) = _
      exact Fin.insertNth_removeNth i (r j) (Fin.init (v j))
    rw [he]
    by_cases hk : k = i
    · simp [hk]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      rfl
  change t ≤ latentTraceScore v (a (Function.update (latentTraceCode v) i r)) i at hv
  rw [ha] at hv
  exact hv


/-- A single dimension threshold gives both the tracing soundness probability
and the sum of the two completeness failure probabilities. -/
private theorem vectorTrace_concentration_constants {m d γ : ℝ}
    (hm : 2 ≤ m) (hγ : 0 < γ) (hγ1 : γ < 1 / 10)
    (hd : 8192 * m ^ 2 * Real.log (1 / γ) ≤ d) :
    Real.exp (-d / (2048 * m ^ 2)) ≤ γ ∧
      Real.exp (-d / 288) + Real.exp (-d / (2048 * m ^ 2)) ≤ 1 / 100 := by
  have hm0 : 0 < m := by linarith
  have hml : 0 < 2048 * m ^ 2 := by positivity
  have hLog : Real.log (1 / γ) = -Real.log γ := by rw [one_div, Real.log_inv]
  have hLog0 : Real.log γ ≤ 0 := Real.log_nonpos hγ.le (by linarith)
  have hE : -d / (2048 * m ^ 2) ≤ 4 * Real.log γ := by
    apply (div_le_iff₀ hml).2
    rw [hLog] at hd
    nlinarith only [hd]
  have hSound : Real.exp (-d / (2048 * m ^ 2)) ≤ γ := by
    rw [← Real.exp_log hγ]
    apply Real.exp_le_exp.mpr
    exact hE.trans (by linarith)
  have hFourth : Real.exp (-d / (2048 * m ^ 2)) ≤ γ ^ 4 := calc
    _ ≤ Real.exp (4 * Real.log γ) := Real.exp_le_exp.mpr hE
    _ = γ ^ 4 := by
      rw [← show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hγ]
  have hd0 : 0 ≤ d := by
    apply le_trans _ hd
    exact mul_nonneg (by positivity) (by rw [hLog]; linarith)
  have hDen : 288 ≤ 2048 * m ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ m + 2)]
  have hFast : Real.exp (-d / 288) ≤ Real.exp (-d / (2048 * m ^ 2)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hd0 (by norm_num) hDen
  refine ⟨hSound, (add_le_add (hFast.trans hFourth) hFourth).trans ?_⟩
  have hp := pow_le_pow_left₀ hγ.le hγ1.le 4
  norm_num at hp
  linarith


/-- An explicit robust ℓ1 fingerprinting code. Each independent column has
a uniformly chosen number of positive signs, with uniform locations given
that number. The extra sign stays hidden from the answering rule and enters
the tracer's score. -/
theorem exists_vectorRobustFingerprintCode (d m : ℕ) (hm : 2 ≤ m)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1 / 10)
    (hLen : 8192 * (m : ℝ)^2 * Real.log (1/γ) ≤ (d : ℝ)) :
    ∃ (ρ : Measure (Fin d → Dataset Bool (m+1))) (_ : IsProbabilityMeasure ρ)
      (C : (Fin d → Dataset Bool (m+1)) → VectorTraceCode d m)
      (trace : Fin m → Set ((Fin d → Dataset Bool (m+1)) × VectorCubeRecord d)),
      Measurable C ∧ (∀ i, MeasurableSet (trace i)) ∧
      (∀ a : VectorTraceCode d m → VectorCubeRecord d,
        ρ {ω | vectorTraceL1 ((a (C ω)).val) (traceCodeMean (C ω)) ≤ (d : ℝ) / 8 ∧
          ∀ i, (ω, a (C ω)) ∉ trace i} ≤ ENNReal.ofReal (1/100)) ∧
      (∀ (i : Fin m) (r : VectorSignRecord d) (a : VectorTraceCode d m → VectorCubeRecord d),
        ρ {ω | (ω, a (Function.update (C ω) i r)) ∈ trace i} ≤ ENNReal.ofReal γ) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hLog : 0 < Real.log (1/γ) := Real.log_pos ((lt_div_iff₀ hγ).2 (by linarith))
  have hdR : (0 : ℝ) < d := (show 0 < 8192 * (m : ℝ)^2 * Real.log (1/γ) by positivity).trans_le hLen
  have hd : 0 < d := by exact_mod_cast hdR
  have ⟨hSound, hComp⟩ := vectorTrace_concentration_constants hmR hγ hγ₁ hLen
  refine ⟨augmentedTracingLaw d m, inferInstance, observedTraceCode, traceAccusation,
    measurable_of_finite _, traceAccusation_measurable, ?_, ?_⟩
  · exact fun a => (augmentedTracingLaw_complete hd hm a).trans (ENNReal.ofReal_le_ofReal hComp)
  · intro i r a
    have hm0 : 0 < m := by omega
    have hmR0 : (0 : ℝ) < m := by exact_mod_cast hm0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    let t : ℝ := (d : ℝ)/(16 * ((k+1 : ℕ) : ℝ))
    have ht : 0 ≤ t := by unfold t; positivity
    have hs := latentTrace_soundness hd i r a ht
    change augmentedTracingLaw d (k+1)
      {ω | (ω, a (Function.update (observedTraceCode ω) i r)) ∈ traceAccusation i} ≤ _ at hs
    apply hs.trans
    apply ENNReal.ofReal_le_ofReal
    have he : -t^2 / (8 * (d : ℝ)) = -(d : ℝ) / (2048 * ((k+1 : ℕ) : ℝ)^2) := by
      unfold t
      field_simp
      ring
    rwa [he]


/-- Population tracing with a constructed robust code and the exact binomial
group-privacy expression for the true iid population experiment. -/
theorem vectorPopulationTracing_exact
    {d m n : ℕ} (hd : 0 < d) (hm : 2 ≤ m) {ε δ α γ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hα : 0 < α) (hα₁ : α ≤ 1 / 16)
    (hγ : 0 < γ) (hγ₁ : γ < 1 / 10) (hLen : 8192 * (m : ℝ)^2 * Real.log (1 / γ) ≤ d)
    (M : Mechanism (VectorSignRecord d) (E d) n) (hM : IsApproxDP M ε δ)
    (hRisk : ∀ P : ProbabilityMeasure (VectorSignRecord d),
      (∫⁻ y, ENNReal.ofReal (vectorTraceL1 y (∫ x, vectorSignRecordValue x ∂(P : Measure _)))
        ∂iidOutputLaw M (P : Measure _)) ≤ ENNReal.ofReal (α * (d : ℝ))) :
    let A := 1 + (16 * α / (m : ℝ)) * (Real.exp ε - 1)
    49 / 100 ≤ (m : ℝ) * (γ * A^n + δ * (A^n - 1) / (Real.exp ε - 1)) := by
  obtain ⟨ρ, hρ, C, trace, hC, hTrace, hComplete, hSound⟩ := exists_vectorRobustFingerprintCode d m hm hγ hγ₁ hLen
  letI : IsProbabilityMeasure ρ := hρ
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact vectorPopulationTracing_of_robustCode ρ C hC trace hTrace hd hε hδ hα hα₁
    hγ.le hComplete hSound M hM hRisk

end FormalDP
