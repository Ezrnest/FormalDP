import FormalDP.Privacy.Composition
import FormalDP.Privacy.GDP.Basic
import FormalDP.Privacy.GDP.Gaussian
import FormalDP.Probability.TestingComposition

/-!
# Adaptive testing comparisons

The actual adaptive joint likelihood is compared with independent reference
likelihoods. Gaussian identification and threshold-test recovery yield finite
adaptive GDP composition from the original testing definition.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP

/-- Testing domination at each stage bounds every positive-part integral of
the actual adaptive likelihood by the independent reference likelihood product. -/
theorem lintegral_rnDeriv_adaptive_sub_le
    {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (P Q : Measure X) (P₀ Q₀ : Measure U) (R₀ S₀ : Measure V)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    [IsProbabilityMeasure R₀] [IsProbabilityMeasure S₀]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hQ₀P₀ : Q₀ ≪ P₀) (hS₀R₀ : S₀ ≪ R₀)
    (hLK : ∀ x, L x ≪ K x)
    (hbase : ∀ a : ℝ≥0∞, a ≤ 1 → testTradeoff P₀ Q₀ a ≤ testTradeoff P Q a)
    (hstage : ∀ x, ∀ a : ℝ≥0∞, a ≤ 1 → testTradeoff R₀ S₀ a ≤ testTradeoff (K x) (L x) a)
    (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    (∫⁻ z, (Q ⊗ₘ L).rnDeriv (P ⊗ₘ K) z - t ∂(P ⊗ₘ K)) ≤
      ∫⁻ z, Q₀.rnDeriv P₀ z.1 * S₀.rnDeriv R₀ z.2 - t ∂(P₀.prod R₀) := by
  have he : (∫⁻ z, (Q ⊗ₘ L).rnDeriv (P ⊗ₘ K) z - t ∂(P ⊗ₘ K)) =
      ∫⁻ z, Q.rnDeriv P z.1 * L.rnDeriv K z.1 z.2 - t ∂(P ⊗ₘ K) := by
    apply lintegral_congr_ae
    filter_upwards [rnDeriv_adaptive_joint Q P hPQ L K hLK] with z hz
    rw [hz]
  rw [he]
  apply lintegral_adaptive_mul_sub_le P P₀ R₀ K (Q.rnDeriv P)
    (fun z => L.rnDeriv K z.1 z.2) (Q₀.rnDeriv P₀) (S₀.rnDeriv R₀)
    (Q.measurable_rnDeriv P) (Kernel.measurable_rnDeriv L K)
    (Q₀.measurable_rnDeriv P₀) (S₀.measurable_rnDeriv R₀)
    (Measure.rnDeriv_ne_top _ _) (Measure.rnDeriv_ne_top _ _) _ _ t ht
  · exact lintegral_rnDeriv_sub_le_of_tradeoff_le P Q P₀ Q₀ hQP hQ₀P₀ hbase
  · intro x r hr
    have hh := lintegral_rnDeriv_sub_le_of_tradeoff_le (K x) (L x) R₀ S₀
      (hLK x) hS₀R₀ (hstage x) r hr
    have heq : (∫⁻ y, L.rnDeriv K x y - r ∂K x) =
        ∫⁻ y, (L x).rnDeriv (K x) y - r ∂K x := by
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := L) (η := K) (a := x)] with y hy
      rw [hy]
    exact heq.trans_le hh

/-- The actual product experiment has the product likelihood, almost everywhere. -/
theorem rnDeriv_product_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (P Q : Measure X) (R S : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hPQ : P ≪ Q) (hSR : S ≪ R) :
    (Q.prod S).rnDeriv (P.prod R) =ᵐ[P.prod R]
      fun z => Q.rnDeriv P z.1 * S.rnDeriv R z.2 := by
  have hh := rnDeriv_adaptive_joint Q P hPQ (Kernel.const X S) (Kernel.const X R)
    (fun _ => hSR)
  simp only [Measure.compProd_const] at hh
  have he : ∀ᵐ z ∂P.prod R, (Kernel.const X S).rnDeriv (Kernel.const X R) z.1 z.2 =
      S.rnDeriv R z.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Kernel.measurable_rnDeriv _ _) (by fun_prop))]
    exact Filter.Eventually.of_forall fun x =>
      Kernel.rnDeriv_eq_rnDeriv_measure (κ := Kernel.const X S) (η := Kernel.const X R) (a := x)
  filter_upwards [hh, he] with z hz hez
  rw [hz, hez]

/-- The independent Gaussian likelihood product is bounded by the scalar
reference at the exact Euclidean sum of the two parameters. -/
theorem gaussianReference_product_sub_le (μ ν : ℝ) (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    (∫⁻ z, (gaussianReal μ 1).rnDeriv (gaussianReal 0 1) z.1 *
      (gaussianReal ν 1).rnDeriv (gaussianReal 0 1) z.2 - t
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) ≤
    ∫⁻ z, (gaussianReal (Real.sqrt (μ ^ 2 + ν ^ 2)) 1).rnDeriv (gaussianReal 0 1) z - t
      ∂gaussianReal 0 1 := by
  have hac (a b : ℝ) : gaussianReal a 1 ≪ gaussianReal b 1 :=
    (gaussianReal_absolutelyContinuous a (by norm_num : (1 : ℝ≥0) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' b (by norm_num : (1 : ℝ≥0) ≠ 0))
  have he := rnDeriv_product_eq (gaussianReal 0 1) (gaussianReal μ 1)
    (gaussianReal 0 1) (gaussianReal ν 1) (hac 0 μ) (hac ν 0)
  have hh := lintegral_rnDeriv_sub_le_of_tradeoff_le
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
    ((gaussianReal μ 1).prod (gaussianReal ν 1))
    (gaussianReal 0 1) (gaussianReal (Real.sqrt (μ ^ 2 + ν ^ 2)) 1)
    ((hac μ 0).prod (hac ν 0)) (hac _ _) (gaussianTradeoff_le_prod μ ν) t ht
  have heq := lintegral_congr_ae (he.fun_comp (fun r => r - t))
  exact heq.symm.trans_le hh

/-- GDP stages control the actual transcript likelihood by the product of the
two scalar Gaussian reference likelihoods, even when stage two is adaptive. -/
theorem adaptiveMechanism_lintegral_rnDeriv_sub_le
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated Z Y] {n : ℕ}
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    (μ ν : ℝ) (hM : IsGDP M μ) (hA : ∀ z, IsGDP (mechanismAtHistory A z) ν)
    (S T : Dataset X n) (hST : Adjacent S T) (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    (∫⁻ z, ((adaptiveMechanism M A).kernel T).rnDeriv
      ((adaptiveMechanism M A).kernel S) z - t ∂(adaptiveMechanism M A).kernel S) ≤
    ∫⁻ z, (gaussianReal μ 1).rnDeriv (gaussianReal 0 1) z.1 *
      (gaussianReal ν 1).rnDeriv (gaussianReal 0 1) z.2 - t
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [adaptiveMechanism_apply, adaptiveMechanism_apply]
  apply lintegral_rnDeriv_adaptive_sub_le
    (M.kernel S) (M.kernel T) (gaussianReal 0 1) (gaussianReal μ 1)
    (gaussianReal 0 1) (gaussianReal ν 1)
    (A.comap (fun z => (S,z)) (by fun_prop))
    (A.comap (fun z => (T,z)) (by fun_prop))
    (hM.absolutelyContinuous M S T hST) (hM.absolutelyContinuous M T S hST.symm)
  · exact (gaussianReal_absolutelyContinuous μ (by norm_num : (1 : ℝ≥0) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0))
  · exact (gaussianReal_absolutelyContinuous ν (by norm_num : (1 : ℝ≥0) ≠ 0)).trans
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0))
  · intro z
    exact (hA z).absolutelyContinuous (mechanismAtHistory A z) T S hST.symm
  · exact hM S T hST
  · intro z
    exact hA z S T hST
  · exact ht

/-- Every finite-slope testing advantage of the adaptive transcript is bounded
by the Gaussian reference with parameter sqrt(μ²+ν²). -/
theorem adaptiveMechanism_testingAdvantage_le
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated Z Y] {n : ℕ}
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    (μ ν : ℝ) (hM : IsGDP M μ) (hA : ∀ z, IsGDP (mechanismAtHistory A z) ν)
    (S T : Dataset X n) (hST : Adjacent S T) (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    testingAdvantage ((adaptiveMechanism M A).kernel S) ((adaptiveMechanism M A).kernel T) t ≤
      testingAdvantage (gaussianReal 0 1) (gaussianReal (Real.sqrt (μ ^ 2 + ν ^ 2)) 1) t := by
  have hac : (adaptiveMechanism M A).kernel T ≪ (adaptiveMechanism M A).kernel S := by
    rw [adaptiveMechanism_apply, adaptiveMechanism_apply]
    exact (hM.absolutelyContinuous M T S hST.symm).compProd
      (Filter.Eventually.of_forall fun z =>
        (hA z).absolutelyContinuous (mechanismAtHistory A z) T S hST.symm)
  rw [testingAdvantage_eq_lintegral_rnDeriv_sub _ _ hac t ht,
    testingAdvantage_eq_lintegral_rnDeriv_sub _ _
      ((gaussianReal_absolutelyContinuous _ (by norm_num : (1 : ℝ≥0) ≠ 0)).trans
        (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0))) t ht]
  exact (adaptiveMechanism_lintegral_rnDeriv_sub_le M A μ ν hM hA S T hST t ht).trans
    (gaussianReference_product_sub_le μ ν t ht)

/-- Two-stage adaptive GDP composition for the original randomized-testing
definition. The entire transcript is retained, and every history is covered. -/
theorem isGDP_adaptiveMechanism
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated Z Y] {n : ℕ}
    (M : Mechanism X Z n) (A : Kernel (Dataset X n × Z) Y) [IsMarkovKernel A]
    (μ ν : ℝ) (hM : IsGDP M μ) (hA : ∀ z, IsGDP (mechanismAtHistory A z) ν) :
    IsGDP (adaptiveMechanism M A) (Real.sqrt (μ ^ 2 + ν ^ 2)) := by
  intro S T hST a ha
  apply gaussianTradeoff_le_of_testingAdvantage_le _ _ _ _ (Real.sqrt_nonneg _) _ a ha
  · rw [adaptiveMechanism_apply, adaptiveMechanism_apply]
    exact (hM.absolutelyContinuous M T S hST.symm).compProd
      (Filter.Eventually.of_forall fun z =>
        (hA z).absolutelyContinuous (mechanismAtHistory A z) T S hST.symm)
  · exact adaptiveMechanism_testingAdvantage_le M A μ ν hM hA S T hST

/-- Restricting to any injectively indexed block preserves GDP. -/
theorem IsGDP.restrictRecords {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n m : ℕ} (M : Mechanism X Y m) {μ : ℝ} (hM : IsGDP M μ) (e : Fin m ↪ Fin n) :
    IsGDP (M.restrictRecords e) μ := by
  intro S T hST a ha
  exact (isGDP_iff_atMostOneChange M μ).mp hM _ _ (adjacent_restrictRecords hST e) a ha

/-- A countable measurable choice of the second mechanism satisfies the same
adaptive GDP bound uniformly over the selected history. -/
theorem selectedMechanism_isGDP {X Y Z ι : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι]
    [MeasurableSpace.CountableOrCountablyGenerated Z Y] {n : ℕ}
    (M₀ : Mechanism X Z n) (M : ι → Mechanism X Y n)
    (j : Z → ι) (hj : Measurable j) {μ ν : ℝ}
    (h₀ : IsGDP M₀ μ) (h₁ : ∀ i, IsGDP (M i) ν) :
    IsGDP (adaptiveMechanism M₀ (selectedMechanismKernel M j hj))
      (Real.sqrt (μ ^ 2 + ν ^ 2)) := by
  apply isGDP_adaptiveMechanism _ _ _ _ h₀
  intro z S T hST a ha
  rw [selectedMechanismKernel_atHistory]
  exact h₁ (j z) S T hST a ha

/-- Arbitrary finite adaptive GDP composition with heterogeneous outputs and
exactly the square root of the sum of squared stage parameters. -/
theorem runAdaptive_isGDP {X : Type*} [MeasurableSpace X] {n : ℕ}
    (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]
    [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k) [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (μ : Fin k → ℝ)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val, IsGDP (mechanismAtHistory (A j) h) (μ j)) :
    IsGDP (runAdaptive Z k A) (Real.sqrt (∑ j, (μ j)^2)) := by
  induction k with
  | zero =>
    apply isGDP_of_kernel_eq
    intro S T _
    rw [runAdaptive_zero_apply, runAdaptive_zero_apply]
  | succ k ih =>
    have hh := @isGDP_adaptiveMechanism X (Z k) (AdaptiveHistory Z k) _ _ _ inferInstance n
      (runAdaptive Z k (fun j => A j.castSucc) (_hmarkov := fun j => hmarkov j.castSucc))
      (A (Fin.last k)) (hmarkov (Fin.last k))
      (Real.sqrt (∑ j : Fin k, (μ j.castSucc)^2)) (μ (Fin.last k))
      (ih (fun j => A j.castSucc) (hmarkov := fun j => hmarkov j.castSucc)
        (fun j => μ j.castSucc) (fun j => hA j.castSucc)) (hA (Fin.last k))
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hh
    rw [Fin.sum_univ_castSucc]
    convert! hh using 1

/-- A final measurable transcript readout preserves the full finite GDP budget. -/
theorem runAdaptive_postprocess_isGDP {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (Z : ℕ → Type*) [∀ j, MeasurableSpace (Z j)]
    [∀ j, MeasurableSpace.CountablyGenerated (Z j)]
    (k : ℕ) (A : AdaptiveStages (X := X) (n := n) Z k) [hmarkov : ∀ j, IsMarkovKernel (A j)]
    (μ : Fin k → ℝ)
    (hA : ∀ j, ∀ h : AdaptiveHistory Z j.val, IsGDP (mechanismAtHistory (A j) h) (μ j))
    (f : AdaptiveHistory Z k → Y) (hf : Measurable f) :
    IsGDP ((runAdaptive Z k A).postprocess f hf) (Real.sqrt (∑ j, (μ j)^2)) :=
  (runAdaptive_isGDP Z k A μ hA).postprocess _ f hf

end FormalDP
end
