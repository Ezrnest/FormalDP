import FormalDP.Privacy.ApproximateDP
import FormalDP.Probability.IID
import Mathlib.Probability.Independence.Integration

/-! Record replacement privacy of independent site releases. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Classical
open scoped ENNReal

namespace FormalDP

variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]

omit [Fintype ι] in
private theorem measurable_dependentUpdate (i : ι) :
    Measurable (fun z : (∀ i, Y i) × Y i => Function.update z.1 i z.2) := by
  apply measurable_pi_lambda
  intro j
  by_cases hji : j=i
  · subst j
    simpa using (measurable_snd : Measurable (Prod.snd : (∀ i, Y i) × Y i → Y i))
  · simp only [Function.update_of_ne hji]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem dependentPi_update_eq_map (R : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (R i)]
    (i : ι) (P : Measure (Y i)) [IsProbabilityMeasure P] :
    ((Measure.pi R).prod P).map (fun z : (∀ i, Y i) × Y i => Function.update z.1 i z.2) =
      Measure.pi (Function.update R i P) := by
  letI (j : ι) : IsProbabilityMeasure (Function.update R i P j) := by
    by_cases hji : j=i
    · subst j; simpa only [Function.update_self] using (inferInstance : IsProbabilityMeasure P)
    · simpa only [Function.update_of_ne hji] using (inferInstance : IsProbabilityMeasure (R j))
  apply (Measure.pi_eq (μ := Function.update R i P) ?_).symm
  intro A hA
  rw [Measure.map_apply (measurable_dependentUpdate i) (MeasurableSet.univ_pi hA)]
  have he : (fun z : (∀ i, Y i) × Y i => Function.update z.1 i z.2) ⁻¹' (Set.univ.pi A) =
      (Set.univ.pi (Function.update A i Set.univ)) ×ˢ A i := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    constructor
    · intro h
      refine ⟨?_, by simpa using h i⟩
      intro j
      by_cases hji : j=i
      · subst j; simp
      · simpa only [Function.update_of_ne hji] using h j
    · rintro ⟨h₁,h₂⟩ j
      by_cases hji : j=i
      · subst j; simpa using h₂
      · simpa only [Function.update_of_ne hji] using h₁ j
  rw [he, Measure.prod_prod, Measure.pi_pi]
  have hR : (fun j => R j (Function.update A i Set.univ j)) =
      Function.update (fun j => R j (A j)) i 1 := by
    funext j
    by_cases hji : j=i
    · subst j; simp
    · simp only [Function.update_of_ne hji]
  have hP : (fun j => Function.update R i P j (A j)) =
      Function.update (fun j => R j (A j)) i (P (A i)) := by
    funext j
    by_cases hji : j=i
    · subst j; simp
    · simp only [Function.update_of_ne hji]
  rw [hR,hP, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_update_of_mem (Finset.mem_univ i), one_mul]
  exact mul_comm _ _

/-- A one-site ordered privacy inequality also holds after publishing every
other independent output, even when the output type varies by site. -/
theorem independentSiteProduct_update_le (R : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (R i)] (i : ι) (P : Measure (Y i)) [IsProbabilityMeasure P]
    {ε δ : ℝ}
    (h : ∀ A : Set (Y i), MeasurableSet A → P A ≤ approxDPFactor ε * R i A + approxDPDefect δ)
    (A : Set (∀ i, Y i)) (hA : MeasurableSet A) :
    Measure.pi (Function.update R i P) A ≤ approxDPFactor ε * Measure.pi R A + approxDPDefect δ := by
  have hself : Function.update R i (R i) = R := Function.update_eq_self _ _
  let f (z : (∀ i, Y i) × Y i) := Function.update z.1 i z.2
  let B := f ⁻¹' A
  have hB : MeasurableSet B := (measurable_dependentUpdate i) hA
  have he (Q : Measure (Y i)) [IsProbabilityMeasure Q] :
      Measure.pi (Function.update R i Q) A = ∫⁻ z, Q (Prod.mk z ⁻¹' B) ∂Measure.pi R := by
    rw [← dependentPi_update_eq_map R i Q, Measure.map_apply (measurable_dependentUpdate i) hA]
    exact Measure.prod_apply hB
  have hR : Measure.pi R A = ∫⁻ z, R i (Prod.mk z ⁻¹' B) ∂Measure.pi R := by
    simpa only [hself] using he (R i)
  rw [he P,hR]
  calc
    _ ≤ ∫⁻ z, approxDPFactor ε * R i (Prod.mk z ⁻¹' B) + approxDPDefect δ ∂Measure.pi R :=
      lintegral_mono (fun z => h _ (measurable_prodMk_left hB))
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _
        (measurable_measure_prodMk_left hB), lintegral_const, measure_univ, mul_one]

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Joint law of independent releases, each applied only to its own site. -/
def independentSiteKernel (K : ∀ i, Kernel (X i) (Y i))
    [∀ i, IsMarkovKernel (K i)] : Kernel (∀ i, X i) (∀ i, Y i) where
  toFun x := Measure.pi (fun i => K i (x i))
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨A, hA, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ (fun i _ =>
      ((K i).measurable_coe (hA i (Set.mem_univ i))).comp (measurable_pi_apply i))

instance (K : ∀ i, Kernel (X i) (Y i)) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (independentSiteKernel K) := ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩

/-- Each site's privacy budget is inherited by the full one-round joint
release, with the local relation arbitrary. -/
theorem independentSiteKernel_isApproxDP (K : ∀ i, Kernel (X i) (Y i))
    [∀ i, IsMarkovKernel (K i)] (i : ι) (Adj : X i → X i → Prop) {ε δ : ℝ}
    (h : IsApproxDPKernel (K i) Adj ε δ) :
    IsApproxDPKernel (independentSiteKernel K)
      (fun s t => Adj (s i) (t i) ∧ ∀ j, j ≠ i → s j = t j) ε δ := by
  intro s t hst A hA
  have hf : (fun j => K j (s j)) = Function.update (fun j => K j (t j)) i (K i (s i)) := by
    funext j
    by_cases hji : j=i
    · subst j; simp
    · simp only [Function.update_of_ne hji, hst.2 j hji]
  change Measure.pi (fun j => K j (s j)) A ≤ approxDPFactor ε * Measure.pi (fun j => K j (t j)) A + _
  rw [hf]
  exact independentSiteProduct_update_le _ i _ (fun A hA => h (s i) (t i) hst.1 A hA) A hA

/-- Integrating independent site kernels against independent site input
experiments gives the product of their actual marginal output experiments. -/
theorem independentSiteKernel_product_bind (K : ∀ i, Kernel (X i) (Y i))
    [∀ i, IsMarkovKernel (K i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)] :
    (Measure.pi P).bind (independentSiteKernel K) = Measure.pi (fun i => (P i).bind (K i)) := by
  apply (Measure.pi_eq (μ := fun i => (P i).bind (K i)) ?_).symm
  intro A hA
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) (Kernel.aemeasurable _)]
  let f (i : ι) (x : X i) := K i x (A i)
  have hf (i : ι) : Measurable (f i) := (K i).measurable_coe (hA i)
  change (∫⁻ S, Measure.pi (fun i => K i (S i)) (Set.univ.pi A) ∂Measure.pi P) = _
  simp only [Measure.pi_pi]
  calc
    _ = ∏ i, ∫⁻ S : (∀ i, X i), f i (S i) ∂(Measure.pi P) :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
        (iIndepFun_pi (fun i => (hf i).aemeasurable))
        (fun i => (hf i).comp (measurable_pi_apply i))
    _ = ∏ i, ∫⁻ x, f i x ∂(P i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (measurePreserving_eval P i).lintegral_comp (hf i)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Measure.bind_apply (hA i) (Kernel.aemeasurable _)]

end FormalDP
end
