import FormalDP.Statistics.Scores.Transport.ConditionalScore
import FormalDP.Probability.IndependentRecords

/-! Scores of independent observations with arbitrary coordinate laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] {p : ℕ}
    (ν : (i : ι) → Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : (i : ι) → Score (ν i) p)

/-- Sum of centered record scores under independent sampling. -/
def independentScore : Score (Measure.pi ν) p where
  toFun x := ∑ i, (s i).toFun (x i)
  memLp := memLp_finsetSum _ fun i _ =>
    (s i).memLp.comp_measurePreserving (measurePreserving_eval ν i)
  centered := by
    have hi (i : ι) : Integrable (fun x : ∀ j, D j => (s i).toFun (x i)) (Measure.pi ν) :=
      ((s i).memLp.comp_measurePreserving (measurePreserving_eval ν i)).integrable (by norm_num)
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_eq_zero
    intro i _
    have h := measurePreserving_eval ν i
    have e := integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable (s i).toFun _ by rw [h.map_eq]; exact (s i).memLp.aestronglyMeasurable)
    rw [h.map_eq] at e
    exact e.symm.trans (s i).centered

theorem independentScore_fisher_quadratic (a : E p) :
    ⟪a, fisherInformation (independentScore ν s) a⟫ =
      ∑ i, ⟪a, fisherInformation (s i) a⟫ := by
  have v := variance_sum_pi (μ := ν) (X := fun i x => ⟪(s i).toFun x, a⟫)
    (fun i => (s i).memLp.inner_const a)
  have he : (∑ i, fun x : ∀ j, D j => ⟪(s i).toFun (x i), a⟫) =
      fun x => ⟪(independentScore ν s).toFun x, a⟫ := by
    funext x
    simp only [Finset.sum_apply, independentScore, sum_inner]
  rw [he, variance_of_integral_eq_zero
    ((independentScore ν s).memLp.inner_const a).aestronglyMeasurable.aemeasurable
    (score_mean_inner (independentScore ν s) a)] at v
  rw [fisherInformation_quadratic, v]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_of_integral_eq_zero ((s i).memLp.inner_const a).aestronglyMeasurable.aemeasurable
    (score_mean_inner (s i) a), fisherInformation_quadratic]

/-- Additivity holds even when the record Fisher operators have different
kernels or the sample is empty. -/
theorem independentScore_fisher :
    fisherInformation (independentScore ν s) = ∑ i, fisherInformation (s i) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp [fisherInformation_selfAdjoint])
  intro a
  simpa only [sum_apply, inner_sum] using independentScore_fisher_quadratic ν s a

variable (K : Kernel ((i : ι) → D i) Y) [IsMarkovKernel K]
    {V : Y → E p} (hV : MemLp V 2 (K ∘ₘ Measure.pi ν))
private theorem integrable_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → E p} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  apply (integrable_product_of_memLp_two hf.norm hg.norm).mono'
    (hf.aestronglyMeasurable.inner (𝕜 := ℝ) hg.aestronglyMeasurable)
  exact ae_of_all _ fun x => norm_inner_le_norm (𝕜 := ℝ) (f x) (g x)

include hV

private theorem score_pairing_integrable (i : ι) :
    Integrable (fun z : ((j : ι) → D j) × Y => ⟪(s i).toFun (z.1 i), V z.2⟫)
      (Measure.pi ν ⊗ₘ K) := by
  have hfst : MeasurePreserving Prod.fst (Measure.pi ν ⊗ₘ K) (Measure.pi ν) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hsnd : MeasurePreserving Prod.snd (Measure.pi ν ⊗ₘ K) (K ∘ₘ Measure.pi ν) :=
    ⟨measurable_snd, Measure.snd_compProd _ _⟩
  exact integrable_pair ((s i).memLp.comp_measurePreserving ((measurePreserving_eval ν i).comp hfst))
    (hV.comp_measurePreserving hsnd)

/-- Apply a square-integrable vector test to the projected total score,
then disintegrate the pairing one record at a time. -/
theorem independentScore_pairing_sum [DecidableEq ι] :
    (∫ y, ⟪(kernelScore (independentScore ν s) K).toFun y, V y⟫ ∂K ∘ₘ Measure.pi ν) =
      ∑ i, ∫ z : D i × Y, ⟪(s i).toFun z.1, V z.2⟫
        ∂(ν i ⊗ₘ averagedKernel (recordContextKernel K i) (Measure.pi ν)) := by
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  let S := independentScore ν s
  let U := kernelScore S K
  have hfst : MeasurePreserving Prod.fst (Measure.pi ν ⊗ₘ K) (Measure.pi ν) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hsnd : MeasurePreserving Prod.snd (Measure.pi ν ⊗ₘ K) (K ∘ₘ Measure.pi ν) :=
    ⟨measurable_snd, Measure.snd_compProd _ _⟩
  calc
    _ = ∑ j, ∫ y, ⟪U.toFun y, e j⟫ * ⟪e j, V y⟫ ∂K ∘ₘ Measure.pi ν := by
      rw [← integral_finsetSum _ (fun j _ => integrable_product_of_memLp_two
        (U.memLp.inner_const (𝕜 := ℝ) (e j)) (hV.const_inner (𝕜 := ℝ) (e j)))]
      exact integral_congr_ae (ae_of_all _ fun y => (e.sum_inner_mul_inner _ _).symm)
    _ = ∫ z, ⟪S.toFun z.1, V z.2⟫ ∂(Measure.pi ν ⊗ₘ K) := by
      have hint (j : Fin p) : Integrable (fun z : ((i : ι) → D i) × Y =>
          ⟪S.toFun z.1, e j⟫ * ⟪e j, V z.2⟫) (Measure.pi ν ⊗ₘ K) :=
        integrable_product_of_memLp_two
          ((S.memLp.inner_const (𝕜 := ℝ) (e j)).comp_measurePreserving hfst)
          ((hV.const_inner (𝕜 := ℝ) (e j)).comp_measurePreserving hsnd)
      have heq (j : Fin p) :
          (∫ y, ⟪U.toFun y, e j⟫ * ⟪e j, V y⟫ ∂K ∘ₘ Measure.pi ν) =
          ∫ z, ⟪S.toFun z.1, e j⟫ * ⟪e j, V z.2⟫ ∂(Measure.pi ν ⊗ₘ K) := by
        exact kernelScore_pairing S K (e j) (g := fun y => ⟪e j, V y⟫)
          (hV.const_inner (𝕜 := ℝ) (e j))
      rw [Finset.sum_congr rfl (fun j _ => heq j), ← integral_finsetSum _ (fun j _ => hint j)]
      exact integral_congr_ae (ae_of_all _ fun z => e.sum_inner_mul_inner _ _)
    _ = _ := by
      simp only [S, independentScore, sum_inner]
      rw [integral_finsetSum _ (fun i _ => score_pairing_integrable ν s K hV i)]
      apply Finset.sum_congr rfl
      intro i _
      have h := measurePreserving_independentRecord ν K i
      have ht : Integrable (fun z : D i × Y => ⟪(s i).toFun z.1, V z.2⟫)
          (ν i ⊗ₘ averagedKernel (recordContextKernel K i) (Measure.pi ν)) := by
        have h1 : MeasurePreserving Prod.fst
            (ν i ⊗ₘ averagedKernel (recordContextKernel K i) (Measure.pi ν)) (ν i) :=
          ⟨measurable_fst, Measure.fst_compProd _ _⟩
        have h2 : MeasurePreserving Prod.snd
            (ν i ⊗ₘ averagedKernel (recordContextKernel K i) (Measure.pi ν)) (K ∘ₘ Measure.pi ν) :=
          ⟨measurable_snd, (Measure.snd_compProd _ _).trans (independentRecord_mixture ν K i)⟩
        exact integrable_pair ((s i).memLp.comp_measurePreserving h1) (hV.comp_measurePreserving h2)
      rw [← h.map_eq] at ht ⊢
      exact (integral_map h.measurable.aemeasurable ht.aestronglyMeasurable).symm

end FormalDP
end
