import FormalDP.Statistics.Scores.Transport.ConditionalScore
import FormalDP.Probability.IndependentRecords

/-! Pairing the score of independent records with a test of a channel output. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] {p : ℕ}
    (ν : (i : ι) → Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : (i : ι) → Score (ν i) p)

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
