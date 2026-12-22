import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable spaces for variable-length observations

A countable disjoint union of standard Borel spaces is standard Borel with
its existing measurable structure. In particular a time tag and a prefix
can be used directly as the observation of a statistical experiment.
-/

noncomputable section
open MeasureTheory
namespace FormalDP

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

theorem measurable_sigmaMk (i : ι) : Measurable (@Sigma.mk ι X i) :=
  Measurable.of_le_map (iInf_le _ i)

theorem measurable_from_sigma {A : Type*} [MeasurableSpace A] {f : (Σ i, X i) → A}
    (hf : ∀ i, Measurable (fun x => f ⟨i,x⟩)) : Measurable f := by
  refine Measurable.of_comap_le (le_iInf fun i => ?_)
  rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
  exact (hf i).comap_le

theorem measurable_sigma_fst [MeasurableSpace ι] :
    Measurable (@Sigma.fst ι X) :=
  measurable_from_sigma fun _ => measurable_const

variable [Countable ι]

theorem borelSpace_sigma [∀ i, TopologicalSpace (X i)] [∀ i, BorelSpace (X i)] :
    BorelSpace (Σ i, X i) := by
  constructor
  refine le_antisymm ?_ ?_
  · intro s hs
    have hm (i : ι) : MeasurableSet (Sigma.mk i ⁻¹' s) := measurable_sigmaMk i hs
    have he : s = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' s) := by
      ext ⟨i,x⟩
      constructor
      · exact fun hz => Set.mem_iUnion.mpr ⟨i,x,hz,rfl⟩
      · intro hz
        obtain ⟨j,y,hy,heq⟩ := Set.mem_iUnion.mp hz
        exact heq ▸ (show Sigma.mk j y ∈ s from hy)
    letI : MeasurableSpace (Σ i, X i) := borel _
    letI : BorelSpace (Σ i, X i) := ⟨rfl⟩
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      Topology.IsOpenEmbedding.sigmaMk.measurableEmbedding.measurableSet_image.mpr (hm i)
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    exact MeasurableSpace.measurableSet_iInf.mpr fun i =>
      (isOpen_sigma_iff.mp hs i).measurableSet

/-- The countable sum uses Mathlib's canonical measurable space on a sigma type. -/
theorem standardBorel_sigma [∀ i, StandardBorelSpace (X i)] :
    StandardBorelSpace (Σ i, X i) := by
  letI (i : ι) := upgradeStandardBorel (X i)
  letI : BorelSpace (Σ i, X i) := borelSpace_sigma
  infer_instance

attribute [scoped instance 100] standardBorel_sigma

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

theorem borelSpace_sum [TopologicalSpace U] [TopologicalSpace V] [BorelSpace U] [BorelSpace V] :
    BorelSpace (U ⊕ V) := by
  constructor
  refine le_antisymm ?_ ?_
  · intro s hs
    obtain ⟨hl,hr⟩ := measurableSet_sum_iff.mp hs
    have he : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext z
      cases z <;> simp
    letI : MeasurableSpace (U ⊕ V) := borel _
    letI : BorelSpace (U ⊕ V) := ⟨rfl⟩
    rw [he]
    exact (Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.mpr hl).union
      (Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.mpr hr)
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    obtain ⟨hl,hr⟩ := isOpen_sum_iff.mp hs
    exact measurableSet_sum_iff.mpr ⟨hl.measurableSet,hr.measurableSet⟩

/-- A public record may be either a finite record or an entire path. -/
theorem standardBorel_sum [StandardBorelSpace U] [StandardBorelSpace V] :
    StandardBorelSpace (U ⊕ V) := by
  letI := upgradeStandardBorel U
  letI := upgradeStandardBorel V
  letI : BorelSpace (U ⊕ V) := borelSpace_sum
  infer_instance

attribute [scoped instance 100] standardBorel_sum

end FormalDP
end
