import FormalDP.Probability.IndexedPosterior

/-!
# Posterior factorization from original finite marginals

The readouts of increasing histories generate the path sigma-algebra,
even when the alphabet changes from round to round. Factorization
passes from these readouts to the complete path without imposing any
conditions on the way the path kernel is implemented.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

namespace IndexedHistory
variable {G : Type*} {Y : ℕ → Type*} [MeasurableSpace G] [∀ i, MeasurableSpace (Y i)]

def cut {s t : ℕ} (h : s ≤ t) (g : IndexedHistory G Y t) : IndexedHistory G Y s :=
  (g.1,fun j => g.2 (Fin.castLE h j))

theorem measurable_cut {s t : ℕ} (h : s ≤ t) : Measurable (cut (G := G) (Y := Y) h) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    (measurable_pi_apply (Fin.castLE h j)).comp measurable_snd)

omit [MeasurableSpace G] [∀ i, MeasurableSpace (Y i)] in
theorem cut_take {s t : ℕ} (h : s ≤ t) (g : IndexedPath G Y) :
    cut h (take t g) = take s g := rfl

theorem take_mono : Monotone (fun t =>
    MeasurableSpace.comap (take (G := G) (Y := Y) t) inferInstance) := by
  intro s t h
  exact MeasurableSpace.comap_le_comap_of_eq_comp (cut h) (measurable_cut h) rfl

/-- All path coordinates can be read from finite histories. -/
theorem take_generate :
    (⨆ t, MeasurableSpace.comap (take (G := G) (Y := Y) t) inferInstance) =
      (inferInstance : MeasurableSpace (IndexedPath G Y)) := by
  let F (t : ℕ) := MeasurableSpace.comap (take (G := G) (Y := Y) t) inferInstance
  have hm (t : ℕ) : Measurable[⨆ n, F n] (take (G := G) (Y := Y) t) :=
    Measurable.of_comap_le (le_iSup F t)
  refine le_antisymm (iSup_le fun t => (measurable_take t).comap_le) ?_
  have hs : Measurable[⨆ n, F n] (Prod.snd : IndexedPath G Y → ∀ i, Y i) := by
    letI : MeasurableSpace (IndexedPath G Y) := ⨆ n, F n
    exact measurable_pi_lambda _ fun n => measurable_latest.comp (hm (n+1))
  have hi : Measurable[⨆ n, F n] (id : IndexedPath G Y → IndexedPath G Y) :=
    (hm 0).fst.prodMk hs
  simpa only [MeasurableSpace.comap_id] using hi.comap_le

end IndexedHistory

namespace HasProductPosterior
variable {ι W : Type*} [Fintype ι] [mW : MeasurableSpace W]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (K : Kernel (∀ i, D i) W) [IsMarkovKernel K]

/-- Pull a result for a coarser readout back to the data-output pair. -/
theorem pullback_map {V : Type*} [MeasurableSpace V] {f : W → V} (hf : Measurable f)
    (h : letI := Kernel.IsMarkovKernel.map K hf
         HasProductPosterior ν (K.map f)) :
    PublicTranscript.PosteriorFactors (Measure.pi ν ⊗ₘ K)
      (MeasurableSpace.comap Prod.snd (MeasurableSpace.comap f inferInstance))
      (fun i => MeasurableSpace.comap (fun z => z.1 i) inferInstance) := by
  letI := Kernel.IsMarkovKernel.map K hf
  have hp : MeasurePreserving (Prod.map id f)
      (Measure.pi ν ⊗ₘ K) (Measure.pi ν ⊗ₘ K.map f) :=
    ⟨measurable_id.prodMap hf, (Measure.compProd_map hf).symm⟩
  have hh := PublicTranscript.PosteriorFactors.pullback hp measurable_snd.comap_le
    (fun i => ((measurable_pi_apply i).comp measurable_fst).comap_le) h
  simp only [MeasurableSpace.comap_comp] at hh ⊢
  exact hh

theorem of_generating_readouts {V : ℕ → Type*} [∀ t, MeasurableSpace (V t)]
    (f : ∀ t, W → V t) (hf : ∀ t, Measurable (f t))
    (hm : Monotone (fun t => MeasurableSpace.comap (f t) inferInstance))
    (hg : (⨆ t, MeasurableSpace.comap (f t) inferInstance) = mW)
    (h : ∀ t, letI := Kernel.IsMarkovKernel.map K (hf t)
              HasProductPosterior ν (K.map (f t))) :
    HasProductPosterior ν K := by
  let F : Filtration ℕ (inferInstance : MeasurableSpace ((∀ i, D i) × W)) :=
    ⟨fun t => MeasurableSpace.comap Prod.snd (MeasurableSpace.comap (f t) inferInstance),
      fun _ _ hst => MeasurableSpace.comap_mono (hm hst),
      fun t => (MeasurableSpace.comap_mono (hf t).comap_le).trans measurable_snd.comap_le⟩
  have he : (⨆ t, F t) = MeasurableSpace.comap Prod.snd mW := by
    change (⨆ t, MeasurableSpace.comap Prod.snd (MeasurableSpace.comap (f t) inferInstance)) = _
    rw [← MeasurableSpace.comap_iSup,hg]
  unfold HasProductPosterior
  rw [← he]
  exact PublicTranscript.PosteriorFactors.iSup_filtration (F := F)
    (fun t => pullback_map ν K (hf t) (h t))

end HasProductPosterior

namespace IndexedProtocol
open HiddenProtocol (Family)
open IndexedHistory
variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A
variable [Fintype ι]
variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)]

include P in
/-- Each kernel realizing the given finite protocol on every prefix
has the product posterior property for its full path. -/
theorem posterior_of_prefixes
    (K : Kernel Data (IndexedPath G (IndexedBatch M A))) [IsMarkovKernel K]
    (he : ∀ t x, (K x).map (IndexedHistory.take t) = P.publicAt x t) :
    HasProductPosterior ν K := by
  refine HasProductPosterior.of_generating_readouts ν K IndexedHistory.take
    measurable_take take_mono take_generate ?_
  intro t
  have hu : K.map (IndexedHistory.take t) = P.publicKernel t := by
    ext1 x
    rw [Kernel.map_apply _ (measurable_take t), he, publicKernel_apply]
  letI := Kernel.IsMarkovKernel.map K (measurable_take t)
  rw [hu]
  exact P.public_posterior ν t

end IndexedProtocol
end FormalDP
end
