import FormalDP.PrivateStatistics.FederatedProtocol
import FormalDP.Privacy.IndependentSiteProduct

/-! A single exchange of independent site releases as an actual public transcript. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP
namespace FederatedProtocol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {X Seed Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Seed i)]
  [yMeas : ∀ i, MeasurableSpace (Y i)] {n : ι → ℕ}

private def parallelSender (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι) (r : ℕ) : ι :=
  if h : r < Fintype.card ι then order.symm ⟨r, h⟩ else tailSite

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem measurable_updateOutput (base : ∀ i, Y i) (i : ι) :
    Measurable (Function.update base i : Y i → ((j : ι) → Y j)) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact measurable_id
  · simp only [Function.update_of_ne hj]
    exact measurable_const

/-- Encode the outputs into the full scheduled transcript. All coordinates
outside the sender's own are fixed, and the rounds after the exchange are constant. -/
def parallelEncoder (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι) (base : ∀ i, Y i)
    (y : ∀ i, Y i) : Unit × (ℕ → ι × ((i : ι) → Y i)) :=
  ((), fun r =>
    let i := parallelSender order tailSite r
    (i, if r < Fintype.card ι then Function.update base i (y i) else base))

/-- Recover each site's output from its publicly known round. -/
def parallelDecoder (order : ι ≃ Fin (Fintype.card ι))
    (t : Unit × (ℕ → ι × ((i : ι) → Y i))) : ∀ i, Y i :=
  fun i => ((t.2 (order i).val).2) i

omit [MeasurableSingletonClass ι] in
theorem measurable_parallelEncoder (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι)
    (base : ∀ i, Y i) : Measurable (parallelEncoder order tailSite base) := by
  refine measurable_const.prodMk (Measurable.of_eval fun r => ?_)
  let i := parallelSender order tailSite r
  change Measurable (fun y : ∀ i, Y i =>
    (i, if r < Fintype.card ι then Function.update base i (y i) else base))
  apply measurable_const.prodMk
  by_cases h : r < Fintype.card ι
  · simp only [ite_eq_left h]
    exact (measurable_updateOutput base i).comp (measurable_pi_apply i)
  · simp only [ite_eq_right h]
    exact measurable_const

omit [DecidableEq ι] [MeasurableSingletonClass ι] in
theorem measurable_parallelDecoder (order : ι ≃ Fin (Fintype.card ι)) :
    Measurable (parallelDecoder (Y := Y) order) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i).comp
    (measurable_snd.comp ((measurable_pi_apply (order i).val).comp measurable_snd))

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] yMeas in
/-- Decoding the scheduled transcript recovers the original vector of releases. -/
theorem parallelDecoder_encoder (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι)
    (base : ∀ i, Y i) :
    parallelDecoder order ∘ parallelEncoder order tailSite base = id := by
  funext y i
  have hs : parallelSender order tailSite (order i).val = i := by
    unfold parallelSender
    rw [dite_eq_left (order i).isLt]
    exact order.symm_apply_apply i
  simp only [Function.comp_apply, parallelDecoder, parallelEncoder, ite_eq_left (order i).isLt, id_eq]
  rw [hs, Function.update_self]

/-- The kernel induced by reading a site's own data and its private seed. -/
def parallelLocalKernel (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (_hrelease : ∀ i, Measurable (release i)) (i : ι) :
    Kernel (Dataset (X i) (n i)) (Y i) :=
  (Kernel.id ×ₖ Kernel.const _ (seed i : Measure (Seed i))).map (release i)

instance (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (hrelease : ∀ i, Measurable (release i)) (i : ι) :
    IsMarkovKernel (parallelLocalKernel seed release hrelease i) := by
  exact Kernel.IsMarkovKernel.map _ (hrelease i)

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Evaluating the local kernel pushes that site's seed law through the fixed-data readout. -/
theorem parallelLocalKernel_apply
    (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (hrelease : ∀ i, Measurable (release i)) (i : ι) (S : Dataset (X i) (n i)) :
    parallelLocalKernel seed release hrelease i S = (seed i : Measure (Seed i)).map (fun z => release i (S, z)) := by
  rw [parallelLocalKernel, Kernel.map_apply _ (hrelease i), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (hrelease i) measurable_prodMk_left]
  rfl

/-- Run each independently seeded local release once, at its fixed public round. -/
def parallel (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι) (base : ∀ i, Y i)
    (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (hrelease : ∀ i, Measurable (release i)) :
    FederatedProtocol Unit Seed X ((i : ι) → Y i) n where
  protocol :=
    { sender := fun r _ => parallelSender order tailSite r
      measurable_sender := fun _ => measurable_const
      send := fun r i z =>
        if r < Fintype.card ι then Function.update base i (release i z.2) else base
      measurable_send := fun r i => by
        by_cases hr : r < Fintype.card ι
        · simp only [ite_eq_left hr]
          exact (measurable_updateOutput base i).comp ((hrelease i).comp measurable_snd)
        · simp only [ite_eq_right hr]
          exact measurable_const }
  publicSeedLaw := ⟨Measure.dirac (), inferInstance⟩
  privateSeedLaw := seed

omit [MeasurableSingletonClass ι] in
private theorem parallel_fullTranscript
    (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι) (base : ∀ i, Y i)
    (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (hrelease : ∀ i, Measurable (release i))
    (x : (i : ι) → Dataset (X i) (n i)) (z : Unit × ((i : ι) → Seed i)) :
    (parallel order tailSite base seed release hrelease).fullTranscript (x, z) =
      parallelEncoder order tailSite base (fun i => release i (x i, z.2 i)) := by
  rcases z with ⟨⟨⟩, z⟩
  rfl

/-- The full transcript kernel is the deterministic encoding of the
joint independent kernel of the local randomized releases. -/
theorem parallel_transcriptKernel
    (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι) (base : ∀ i, Y i)
    (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (hrelease : ∀ i, Measurable (release i)) :
    (parallel order tailSite base seed release hrelease).transcriptKernel =
      (independentSiteKernel (parallelLocalKernel seed release hrelease)).map (parallelEncoder order tailSite base) := by
  let P := parallel order tailSite base seed release hrelease
  let T := parallelEncoder order tailSite base
  let ζ := Measure.pi (fun i => (seed i : Measure (Seed i)))
  have hT : Measurable T := measurable_parallelEncoder order tailSite base
  ext x A hA
  change P.transcriptKernel x A =
    ((independentSiteKernel (parallelLocalKernel seed release hrelease)).map T) x A
  have hK : P.transcriptKernel x =
      (P.seedLaw.map (Prod.mk x)).map P.fullTranscript := by
    rw [transcriptKernel, Kernel.map_apply _ P.measurable_fullTranscript,
      Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [hK, Kernel.map_apply _ hT, Measure.map_map P.measurable_fullTranscript measurable_prodMk_left]
  have hseed : P.seedLaw = ζ.map (Prod.mk ()) := by
    change (Measure.dirac ()).prod ζ = _
    exact Measure.dirac_prod (ν := ζ) ()
  rw [hseed, Measure.map_map (P.measurable_fullTranscript.comp measurable_prodMk_left)
    measurable_prodMk_left]
  let f (i : ι) (z : Seed i) := release i (x i, z)
  have hf (i : ι) : Measurable (f i) :=
    (hrelease i).comp (measurable_const.prodMk measurable_id)
  have hmf : Measurable (fun z : ∀ i, Seed i => fun i => f i (z i)) :=
    Measurable.of_eval (fun i => (hf i).comp (measurable_pi_apply i))
  have hpoint :
      ((P.fullTranscript ∘ Prod.mk x) ∘ Prod.mk ()) =
        T ∘ (fun z : ∀ i, Seed i => fun i => f i (z i)) := by
    funext z
    exact parallel_fullTranscript order tailSite base seed release hrelease x ((), z)
  rw [hpoint, ← Measure.map_map hT hmf]
  have hπ : ζ.map (fun z : ∀ i, Seed i => fun i => f i (z i)) =
      Measure.pi (fun i => (seed i : Measure (Seed i)).map (f i)) :=
    Measure.pi_map_pi (fun i => (hf i).aemeasurable)
  rw [hπ]
  have hrow : independentSiteKernel (parallelLocalKernel seed release hrelease) x =
      Measure.pi (fun i => (seed i : Measure (Seed i)).map (f i)) := by
    change Measure.pi (fun i => parallelLocalKernel seed release hrelease i (x i)) = _
    congr 1
    funext i
    exact parallelLocalKernel_apply seed release hrelease i (x i)
  rw [hrow]

/-- Each local record budget holds on the complete public transcript. -/
theorem parallel_isPrivate
    (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι) (base : ∀ i, Y i)
    (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (hrelease : ∀ i, Measurable (release i)) {ε δ : ι → ℝ}
    (hprivate : ∀ i, IsApproxDPKernel (parallelLocalKernel seed release hrelease i)
      Adjacent (ε i) (δ i)) :
    (parallel order tailSite base seed release hrelease).IsPrivate ε δ := by
  intro i
  rw [parallel_transcriptKernel]
  have hs := independentSiteKernel_isApproxDP (parallelLocalKernel seed release hrelease) i
    (fun S T : Dataset (X i) (n i) => Adjacent S T) (hprivate i)
  exact IsApproxDPKernel.postprocess _ _ (measurable_parallelEncoder order tailSite base) hs

/-- The decoded public transcript has the product law of the local
experiments, for every independent family of site input laws. -/
theorem parallel_outputLaw_map_decoder
    (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι) (base : ∀ i, Y i)
    (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (hrelease : ∀ i, Measurable (release i))
    (ν : ∀ i, Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)] :
    ((parallel order tailSite base seed release hrelease).outputLaw ν).map (parallelDecoder order) =
      Measure.pi (fun i => (ν i).bind (parallelLocalKernel seed release hrelease i)) := by
  have he := measurable_parallelEncoder order tailSite base
  have hd := measurable_parallelDecoder (Y := Y) order
  unfold outputLaw
  rw [parallel_transcriptKernel, ← Measure.map_comp _ _ he, Measure.map_map hd he,
    parallelDecoder_encoder, Measure.map_id, independentSiteKernel_product_bind]

/-- Applying a measurable estimator to the decoded transcript has exactly
its squared risk under the independent local output law. -/
theorem parallel_readoutRisk
    (order : ι ≃ Fin (Fintype.card ι)) (tailSite : ι) (base : ∀ i, Y i)
    (seed : ∀ i, ProbabilityMeasure (Seed i))
    (release : ∀ i, Dataset (X i) (n i) × Seed i → Y i)
    (hrelease : ∀ i, Measurable (release i))
    (ν : ∀ i, Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    (readout : (∀ i, Y i) → ℝ) (hr : Measurable readout) (θ : ℝ) :
    (parallel order tailSite base seed release hrelease).readoutRisk ν
        (readout ∘ parallelDecoder order) θ =
      ∫⁻ y, metricSquaredLoss θ (readout y) ∂
        (Measure.pi (fun i => (ν i).bind (parallelLocalKernel seed release hrelease i))) := by
  have hf : Measurable (fun y => metricSquaredLoss θ (readout y)) :=
    (measurable_metricSquaredLoss θ).comp hr
  rw [← parallel_outputLaw_map_decoder order tailSite base seed release hrelease ν,
    lintegral_map hf (measurable_parallelDecoder order)]
  rfl

end FederatedProtocol
end FormalDP
