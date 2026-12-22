import FormalDP.PrivateStatistics.FederatedProtocol
import FormalDP.Probability.IID

/-! Restricting a private public protocol to a measurable record subexperiment. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP.FederatedProtocol

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}
  (P : FederatedProtocol PublicSeed PrivateSeed X Message n)
  (f : (i : ι) → Y i → X i) (hf : ∀ i, Measurable (f i))

private def mapData (T : (i : ι) → Dataset (Y i) (n i)) : (i : ι) → Dataset (X i) (n i) :=
  fun i j => f i (T i j)

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
include hf in
private theorem measurable_mapData : Measurable (mapData (n := n) f) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (hf i).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Run the original publicly scheduled protocol after mapping each record
within its own site. The public dispatch and all seeds retain their laws. -/
def comapRecords : FederatedProtocol PublicSeed PrivateSeed Y Message n where
  protocol :=
    { sender := P.protocol.sender
      measurable_sender := P.protocol.measurable_sender
      send := fun r i h => P.protocol.send r i
        (h.1, ((fun j => f i (h.2.1 j)), h.2.2))
      measurable_send := fun r i => by
        apply (P.protocol.measurable_send r i).comp
        refine measurable_fst.prodMk ((measurable_pi_lambda _ fun j => ?_).prodMk
          (measurable_snd.comp measurable_snd))
        exact (hf i).comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) }
  publicSeedLaw := P.publicSeedLaw
  privateSeedLaw := P.privateSeedLaw

omit [Fintype ι] [MeasurableSingletonClass ι] in
private theorem comapRecords_past_eq
    (z : ((i : ι) → Dataset (Y i) (n i)) × (PublicSeed × ((i : ι) → PrivateSeed i))) :
    ∀ r, (P.comapRecords f hf).protocol.pastMessages (fun a => a.2.1)
        (fun i a => (a.1 i, a.2.2 i)) r z =
      P.protocol.pastMessages (fun a => a.2.1) (fun i a => (a.1 i, a.2.2 i))
        r (mapData f z.1, z.2) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [PublicTranscript.Protocol.pastMessages_succ, PublicTranscript.Protocol.pastMessages_succ, ih]
    unfold PublicTranscript.Protocol.nextMessage PublicTranscript.Protocol.history
    rw [ih]
    rfl

omit [Fintype ι] [MeasurableSingletonClass ι] in
/-- The recorded complete transcripts agree pathwise under record mapping. -/
theorem comapRecords_fullTranscript
    (z : ((i : ι) → Dataset (Y i) (n i)) × (PublicSeed × ((i : ι) → PrivateSeed i))) :
    (P.comapRecords f hf).fullTranscript z = P.fullTranscript (mapData f z.1, z.2) := by
  unfold fullTranscript PublicTranscript.Protocol.completeWithSenders
  congr 1
  funext r
  unfold PublicTranscript.Protocol.nextMessage PublicTranscript.Protocol.history
  rw [comapRecords_past_eq P f hf z r]
  rfl

/-- The complete transcript kernel is the original kernel evaluated on the
mapped deterministic database. -/
theorem comapRecords_transcriptKernel (T : (i : ι) → Dataset (Y i) (n i)) :
    (P.comapRecords f hf).transcriptKernel T = P.transcriptKernel (mapData f T) := by
  let g (y : ((i : ι) → Dataset (Y i) (n i)) × (PublicSeed × ((i : ι) → PrivateSeed i))) :=
    (mapData f y.1, y.2)
  have hg : Measurable g := ((measurable_mapData (n := n) f hf).comp measurable_fst).prodMk measurable_snd
  let C := P.comapRecords f hf
  have hSeed : C.seedLaw = P.seedLaw := rfl
  have hG : C.fullTranscript = P.fullTranscript ∘ g :=
    funext (comapRecords_fullTranscript P f hf)
  ext B hB
  change C.transcriptKernel T B = P.transcriptKernel (mapData f T) B
  simp only [transcriptKernel]
  rw [Kernel.map_apply' _ C.measurable_fullTranscript _ hB,
    Kernel.map_apply' _ P.measurable_fullTranscript _ hB,
    Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.id_apply,
    Kernel.const_apply, Kernel.const_apply, hSeed, Measure.dirac_prod, Measure.dirac_prod]
  rw [Measure.map_apply (by fun_prop : Measurable (Prod.mk T)) (C.measurable_fullTranscript hB),
    Measure.map_apply (by fun_prop : Measurable (Prod.mk (mapData f T))) (P.measurable_fullTranscript hB),
    hG]
  rfl

/-- Restricting to an injective record family preserves exactly the
replace-one budgets at every site. -/
theorem comapRecords_private {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ)
    (hinj : ∀ i, Function.Injective (f i)) :
    (P.comapRecords f hf).IsPrivate ε δ := by
  intro i S T hST B hB
  change (P.comapRecords f hf).transcriptKernel S B ≤
    approxDPFactor (ε i) * (P.comapRecords f hf).transcriptKernel T B + approxDPDefect (δ i)
  rw [comapRecords_transcriptKernel, comapRecords_transcriptKernel]
  apply hP i _ _ _ B hB
  obtain ⟨⟨j, hj, hrest⟩, hsites⟩ := hST
  refine ⟨⟨j, fun h => hj (hinj i h), fun k hk => congrArg (f i) (hrest k hk)⟩, ?_⟩
  intro l hl
  unfold mapData
  rw [hsites l hl]

/-- Independent sampling followed by per-record mapping agrees with
running the restricted protocol on the original independent site laws. -/
theorem comapRecords_outputLaw
    (ν : (i : ι) → Measure (Dataset (Y i) (n i))) [∀ i, IsProbabilityMeasure (ν i)] :
    (P.comapRecords f hf).outputLaw ν = P.outputLaw
      (fun i => (ν i).map (fun T j => f i (T j))) := by
  let F (i : ι) (T : Dataset (Y i) (n i)) : Dataset (X i) (n i) := fun j => f i (T j)
  have hm (i : ι) : Measurable (F i) :=
    measurable_pi_lambda _ (fun j => (hf i).comp (measurable_pi_apply j))
  have hmap : (Measure.pi ν).map (mapData (n := n) f) =
      Measure.pi (fun i => (ν i).map (F i)) := by
    change Measure.map (fun T i => F i (T i)) (Measure.pi ν) = _
    exact Measure.pi_map_pi (fun i => (hm i).aemeasurable)
  change (P.comapRecords f hf).outputLaw ν = P.outputLaw (fun i => (ν i).map (F i))
  unfold outputLaw
  rw [← hmap]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (P.transcriptKernel.measurable_coe hA) (measurable_mapData f hf)]
  simp_rw [comapRecords_transcriptKernel]

end FormalDP.FederatedProtocol
end
