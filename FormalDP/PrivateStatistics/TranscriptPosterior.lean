import FormalDP.Probability.PosteriorKernel
import FormalDP.PrivateStatistics.FederatedScores
import FormalDP.PrivateStatistics.IndexedStopped
import FormalDP.PrivateStatistics.StoppedPosterior

/-!
# Posterior factorization for the transcript kernel

Lemma A.3 on the joint law of the original datasets and the actual
public history. The data spaces only need measurable structures for
the event statement. For standard Borel data, apply
`HasProductPosterior.condDistrib_pi` to obtain the conditional law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

section
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    {n : ι → ℕ}
    (ν : ∀ i, Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]

namespace FederatedProtocol

theorem product_posterior (P : FederatedProtocol G H X Y n) :
    HasProductPosterior ν P.transcriptKernel :=
  HasProductPosterior.of_realization ν _ (P.measurePreserving_data_fullTranscript (Measure.pi ν))
    (P.data_independence_and_posterior ν).2

end FederatedProtocol

variable [DecidableEq ι] [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]

namespace HiddenProtocol

theorem product_posterior [StandardBorelSpace Y] [Nonempty Y]
    (P : HiddenProtocol G (fun i => Dataset (X i) (n i)) H Y) (t : ℕ) :
    HasProductPosterior ν (P.publicKernel t) := by
  refine ((P.federated t).product_posterior ν).of_encoding _ (P.record t)
    (P.measurable_record t) (truncate t) (measurable_truncate t) (P.truncate_record t) ?_
  intro x
  rw [P.transcriptKernel_eq, P.publicKernel_apply]

end HiddenProtocol

namespace RoundProtocol

variable [Nonempty ι] {M A : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)

/-- A finite horizon (possibly zero) or the full countable transcript. -/
theorem product_posterior (T : RoundHorizon) :
    HasProductPosterior ν (P.releaseKernel T) := by
  refine ((P.implementation T).product_posterior ν).of_encoding _ (P.encodeOutput T)
    (P.measurable_encodeOutput T) (P.decodeOutput T) (P.measurable_decodeOutput T)
    (P.decode_encodeOutput T) ?_
  intro x
  rw [P.implementation_law, P.releaseKernel_apply]

/-- A public stop needs no deterministic upper bound. Only the length
and history through the stop are observed. -/
theorem stopped_product_posterior (S : PublicStopping G (Batch ι M A)) (h : P.Stops S) :
    HasProductPosterior ν (P.stoppedKernel S) := by
  let c : ∀ i, H i := fun i => Classical.arbitrary _
  refine ((P.stopped S c).product_posterior ν .all).readout _ S.record S.measurable_record
    (PublicStopping.pad P.emptyRound) (PublicStopping.measurable_pad _) ?_
    (P.pad_record_ae S c h (Measure.pi ν))
  exact Kernel.ext fun x => (P.stoppedKernel_read S c x).symm.trans
    (Kernel.map_apply _ S.measurable_record x).symm

end RoundProtocol
end

variable {ι : Type*} {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t i, StandardBorelSpace (H t i)] [∀ t, StandardBorelSpace (A t)]
    [∀ t i, Nonempty (M t i)] [∀ t i, Nonempty (H t i)] [∀ t, Nonempty (A t)]
variable [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ}
    (P : IndexedProtocol G (fun i => Dataset (X i) (n i)) H M A)
    (ν : ∀ i, Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]

namespace IndexedProtocol

/-- State, message and server spaces may change at every round. -/
theorem product_posterior (T : RoundHorizon) :
    HasProductPosterior ν (P.releaseKernel T) := by
  let E := P.realEncoding
  exact ((E.protocol P).product_posterior ν T).of_encoding _ _ (E.output T).measurable_encode
    _ (E.output T).measurable_decode (E.output T).leftInverse (P.encode E T)

/-- Product posterior on the disjoint union of length-dependent histories. -/
theorem stopped_product_posterior (S : IndexedStopping G (IndexedBatch M A)) (h : P.Stops S) :
    HasProductPosterior ν (P.stoppedKernel S) := by
  let E := P.realEncoding
  exact ((E.protocol P).stopped_product_posterior ν (E.stopping S)
    ((P.stops_iff S E).mpr h)).of_encoding _ _ E.records.measurable_encode
      _ E.records.measurable_decode E.records.leftInverse (P.stopped_encode S E)

end IndexedProtocol
end FormalDP
end
