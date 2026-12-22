import FormalDP.Probability.HiddenExecution
import FormalDP.PrivateStatistics.FederatedProtocol

/-!
# Privacy, posteriors and losses under compilation

For every pair of deterministic inputs the original finite protocol and
its seeded implementation have identical Rényi divergence at each order.
We also transfer arbitrary transcript losses and the posterior product law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
namespace FormalDP

variable {ι : Type*} [MeasurableSpace ι] {G Y : Type*}
    [MeasurableSpace G] [MeasurableSpace Y]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    {n : ι → ℕ}

namespace PublicTranscript
namespace Protocol

/-- Execution is unchanged by reindexing the underlying sample space. -/
theorem complete_comp {Ω Ω' : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (P : Protocol G S Y) (seed : Ω → G) (state : (i : ι) → Ω → S i) (f : Ω' → Ω) :
    P.completeWithSenders seed state ∘ f =
      P.completeWithSenders (seed ∘ f) (fun i => state i ∘ f) := by
  funext z
  have he (t : ℕ) : P.pastMessages seed state t (f z) =
      P.pastMessages (seed ∘ f) (fun i => state i ∘ f) t z := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pastMessages_succ, pastMessages_succ]
      unfold nextMessage history
      rw [ih]
      rfl
  refine Prod.ext rfl (funext fun t => ?_)
  dsimp only [Function.comp_apply, completeWithSenders, nextMessage, history]
  rw [he]

end Protocol
end PublicTranscript

namespace HiddenProtocol

variable [Fintype ι] [DecidableEq ι] [MeasurableSingletonClass ι]
    [StandardBorelSpace Y] [Nonempty Y]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    (P : HiddenProtocol G (fun i => Dataset (X i) (n i)) H Y)
local notation "Data" => Family (fun i => Dataset (X i) (n i))
local notation "Hist" => History G Y
local notation "Sample" => fun T => FederatedProtocol.ExperimentSpace G (fun _ => Tape T) X n

/-- Interpret the ordered hidden-state kernels as a seeded federation. -/
def federated (T : ℕ) : FederatedProtocol G (fun _ => Tape T) X Y n where
  protocol := P.compiled T
  publicSeedLaw := P.publicLaw
  privateSeedLaw := fun _ => ⟨Measure.pi (fun _ => volume), by infer_instance⟩

theorem transcriptKernel_eq (T : ℕ) (x : Data) :
    (P.federated T).transcriptKernel x = (P.publicAt x T).map (P.record T) := by
  rw [FederatedProtocol.transcriptKernel, Kernel.map_apply _ (P.federated T).measurable_fullTranscript,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (P.federated T).measurable_fullTranscript
      (show Measurable (Prod.mk x : G × (ι → Tape T) → _) from measurable_const.prodMk measurable_id)]
  unfold FederatedProtocol.fullTranscript
  rw [PublicTranscript.Protocol.complete_comp]
  exact P.complete_law T x

theorem truncate_law (T : ℕ) (x : Data) :
    ((P.federated T).transcriptKernel x).map (truncate T) = P.publicAt x T := by
  rw [P.transcriptKernel_eq, Measure.map_map (measurable_truncate T) (P.measurable_record T),
    show truncate T ∘ P.record T = id from funext (P.truncate_record T), Measure.map_id]

/-- Full-transcript privacy on the original, unpadded public space. -/
def IsZCDP (T : ℕ) (ρ : ι → ℝ) : Prop :=
  ∀ i (x x' : Data), Adjacent (x i) (x' i) → (∀ j, j ≠ i → x j = x' j) →
    ∀ a : RenyiOrder, renyiDivergence a (P.publicAt x T) (P.publicAt x' T) ≤
      ((a : ℝ) * ρ i : ℝ)

theorem divergence_eq (T : ℕ) (x x' : Data) (a : RenyiOrder) :
    renyiDivergence a ((P.federated T).transcriptKernel x)
      ((P.federated T).transcriptKernel x') =
      renyiDivergence a (P.publicAt x T) (P.publicAt x' T) := by
  apply le_antisymm
  · rw [P.transcriptKernel_eq, P.transcriptKernel_eq]
    exact renyiDivergence_map_le a _ _ _ (P.measurable_record T)
  · rw [← P.truncate_law T x, ← P.truncate_law T x']
    exact renyiDivergence_map_le a _ _ _ (measurable_truncate T)

/-- `def:full-transcript-zcdp` (II.2), with no loss of budget. -/
theorem federated_zcdp_iff (T : ℕ) (ρ : ι → ℝ) :
    (P.federated T).IsTranscriptZCDP ρ ↔ P.IsZCDP T ρ := by
  simp only [FederatedProtocol.IsTranscriptZCDP, IsZCDP, P.divergence_eq]

/-- The probability kernel of the original public transcript. -/
def publicKernel (T : ℕ) : Kernel Data (Hist T) :=
  (P.federated T).transcriptKernel.map (truncate T)

instance (T : ℕ) : IsMarkovKernel (P.publicKernel T) :=
  Kernel.IsMarkovKernel.map _ (measurable_truncate T)

theorem publicKernel_apply (T : ℕ) (x : Data) :
    P.publicKernel T x = P.publicAt x T := by
  rw [publicKernel, Kernel.map_apply _ (measurable_truncate T), P.truncate_law]

/-- The original public history on the common space of data and seeds. -/
def observe (T : ℕ) : Sample T → Hist T := truncate T ∘ (P.federated T).fullTranscript

theorem measurable_observe (T : ℕ) : Measurable (P.observe T) :=
  (measurable_truncate T).comp (P.federated T).measurable_fullTranscript

omit [Fintype ι] in
theorem record_observe (T : ℕ) : P.record T ∘ P.observe T = (P.federated T).fullTranscript := by
  funext w
  rcases w with ⟨x,z⟩
  let Q := P.federated T
  have he : Q.fullTranscript (x,z) = P.record T (P.live T x T z).1 := by
    have hc := PublicTranscript.Protocol.complete_comp Q.protocol
      (fun a : Sample T => a.2.1) (fun i (a : Sample T) => (a.1 i,a.2.2 i))
      (Prod.mk x : G × (ι → Tape T) → Sample T)
    exact (congrFun hc z).trans (P.record_live T x z).symm
  change P.record T (truncate T (Q.fullTranscript (x,z))) = Q.fullTranscript (x,z)
  rw [he, P.truncate_record]

omit [Fintype ι] in
theorem observe_comap (T : ℕ) :
    MeasurableSpace.comap (P.observe T) inferInstance =
      MeasurableSpace.comap (P.federated T).fullTranscript inferInstance := by
  apply le_antisymm
  · have hm : Measurable[MeasurableSpace.comap (P.federated T).fullTranscript inferInstance]
        (P.federated T).fullTranscript := Measurable.of_comap_le le_rfl
    exact ((measurable_truncate T).comp hm).comap_le
  · have hm : Measurable[MeasurableSpace.comap (P.observe T) inferInstance] (P.observe T) :=
      Measurable.of_comap_le le_rfl
    rw [← P.record_observe T]
    exact ((P.measurable_record T).comp hm).comap_le

/-- Recover the unpadded public law after mixing over arbitrary inputs. -/
theorem bind_publicKernel (T : ℕ) (μ : Measure Data) :
    μ.bind (P.publicKernel T) =
      (μ.bind (P.federated T).transcriptKernel).map (truncate T) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply (measurable_truncate T) hs,
    Measure.bind_apply ((measurable_truncate T) hs) (Kernel.aemeasurable _)]
  refine lintegral_congr fun x => ?_
  rw [publicKernel, Kernel.map_apply' _ (measurable_truncate T) _ hs]

/-- Every measurable nonnegative loss has identical expectation, including
infinite risk. The readout may depend on the entire public history. -/
theorem loss_eq (T : ℕ) (μ : Measure Data) (L : Hist T → ℝ≥0∞) (hL : Measurable L) :
    ∫⁻ g, L g ∂μ.bind (P.publicKernel T) =
    ∫⁻ g, L (truncate T g) ∂μ.bind (P.federated T).transcriptKernel := by
  rw [P.bind_publicKernel, lintegral_map hL (measurable_truncate T)]

variable (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]

theorem observe_law (T : ℕ) :
    (Measure.pi ν).bind (P.publicKernel T) =
      ((Measure.pi ν).prod (P.federated T).seedLaw).map (P.observe T) := by
  rw [P.bind_publicKernel]
  change ((P.federated T).outputLaw ν).map (truncate T) = _
  rw [(P.federated T).outputLaw_eq_map, Measure.map_map (measurable_truncate T)
    (P.federated T).measurable_fullTranscript]
  rfl

/-- `lem:posterior-factorization` for the *original* public record of a
hidden-state protocol, with a single exceptional set of histories. -/
theorem posteriorLaw_pi [∀ i, StandardBorelSpace (X i)] (T : ℕ) :
    letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    let R := (Measure.pi ν).prod (P.federated T).seedLaw
    ∀ᵐ g ∂(Measure.pi ν).bind (P.publicKernel T),
      condDistrib (fun z : Sample T => z.1) (P.observe T) R g =
      Measure.pi (fun i => condDistrib (fun z : Sample T => z.1 i) (P.observe T) R g) := by
  letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  rw [P.observe_law]
  apply PublicTranscript.PosteriorFactors.condDistrib_pi (X := fun z : Sample T => z.1)
    _ (P.measurable_observe T) measurable_fst
  rw [P.observe_comap]
  exact ((P.federated T).data_independence_and_posterior ν).2


end HiddenProtocol
end FormalDP
end
