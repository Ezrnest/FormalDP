import Mathlib.MeasureTheory.Function.FactorsThrough
import FormalDP.Probability.RoundExecution
import FormalDP.PrivateStatistics.HiddenFederation

/-!
# The public experiment of an interactive federation

These results apply to the simultaneous hidden-state kernel model with
a public server. We work on its original transcript space, retaining
the exact divergence and the risk of every measurable decision rule.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

/-- A reversible encoding of the output law preserves all conditional
expectations. Only the readout needs to be defined on every code. -/
theorem condExp_of_encoded_law {Ω U V B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → V) (hZ : Measurable Z)
    (Q : Measure U) (code : U → V) (hc : Measurable code)
    (read : V → U) (hr : Measurable read) (hinv : Function.LeftInverse read code)
    (he : μ.map Z = Q.map code) (f : Ω → B) :
    μ[f | MeasurableSpace.comap (read ∘ Z) inferInstance] =ᵐ[μ]
      μ[f | MeasurableSpace.comap Z inferInstance] := by
  have hm : Measurable[MeasurableSpace.comap Z inferInstance] Z := Measurable.of_comap_le le_rfl
  have hle : MeasurableSpace.comap (read ∘ Z) inferInstance ≤ MeasurableSpace.comap Z inferInstance := (hr.comp hm).comap_le
  refine (condExp_condExp_of_le (μ := μ) (f := f) hle hZ.comap_le).symm.trans
    (condExp_of_aestronglyMeasurable' (hr.comp hZ).comap_le ?_ integrable_condExp)
  obtain ⟨g,hg,h⟩ :=
    (stronglyMeasurable_condExp (μ := μ) (m := MeasurableSpace.comap Z inferInstance) (f := f)).exists_eq_measurable_comp
  have ha : ∀ᵐ z ∂μ.map Z, g z = g (code (read z)) := by
    rw [he, ae_map_iff (p := fun z => g z = g (code (read z))) hc.aemeasurable
      (measurableSet_eq_fun hg.measurable (hg.measurable.comp (hc.comp hr)))]
    exact Filter.Eventually.of_forall fun u => by rw [hinv u]
  rw [h]
  refine ⟨g ∘ code ∘ (read ∘ Z), hg.comp_measurable (hc.comp (Measurable.of_comap_le le_rfl)), ?_⟩
  exact ae_of_ae_map hZ.aemeasurable ha

variable {ι : Type*} [Fintype ι] {G M A : Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    {n : ι → ℕ}

namespace RoundProtocol
variable (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Data" => Family (fun i => Dataset (X i) (n i))
local notation "Hist" => History G (Batch ι M A)

/-- `def:full-transcript-zcdp` on all messages and all public records,
with hidden client histories integrated out. -/
def IsZCDP (T : ℕ) (ρ : ι → ℝ) : Prop :=
  ∀ i (x x' : Data), Adjacent (x i) (x' i) → (∀ j, j ≠ i → x j = x' j) →
    ∀ a : RenyiOrder, renyiDivergence a (P.publicAt x T) (P.publicAt x' T) ≤
      ((a : ℝ) * ρ i : ℝ)

variable [MeasurableSpace ι] [Nonempty ι]

local notation "Full" => G × (ℕ → ι × (M × A))
local notation "Sample" => fun T => FederatedProtocol.ExperimentSpace G
    (fun _ => Tape (P.layout.offset T)) X n

def record (T : ℕ) : Hist T → Full :=
  (P.serial P.layout).record (P.layout.offset T) ∘ P.layout.encode

def readout (T : ℕ) : Full → Hist T :=
  P.layout.decode T ∘ HiddenProtocol.truncate (P.layout.offset T)

theorem measurable_record (T : ℕ) : Measurable (P.record T) :=
  ((P.serial P.layout).measurable_record _).comp (P.layout.measurable_encode T)

theorem measurable_readout (T : ℕ) : Measurable (P.readout T) :=
  (P.layout.measurable_decode _ _).comp (measurable_truncate _)

theorem readout_record (T : ℕ) (g : Hist T) : P.readout T (P.record T g) = g := by
  simp only [readout, record, Function.comp_apply, truncate_record, RoundLayout.decode_encode]

variable [DecidableEq ι] [MeasurableSingletonClass ι]
    [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace A] [Nonempty A]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]

/-- Seeded implementation on a nonempty finite set of clients. -/
def federated (T : ℕ) : FederatedProtocol G (fun _ => Tape (P.layout.offset T)) X (M × A) n :=
  (P.serial P.layout).federated (P.layout.offset T)

theorem transcriptKernel_eq (T : ℕ) (x : Data) :
    (P.federated T).transcriptKernel x = (P.publicAt x T).map (P.record T) := by
  rw [federated, HiddenProtocol.transcriptKernel_eq, P.serial_publicAt,
    Measure.map_map ((P.serial P.layout).measurable_record _) (P.layout.measurable_encode T)]
  rfl

theorem readout_law (T : ℕ) (x : Data) :
    ((P.federated T).transcriptKernel x).map (P.readout T) = P.publicAt x T := by
  rw [P.transcriptKernel_eq, Measure.map_map (P.measurable_readout T) (P.measurable_record T),
    show P.readout T ∘ P.record T = id from funext (P.readout_record T), Measure.map_id]

theorem divergence_eq (T : ℕ) (x x' : Data) (a : RenyiOrder) :
    renyiDivergence a ((P.federated T).transcriptKernel x)
      ((P.federated T).transcriptKernel x') =
      renyiDivergence a (P.publicAt x T) (P.publicAt x' T) := by
  apply le_antisymm
  · rw [P.transcriptKernel_eq, P.transcriptKernel_eq]
    exact renyiDivergence_map_le a _ _ _ (P.measurable_record T)
  · rw [← P.readout_law T x, ← P.readout_law T x']
    exact renyiDivergence_map_le a _ _ _ (P.measurable_readout T)

theorem federated_zcdp_iff (T : ℕ) (ρ : ι → ℝ) :
    (P.federated T).IsTranscriptZCDP ρ ↔ P.IsZCDP T ρ := by
  simp only [FederatedProtocol.IsTranscriptZCDP, IsZCDP, P.divergence_eq]

def publicKernel (T : ℕ) : Kernel Data (Hist T) :=
  (P.federated T).transcriptKernel.map (P.readout T)

instance (T : ℕ) : IsMarkovKernel (P.publicKernel T) :=
  Kernel.IsMarkovKernel.map _ (P.measurable_readout T)

theorem publicKernel_apply (T : ℕ) (x : Data) :
    P.publicKernel T x = P.publicAt x T := by
  rw [publicKernel, Kernel.map_apply _ (P.measurable_readout T), P.readout_law]

theorem bind_publicKernel (T : ℕ) (μ : Measure Data) :
    μ.bind (P.publicKernel T) =
      (μ.bind (P.federated T).transcriptKernel).map (P.readout T) := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (P.measurable_readout T)]
  refine congrArg (Measure.bind μ) (funext fun x => ?_)
  rw [P.publicKernel_apply, P.readout_law]

theorem bind_record (T : ℕ) (μ : Measure Data) :
    μ.bind (P.federated T).transcriptKernel =
      (μ.bind (P.publicKernel T)).map (P.record T) := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (P.measurable_record T)]
  refine congrArg (Measure.bind μ) (funext fun x => ?_)
  rw [P.publicKernel_apply, P.transcriptKernel_eq]

/-- Every measurable nonnegative loss has identical expectation, also for
unbounded estimators or infinite risk. -/
theorem loss_eq (T : ℕ) (μ : Measure Data) (L : Hist T → ℝ≥0∞) (hL : Measurable L) :
    ∫⁻ g, L g ∂μ.bind (P.publicKernel T) =
    ∫⁻ g, L (P.readout T g) ∂μ.bind (P.federated T).transcriptKernel := by
  rw [P.bind_publicKernel, lintegral_map hL (P.measurable_readout T)]

def observe (T : ℕ) : Sample T → Hist T := P.readout T ∘ (P.federated T).fullTranscript

theorem measurable_observe (T : ℕ) : Measurable (P.observe T) :=
  (P.measurable_readout T).comp (P.federated T).measurable_fullTranscript

variable (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]

theorem observe_law (T : ℕ) :
    (Measure.pi ν).bind (P.publicKernel T) =
      ((Measure.pi ν).prod (P.federated T).seedLaw).map (P.observe T) := by
  rw [P.bind_publicKernel]
  change ((P.federated T).outputLaw ν).map (P.readout T) = _
  rw [(P.federated T).outputLaw_eq_map, Measure.map_map (P.measurable_readout T)
    (P.federated T).measurable_fullTranscript]
  rfl

/-- In particular, projection of a raw score does not change under the
implementation of simultaneous rounds by ordered transmissions. -/
theorem condExp_observe (T : ℕ) {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] (f : Sample T → B) :
    let R := (Measure.pi ν).prod (P.federated T).seedLaw
    R[f | MeasurableSpace.comap (P.observe T) inferInstance] =ᵐ[R]
      R[f | MeasurableSpace.comap (P.federated T).fullTranscript inferInstance] := by
  refine condExp_of_encoded_law _ _ (P.federated T).measurable_fullTranscript
    ((Measure.pi ν).bind (P.publicKernel T)) _ (P.measurable_record T) _
    (P.measurable_readout T) (P.readout_record T) ?_ f
  rw [← (P.federated T).outputLaw_eq_map]
  exact P.bind_record _ _

/-- `lem:posterior-factorization` for the simultaneous hidden-state
model. The exceptional set is common to all measurable data events. -/
theorem posteriorLaw_pi [∀ i, StandardBorelSpace (X i)] (T : ℕ) :
    letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    let R := (Measure.pi ν).prod (P.federated T).seedLaw
    ∀ᵐ g ∂(Measure.pi ν).bind (P.publicKernel T),
      condDistrib (fun z : Sample T => z.1) (P.observe T) R g =
      Measure.pi (fun i => condDistrib (fun z : Sample T => z.1 i) (P.observe T) R g) := by
  let _ : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  rw [P.observe_law]
  apply PublicTranscript.PosteriorFactors.condDistrib_pi (X := fun z : Sample T => z.1)
    _ (P.measurable_observe T) measurable_fst
  intro E hE
  refine (P.condExp_observe ν T _).trans
    ((((P.federated T).data_independence_and_posterior ν).2 E hE).trans ?_)
  filter_upwards [ae_all_iff.mpr (fun i => P.condExp_observe ν T
    (PublicTranscript.eventIndicator (E i)))] with z hz
  exact Finset.prod_congr rfl fun i _ => (hz i).symm


end RoundProtocol
end FormalDP
end
