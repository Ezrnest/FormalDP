import FormalDP.PrivateStatistics.CountableFederation

/-!
# Finite and countable horizons of a public round protocol

The same public-history interface covers a fixed number of rounds and
the entire countable path. All statements are about the original public
record. The implementation uses independent private randomness.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

inductive RoundHorizon
  | finite (rounds : ℕ)
  | all

namespace RoundHorizon
instance : Coe ℕ RoundHorizon := ⟨finite⟩

def Index : RoundHorizon → Type
  | .finite t => Fin t
  | .all => ℕ

instance (T : RoundHorizon) : Countable T.Index := by
  cases T with
  | finite t => exact inferInstanceAs (Countable (Fin t))
  | all => exact inferInstanceAs (Countable ℕ)

abbrev Output (G Y : Type*) (T : RoundHorizon) := G × (T.Index → Y)

def Randomness (offset : ℕ → ℕ) : RoundHorizon → Type
  | .finite t => Tape (offset t)
  | .all => StreamTape

instance (offset : ℕ → ℕ) (T : RoundHorizon) : MeasurableSpace (Randomness offset T) := by
  cases T with
  | finite t => exact inferInstanceAs (MeasurableSpace (Tape (offset t)))
  | all => exact inferInstanceAs (MeasurableSpace StreamTape)

instance (offset : ℕ → ℕ) (T : RoundHorizon) : StandardBorelSpace (Randomness offset T) := by
  cases T with
  | finite t => exact inferInstanceAs (StandardBorelSpace (Tape (offset t)))
  | all => exact inferInstanceAs (StandardBorelSpace StreamTape)

end RoundHorizon

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [DecidableEq ι] {G : Type*} [MeasurableSpace G]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    {n : ι → ℕ}
local notation "Data" => Family (fun i => Dataset (X i) (n i))

namespace RoundProtocol
variable [Nonempty ι] {M A : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Hist" => History G (Batch ι M A)
local notation "Path" => PublicPath G (Batch ι M A)
local notation "Full" => PublicPath G (ι × M × A)

local notation "Output" => RoundHorizon.Output G (Batch ι M A)

def implementation : (T : RoundHorizon) →
    FederatedProtocol G (fun _ => RoundHorizon.Randomness P.layout.offset T) X (M × A) n
  | .finite t => P.federated t
  | .all => P.streamFederated

def encodeOutput : (T : RoundHorizon) → Output T → Full
  | .finite t => P.record t
  | .all => P.layout.encodePath

def decodeOutput : (T : RoundHorizon) → Full → Output T
  | .finite t => P.readout t
  | .all => P.layout.decodePath

section
omit [MeasurableSingletonClass ι] [DecidableEq ι] [∀ i, StandardBorelSpace (H i)]
    [∀ i, Nonempty (H i)] [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace A] [Nonempty A]

theorem measurable_encodeOutput (T : RoundHorizon) : Measurable (P.encodeOutput T) := by
  cases T with
  | finite t => exact P.measurable_record t
  | all => exact P.layout.measurable_encodePath

theorem measurable_decodeOutput (T : RoundHorizon) : Measurable (P.decodeOutput T) := by
  cases T with
  | finite t => exact P.measurable_readout t
  | all => exact P.layout.measurable_decodePath

theorem decode_encodeOutput (T : RoundHorizon) (g : Output T) :
    P.decodeOutput T (P.encodeOutput T g) = g := by
  cases T with
  | finite t => exact P.readout_record t g
  | all => exact P.layout.decodePath_encodePath g

end

def releaseLaw (x : Data) : (T : RoundHorizon) → Measure (Output T)
  | .finite t => P.publicAt x t
  | .all => P.pathKernel x

def releaseKernel : (T : RoundHorizon) → Kernel Data (Output T)
  | .finite t => P.publicKernel t
  | .all => P.pathKernel

instance (T : RoundHorizon) : IsMarkovKernel (P.releaseKernel T) := by
  cases T with
  | finite t => exact inferInstanceAs (IsMarkovKernel (P.publicKernel t))
  | all => exact inferInstanceAs (IsMarkovKernel P.pathKernel)

theorem releaseKernel_apply (T : RoundHorizon) (x : Data) :
    P.releaseKernel T x = P.releaseLaw x T := by
  cases T with
  | finite t => exact P.publicKernel_apply t x
  | all => rfl

theorem implementation_law (T : RoundHorizon) (x : Data) :
    (P.implementation T).transcriptKernel x = (P.releaseLaw x T).map (P.encodeOutput T) := by
  cases T with
  | finite t => exact P.transcriptKernel_eq t x
  | all => exact P.streamFederated_law x

theorem release_law (T : RoundHorizon) (x : Data) :
    ((P.implementation T).transcriptKernel x).map (P.decodeOutput T) = P.releaseLaw x T := by
  cases T with
  | finite t => exact P.readout_law t x
  | all => exact (P.pathKernel_apply x).symm

/-- Full-transcript privacy on the original output space for either horizon. -/
def IsPrivate (T : RoundHorizon) (ρ : ι → ℝ) : Prop :=
  ∀ i (x x' : Data), Adjacent (x i) (x' i) → (∀ j, j ≠ i → x j = x' j) →
    ∀ a : RenyiOrder, renyiDivergence a (P.releaseLaw x T) (P.releaseLaw x' T) ≤
      ((a : ℝ) * ρ i : ℝ)

theorem isPrivate_finite (t : ℕ) (ρ : ι → ℝ) : P.IsPrivate (.finite t) ρ ↔ P.IsZCDP t ρ := Iff.rfl

theorem isPrivate_all (ρ : ι → ℝ) : P.IsPrivate .all ρ ↔ P.IsPathZCDP ρ := Iff.rfl

theorem implementation_zcdp_iff (T : RoundHorizon) (ρ : ι → ℝ) :
    (P.implementation T).IsTranscriptZCDP ρ ↔ P.IsPrivate T ρ := by
  cases T with
  | finite t => exact P.federated_zcdp_iff t ρ
  | all => exact P.streamFederated_zcdp_iff ρ

theorem bind_release (T : RoundHorizon) (μ : Measure Data) :
    μ.bind (P.releaseKernel T) =
      (μ.bind (P.implementation T).transcriptKernel).map (P.decodeOutput T) := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (P.measurable_decodeOutput T)]
  refine congrArg (Measure.bind μ) (funext fun x => ?_)
  rw [P.releaseKernel_apply, P.release_law]

theorem bind_implementation (T : RoundHorizon) (μ : Measure Data) :
    μ.bind (P.implementation T).transcriptKernel =
      (μ.bind (P.releaseKernel T)).map (P.encodeOutput T) := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (P.measurable_encodeOutput T)]
  refine congrArg (Measure.bind μ) (funext fun x => ?_)
  rw [P.releaseKernel_apply, P.implementation_law]

theorem release_loss_eq (T : RoundHorizon) (μ : Measure Data)
    (L : Output T → ℝ≥0∞) (hL : Measurable L) :
    ∫⁻ g, L g ∂μ.bind (P.releaseKernel T) =
      ∫⁻ g, L (P.decodeOutput T g) ∂μ.bind (P.implementation T).transcriptKernel := by
  rw [P.bind_release, lintegral_map hL (P.measurable_decodeOutput T)]

local notation "Sample" => fun T : RoundHorizon =>
  FederatedProtocol.ExperimentSpace G (fun _ => RoundHorizon.Randomness P.layout.offset T) X n

def observeOutput (T : RoundHorizon) : Sample T → Output T :=
  P.decodeOutput T ∘ (P.implementation T).fullTranscript

theorem measurable_observeOutput (T : RoundHorizon) : Measurable (P.observeOutput T) :=
  (P.measurable_decodeOutput T).comp (P.implementation T).measurable_fullTranscript

variable (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]

theorem observeOutput_law (T : RoundHorizon) :
    (Measure.pi ν).bind (P.releaseKernel T) =
      ((Measure.pi ν).prod (P.implementation T).seedLaw).map (P.observeOutput T) := by
  rw [P.bind_release]
  change ((P.implementation T).outputLaw ν).map (P.decodeOutput T) = _
  rw [(P.implementation T).outputLaw_eq_map, Measure.map_map (P.measurable_decodeOutput T)
    (P.implementation T).measurable_fullTranscript]
  rfl

theorem condExp_observeOutput (T : RoundHorizon) {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] (f : Sample T → B) :
    let R := (Measure.pi ν).prod (P.implementation T).seedLaw
    R[f | MeasurableSpace.comap (P.observeOutput T) inferInstance] =ᵐ[R]
      R[f | MeasurableSpace.comap (P.implementation T).fullTranscript inferInstance] := by
  refine condExp_of_encoded_law _ _ (P.implementation T).measurable_fullTranscript
    ((Measure.pi ν).bind (P.releaseKernel T)) _ (P.measurable_encodeOutput T) _
    (P.measurable_decodeOutput T) (P.decode_encodeOutput T) ?_ f
  rw [← (P.implementation T).outputLaw_eq_map]
  exact P.bind_implementation _ _

/-- Lemma A.3 on the original histories for both horizons. -/
theorem release_posteriorLaw_pi [∀ i, StandardBorelSpace (X i)] (T : RoundHorizon) :
    letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    let R := (Measure.pi ν).prod (P.implementation T).seedLaw
    ∀ᵐ g ∂(Measure.pi ν).bind (P.releaseKernel T),
      condDistrib (fun z : Sample T => z.1) (P.observeOutput T) R g =
      Measure.pi (fun i => condDistrib (fun z : Sample T => z.1 i) (P.observeOutput T) R g) := by
  letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  rw [P.observeOutput_law]
  apply PublicTranscript.PosteriorFactors.condDistrib_pi (X := fun z : Sample T => z.1)
    _ (P.measurable_observeOutput T) measurable_fst
  intro E hE
  refine (P.condExp_observeOutput ν T _).trans
    ((((P.implementation T).data_independence_and_posterior ν).2 E hE).trans ?_)
  filter_upwards [ae_all_iff.mpr (fun i => P.condExp_observeOutput ν T
    (PublicTranscript.eventIndicator (E i)))] with z hz
  exact Finset.prod_congr rfl fun i _ => (hz i).symm

instance (x : Data) (T : RoundHorizon) : IsProbabilityMeasure (P.releaseLaw x T) := by
  rw [← P.releaseKernel_apply]
  infer_instance

end RoundProtocol
end FormalDP
end
