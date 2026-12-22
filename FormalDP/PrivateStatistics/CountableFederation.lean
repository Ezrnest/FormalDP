import FormalDP.Probability.CountableExecution
import FormalDP.Probability.RoundPaths
import FormalDP.PrivateStatistics.RoundFederation

/-!
# Countable interactive federations

The simultaneous protocol induces a single public path kernel. Each
finite marginal is exactly the original iterated public law. The seeded
implementation and the original path are reversible on their laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [DecidableEq ι] {G : Type*} [MeasurableSpace G]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    {n : ι → ℕ}
local notation "Data" => Family (fun i => Dataset (X i) (n i))

namespace HiddenProtocol
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : HiddenProtocol G (fun i => Dataset (X i) (n i)) H Y)

def streamFederated : FederatedProtocol G (fun _ => StreamTape) X Y n where
  protocol := P.streamProtocol
  publicSeedLaw := P.publicLaw
  privateSeedLaw := fun _ => ⟨streamLaw, inferInstance⟩

theorem streamFederated_law (x : Data) :
    P.streamFederated.transcriptKernel x = P.streamRandomness.map (P.runStream x) := by
  rw [FederatedProtocol.transcriptKernel,
    Kernel.map_apply _ P.streamFederated.measurable_fullTranscript, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map P.streamFederated.measurable_fullTranscript
      (show Measurable (Prod.mk x : G × (ι → StreamTape) → _) from
        measurable_const.prodMk measurable_id)]
  unfold FederatedProtocol.fullTranscript
  rw [PublicTranscript.Protocol.complete_comp]
  rfl

theorem measurable_runStream (x : Data) : Measurable (P.runStream x) := by
  have he := P.streamFederated.measurable_fullTranscript.comp
    (measurable_const (a := x) |>.prodMk measurable_id)
  unfold FederatedProtocol.fullTranscript at he
  rw [PublicTranscript.Protocol.complete_comp] at he
  exact he

theorem streamFederated_prefix (x : Data) (t : ℕ) :
    (P.streamFederated.transcriptKernel x).map (truncate t) = P.publicAt x t := by
  rw [P.streamFederated_law, Measure.map_map (measurable_truncate t) (P.measurable_runStream x),
    P.stream_prefix_law]

end HiddenProtocol

namespace RoundProtocol
variable [Nonempty ι] {M A : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Hist" => History G (Batch ι M A)
local notation "Path" => PublicPath G (Batch ι M A)
local notation "Full" => PublicPath G (ι × M × A)

def streamFederated : FederatedProtocol G (fun _ => StreamTape) X (M × A) n :=
  (P.serial P.layout).streamFederated

def pathKernel : Kernel Data Path :=
  P.streamFederated.transcriptKernel.map P.layout.decodePath

instance : IsMarkovKernel P.pathKernel :=
  Kernel.IsMarkovKernel.map _ P.layout.measurable_decodePath

theorem pathKernel_apply (x : Data) :
    P.pathKernel x = (P.streamFederated.transcriptKernel x).map P.layout.decodePath :=
  Kernel.map_apply _ P.layout.measurable_decodePath x

/-- All the public rounds, including the initial record and each public
response, have the finite-dimensional laws of the original kernels. -/
theorem pathKernel_take (x : Data) (t : ℕ) :
    (P.pathKernel x).map (PublicPath.take t) = P.publicAt x t := by
  rw [P.pathKernel_apply, Measure.map_map (PublicPath.measurable_take _) P.layout.measurable_decodePath,
    show PublicPath.take t ∘ P.layout.decodePath = P.layout.decode t ∘ truncate (P.layout.offset t)
      from funext (fun g : Full => P.layout.take_decodePath g t),
    ← Measure.map_map (P.layout.measurable_decode _ _) (measurable_truncate _),
    streamFederated, HiddenProtocol.streamFederated_prefix, P.decode_publicAt]

theorem pathKernel_unique (x : Data) (μ : Measure Path)
    (h : ∀ t, μ.map (PublicPath.take t) = P.publicAt x t) : P.pathKernel x = μ :=
  PublicPath.law_ext fun t => ⟨t,le_rfl,(P.pathKernel_take x t).trans (h t).symm⟩

theorem streamFederated_take (x : Data) (u : ℕ) :
    (P.streamFederated.transcriptKernel x).map (PublicPath.take u) =
      ((P.serial P.layout).publicAt x u).map P.layout.label := by
  let Q := P.serial P.layout
  rw [← Q.streamFederated_prefix x u, Measure.map_map (P.layout.measurable_label _)
    (measurable_truncate u), streamFederated, HiddenProtocol.streamFederated_law,
    Measure.map_map (PublicPath.measurable_take _) (Q.measurable_runStream x),
    Measure.map_map ((P.layout.measurable_label _).comp (measurable_truncate _))
      (Q.measurable_runStream x)]
  rfl

theorem streamFederated_law (x : Data) :
    P.streamFederated.transcriptKernel x = (P.pathKernel x).map P.layout.encodePath := by
  apply PublicPath.law_ext
  intro t
  refine ⟨P.layout.offset t, Nat.le_mul_of_pos_left _ P.layout.width_pos, ?_⟩
  rw [P.streamFederated_take, P.serial_publicAt,
    Measure.map_map (PublicPath.measurable_take _) P.layout.measurable_encodePath,
    show PublicPath.take (P.layout.offset t) ∘ P.layout.encodePath =
      P.layout.label ∘ P.layout.encode ∘ PublicPath.take t from
        funext (fun g : Path => P.layout.take_encodePath g t),
    ← Measure.map_map (P.layout.measurable_label _) ((P.layout.measurable_encode _).comp
      (PublicPath.measurable_take _)),
    ← Measure.map_map (P.layout.measurable_encode _) (PublicPath.measurable_take _),
    P.pathKernel_take]

/-- Privacy of the entire countable path. No assumption on individual
messages or on the cost of each round enters this definition. -/
def IsPathZCDP (ρ : ι → ℝ) : Prop :=
  ∀ i (x x' : Data), Adjacent (x i) (x' i) → (∀ j, j ≠ i → x j = x' j) →
    ∀ a : RenyiOrder, renyiDivergence a (P.pathKernel x) (P.pathKernel x') ≤
      ((a : ℝ) * ρ i : ℝ)

theorem path_divergence_eq (x y : Data) (a : RenyiOrder) :
    renyiDivergence a (P.streamFederated.transcriptKernel x)
      (P.streamFederated.transcriptKernel y) =
      renyiDivergence a (P.pathKernel x) (P.pathKernel y) := by
  apply le_antisymm
  · rw [P.streamFederated_law, P.streamFederated_law]
    exact renyiDivergence_map_le a _ _ _ P.layout.measurable_encodePath
  · rw [P.pathKernel_apply, P.pathKernel_apply]
    exact renyiDivergence_map_le a _ _ _ P.layout.measurable_decodePath

theorem streamFederated_zcdp_iff (ρ : ι → ℝ) :
    P.streamFederated.IsTranscriptZCDP ρ ↔ P.IsPathZCDP ρ := by
  simp only [FederatedProtocol.IsTranscriptZCDP, IsPathZCDP, P.path_divergence_eq]

theorem IsPathZCDP.finite {P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A}
    {ρ : ι → ℝ} (h : P.IsPathZCDP ρ) (t : ℕ) : P.IsZCDP t ρ := by
  intro i x y hxy hrest a
  rw [← P.pathKernel_take x, ← P.pathKernel_take y]
  exact (renyiDivergence_map_le a _ _ _ (PublicPath.measurable_take _)).trans (h i x y hxy hrest a)

theorem path_loss_eq (μ : Measure Data) (L : Path → ℝ≥0∞) (hL : Measurable L) :
    ∫⁻ g, L g ∂μ.bind P.pathKernel =
    ∫⁻ g, L (P.layout.decodePath g) ∂μ.bind P.streamFederated.transcriptKernel := by
  rw [← lintegral_map hL P.layout.measurable_decodePath,
    map_bind_output _ _ (Kernel.measurable _) _ P.layout.measurable_decodePath]
  exact congrArg (fun K => ∫⁻ g, L g ∂μ.bind K) (funext P.pathKernel_apply)

end RoundProtocol
end FormalDP
end
