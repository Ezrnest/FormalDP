import FormalDP.Probability.IndexedStopping
import FormalDP.PrivateStatistics.IndexedMinimax

/-!
# Stopped kernels on varying standard Borel spaces

Recovering the actual length and history does not require the
unstopped continuation to be private. All comparisons use the law
of the variable-length observation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol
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
local notation "Data" => Family (fun i => Dataset (X i) (n i))
local notation "Out" => IndexedOutput G (IndexedBatch M A)
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Path" => IndexedPath G (IndexedBatch M A)
variable (S : IndexedStopping G (IndexedBatch M A)) (E : IndexedEncoding G H M A)
local notation "Record" => IndexedStopping.Record G (IndexedBatch M A)

def IndexedEncoding.stopping (E : IndexedEncoding G H M A)
    (S : IndexedStopping G (IndexedBatch M A)) : PublicStopping ℝ (Batch ι ℝ ℝ) :=
  S.encoded E.initial E.batch

def IndexedEncoding.records (E : IndexedEncoding G H M A) :=
  IndexedStopping.records E.initial E.batch

namespace IndexedProtocol

def Stops : Prop := ∀ x : Data, ∀ᵐ g ∂P.pathKernel x, S.terminates g

def stoppedKernel : Kernel Data Record := P.pathKernel.map S.record

instance : IsMarkovKernel (P.stoppedKernel S) := Kernel.IsMarkovKernel.map _ S.measurable_record

theorem stoppedKernel_apply (x : Data) :
    P.stoppedKernel S x = (P.pathKernel x).map S.record :=
  Kernel.map_apply _ S.measurable_record x

def IsStoppedZCDP (ρ : ι → ℝ) : Prop :=
  ∀ i (x y : Data), Adjacent (x i) (y i) → (∀ j, j ≠ i → x j = y j) →
    ∀ a : RenyiOrder, renyiDivergence a (P.stoppedKernel S x) (P.stoppedKernel S y) ≤
      ((a : ℝ) * ρ i : ℝ)

theorem path_encode (x : Data) :
    (E.protocol P).pathKernel x = (P.pathKernel x).map E.path.encode := P.encode E .all x

theorem stops_iff : (E.protocol P).Stops (E.stopping S) ↔ P.Stops S := by
  unfold RoundProtocol.Stops Stops
  refine forall_congr' fun x => ?_
  rw [P.path_encode E, ae_map_iff E.path.measurable_encode.aemeasurable
    (E.stopping S).measurable_terminates]
  exact Filter.eventually_congr (Filter.Eventually.of_forall (S.terminates_iff E.initial E.batch))

theorem stopped_encode (x : Data) : (E.protocol P).stoppedKernel (E.stopping S) x =
    (P.stoppedKernel S x).map E.records.encode := by
  rw [RoundProtocol.stoppedKernel_apply, P.path_encode, P.stoppedKernel_apply,
    Measure.map_map (E.stopping S).measurable_record E.path.measurable_encode,
    Measure.map_map E.records.measurable_encode S.measurable_record]
  exact congrArg (fun f => (P.pathKernel x).map f) (funext (S.record_encode E.initial E.batch))

theorem stopped_decode (x : Data) :
    ((E.protocol P).stoppedKernel (E.stopping S) x).map E.records.decode = P.stoppedKernel S x := by
  rw [P.stopped_encode,MeasurableEncoding.map_decode]

theorem stopped_divergence_eq (x y : Data) (a : RenyiOrder) :
    renyiDivergence a ((E.protocol P).stoppedKernel (E.stopping S) x)
        ((E.protocol P).stoppedKernel (E.stopping S) y) =
      renyiDivergence a (P.stoppedKernel S x) (P.stoppedKernel S y) := by
  apply le_antisymm
  · rw [P.stopped_encode,P.stopped_encode]
    exact renyiDivergence_map_le a _ _ _ E.records.measurable_encode
  · rw [← P.stopped_decode S E x,← P.stopped_decode S E y]
    exact renyiDivergence_map_le a _ _ _ E.records.measurable_decode

theorem stopped_private_iff (ρ : ι → ℝ) :
    (E.protocol P).IsStoppedZCDP (E.stopping S) ρ ↔ P.IsStoppedZCDP S ρ := by
  simp only [RoundProtocol.IsStoppedZCDP, IsStoppedZCDP,P.stopped_divergence_eq]

theorem stopped_loss_eq (μ : Measure Data) (L : Record → ℝ≥0∞) (hL : Measurable L) :
    ∫⁻ g, L g ∂μ.bind (P.stoppedKernel S) =
      ∫⁻ g, L (E.records.decode g) ∂μ.bind ((E.protocol P).stoppedKernel (E.stopping S)) := by
  have he : μ.bind (P.stoppedKernel S) =
      (μ.bind ((E.protocol P).stoppedKernel (E.stopping S))).map E.records.decode := by
    rw [map_bind_output _ _ (Kernel.measurable _) _ E.records.measurable_decode]
    exact congrArg μ.bind (funext fun x => (P.stopped_decode S E x).symm)
  rw [he,lintegral_map hL E.records.measurable_decode]

end IndexedProtocol

theorem federatedMinimaxRisk_le_indexed_stopped {Θ Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {ρ : ι → ℝ}
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y)
    (h : P.Stops S) (hp : P.IsStoppedZCDP S ρ)
    (f : Record → Y) (hf : Measurable f) :
    federatedMinimaxRisk n ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (P.stoppedKernel S) := by
  let c := P.realEncoding
  refine (federatedMinimaxRisk_le_large_stopped U μ ψ (c.protocol P) (c.stopping S)
    ((P.stops_iff S c).mpr h) ((P.stopped_private_iff S c ρ).mpr hp)
    (f ∘ c.records.decode) (hf.comp c.records.measurable_decode)).trans ?_
  refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ hθ ?_
  exact (P.stopped_loss_eq S c _ _
    (((show Continuous (fun z : Y => ‖z - ψ θ‖^2) by fun_prop).measurable.comp
      hf).ennreal_ofReal)).symm.le

end FormalDP
end
