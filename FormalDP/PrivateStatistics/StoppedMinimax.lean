import FormalDP.Statistics.Decision.Minimax
import FormalDP.PrivateStatistics.StoppedFederation
import FormalDP.PrivateStatistics.FederatedMinimax

/-!
# Inclusion of stopped estimators in the minimax comparison

The full path class contains a realization of each almost surely finite
public stopping rule. The readout is evaluated on the original
variable-length record. Its law and its risk are unchanged.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Y Θ : Type*} [MeasurableSpace Y]
    {G M A : Type} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace G] [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Msg" => Batch ι M A
local notation "Record" => PublicStopping.Record G (Batch ι M A)

namespace RoundProtocol

def estimatorAt (T : RoundHorizon) (hp : P.IsPrivate T ρ)
    (f : RoundHorizon.Output G Msg T → Y) (hf : Measurable f) :
    InteractiveEstimator X n ρ Y :=
  { G, M, A, H, protocol := P, rounds := T, privacy := hp, read := f, measurable := hf }

variable (S : PublicStopping G (Batch ι M A)) (h : P.Stops S) (hp : P.IsStoppedZCDP S ρ)
    (f : PublicStopping.Record G (Batch ι M A) → Y) (hf : Measurable f)

def stoppedEstimator : InteractiveEstimator X n ρ Y :=
  let c := fun i => Classical.arbitrary (H i)
  (P.stopped S c).estimatorAt .all ((P.stopped_zcdp_iff S c h ρ).mpr hp)
    (f ∘ S.record) (hf.comp S.measurable_record)

include h hp hf in
theorem stoppedEstimator_risk [NormedAddCommGroup Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : (i : ι) → Measure (Dataset (X i) (n i))) (y : Y) :
    (P.stoppedEstimator S h hp f hf).risk μ y =
      ∫⁻ g, ENNReal.ofReal (‖f g - y‖^2) ∂(Measure.pi μ).bind (P.stoppedKernel S) :=
  (P.stopped_loss_eq S (fun i => Classical.arbitrary (H i)) _ _
    (((hf.sub measurable_const).norm.pow_const _).ennreal_ofReal)).symm

end RoundProtocol

variable [NormedAddCommGroup Y]
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y)

theorem federatedMinimaxRisk_le_release {T : RoundHorizon} (hp : P.IsPrivate T ρ)
    (f : RoundHorizon.Output G Msg T → Y) (hf : Measurable f) :
    federatedMinimaxRisk n ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (P.releaseKernel T) :=
  iInf_le _ (P.estimatorAt T hp f hf)

/-- Every minimax lower bound transfers directly to the risk of a
stopped protocol. No privacy of its unstopped continuation is required. -/
theorem federatedMinimaxRisk_le_stopped [BorelSpace Y] [SecondCountableTopology Y]
    (S : PublicStopping G Msg) (h : P.Stops S) (hp : P.IsStoppedZCDP S ρ)
    (f : Record → Y) (hf : Measurable f) :
    federatedMinimaxRisk n ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (P.stoppedKernel S) :=
  Minimax.valueOn_le_of_le _ _ (P.stoppedEstimator S h hp f hf)
    (fun _ _ => (P.stoppedEstimator_risk S h hp f hf _ _).le)

end FormalDP
end
