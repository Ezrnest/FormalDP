import FormalDP.Statistics.Decision.Minimax
import FormalDP.PrivateStatistics.IndexedFederation
import FormalDP.PrivateStatistics.StoppedMinimax

/-!
# Minimax invariance under measurable encoding

A single real slot for each public or private variable suffices. The
minimax lower bounds therefore also apply to varying standard Borel
spaces in any universe, including the original large public readout.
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
variable {Y Θ : Type*} [MeasurableSpace Y] {ρ : ι → ℝ} {T : RoundHorizon}
namespace IndexedProtocol

def estimator (hp : P.IsPrivate T ρ) (f : Out T → Y) (hf : Measurable f) :
    InteractiveEstimator X n ρ Y :=
  P.realProtocol.estimatorAt T ((P.privacy_iff P.realEncoding T ρ).mpr hp)
    (f ∘ (P.realEncoding.output T).decode) (hf.comp (P.realEncoding.output T).measurable_decode)

theorem estimator_law (hp : P.IsPrivate T ρ) (f : Out T → Y) (hf : Measurable f)
    (μ : Measure Data) :
    let Q := P.estimator hp f hf
    (μ.bind (Q.protocol.releaseKernel Q.rounds)).map Q.read = (μ.bind (P.releaseKernel T)).map f := by
  rw [P.bind_decode P.realEncoding,Measure.map_map hf (P.realEncoding.output T).measurable_decode]
  rfl

theorem estimator_risk [NormedAddCommGroup Y] [BorelSpace Y]
    (hp : P.IsPrivate T ρ) (f : Out T → Y) (hf : Measurable f)
    (μ : (i : ι) → Measure (Dataset (X i) (n i))) (y : Y) :
    (P.estimator hp f hf).risk μ y =
      ∫⁻ g, ENNReal.ofReal (‖f g - y‖^2) ∂(Measure.pi μ).bind (P.releaseKernel T) :=
  (P.loss_eq P.realEncoding T _ _
    (((show Continuous (fun z : Y => ‖z - y‖^2) by fun_prop).measurable.comp hf).ennreal_ofReal)).symm

end IndexedProtocol

variable [NormedAddCommGroup Y] [BorelSpace Y]
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y)

theorem federatedMinimaxRisk_le_indexed (hp : P.IsPrivate T ρ)
    (f : Out T → Y) (hf : Measurable f) :
    federatedMinimaxRisk n ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (P.releaseKernel T) :=
  Minimax.valueOn_le_of_le _ _ (P.estimator hp f hf)
    (fun _ _ => (P.estimator_risk hp f hf _ _).le)

section
variable {G M A : Type*} {H : ι → Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A] [∀ i, MeasurableSpace (H i)]
    [StandardBorelSpace G] [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    (Q : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)

theorem federatedMinimaxRisk_le_large (hp : Q.IsPrivate T ρ)
    (f : RoundHorizon.Output G (Batch ι M A) T → Y) (hf : Measurable f) :
    federatedMinimaxRisk n ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (Q.releaseKernel T) := by
  rw [← Q.asIndexed_releaseKernel]
  exact federatedMinimaxRisk_le_indexed Q.asIndexed U μ ψ ((Q.asIndexed_private_iff T ρ).mpr hp) f hf

theorem federatedMinimaxRisk_le_large_stopped
    (S : PublicStopping G (Batch ι M A)) (h : Q.Stops S) (hp : Q.IsStoppedZCDP S ρ)
    (f : PublicStopping.Record G (Batch ι M A) → Y) (hf : Measurable f) :
    federatedMinimaxRisk n ρ U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (Q.stoppedKernel S) := by
  let c := fun i => Classical.arbitrary (H i)
  refine (federatedMinimaxRisk_le_large (T := .all) U μ ψ (Q.stopped S c)
    ((Q.stopped_zcdp_iff S c h ρ).mpr hp) (f ∘ S.record) (hf.comp S.measurable_record)).trans ?_
  refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ hθ ?_
  exact (Q.stopped_loss_eq S c _ _
    (((show Continuous (fun z : Y => ‖z - ψ θ‖^2) by fun_prop).measurable.comp
      hf).ennreal_ofReal)).symm.le

end

/-- All the same risk values are attainable with real auxiliary spaces.
Each private update, message, public seed and answer has one real slot. -/
theorem federatedMinimaxRisk_eq_real (n : ι → ℕ) (ρ : ι → ℝ)
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y) :
    federatedMinimaxRisk n ρ U μ ψ =
      ⨅ Q : RoundProtocol ℝ (fun i => Dataset (X i) (n i)) (fun _ => ℝ) ℝ ℝ,
      ⨅ T : RoundHorizon, ⨅ _ : Q.IsPrivate T ρ,
      ⨅ f : RoundHorizon.Output ℝ (Batch ι ℝ ℝ) T → Y, ⨅ _ : Measurable f,
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (Q.releaseKernel T) := by
  refine le_antisymm ?_ (le_iInf fun P => ?_)
  · exact le_iInf fun Q => le_iInf fun _ => le_iInf fun hp => le_iInf fun f => le_iInf fun hf =>
      federatedMinimaxRisk_le_release Q U μ ψ hp f hf
  let S := P.protocol.asIndexed
  have hp := (P.protocol.asIndexed_private_iff _ _).mpr P.privacy
  let f := P.read ∘ (S.realEncoding.output P.rounds).decode
  have hf : Measurable f := P.measurable.comp (S.realEncoding.output P.rounds).measurable_decode
  refine iInf_le_of_le S.realProtocol (iInf_le_of_le P.rounds
    (iInf_le_of_le ((S.privacy_iff S.realEncoding _ _).mpr hp)
      (iInf_le_of_le f (iInf_le_of_le hf ?_))))
  refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ hθ ?_
  have h := S.estimator_risk hp P.read P.measurable (μ θ) (ψ θ)
  rw [show S.releaseKernel P.rounds = P.protocol.releaseKernel P.rounds from
    P.protocol.asIndexed_releaseKernel _] at h
  exact h.le

end FormalDP
end
