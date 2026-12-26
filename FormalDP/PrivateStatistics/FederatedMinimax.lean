import FormalDP.Statistics.Decision.Minimax
import FormalDP.Statistics.Decision.TwoPoint
import FormalDP.PrivateStatistics.ProtocolHorizon

/-!
# Minimax risk over interactive estimators

The infimum ranges over all fixed and countable horizons, public and local kernels,
private state spaces and measurable readouts. Only the law of the complete
public record must be private. The risk may be infinite.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

/-- An admissible estimator in the simultaneous model, including every
public response and independent private history. Standard Borel auxiliary
spaces can be chosen in the base universe. -/
structure InteractiveEstimator {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] (n : ι → ℕ) (ρ : ι → ℝ)
    (Y : Type*) [MeasurableSpace Y] where
  G : Type
  M : Type
  A : Type
  H : ι → Type
  [mG : MeasurableSpace G]
  [mM : MeasurableSpace M]
  [mA : MeasurableSpace A]
  [mH : ∀ i, MeasurableSpace (H i)]
  [sG : StandardBorelSpace G]
  [sM : StandardBorelSpace M]
  [sA : StandardBorelSpace A]
  [sH : ∀ i, StandardBorelSpace (H i)]
  [neM : Nonempty M]
  [neA : Nonempty A]
  [neH : ∀ i, Nonempty (H i)]
  protocol : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A
  rounds : RoundHorizon
  privacy : protocol.IsPrivate rounds ρ
  read : RoundHorizon.Output G (Batch ι M A) rounds → Y
  measurable : Measurable read

attribute [instance] InteractiveEstimator.mG InteractiveEstimator.mM InteractiveEstimator.mA
  InteractiveEstimator.mH InteractiveEstimator.sG InteractiveEstimator.sM InteractiveEstimator.sA
  InteractiveEstimator.sH InteractiveEstimator.neM InteractiveEstimator.neA InteractiveEstimator.neH

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Y W Θ Ξ : Type*} [MeasurableSpace Y] [MeasurableSpace W]

namespace InteractiveEstimator
variable (P : InteractiveEstimator X n ρ Y)

/-- Post-processing retains the very same transcript. -/
def map (f : Y → W) (hf : Measurable f) : InteractiveEstimator X n ρ W where
  G := P.G
  M := P.M
  A := P.A
  H := P.H
  protocol := P.protocol
  rounds := P.rounds
  privacy := P.privacy
  read := f ∘ P.read
  measurable := hf.comp P.measurable

def risk [NormedAddCommGroup Y] (μ : (i : ι) → Measure (Dataset (X i) (n i))) (y : Y) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (‖P.read g - y‖^2) ∂(Measure.pi μ).bind (P.protocol.releaseKernel P.rounds)

/-- In particular, the randomized simulation of an interactive protocol
does not change the risk of its readout. -/
theorem risk_eq [NormedAddCommGroup Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : (i : ι) → Measure (Dataset (X i) (n i))) (y : Y) :
    P.risk μ y = ∫⁻ g, ENNReal.ofReal (‖P.read (P.protocol.decodeOutput P.rounds g) - y‖^2)
      ∂(P.protocol.implementation P.rounds).outputLaw μ :=
  P.protocol.release_loss_eq P.rounds (Measure.pi μ) _
    (((P.measurable.sub measurable_const).norm.pow_const _).ennreal_ofReal)

/-- The data-independent estimator uses zero rounds, also at zero budget. -/
def constant (n : ι → ℕ) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (y : Y) :
    InteractiveEstimator X n ρ Y :=
  let Z : RoundProtocol Unit (fun i => Dataset (X i) (n i)) (fun _ => Unit) Unit Unit :=
    { publicLaw := ⟨Measure.dirac (), inferInstance⟩
      null := ()
      blank := ()
      initial := fun _ => Kernel.const _ (Measure.dirac ())
      initial_markov := by intros; infer_instance
      localStep := fun _ _ => Kernel.const _ (Measure.dirac ((), ()))
      local_markov := by intros; infer_instance
      server := fun _ => Kernel.const _ (Measure.dirac ())
      server_markov := by intros; infer_instance }
  { G := Unit
    M := Unit
    A := Unit
    H := fun _ => Unit
    protocol := Z
    rounds := .finite 0
    privacy := by
      intro i x x' _ _ a
      have he : Z.publicAt x 0 = Z.publicAt x' 0 := rfl
      change renyiDivergence a (Z.publicAt x 0) (Z.publicAt x' 0) ≤ _
      rw [he, renyiDivergence_self]
      exact EReal.coe_nonneg.mpr (mul_nonneg (le_of_lt (lt_trans zero_lt_one a.property)) (hρ i))
    read := fun _ => y
    measurable := measurable_const }

theorem constant_risk [NormedAddCommGroup Y] (hρ : ∀ i, 0 ≤ ρ i)
    (μ : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (μ i)] (y z : Y) :
    (constant n hρ y).risk μ z = ENNReal.ofReal (‖y - z‖^2) := by
  let Q : InteractiveEstimator X n ρ Y := constant n hρ y
  change (∫⁻ _, ENNReal.ofReal (‖y - z‖^2) ∂(Measure.pi μ).bind
    (Q.protocol.releaseKernel Q.rounds)) = _
  rw [lintegral_const, measure_univ, mul_one]

end InteractiveEstimator

/-- Minimax squared loss for a family of site sampling laws. -/
def federatedMinimaxRisk [NormedAddCommGroup Y] (n : ι → ℕ) (ρ : ι → ℝ)
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y) : ℝ≥0∞ :=
  ⨅ P : InteractiveEstimator X n ρ Y, ⨆ θ ∈ U, P.risk (μ θ) (ψ θ)

variable [NormedAddCommGroup Y] [NormedAddCommGroup W]

/-- Comparison with a submodel. A measurable reduction of the output need
only contract the loss at the matching parameter values. -/
theorem federatedMinimaxRisk_submodel
    {U : Set Θ} {V : Set Ξ}
    {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    {ν : Ξ → (i : ι) → Measure (Dataset (X i) (n i))}
    {ψ : Θ → Y} {φ : Ξ → W} (f : W → Y) (hf : Measurable f)
    (h : ∀ θ ∈ U, ∃ ξ ∈ V, μ θ = ν ξ ∧ ∀ w, ‖f w - ψ θ‖ ≤ ‖w - φ ξ‖) :
    federatedMinimaxRisk n ρ U μ ψ ≤ federatedMinimaxRisk n ρ V ν φ := by
  refine Minimax.compareOn _ _ (fun P => P.map f hf) ?_
  intro P θ hθ
  obtain ⟨ξ, hξ, hμ, hl⟩ := h θ hθ
  refine ⟨ξ, hξ, ?_⟩
  rw [hμ]
  apply lintegral_mono
  intro g
  exact ENNReal.ofReal_le_ofReal (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
    (hl (P.read g)))

/-- It suffices to find one parameter for each value of the submodel.
In particular, no measurable choice of parameters is required. -/
theorem federatedMinimaxRisk_mono
    {U : Set Θ} {V : Set Ξ}
    {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    {ν : Ξ → (i : ι) → Measure (Dataset (X i) (n i))}
    {ψ : Θ → Y} {φ : Ξ → Y}
    (h : ∀ θ ∈ U, ∃ ξ ∈ V, μ θ = ν ξ ∧ ψ θ = φ ξ) :
    federatedMinimaxRisk n ρ U μ ψ ≤ federatedMinimaxRisk n ρ V ν φ := by
  apply federatedMinimaxRisk_submodel id measurable_id
  intro θ hθ
  obtain ⟨ξ, hξ, hm, he⟩ := h θ hθ
  exact ⟨ξ, hξ, hm, by simp [he]⟩

theorem federatedMinimaxRisk_le_const (hρ : ∀ i, 0 ≤ ρ i) {U : Set Θ}
    {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    [∀ θ i, IsProbabilityMeasure (μ θ i)] {ψ : Θ → Y} (y : Y)
    {C : ℝ} (h : ∀ θ ∈ U, ‖y - ψ θ‖^2 ≤ C) :
    federatedMinimaxRisk n ρ U μ ψ ≤ ENNReal.ofReal C := by
  refine Minimax.valueOn_le _ (InteractiveEstimator.constant n hρ y) fun θ hθ => ?_
  exact (InteractiveEstimator.constant_risk hρ (μ θ) y (ψ θ)).trans_le
    (ENNReal.ofReal_le_ofReal (h θ hθ))

/-- Two indistinguishable parameter values cost at least one quarter of
their squared separation. This needs neither integrability of the readout
nor privacy, and applies to arbitrary Borel normed targets. -/
theorem federatedMinimaxRisk_two_point_of_transcript [BorelSpace Y]
    {U : Set Θ} {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    {θ ξ : Θ} [∀ i, IsProbabilityMeasure (μ θ i)] (ψ : Θ → Y)
    (hθ : θ ∈ U) (hξ : ξ ∈ U)
    (he : ∀ P : InteractiveEstimator X n ρ Y,
      (Measure.pi (μ θ)).bind (P.protocol.releaseKernel P.rounds) =
      (Measure.pi (μ ξ)).bind (P.protocol.releaseKernel P.rounds)) :
    ENNReal.ofReal (‖ψ θ - ψ ξ‖^2 / 4) ≤ federatedMinimaxRisk n ρ U μ ψ := by
  refine le_iInf fun P => le_trans ?_
    (max_le (le_iSup₂_of_le θ hθ le_rfl) (le_iSup₂_of_le ξ hξ le_rfl))
  unfold InteractiveEstimator.risk
  have h := twoPoint_overlap (le_refl _) (he P).le (ψ θ) (ψ ξ) P.measurable
  rwa [measure_univ,mul_one] at h

/-- Coupling the datasets suffices, even when their full laws differ. -/
theorem federatedMinimaxRisk_coupled [BorelSpace Y]
    {U : Set Θ} {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    {θ ξ : Θ} (ψ : Θ → Y) (hθ : θ ∈ U) (hξ : ξ ∈ U)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {f g : Ω → (i : ι) → Dataset (X i) (n i)} (hf : Measurable f) (hg : Measurable g)
    (h₁ : Q.map f = Measure.pi (μ θ)) (h₂ : Q.map g = Measure.pi (μ ξ))
    {A : Set Ω} (hA : MeasurableSet A) (he : Set.EqOn f g A) :
    ENNReal.ofReal (‖ψ θ - ψ ξ‖^2 / 4) * Q A ≤ federatedMinimaxRisk n ρ U μ ψ := by
  refine le_iInf fun P => le_trans ?_
    (max_le (le_iSup₂_of_le θ hθ le_rfl) (le_iSup₂_of_le ξ hξ le_rfl))
  unfold InteractiveEstimator.risk
  rw [← h₁, ← h₂]
  exact twoPoint_coupled Q hf hg hA he _ _ _ P.measurable

/-- A sequence of separated pairs which eventually agree under a common
sampling seed yields the full two-point bound in the limit. -/
theorem federatedMinimaxRisk_coupled_limit [BorelSpace Y]
    [MeasurableEq ((i : ι) → Dataset (X i) (n i))]
    {U : Set Θ} {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    (ψ : Θ → Y) {θ ξ : ℕ → Θ} (hθ : ∀ k, θ k ∈ U) (hξ : ∀ k, ξ k ∈ U)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {f g : ℕ → Ω → (i : ι) → Dataset (X i) (n i)} (hf : ∀ k, Measurable (f k))
    (hg : ∀ k, Measurable (g k))
    (h₁ : ∀ k, Q.map (f k) = Measure.pi (μ (θ k)))
    (h₂ : ∀ k, Q.map (g k) = Measure.pi (μ (ξ k)))
    (he : ∀ᵐ ω ∂Q, ∀ᶠ k in Filter.atTop, f k ω = g k ω)
    {r : ℝ} (hr : ∀ k, r ≤ ‖ψ (θ k) - ψ (ξ k)‖^2 / 4) :
    ENNReal.ofReal r ≤ federatedMinimaxRisk n ρ U μ ψ := by
  exact le_iInf fun P => twoPoint_coupled_limit (fun t => Measure.pi (μ t)) U ψ
    hθ hξ Q hf hg h₁ h₂ he hr (P.protocol.releaseKernel P.rounds) P.measurable

/-- Identical input laws imply indistinguishability of all transcripts. -/
theorem federatedMinimaxRisk_two_point [BorelSpace Y]
    {U : Set Θ} {μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))}
    {θ ξ : Θ} [∀ i, IsProbabilityMeasure (μ θ i)] (ψ : Θ → Y)
    (hθ : θ ∈ U) (hξ : ξ ∈ U) (he : μ θ = μ ξ) :
    ENNReal.ofReal (‖ψ θ - ψ ξ‖^2 / 4) ≤ federatedMinimaxRisk n ρ U μ ψ :=
  federatedMinimaxRisk_two_point_of_transcript ψ hθ hξ (fun _ => by rw [he])

end FormalDP
end
