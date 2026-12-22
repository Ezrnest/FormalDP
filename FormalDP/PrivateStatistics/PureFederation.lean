import FormalDP.PrivateStatistics.AuxiliaryPrivacy
import FormalDP.PrivateStatistics.PublicRealization
import FormalDP.PrivateStatistics.FederatedMinimax
import FormalDP.Privacy.PureToZCDP
import FormalDP.Privacy.MixtureDensity.Density

/-!
# Pure differential privacy of the complete public record

The conversion applies separately to every client and needs no
per-round privacy assignment. It also transfers any minimax lower bound
without changing the original transcript, readout, target or loss.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ε : ι → ℝ} {T : ℕ}

section Record
variable {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    {W : Type*} [MeasurableSpace W]

/-- Event privacy on an arbitrary observed transcript. Each coordinate
can have its own record type, including within a single client. -/
def IsRecordPure (K : Kernel (RecordData D) W) (ε : ι → ℝ) : Prop :=
  ∀ i (x y : RecordData D), RecordAdjacent (x i) (y i) → (∀ j, j ≠ i → x j = y j) →
    ∀ B, MeasurableSet B → K x B ≤ approxDPFactor (ε i) * K y B

omit [Fintype ι] in
theorem IsRecordPure.toPrivate {K : Kernel (RecordData D) W} [IsMarkovKernel K]
    (h : IsRecordPure K ε) (hε : ∀ i, 0 ≤ ε i) :
    IsRecordPrivate K (fun i => (ε i)^2 / 2) := by
  intro i x y hxy hrest a
  apply renyiDivergence_le_of_pure a (hε i)
  · exact Measure.le_iff.mpr (h i x y hxy hrest)
  exact Measure.le_iff.mpr (h i y x hxy.symm (fun j hj => (hrest j hj).symm))

omit [Fintype ι] in
theorem isRecordPure_zero_iff {K : Kernel (RecordData D) W} [IsMarkovKernel K] :
    IsRecordPure K 0 ↔ IsRecordPrivate K 0 := by
  constructor
  · intro h
    simpa [Pi.zero_def] using h.toPrivate (fun _ => le_rfl)
  · intro h i x y hxy hrest B _
    have he : K x = K y := by
      apply measure_eq_of_renyi_two_le_zero
      simpa using h i x y hxy hrest renyiOrderTwo
    simp [he, approxDPFactor]

variable {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]
    (Q : IndexedProtocol G (fun i => ∀ j, D i j) H M A)
    (O : PublicObservation G (IndexedBatch M A))

/-- The discussion's conversion for a countable conversation also follows
from a uniform pure-DP budget at all prefixes. -/
theorem IndexedProtocol.private_path_of_pure (hε : ∀ i, 0 ≤ ε i)
    (h : ∀ t, IsRecordPure (Q.publicKernel t) ε) :
    IsRecordPrivate Q.publicPath (fun i => (ε i)^2 / 2) :=
  Q.publicPath_private_iff.mpr fun t => (h t).toPrivate hε

variable [∀ t i, StandardBorelSpace (H t i)]

/-- Use in the information and van Trees inequalities without any
privacy requirement on the randomizations after a public stop. -/
theorem IndexedProtocol.pure_transcript [∀ i j, StandardBorelSpace (D i j)]
    (hs : Q.Terminates O) (hε : ∀ i, 0 ≤ ε i) (h : IsRecordPure (Q.observe O) ε) :
    IsRecordTranscript (Q.observe O) (fun i => (ε i)^2 / 2) :=
  Q.direct_transcript O hs (h.toPrivate hε)

/-- Every minimax lower bound at ρᵢ = εᵢ²/2 holds for each pure-DP
estimator on the original observation, including either stopping convention. -/
theorem publicMinimaxRisk_le_pure_observation {Y Θ : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [BorelSpace Y]
    (U : Set Θ) (μ : Θ → ∀ i, Measure (∀ j, D i j)) (ψ : Θ → Y)
    (hs : Q.Terminates O) (hε : ∀ i, 0 ≤ ε i) (h : IsRecordPure (Q.observe O) ε)
    (f : O.Output → Y) (hf : Measurable f) :
    publicMinimaxRisk (fun i => (ε i)^2 / 2) U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (Q.observe O) :=
  publicMinimaxRisk_le_arbitrary Q O U μ ψ hs (h.toPrivate hε) f hf

end Record

namespace RoundProtocol
variable {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    {P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A}
local notation "Data" => Family (fun i => Dataset (X i) (n i))

/-- Event privacy on the complete record, under one replacement at
the selected site and arbitrary fixed data at every other site. -/
def IsPureDP (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
    (T : ℕ) (ε : ι → ℝ) : Prop :=
  ∀ i (x x' : Data), Adjacent (x i) (x' i) → (∀ j, j ≠ i → x j = x' j) →
    ∀ B, MeasurableSet B → P.publicAt x T B ≤ approxDPFactor (ε i) * P.publicAt x' T B

theorem IsPureDP.toZCDP (h : P.IsPureDP T ε) (hε : ∀ i, 0 ≤ ε i) :
    P.IsZCDP T (fun i => (ε i)^2 / 2) := by
  intro i x y hxy hrest a
  apply renyiDivergence_le_of_pure a (hε i)
  · exact Measure.le_iff.mpr (h i x y hxy hrest)
  exact Measure.le_iff.mpr (h i y x hxy.symm (fun j hj => (hrest j hj).symm))

/-- With zero zCDP budget at a client, changing one of that client's
records preserves the entire public law. -/
theorem IsZCDP.law_eq_of_zero {ρ : ι → ℝ} (h : P.IsZCDP T ρ)
    (i : ι) (hi : ρ i = 0) {x y : Data} (hxy : Adjacent (x i) (y i))
    (hrest : ∀ j, j ≠ i → x j = y j) : P.publicAt x T = P.publicAt y T := by
  apply measure_eq_of_renyi_two_le_zero
  simpa [hi] using h i x y hxy hrest renyiOrderTwo

theorem pure_zero_iff_zcdp_zero : P.IsPureDP T 0 ↔ P.IsZCDP T 0 := by
  constructor
  · intro h
    have h' := h.toZCDP (fun _ => le_rfl)
    rw [show (fun i => ((0 : ι → ℝ) i)^2 / 2) = 0 by ext; simp] at h'
    exact h'
  · intro h i x y hxy hrest B _
    simp [h.law_eq_of_zero i rfl hxy hrest, approxDPFactor]

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [StandardBorelSpace M] [StandardBorelSpace A] [Nonempty M] [Nonempty A]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]

/-- Event privacy on either an ordinary finite transcript or the full path. -/
def IsPure (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
    (T : RoundHorizon) (ε : ι → ℝ) : Prop :=
  ∀ i (x x' : Data), Adjacent (x i) (x' i) → (∀ j, j ≠ i → x j = x' j) →
    ∀ B, MeasurableSet B → P.releaseLaw x T B ≤ approxDPFactor (ε i) * P.releaseLaw x' T B

theorem isPure_finite (t : ℕ) (ε : ι → ℝ) : P.IsPure (.finite t) ε ↔ P.IsPureDP t ε := Iff.rfl

theorem isPure_iff_record {T : RoundHorizon} :
    P.IsPure T ε ↔ IsRecordPure (D := fun i (_ : Fin (n i)) => X i) (P.releaseKernel T) ε := by
  simp only [IsRecordPure, IsPure, P.releaseKernel_apply]
  rfl

theorem IsPure.toPrivate {T : RoundHorizon} (h : P.IsPure T ε) (hε : ∀ i, 0 ≤ ε i) :
    P.IsPrivate T (fun i => (ε i)^2 / 2) := by
  have hp := (isPure_iff_record.mp h).toPrivate hε
  simp only [IsRecordPrivate, P.releaseKernel_apply] at hp
  exact hp

theorem isPure_zero_iff {T : RoundHorizon} : P.IsPure T 0 ↔ P.IsPrivate T 0 := by
  rw [isPure_iff_record, isRecordPure_zero_iff]
  simp only [IsRecordPrivate, IsPrivate, P.releaseKernel_apply]
  rfl

end RoundProtocol

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Y Θ : Type*} [MeasurableSpace Y] [NormedAddCommGroup Y]

/-- Minimax risk over pure-DP protocols. The enclosing zCDP class
contains every pure-DP estimator by the conversion above. -/
def federatedPureMinimaxRisk (n : ι → ℕ) (ε : ι → ℝ)
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y) : ℝ≥0∞ :=
  ⨅ P : InteractiveEstimator X n (fun i => (ε i)^2 / 2) Y,
    ⨅ _ : P.protocol.IsPure P.rounds ε, ⨆ θ ∈ U, P.risk (μ θ) (ψ θ)

/-- Every zCDP minimax lower bound at the converted budget is valid
for pure DP, including zero sample sizes and zero budgets. -/
theorem federatedMinimaxRisk_le_pure (n : ι → ℕ) (ε : ι → ℝ)
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y) :
    federatedMinimaxRisk n (fun i => (ε i)^2 / 2) U μ ψ ≤
      federatedPureMinimaxRisk n ε U μ ψ :=
  le_iInf₂ fun P _ => iInf_le _ P

/-- Inclusion of an arbitrary pure-DP protocol in the infimum. The
only privacy hypothesis is the event comparison for original outputs. -/
theorem federatedPureMinimaxRisk_le {T : RoundHorizon} (hε : ∀ i, 0 ≤ ε i)
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y)
    {G M A : Type} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace G] [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
    (hP : P.IsPure T ε) (f : RoundHorizon.Output G (Batch ι M A) T → Y) (hf : Measurable f) :
    federatedPureMinimaxRisk n ε U μ ψ ≤
      ⨆ θ ∈ U, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (μ θ)).bind (P.releaseKernel T) := by
  let Q : InteractiveEstimator X n (fun i => (ε i)^2 / 2) Y :=
    { G, M, A, H, protocol := P, rounds := T, privacy := hP.toPrivate hε, read := f, measurable := hf }
  exact iInf_le_of_le Q (iInf_le_of_le (show Q.protocol.IsPure Q.rounds ε from hP) le_rfl)

theorem federatedPureMinimaxRisk_zero (n : ι → ℕ)
    (U : Set Θ) (μ : Θ → (i : ι) → Measure (Dataset (X i) (n i))) (ψ : Θ → Y) :
    federatedPureMinimaxRisk n 0 U μ ψ = federatedMinimaxRisk n 0 U μ ψ := by
  have he (r : ι → ℝ) (hr : r = 0) :
      (⨅ P : InteractiveEstimator X n r Y,
        ⨅ _ : P.protocol.IsPure P.rounds 0, ⨆ θ ∈ U, P.risk (μ θ) (ψ θ)) =
        federatedMinimaxRisk n 0 U μ ψ := by
    subst r
    unfold federatedMinimaxRisk
    apply iInf_congr
    intro P
    exact iInf_pos (RoundProtocol.isPure_zero_iff.mpr P.privacy)
  exact he (fun i => ((0 : ι → ℝ) i)^2 / 2) (by ext; simp)

end FormalDP
end
