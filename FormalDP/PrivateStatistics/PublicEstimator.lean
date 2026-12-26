import FormalDP.Statistics.Decision.Minimax
import FormalDP.PrivateStatistics.DirectTranscript

/-!
# Estimators on the actual public observation

Each record and each state or message may have a different type.
The minimax criterion includes estimators on variable-length records.
Preprocessing one record at a time preserves the privacy unit and
therefore gives a comparison of these criteria.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

/-- All auxiliary spaces in the base universe, with no default
values required for the local states, replies or initial record. -/
structure PublicEstimator {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (D : (i : ι) → Fin (n i) → Type*) [∀ i j, MeasurableSpace (D i j)]
    (ρ : ι → ℝ) (Y : Type*) [MeasurableSpace Y] where
  G : Type
  H : ℕ → ι → Type
  M : ℕ → ι → Type
  A : ℕ → Type
  [mG : MeasurableSpace G]
  [mH : ∀ t i, MeasurableSpace (H t i)]
  [mM : ∀ t i, MeasurableSpace (M t i)]
  [mA : ∀ t, MeasurableSpace (A t)]
  [sG : StandardBorelSpace G]
  [sH : ∀ t i, StandardBorelSpace (H t i)]
  [sM : ∀ t i, StandardBorelSpace (M t i)]
  [sA : ∀ t, StandardBorelSpace (A t)]
  protocol : IndexedProtocol G (fun i => ∀ j, D i j) H M A
  observation : PublicObservation G (IndexedBatch M A)
  stops : protocol.Terminates observation
  privacy : IsRecordPrivate (protocol.observe observation) ρ
  read : observation.Output → Y
  measurable : Measurable read

attribute [instance] PublicEstimator.mG PublicEstimator.mH PublicEstimator.mM PublicEstimator.mA
  PublicEstimator.sG PublicEstimator.sH PublicEstimator.sM PublicEstimator.sA

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {D X : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] [∀ i j, MeasurableSpace (X i j)]
    {Y : Type*} [MeasurableSpace Y] {Θ : Type*}

namespace PublicEstimator
variable (P : PublicEstimator D ρ Y)

abbrev kernel := P.protocol.observe P.observation

theorem private_transcript [∀ i j, StandardBorelSpace (D i j)] :
    IsRecordTranscript P.kernel ρ :=
  P.protocol.direct_transcript P.observation P.stops P.privacy

def risk [NormedAddCommGroup Y] (μ : ∀ i, Measure (∀ j, D i j)) (y : Y) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (‖P.read g - y‖^2) ∂(Measure.pi μ).bind P.kernel

variable (f : ∀ i j, X i j → D i j) (hf : ∀ i j, Measurable (f i j))
    (hρ : ∀ i, 0 ≤ ρ i)

def localRead (i : ι) (x : ∀ j, X i j) (j : Fin (n i)) := f i j (x j)

omit [Fintype ι] in
include hf in
theorem measurable_localRead (i : ι) : Measurable (localRead f i) :=
  Measurable.of_eval fun j => (hf i j).comp (measurable_pi_apply j)

private theorem preprocess_stops {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]
    (Q : IndexedProtocol G (fun i => ∀ j, D i j) H M A)
    (O : PublicObservation G (IndexedBatch M A)) (hs : Q.Terminates O) :
    (Q.preprocess (localRead f) (measurable_localRead f hf)).Terminates O := by
  cases O with
  | finite _ | all | terminal _ => trivial
  | stopped S =>
    intro x
    have he : (Q.preprocess (localRead f) (measurable_localRead f hf)).publicPath x =
        Q.publicPath (mapRecords f x) :=
      Q.observe_preprocess (localRead f) (measurable_localRead f hf) .all x
    rw [he]
    exact hs _

/-- Apply the local records map before running the estimator. -/
def preprocess : PublicEstimator X ρ Y where
  G := P.G
  H := P.H
  M := P.M
  A := P.A
  protocol := P.protocol.preprocess (localRead f) (measurable_localRead f hf)
  observation := P.observation
  stops := preprocess_stops f hf P.protocol P.observation P.stops
  privacy := by
    intro i x y hxy hrest a
    rw [P.protocol.observe_preprocess, P.protocol.observe_preprocess]
    exact P.privacy.preprocess hρ f hf i x y hxy hrest a
  read := P.read
  measurable := P.measurable

theorem preprocess_kernel (x : RecordData X) :
    (P.preprocess f hf hρ).kernel x = P.kernel (mapRecords f x) :=
  P.protocol.observe_preprocess (localRead f) (measurable_localRead f hf) P.observation x

theorem preprocess_law (μ : ∀ i, Measure (∀ j, X i j)) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).bind (P.preprocess f hf hρ).kernel =
      (Measure.pi (fun i => (μ i).map (localRead f i))).bind P.kernel := by
  have he : (Measure.pi μ).map (mapRecords f) =
      Measure.pi (fun i => (μ i).map (localRead f i)) :=
    Measure.pi_map_pi (μ := μ) (f := localRead f)
      (fun i => (measurable_localRead f hf i).aemeasurable)
  rw [← he,bind_map_input _ _ (measurable_mapRecords hf) _ P.kernel.measurable]
  exact congrArg (Measure.pi μ).bind (funext (P.preprocess_kernel f hf hρ))

theorem preprocess_risk [NormedAddCommGroup Y] (μ : ∀ i, Measure (∀ j, X i j))
    [∀ i, IsProbabilityMeasure (μ i)] (y : Y) :
    (P.preprocess f hf hρ).risk μ y = P.risk (fun i => (μ i).map (localRead f i)) y := by
  unfold risk
  rw [P.preprocess_law]
  rfl

end PublicEstimator

variable [NormedAddCommGroup Y]

/-- Minimax risk on the original protocol model and observation spaces. -/
def publicMinimaxRisk (ρ : ι → ℝ) (U : Set Θ)
    (μ : Θ → ∀ i, Measure (∀ j, D i j)) (ψ : Θ → Y) : ℝ≥0∞ :=
  ⨅ P : PublicEstimator D ρ Y, ⨆ θ ∈ U, P.risk (μ θ) (ψ θ)

theorem publicMinimaxRisk_preprocess (hρ : ∀ i, 0 ≤ ρ i)
    (U : Set Θ) (μ : Θ → ∀ i, Measure (∀ j, X i j))
    (ν : Θ → ∀ i, Measure (∀ j, D i j)) (ψ : Θ → Y)
    (f : ∀ i j, X i j → D i j) (hf : ∀ i j, Measurable (f i j))
    (hm : ∀ θ ∈ U, ∀ i, IsProbabilityMeasure (μ θ i))
    (he : ∀ θ ∈ U, ∀ i, (μ θ i).map (PublicEstimator.localRead f i) = ν θ i) :
    publicMinimaxRisk ρ U μ ψ ≤ publicMinimaxRisk ρ U ν ψ := by
  refine Minimax.compareOn_same _ _ (fun P => P.preprocess f hf hρ) ?_
  intro P θ hθ
  let : ∀ i, IsProbabilityMeasure (μ θ i) := hm θ hθ
  rw [P.preprocess_risk, funext (he θ hθ)]

/-- Record encodings preserve the entire minimax criterion. The laws
only need to agree on the parameter set. The privacy comparison uses
every input to the decoding maps. -/
theorem publicMinimaxRisk_encode (hρ : ∀ i, 0 ≤ ρ i)
    (U : Set Θ) (μ : Θ → ∀ i, Measure (∀ j, D i j))
    (ν : Θ → ∀ i, Measure (∀ j, X i j)) (ψ : Θ → Y)
    (e : ∀ i j, MeasurableEncoding (D i j) (X i j))
    (hm : ∀ θ ∈ U, ∀ i, IsProbabilityMeasure (μ θ i))
    (he : ∀ θ ∈ U, ∀ i, (μ θ i).map (MeasurableEncoding.pi (e i)).encode = ν θ i) :
    publicMinimaxRisk ρ U μ ψ = publicMinimaxRisk ρ U ν ψ := by
  apply le_antisymm
  · exact publicMinimaxRisk_preprocess hρ U μ ν ψ (fun i j => (e i j).encode)
      (fun i j => (e i j).measurable_encode) hm he
  refine publicMinimaxRisk_preprocess hρ U ν μ ψ (fun i j => (e i j).decode)
    (fun i j => (e i j).measurable_decode) ?_ ?_
  · intro θ hθ i
    let := hm θ hθ i
    rw [← he θ hθ i]
    exact (Measure.isProbabilityMeasure_map_iff (MeasurableEncoding.pi (e i)).measurable_encode.aemeasurable).mpr inferInstance
  · intro θ hθ i
    rw [← he θ hθ i]
    exact (MeasurableEncoding.pi (e i)).map_decode _

end FormalDP
end
