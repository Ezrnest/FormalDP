import FormalDP.Probability.IndexedObservation
import FormalDP.PrivateStatistics.IndexedInputs
import FormalDP.Privacy.RenyiFiltration

/-!
# Sample-level privacy on the original histories

A simultaneous-round protocol already supplies the posterior property
required for the statistical bounds. Only the complete observation is
tested for privacy. When observing a stop, no privacy condition on the
continuation of the path is imposed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol (Family)
namespace IndexedProtocol

variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A
variable [Fintype ι]
local notation "View" => PublicObservation G (IndexedBatch M A)
variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem observe_preprocess {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (f : ∀ i, Y i → D i) (hf : ∀ i, Measurable (f i)) (O : View) (x : Family Y) :
    (P.preprocess f hf).observe O x = P.observe O (fun i => f i (x i)) :=
  (P.preprocess f hf).observe_ext P x _ (P.publicAt_preprocess f hf x) O

/-- All orders on the complete path are determined by the finite prefixes. -/
theorem publicPath_divergence (x y : Data) (a : RenyiOrder) :
    renyiDivergence a (P.publicPath x) (P.publicPath y) =
      ⨆ t, renyiDivergence a (P.publicKernel t x) (P.publicKernel t y) := by
  refine (renyiDivergence_eq_iSup_maps a _ _ IndexedHistory.take
    IndexedHistory.measurable_take IndexedHistory.take_mono IndexedHistory.take_generate).trans ?_
  exact iSup_congr fun t => by rw [P.publicPath_take,P.publicPath_take]; rfl

variable {n : ι → ℕ} {X : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (X i j)]
    (Q : IndexedProtocol G (fun i => ∀ j, X i j) H M A) {ρ : ι → ℝ}

theorem publicPath_private_iff :
    IsRecordPrivate Q.publicPath ρ ↔ ∀ t, IsRecordPrivate (Q.publicKernel t) ρ := by
  constructor
  · intro h t i x y hxy hrest a
    have hu := h i x y hxy hrest a
    rw [Q.publicPath_divergence] at hu
    exact (le_iSup _ t).trans hu
  · intro h i x y hxy hrest a
    rw [Q.publicPath_divergence]
    exact iSup_le fun t => h t i x y hxy hrest a

variable [∀ t i, StandardBorelSpace (H t i)] [∀ i j, StandardBorelSpace (X i j)]

/-- Definition II.2 supplies the only privacy input to the statistical bounds. -/
theorem direct_transcript (O : View) (hs : Q.Terminates O)
    (hp : IsRecordPrivate (Q.observe O) ρ) : IsRecordTranscript (Q.observe O) ρ :=
  ⟨hp,fun ν _ => Q.observe_posterior ν O hs⟩

theorem finite_direct_transcript (t : ℕ) (hp : IsRecordPrivate (Q.publicKernel t) ρ) :
    IsRecordTranscript (Q.publicKernel t) ρ :=
  Q.direct_transcript (.finite t) trivial hp

theorem path_direct_transcript (hp : ∀ t, IsRecordPrivate (Q.publicKernel t) ρ) :
    IsRecordTranscript Q.publicPath ρ :=
  Q.direct_transcript .all trivial (Q.publicPath_private_iff.mpr hp)

theorem stopped_direct_transcript (S : IndexedStopping G (IndexedBatch M A))
    (hs : ∀ x, ∀ᵐ g ∂Q.publicPath x, S.terminates g)
    (hp : IsRecordPrivate (S.release Q.publicPath) ρ) :
    IsRecordTranscript (S.release Q.publicPath) ρ :=
  Q.direct_transcript (.stopped S) hs hp

theorem direct_uniform_transcript {U : ι → Type*}
    [∀ i, MeasurableSpace (U i)] [∀ i, StandardBorelSpace (U i)]
    (R : IndexedProtocol G (fun i => Dataset (U i) (n i)) H M A)
    (O : View) (hs : R.Terminates O)
    (hp : IsRecordPrivate (D := fun i (_ : Fin (n i)) => U i) (R.observe O) ρ) :
    IsPrivateTranscript (R.observe O) ρ :=
  isRecordTranscript_iff.mp (R.direct_transcript O hs hp)

section Encoded
variable [∀ t i, Nonempty (M t i)] [∀ t i, Nonempty (H t i)] [∀ t, Nonempty (A t)]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem publicKernel_eq_history (t : ℕ) :
    P.publicKernel t = P.historyKernel (.finite t) := by
  ext1 x
  exact (P.history_finite x t).symm

theorem publicPath_eq_history : P.publicPath = P.historyKernel .all := by
  ext1 x
  let μ : Measure (IndexedPath G (IndexedBatch M A)) := P.historyKernel .all x
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (P.historyKernel .all x))
  exact (P.publicPath_unique x μ (P.history_take x)).symm

theorem release_eq_history (S : IndexedStopping G (IndexedBatch M A)) :
    S.release P.publicPath = P.stoppedHistoryKernel S := by
  rw [P.publicPath_eq_history]
  rfl

end Encoded
end IndexedProtocol
end FormalDP
end
