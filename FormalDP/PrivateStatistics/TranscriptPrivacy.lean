import FormalDP.PrivateStatistics.TranscriptPosterior
import FormalDP.Probability.IndependentRecords

/-!
# Privacy and conditional independence of a public transcript

Two properties of the released kernel suffice for the information bounds.
A site budget applies to one record with the other datasets held fixed.
For every product input law the posterior also factors. Neither property
requires access to an implementation when using the bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

section
variable {ι W : Type*} [Fintype ι] [MeasurableSpace W]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    (K : Kernel (∀ i, Dataset (X i) (n i)) W) [IsMarkovKernel K]
local notation "Data" => HiddenProtocol.Family (fun i => Dataset (X i) (n i))

/-- The privacy part of Definition II.2 together with the consequence
of public local communication in Lemma A.3. No score conditions enter. -/
structure IsPrivateTranscript (ρ : ι → ℝ) : Prop where
  privacy : ∀ i (x y : Data), Adjacent (x i) (y i) → (∀ j, j ≠ i → x j = y j) →
    ∀ a : RenyiOrder, renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * ρ i : ℝ)
  posterior : ∀ (ν : ∀ i, Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)],
    HasProductPosterior ν K

variable {K} [DecidableEq ι]

namespace IsPrivateTranscript

/-- An arbitrary common background distribution is allowed, and can
even correlate the other sites. Privacy is preserved at every order. -/
theorem site_private (h : IsPrivateTranscript K ρ) (ν : Measure Data)
    [IsProbabilityMeasure ν] (i : ι) :
    IsZCDP ⟨averagedKernel (recordContextKernel K i) ν, inferInstance⟩ (ρ i) := by
  intro x y he a
  change renyiDivergence a (averagedKernel (recordContextKernel K i) ν x)
    (averagedKernel (recordContextKernel K i) ν y) ≤ _
  rw [averagedKernel_apply, averagedKernel_apply]
  apply renyiDivergence_mixture_le
  intro z
  exact h.privacy i (Function.update z i x) (Function.update z i y) (by simpa using he)
    (fun j hj => by simp only [Function.update_of_ne hj]) a

end IsPrivateTranscript
end

section
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    {n : ι → ℕ}
    {ρ : ι → ℝ}

namespace FederatedProtocol

theorem private_transcript (P : FederatedProtocol G H X Y n) (h : P.IsTranscriptZCDP ρ) :
    IsPrivateTranscript P.transcriptKernel ρ :=
  ⟨h, fun ν _ => P.product_posterior ν⟩

end FederatedProtocol

variable [DecidableEq ι] [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]

namespace HiddenProtocol

theorem private_transcript [StandardBorelSpace Y] [Nonempty Y]
    (P : HiddenProtocol G (fun i => Dataset (X i) (n i)) H Y) {t : ℕ} (h : P.IsZCDP t ρ) :
    IsPrivateTranscript (P.publicKernel t) ρ := by
  refine ⟨?_, fun ν _ => P.product_posterior ν t⟩
  intro i x y ha hb a
  rw [P.publicKernel_apply, P.publicKernel_apply]
  exact h i x y ha hb a

end HiddenProtocol

namespace RoundProtocol

variable [Nonempty ι] {M A : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)

theorem private_transcript {T : RoundHorizon} (h : P.IsPrivate T ρ) :
    IsPrivateTranscript (P.releaseKernel T) ρ := by
  refine ⟨?_, fun ν _ => P.product_posterior ν T⟩
  intro i x y ha hb a
  rw [P.releaseKernel_apply, P.releaseKernel_apply]
  exact h i x y ha hb a

theorem private_stopped_transcript {S : PublicStopping G (Batch ι M A)}
    (hs : P.Stops S) (h : P.IsStoppedZCDP S ρ) :
    IsPrivateTranscript (P.stoppedKernel S) ρ :=
  ⟨h, fun ν _ => P.stopped_product_posterior ν S hs⟩

end RoundProtocol
end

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
    {ρ : ι → ℝ}

namespace IndexedProtocol

theorem private_transcript {T : RoundHorizon} (h : P.IsPrivate T ρ) :
    IsPrivateTranscript (P.releaseKernel T) ρ :=
  ⟨h, fun ν _ => P.product_posterior ν T⟩

theorem private_stopped_transcript {S : IndexedStopping G (IndexedBatch M A)}
    (hs : P.Stops S) (h : P.IsStoppedZCDP S ρ) :
    IsPrivateTranscript (P.stoppedKernel S) ρ :=
  ⟨h, fun ν _ => P.stopped_product_posterior ν S hs⟩

end IndexedProtocol
end FormalDP
end
