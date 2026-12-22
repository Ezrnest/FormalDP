import FormalDP.PrivateStatistics.TranscriptPrivacy
import FormalDP.Probability.LocalPosterior
import FormalDP.Probability.MeasurableEncoding

/-!
# Sample-level transcript privacy for different record spaces

An observation has its own measurable space, indexed by site and record.
The privacy unit is one coordinate of one site, even when every type is
different. Local encodings with a total decoder preserve privacy for
every possible input and preserve the posterior factorization.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

/-- The entire data tuple in the heterogeneous model. -/
abbrev RecordData {ι : Type*} {n : ι → ℕ} (D : (i : ι) → Fin (n i) → Type*) :=
  (i : ι) → (j : Fin (n i)) → D i j

def RecordAdjacent {m : ℕ} {A : Fin m → Type*} (x y : ∀ j, A j) : Prop :=
  ∃ j, x j ≠ y j ∧ ∀ k, k ≠ j → x k = y k

variable {ι W : Type*} [MeasurableSpace W] {n : ι → ℕ} {ρ : ι → ℝ}
    {D Y : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] [∀ i j, MeasurableSpace (Y i j)]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The actual ordered-pair Rényi inequalities in Definition II.2. -/
def IsRecordPrivate (K : Kernel (RecordData D) W) (ρ : ι → ℝ) : Prop :=
  ∀ i (x y : RecordData D), RecordAdjacent (x i) (y i) → (∀ j, j ≠ i → x j = y j) →
    ∀ a : RenyiOrder, renyiDivergence a (K x) (K y) ≤ ((a : ℝ) * ρ i : ℝ)

def mapRecords (f : ∀ i j, Y i j → D i j) (x : RecordData Y) : RecordData D :=
  fun i j => f i j (x i j)

theorem measurable_mapRecords {f : ∀ i j, Y i j → D i j} (hf : ∀ i j, Measurable (f i j)) :
    Measurable (mapRecords f) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (hf i j).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

variable {K : Kernel (RecordData D) W} [IsMarkovKernel K]

/-- Local maps may collapse the differing pair to equal records.
Reflexivity uses precisely the nonnegative-budget hypothesis. -/
theorem IsRecordPrivate.preprocess (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    (f : ∀ i j, Y i j → D i j) (hf : ∀ i j, Measurable (f i j)) :
    IsRecordPrivate (K.comap (mapRecords f) (measurable_mapRecords hf)) ρ := by
  intro i x y hxy hrest a
  obtain ⟨j,_,he⟩ := hxy
  have hh (l) (hl : l ≠ i) : mapRecords f x l = mapRecords f y l := by
    funext k
    simp only [mapRecords, hrest l hl]
  rw [Kernel.comap_apply,Kernel.comap_apply]
  by_cases hx : f i j (x i j) = f i j (y i j)
  · have eq : mapRecords f x = mapRecords f y := by
      funext l
      by_cases hl : l = i
      · subst l
        funext k
        by_cases hk : k = j
        · subst k
          exact hx
        · simp only [mapRecords, he k hk]
      · exact hh l hl
    rw [eq,renyiDivergence_self]
    exact EReal.coe_nonneg.mpr (mul_nonneg (le_of_lt (lt_trans zero_lt_one a.property)) (hρ i))
  exact h i _ _ ⟨j,hx,fun k hk => congrArg (f i k) (he k hk)⟩ hh a

variable [Fintype ι]

structure IsRecordTranscript (K : Kernel (RecordData D) W) [IsMarkovKernel K] (ρ : ι → ℝ) : Prop where
  privacy : IsRecordPrivate K ρ
  posterior : ∀ (ν : ∀ i, Measure (∀ j, D i j)) [∀ i, IsProbabilityMeasure (ν i)],
    HasProductPosterior ν K

/-- On a common record space at each site, this is exactly the original
transcript condition. -/
theorem isRecordTranscript_iff {P : Kernel (∀ i, Dataset (X i) (n i)) W} [IsMarkovKernel P] :
    IsRecordTranscript (D := fun i (_ : Fin (n i)) => X i) P ρ ↔ IsPrivateTranscript P ρ :=
  ⟨fun h => ⟨h.privacy,h.posterior⟩, fun h => ⟨h.privacy,h.posterior⟩⟩

omit [Fintype ι] in
/-- Measuring privacy on decoded transcripts gives exactly the
same condition, including for encoded data outside the model support. -/
theorem recordPrivacy_decode_iff (hρ : ∀ i, 0 ≤ ρ i)
    (e : ∀ i j, MeasurableEncoding (D i j) (Y i j)) :
    IsRecordPrivate
      (K.comap (mapRecords (fun i j => (e i j).decode))
        (measurable_mapRecords (fun i j => (e i j).measurable_decode))) ρ ↔
      IsRecordPrivate K ρ := by
  constructor
  · intro h
    have hh := h.preprocess hρ (fun i j => (e i j).encode)
      (fun i j => (e i j).measurable_encode)
    have he (x : RecordData D) : mapRecords (fun i j => (e i j).decode)
        (mapRecords (fun i j => (e i j).encode) x) = x :=
      funext fun i => funext fun j => (e i j).leftInverse (x i j)
    intro i x y hxy hrest a
    simpa only [Kernel.comap_apply, he] using hh i x y hxy hrest a
  · exact fun h => h.preprocess hρ _ (fun i j => (e i j).measurable_decode)

namespace IsRecordTranscript

variable [∀ i j, StandardBorelSpace (D i j)]

theorem preprocess [∀ i j, StandardBorelSpace (Y i j)] (h : IsRecordTranscript K ρ)
    (hρ : ∀ i, 0 ≤ ρ i) (f : ∀ i j, Y i j → D i j) (hf : ∀ i j, Measurable (f i j)) :
    IsRecordTranscript (K.comap (mapRecords f) (measurable_mapRecords hf)) ρ :=
  ⟨h.privacy.preprocess hρ f hf, fun ν _ => HasProductPosterior.preprocess h.posterior
    (fun i (x : ∀ j, Y i j) j => f i j (x j))
    (fun i => measurable_pi_lambda _ fun j => (hf i j).comp (measurable_pi_apply j)) ν⟩

/-- An encoding transports both properties in either direction. -/
theorem decode_iff [∀ i j, StandardBorelSpace (Y i j)] (hρ : ∀ i, 0 ≤ ρ i)
    (e : ∀ i j, MeasurableEncoding (D i j) (Y i j)) :
    IsRecordTranscript
      (K.comap (mapRecords (fun i j => (e i j).decode))
        (measurable_mapRecords (fun i j => (e i j).measurable_decode))) ρ ↔
      IsRecordTranscript K ρ := by
  constructor
  · intro h
    have hh := h.preprocess hρ (fun i j => (e i j).encode)
      (fun i j => (e i j).measurable_encode)
    have he (x : RecordData D) : mapRecords (fun i j => (e i j).decode)
        (mapRecords (fun i j => (e i j).encode) x) = x :=
      funext fun i => funext fun j => (e i j).leftInverse (x i j)
    have hK : (K.comap (mapRecords (fun i j => (e i j).decode))
        (measurable_mapRecords (fun i j => (e i j).measurable_decode))).comap
          (mapRecords (fun i j => (e i j).encode))
          (measurable_mapRecords (fun i j => (e i j).measurable_encode)) = K := by
      ext1 x
      rw [Kernel.comap_apply,Kernel.comap_apply,he]
    simpa only [hK] using hh
  · exact fun h => h.preprocess hρ _ (fun i j => (e i j).measurable_decode)

theorem decoded [∀ i, StandardBorelSpace (X i)] (h : IsRecordTranscript K ρ)
    (hρ : ∀ i, 0 ≤ ρ i) (e : ∀ i j, MeasurableEncoding (D i j) (X i)) :
    IsPrivateTranscript (X := X) (n := n)
      (K.comap (mapRecords (Y := fun i _ => X i) (fun i j => (e i j).decode))
        (measurable_mapRecords (fun i j => (e i j).measurable_decode))) ρ :=
  isRecordTranscript_iff.mp
    (h.preprocess (Y := fun i _ => X i) hρ _ (fun i j => (e i j).measurable_decode))

end IsRecordTranscript
end FormalDP
end
