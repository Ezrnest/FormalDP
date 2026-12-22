import FormalDP.Papers.FederatedVanTrees.Sites.SiteSample
import FormalDP.Papers.FederatedVanTrees.Domination.DominatedInformation

/-!
# Pointwise contraction with site-level moment assumptions

Use the original gradient sums and all their actual second moments under
the data-transcript joint law. A boundary point needs the stated score
mean identities. The likelihood assumptions imply them in the interior.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace SiteSample

variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : SiteSample Θ X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ

variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (∀ i, Dataset (X i) (n i)) V) [IsMarkovKernel K]

def fullGradient (θ : E p) (x : ∀ i, Dataset (X i) (n i)) :=
  ∑ i, (F i).gradientSum θ (x i)

/-- The first score identity of Assumption 1(vii). -/
def HasProjection (θ : E p) (t : V → E p) : Prop :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  AEMeasurable t ((Measure.pi (F.law θ)).bind K) ∧
    t ∘ Prod.snd =ᵐ[R] R[F.fullGradient θ ∘ Prod.fst |
      MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]

def transcriptInformation (θ : E p) (t : V → E p) :=
  operatorMatrix p (scoreInformation ((Measure.pi (F.law θ)).bind K) t)

def contribution (θ : E p) (i : ι) :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  operatorMatrix p (scoreInformation R
    (R[(fun z => (F i).gradientSum θ (z.1 i)) | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]))

variable (h : F.HasFiniteInformation) {θ : E p} (hr : F.RegularAt θ)
    {t : V → E p} (ht : F.HasProjection K θ t)

omit [Fintype ι] in
include h hr in
theorem info_posSemidef (i : ι) : (F.info θ i).PosSemidef := by
  rw [← F.info_at h (F.records_regular h hr)]
  exact (F.records h).info_posSemidef (F.records_regular h hr) i

include h hr ht

theorem projection_moment :
    let R := Measure.pi (F.law θ) ⊗ₘ K
    F.transcriptInformation K θ t =
      operatorMatrix p (scoreInformation R (R[F.fullGradient θ ∘ Prod.fst |
        MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›])) :=
  (F.records h).projection_moment (F.records_regular h hr) K (t := t) ht

variable [DecidableEq ι]

/-- A.4 at one parameter using only the posterior property there. -/
theorem score_decomposition
    (hp : letI : ∀ i j, IsProbabilityMeasure ((F i).recordLaw θ j) :=
            fun i j => (F i).probability j θ hr.mem
          HasProductPosterior (fun i => Measure.pi ((F i).recordLaw θ)) K) :
    F.transcriptInformation K θ t = ∑ i, F.contribution K θ i :=
  Transcript.dominated_score_decomposition K (F.records h) (F.records_regular h hr) (t := t) ht hp

variable (hρ : ∀ i, 0 ≤ ρ i) (hK : IsPrivateTranscript K ρ)
include hρ hK

/-- III.3 with J defined by the site-score sum itself and A by the raw
conditional second moment of exactly that site. -/
theorem matrix_contraction :
    F.transcriptInformation K θ t = ∑ i, F.contribution K θ i ∧
    ∀ i, let L := F.contribution K θ i
         L.PosSemidef ∧ (F.info θ i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef h hr i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  have hr' := F.records_regular h hr
  obtain ⟨he,hc⟩ := hK.dominated_matrix_contraction (F.records h) hr' (t := t) ht hρ
  refine ⟨he, fun i => ?_⟩
  have hj := congrFun (F.info_at h hr') i
  have hinv := rangeInverse_congr ((F.records h).info_posSemidef hr' i).isHermitian
    (F.info_posSemidef h hr i).isHermitian hj
  dsimp only
  rw [← hinv, ← hj]
  exact hc i

/-- The equivalent range-restricted form, using one allocation for the
total and each site, including singular matrices. -/
theorem matrix_allocation :
    ∃ B : ι → Mat, F.transcriptInformation K θ t =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, F.contribution K θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef h hr i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  obtain ⟨he,ha⟩ := F.matrix_contraction K h hr ht hρ hK
  let B := fun i => informationAllocation (F.info_posSemidef h hr i) (F.contribution K θ i)
  have hb (i) := informationAllocation_spec (F.info_posSemidef h hr i) (ha i).1 (ha i).2.1
  refine ⟨B, he.trans (Finset.sum_congr rfl fun i _ => (hb i).2.2.1.symm), fun i => ?_⟩
  exact ⟨(hb i).2.2.1.symm, (hb i).1, (hb i).2.1, (hb i).2.2.2.trans_le (ha i).2.2⟩

theorem heterogeneous_trace :
    Matrix.trace (F.transcriptInformation K θ t) ≤ heterogeneousTraceBudget n ρ (F.info θ) := by
  obtain ⟨he,ha⟩ := F.matrix_contraction K h hr ht hρ hK
  rw [he, Matrix.trace_sum]
  exact Finset.sum_le_sum fun i _ => clientTraceCap_bound (F.info_posSemidef h hr i)
    (ha i).1 (ha i).2.1 (ha i).2.2

end SiteSample
end FormalDP
end
