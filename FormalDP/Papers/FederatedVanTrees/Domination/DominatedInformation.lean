import FormalDP.Papers.FederatedVanTrees.Domination.DominatedObservation
import FormalDP.Papers.FederatedVanTrees.Domination.PointwiseInformation

/-!
# Fisher contraction for the original dominated families

At any regular point, including a boundary point, we use the given
density and the score of the observed law itself. The site matrices
are the second moments of the conditional expectations under the
original joint data and observation law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol FederatedProtocol
section
variable {p : ℕ} {ι V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    (P : Kernel (∀ i, Dataset (X i) (n i)) V) [IsMarkovKernel P]

variable {Θ : Set (E p)} (F : DominatedSample Θ X n) {θ : E p} (hr : F.RegularAt θ)
local notation "laws" => (fun i j => DominatedFamily.law (F i j) θ)
local notation "scores" => (fun i j => DominatedFamily.pointScore (F i j) (hr i j))

namespace Transcript
/-- The averaged site channel computes the actual conditional moment
given the full history, under the original joint law. -/
theorem dominated_siteFisher (i : ι) :
    letI : ∀ i j, IsProbabilityMeasure (laws i j) :=
      fun i j => (F i j).probability θ (hr i j).mem
    siteFisher P laws scores i = F.projectedSite P θ i := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  let s := independentScore (laws i) (scores i)
  exact congrArg (operatorMatrix p) (sitePublic_information P (fun i => Measure.pi (laws i)) i s)

variable {t : V → E p}
    (ht : F.HasProjection P θ t)
include hr ht

/-- Corollary A.4 for a given score on the actual output space. -/
theorem dominated_score_decomposition
    (hp : letI : ∀ i j, IsProbabilityMeasure (laws i j) :=
            fun i j => (F i j).probability θ (hr i j).mem
          HasProductPosterior (fun i => Measure.pi (laws i)) P) :
    F.transcriptInformation P θ t =
      ∑ i, F.projectedSite P θ i := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  rw [F.projection_information hr _ ht, HasProductPosterior.fisher_eq_sum hp, map_sum]
  exact Finset.sum_congr rfl fun i _ => Transcript.dominated_siteFisher P F hr i

end Transcript

namespace IsPrivateTranscript
variable {t : V → E p}
    (ht : F.HasProjection P θ t)
include hr ht

variable {P} (hρ : ∀ i, 0 ≤ ρ i) (hP : IsPrivateTranscript P ρ)
include hρ hP

/-- III.3 in contribution form, for every fixed regular parameter.
No nonsingularity of the site information is needed. -/
theorem dominated_matrix_contraction :
    F.transcriptInformation P θ t =
      ∑ i, F.projectedSite P θ i ∧
    ∀ i, let L := F.projectedSite P θ i
         L.PosSemidef ∧ (F.info θ i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef hr i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  refine ⟨Transcript.dominated_score_decomposition P F hr ht (hP.posterior _), fun i => ?_⟩
  have he : F.info θ i = clientFisher laws scores i :=
    congrArg (operatorMatrix p) (F.site_information_at hr i).symm
  have hj := rangeInverse_congr (F.info_posSemidef hr i).isHermitian
    (clientFisher_posSemidef laws scores i).isHermitian he
  dsimp only
  rw [← Transcript.dominated_siteFisher P F hr i, hj, he]
  exact (hP.matrix_contraction laws scores hρ).2 i

/-- Both forms of III.3 use the very same site contributions. -/
theorem dominated_matrix_allocation :
    ∃ B : ι → Matrix (Fin p) (Fin p) ℝ, F.transcriptInformation P θ t =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, F.projectedSite P θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef hr i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  obtain ⟨he,ha⟩ := hP.dominated_matrix_contraction F hr ht hρ
  let B := fun i => informationAllocation (F.info_posSemidef hr i)
    (F.projectedSite P θ i)
  have hb (i) := informationAllocation_spec (F.info_posSemidef hr i) (ha i).1 (ha i).2.1
  refine ⟨B, he.trans (Finset.sum_congr rfl fun i _ => (hb i).2.2.1.symm), fun i => ?_⟩
  exact ⟨(hb i).2.2.1.symm, (hb i).1, (hb i).2.1, (hb i).2.2.2.trans_le (ha i).2.2⟩

theorem dominated_heterogeneous_trace :
    Matrix.trace (F.transcriptInformation P θ t) ≤
      heterogeneousTraceBudget n ρ (F.info θ) := by
  obtain ⟨he,h⟩ := hP.dominated_matrix_contraction F hr ht hρ
  rw [he, Matrix.trace_sum]
  exact Finset.sum_le_sum fun i _ => clientTraceCap_bound (F.info_posSemidef hr i)
    (h i).1 (h i).2.1 (h i).2.2

omit hr ht hP
variable {W : Type*} [MeasurableSpace W]
    {Q : Kernel (∀ i, Dataset W (n i)) V} [IsMarkovKernel Q]

/-- A.5 and III.1 in the iid case. Each client contribution is the
second moment of its projected sum of log gradients. -/
theorem dominated_trace_contraction (hQ : IsPrivateTranscript Q ρ)
    (M₀ : DominatedFamily Θ W) (hm : M₀.RegularAt θ)
    (ht : DominatedSample.HasProjection (fun _ _ => M₀) Q θ t) :
    let R : DominatedSample Θ (fun _ : ι => W) n := fun _ _ => M₀
    let K := Q
    Matrix.trace (R.transcriptInformation K θ t) ≤ federatedTraceBudget n ρ (M₀.information θ) ∧
    ∀ i, Matrix.trace (R.projectedSite K θ i) ≤
      min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖M₀.information θ‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p (M₀.information θ))) := by
  intro R K
  letI : IsProbabilityMeasure (M₀.law θ) := M₀.probability θ hm.mem
  have hr : R.RegularAt θ := fun _ _ => hm
  let s := M₀.pointScore hm
  rw [← M₀.pointScore_fisher hm, R.projection_information hr _ ht]
  refine ⟨hQ.trace_contraction s hρ, fun i => ?_⟩
  rw [← Transcript.dominated_siteFisher Q R hr i]
  exact le_min_iff.mpr ((hQ.iid_client_traces s hρ).2 i)

end IsPrivateTranscript
end

namespace RoundProtocol
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A) {T : RoundHorizon}
variable {Θ : Set (E p)} (F : DominatedSample Θ X n) {θ : E p} (hr : F.RegularAt θ)
local notation "laws" => (fun i j => DominatedFamily.law (F i j) θ)
local notation "scores" => (fun i j => DominatedFamily.pointScore (F i j) (hr i j))

/-- The averaged site channel computes the actual conditional moment
given the full history, under the original joint law. -/
theorem dominated_siteFisher (T : RoundHorizon) (i : ι) :
    letI : ∀ i j, IsProbabilityMeasure (laws i j) :=
      fun i j => (F i j).probability θ (hr i j).mem
    P.siteFisher laws scores T i = F.projectedSite (P.releaseKernel T) θ i :=
  Transcript.dominated_siteFisher (P.releaseKernel T) F hr i

variable {t : RoundHorizon.Output G (Batch ι M A) T → E p}
    (ht : F.HasProjection (P.releaseKernel T) θ t)
include hr ht

/-- Corollary A.4 for a given score on the actual output space. -/
theorem dominated_score_decomposition :
    F.transcriptInformation (P.releaseKernel T) θ t =
      ∑ i, F.projectedSite (P.releaseKernel T) θ i := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  exact Transcript.dominated_score_decomposition (P.releaseKernel T) F hr ht (P.product_posterior _ T)

variable (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsPrivate T ρ)
include hρ hP

/-- III.3 in contribution form, for every fixed regular parameter.
No nonsingularity of the site information is needed. -/
theorem dominated_matrix_contraction :
    F.transcriptInformation (P.releaseKernel T) θ t =
      ∑ i, F.projectedSite (P.releaseKernel T) θ i ∧
    ∀ i, let L := F.projectedSite (P.releaseKernel T) θ i
         L.PosSemidef ∧ (F.info θ i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef hr i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) :=
  (P.private_transcript hP).dominated_matrix_contraction F hr ht hρ

/-- Both forms of III.3 use the very same site contributions. -/
theorem dominated_matrix_allocation :
    ∃ B : ι → Matrix (Fin p) (Fin p) ℝ, F.transcriptInformation (P.releaseKernel T) θ t =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, F.projectedSite (P.releaseKernel T) θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef hr i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) :=
  (P.private_transcript hP).dominated_matrix_allocation F hr ht hρ

theorem dominated_heterogeneous_trace :
    Matrix.trace (F.transcriptInformation (P.releaseKernel T) θ t) ≤
      heterogeneousTraceBudget n ρ (F.info θ) :=
  (P.private_transcript hP).dominated_heterogeneous_trace F hr ht hρ

omit hr ht hP
variable {W : Type*} [MeasurableSpace W]
    (Q : RoundProtocol G (fun i => Dataset W (n i)) H M A)

/-- A.5 and III.1 in the iid case. Each client contribution is the
second moment of its projected sum of log gradients. -/
theorem dominated_trace_contraction (hQ : Q.IsPrivate T ρ)
    (M₀ : DominatedFamily Θ W) (hm : M₀.RegularAt θ)
    (ht : DominatedSample.HasProjection (fun _ _ => M₀) (Q.releaseKernel T) θ t) :
    let R : DominatedSample Θ (fun _ : ι => W) n := fun _ _ => M₀
    let K := Q.releaseKernel T
    Matrix.trace (R.transcriptInformation K θ t) ≤ federatedTraceBudget n ρ (M₀.information θ) ∧
    ∀ i, Matrix.trace (R.projectedSite K θ i) ≤
      min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖M₀.information θ‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p (M₀.information θ))) :=
  (Q.private_transcript hQ).dominated_trace_contraction hρ M₀ hm ht

end RoundProtocol
end FormalDP
end
