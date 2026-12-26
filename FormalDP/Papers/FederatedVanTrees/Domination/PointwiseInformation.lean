import FormalDP.Papers.FederatedVanTrees.Domination.CompactObservation
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RoundInformation

/-!
# Pointwise contraction for the original log gradients

Both the full score and every client score are conditioned on the
same public history in the joint experiment of all records and public
outputs. The pointwise hypotheses include boundary parameters at which
the raw score identities hold. There is no prior in these statements.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol FederatedProtocol
namespace CompactSample
variable {p : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : CompactSample Θ X n)

/-- The local requirements of the raw score identities at a fixed
parameter. These are automatic in the interior. -/
def RegularAt (θ : E p) := ∀ i j, (F i j).RegularAt θ

theorem regularAt_of_interior {θ : E p} (hθ : θ ∈ interior Θ) : F.RegularAt θ :=
  fun i j => (F i j).regularAt_of_interior hθ

variable {θ : E p} (hr : F.RegularAt θ)

theorem site_information_at (i : ι) :
    letI : ∀ j, IsProbabilityMeasure ((F i j).law θ) :=
      fun j => (F i j).probability θ (hr i j).mem
    fisherInformation (independentScore (fun j => (F i j).law θ)
      (fun j => (F i j).pointScore (hr i j))) = F.siteInformation θ i := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i j).law θ) :=
    (F i j).probability θ (hr i j).mem
  refine (independentScore_fisher (fun j => (F i j).law θ) (fun j => (F i j).pointScore (hr i j))).trans ?_
  unfold siteInformation
  exact Finset.sum_congr rfl fun j _ => (F i j).pointScore_fisher (hr i j)

include hr

/-- Raw Fisher additivity at every point satisfying the moment identities. -/
theorem site_regular_at (i : ι) :
    (∫ x, F.siteGradient θ i x ∂F.law θ i) = 0 ∧
      scoreInformation (F.law θ i) (F.siteGradient θ i) = F.siteInformation θ i := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i j).law θ) :=
    (F i j).probability θ (hr i j).mem
  let s := independentScore (fun j => (F i j).law θ) (fun j => (F i j).pointScore (hr i j))
  exact ⟨s.centered, (fisher_eq_scoreInformation s Filter.EventuallyEq.rfl).symm.trans
    (F.site_information_at hr i)⟩

theorem info_posSemidef (i : ι) : (F.info θ i).PosSemidef := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i j).law θ) :=
    (F i j).probability θ (hr i j).mem
  rw [info, ← F.site_information_at hr]
  exact (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)

variable [Fintype ι] {W : Type*} [MeasurableSpace W]
    (K : Kernel ((i : ι) → Dataset (X i) (n i)) W) [IsMarkovKernel K]

/-- The conditional second moment of site i on the full joint experiment. -/
def observedSite (θ : E p) (i : ι) :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  operatorMatrix p (scoreInformation R
    (R[(fun z => F.siteGradient θ i (z.1 i)) | MeasurableSpace.comap Prod.snd ‹MeasurableSpace W›]))

theorem observed_at :
    let μ := fun i j => (F i j).law θ
    letI : ∀ i j, IsProbabilityMeasure (μ i j) :=
      fun i j => (F i j).probability θ (hr i j).mem
    let s := fun i j => (F i j).pointScore (hr i j)
    F.observedInformation K θ = operatorMatrix p
      (fisherInformation (kernelScore (independentScore (fun i => Measure.pi (μ i))
        (fun i => independentScore (μ i) (s i))) K)) := by
  intro μ s
  letI (i) (j) : IsProbabilityMeasure (μ i j) := (F i j).probability θ (hr i j).mem
  rw [kernelScore_information]
  rfl

omit hr in
/-- The second identity of the transcript projection formula follows
from the first. The function t can be the log gradient of any chosen
transcript density that satisfies Assumption 1(vii). -/
theorem observed_eq_projected (θ : E p) (t : W → E p) (ht : Measurable t)
    (he : let R := Measure.pi (F.law θ) ⊗ₘ K
          t ∘ Prod.snd =ᵐ[R] R[F.fullGradient θ ∘ Prod.fst |
            MeasurableSpace.comap Prod.snd ‹MeasurableSpace W›])
    [IsProbabilityMeasure (Measure.pi (F.law θ))] :
    operatorMatrix p (scoreInformation ((Measure.pi (F.law θ)).bind K) t) =
      F.observedInformation K θ := by
  let R := Measure.pi (F.law θ) ⊗ₘ K
  have hm : (Measure.pi (F.law θ)).bind K = R.map Prod.snd := (Measure.snd_compProd _ _).symm
  ext i j
  have ht' : Measurable (fun y => t y i * t y j) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp ht).mul
      ((PiLp.continuous_apply 2 _ j).measurable.comp ht)
  rw [observedInformation, scoreInformation_apply, scoreInformation_apply, hm,
    integral_map measurable_snd.aemeasurable ht'.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  change t z.2 = _ at hz
  rw [hz]

end CompactSample

section
variable {p : ℕ} {ι V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    (P : Kernel (∀ i, Dataset (X i) (n i)) V) [IsMarkovKernel P]

namespace Transcript
/-- Realization of any client score under the full, unaveraged law. -/
theorem sitePublic_information
    (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) (s : Score (ν i) p) :
    let R := Measure.pi ν ⊗ₘ P
    fisherInformation (kernelScore s (siteKernel P ν i)) =
      scoreInformation R (R[(fun z => s.toFun (z.1 i)) |
        MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace V)]) := by
  intro R
  have hm : MeasurePreserving
      (fun z : ((i : ι) → Dataset (X i) (n i)) × V => (z.1 i, z.2))
      R (ν i ⊗ₘ siteKernel P ν i) :=
    measurePreserving_independentRecord ν P i
  exact kernelScore_joint_information (P := R) s (siteKernel P ν i)
    (fun z => z.1 i) Prod.snd hm

end Transcript

variable {Θ : Set (E p)} (F : CompactSample Θ X n) {θ : E p} (hr : F.RegularAt θ)
local notation "laws" => (fun i j => CompactLikelihood.law (F i j) θ)
local notation "scores" => (fun i j => CompactLikelihood.pointScore (F i j) (hr i j))

namespace Transcript
/-- The averaged site channel computes the actual conditional moment
given the full history, under the original joint law. -/
theorem compact_siteFisher (i : ι) :
    letI : ∀ i j, IsProbabilityMeasure (laws i j) :=
      fun i j => (F i j).probability θ (hr i j).mem
    siteFisher P laws scores i = F.observedSite P θ i := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  let s := independentScore (laws i) (scores i)
  exact congrArg (operatorMatrix p) (sitePublic_information P (fun i => Measure.pi (laws i)) i s)

include hr

/-- A.4 with the literal conditional expectations and no choice of
output score version. -/
theorem compact_score_decomposition
    (hp : letI : ∀ i j, IsProbabilityMeasure (laws i j) :=
            fun i j => (F i j).probability θ (hr i j).mem
          HasProductPosterior (fun i => Measure.pi (laws i)) P) :
    F.observedInformation P θ =
      ∑ i, F.observedSite P θ i := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  rw [F.observed_at hr, HasProductPosterior.fisher_eq_sum hp, map_sum]
  exact Finset.sum_congr rfl fun i _ => Transcript.compact_siteFisher P F hr i

end Transcript

namespace IsPrivateTranscript
include hr
variable {P} (hρ : ∀ i, 0 ≤ ρ i) (hP : IsPrivateTranscript P ρ)
include hρ hP

/-- III.3 in contribution form, for every fixed regular parameter.
No nonsingularity of the site information is needed. -/
theorem compact_matrix_contraction :
    F.observedInformation P θ =
      ∑ i, F.observedSite P θ i ∧
    ∀ i, let L := F.observedSite P θ i
         L.PosSemidef ∧ (F.info θ i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef hr i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  refine ⟨Transcript.compact_score_decomposition P F hr (hP.posterior _), fun i => ?_⟩
  have he : F.info θ i = clientFisher laws scores i :=
    congrArg (operatorMatrix p) (F.site_information_at hr i).symm
  have hj := rangeInverse_congr (F.info_posSemidef hr i).isHermitian
    (clientFisher_posSemidef laws scores i).isHermitian he
  dsimp only
  rw [← Transcript.compact_siteFisher P F hr i, hj, he]
  exact (hP.matrix_contraction laws scores hρ).2 i

/-- Both forms of III.3 use the very same site contributions. -/
theorem compact_matrix_allocation :
    ∃ B : ι → Matrix (Fin p) (Fin p) ℝ, F.observedInformation P θ =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, F.observedSite P θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef hr i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  obtain ⟨he,ha⟩ := hP.compact_matrix_contraction F hr hρ
  let B := fun i => informationAllocation (F.info_posSemidef hr i)
    (F.observedSite P θ i)
  have hb (i) := informationAllocation_spec (F.info_posSemidef hr i) (ha i).1 (ha i).2.1
  refine ⟨B, he.trans (Finset.sum_congr rfl fun i _ => (hb i).2.2.1.symm), fun i => ?_⟩
  exact ⟨(hb i).2.2.1.symm, (hb i).1, (hb i).2.1, (hb i).2.2.2.trans_le (ha i).2.2⟩

theorem compact_heterogeneous_trace :
    Matrix.trace (F.observedInformation P θ) ≤
      heterogeneousTraceBudget n ρ (F.info θ) := by
  obtain ⟨he,h⟩ := hP.compact_matrix_contraction F hr hρ
  rw [he, Matrix.trace_sum]
  exact Finset.sum_le_sum fun i _ => clientTraceCap_bound (F.info_posSemidef hr i)
    (h i).1 (h i).2.1 (h i).2.2

omit hr hP
variable {W : Type*} [MeasurableSpace W]
    {Q : Kernel (∀ i, Dataset W (n i)) V} [IsMarkovKernel Q]

/-- A.5 and III.1 in the iid case. Each client contribution is the
second moment of its projected sum of log gradients. -/
theorem compact_trace_contraction (hQ : IsPrivateTranscript Q ρ)
    (M₀ : CompactLikelihood Θ W) (hm : M₀.RegularAt θ) :
    let R : CompactSample Θ (fun _ : ι => W) n := fun _ _ => M₀
    let K := Q
    Matrix.trace (R.observedInformation K θ) ≤ federatedTraceBudget n ρ (M₀.information θ) ∧
    ∀ i, Matrix.trace (R.observedSite K θ i) ≤
      min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖M₀.information θ‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p (M₀.information θ))) := by
  intro R K
  letI : IsProbabilityMeasure (M₀.law θ) := M₀.probability θ hm.mem
  have hr : R.RegularAt θ := fun _ _ => hm
  let s := M₀.pointScore hm
  rw [← M₀.pointScore_fisher hm, R.observed_at hr]
  refine ⟨hQ.trace_contraction s hρ, fun i => ?_⟩
  rw [← Transcript.compact_siteFisher Q R hr i]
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
/-- Realization of any client score under the full, unaveraged law. -/
theorem sitePublic_information (T : RoundHorizon)
    (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) (s : Score (ν i) p) :
    let R := Measure.pi ν ⊗ₘ P.releaseKernel T
    fisherInformation (kernelScore s (P.sitePublicKernel ν T i)) =
      scoreInformation R (R[(fun z => s.toFun (z.1 i)) |
        MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace (RoundHorizon.Output G (Batch ι M A) T))]) :=
  Transcript.sitePublic_information (P.releaseKernel T) ν i s

variable {Θ : Set (E p)} (F : CompactSample Θ X n) {θ : E p} (hr : F.RegularAt θ)
local notation "laws" => (fun i j => CompactLikelihood.law (F i j) θ)
local notation "scores" => (fun i j => CompactLikelihood.pointScore (F i j) (hr i j))

/-- The averaged site channel computes the actual conditional moment
given the full history, under the original joint law. -/
theorem compact_siteFisher (T : RoundHorizon) (i : ι) :
    letI : ∀ i j, IsProbabilityMeasure (laws i j) :=
      fun i j => (F i j).probability θ (hr i j).mem
    P.siteFisher laws scores T i = F.observedSite (P.releaseKernel T) θ i :=
  Transcript.compact_siteFisher (P.releaseKernel T) F hr i

include hr

/-- A.4 with the literal conditional expectations and no choice of
output score version. -/
theorem compact_score_decomposition (T : RoundHorizon) :
    F.observedInformation (P.releaseKernel T) θ =
      ∑ i, F.observedSite (P.releaseKernel T) θ i := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  exact Transcript.compact_score_decomposition (P.releaseKernel T) F hr (P.product_posterior _ T)

variable (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsPrivate T ρ)
include hρ hP

/-- III.3 in contribution form, for every fixed regular parameter.
No nonsingularity of the site information is needed. -/
theorem compact_matrix_contraction :
    F.observedInformation (P.releaseKernel T) θ =
      ∑ i, F.observedSite (P.releaseKernel T) θ i ∧
    ∀ i, let L := F.observedSite (P.releaseKernel T) θ i
         L.PosSemidef ∧ (F.info θ i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef hr i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) :=
  (P.private_transcript hP).compact_matrix_contraction F hr hρ

/-- Both forms of III.3 use the very same site contributions. -/
theorem compact_matrix_allocation :
    ∃ B : ι → Matrix (Fin p) (Fin p) ℝ, F.observedInformation (P.releaseKernel T) θ =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, F.observedSite (P.releaseKernel T) θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef hr i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) :=
  (P.private_transcript hP).compact_matrix_allocation F hr hρ

theorem compact_heterogeneous_trace :
    Matrix.trace (F.observedInformation (P.releaseKernel T) θ) ≤
      heterogeneousTraceBudget n ρ (F.info θ) :=
  (P.private_transcript hP).compact_heterogeneous_trace F hr hρ

omit hr hP
variable {W : Type*} [MeasurableSpace W]
    (Q : RoundProtocol G (fun i => Dataset W (n i)) H M A)

/-- A.5 and III.1 in the iid case. Each client contribution is the
second moment of its projected sum of log gradients. -/
theorem compact_trace_contraction (hQ : Q.IsPrivate T ρ)
    (M₀ : CompactLikelihood Θ W) (hm : M₀.RegularAt θ) :
    let R : CompactSample Θ (fun _ : ι => W) n := fun _ _ => M₀
    let K := Q.releaseKernel T
    Matrix.trace (R.observedInformation K θ) ≤ federatedTraceBudget n ρ (M₀.information θ) ∧
    ∀ i, Matrix.trace (R.observedSite K θ i) ≤
      min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖M₀.information θ‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p (M₀.information θ))) :=
  (Q.private_transcript hQ).compact_trace_contraction hρ M₀ hm

end RoundProtocol
end FormalDP
end
