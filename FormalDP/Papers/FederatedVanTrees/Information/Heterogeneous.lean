import FormalDP.LinearAlgebra.InformationAllocation
import FormalDP.PrivateStatistics.FederatedScores
import FormalDP.Papers.FederatedVanTrees.Information.MatrixClient

/-!
# Heterogeneous federated information contraction

At a fixed parameter, both forms of the budget in
`thm:heterogeneous-matrix-information-contraction` follow from full-transcript
privacy. The allocations are given by formulas, without a choice of optimizers.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped MatrixOrder
namespace FormalDP
namespace FederatedProtocol

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {p : ℕ}
    (μ : (i : ι) → Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (μ i j)]
    (s : ∀ i j, Score (μ i j) p)

local notation "laws" => (fun i => Measure.pi (μ i))
local notation "S" => (fun i => independentScore (μ i) (s i))

/-- The raw Fisher information of an entire client, whose records can have
different laws and Fisher matrices. -/
def clientFisher (i : ι) := operatorMatrix p (fisherInformation (S i))

theorem clientFisher_posSemidef (i : ι) : (clientFisher μ s i).PosSemidef :=
  (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    (P : FederatedProtocol PublicSeed PrivateSeed X Message n)

local notation "G" => PublicSeed × (ℕ → ι × Message)

/-- Output law and the projection of the sum of all individual scores in
Assumption 1(vii) for independent, possibly nonidentical records. -/
def IsIndependentTranscriptScore {Q : Measure G} (t : Score Q p) : Prop :=
  let R := (Measure.pi laws).prod P.seedLaw
  let F := MeasurableSpace.comap P.fullTranscript inferInstance
  Q = P.outputLaw laws ∧ t.toFun ∘ P.fullTranscript =ᵐ[R]
    R[(fun z : ExperimentSpace PublicSeed PrivateSeed X n =>
      ∑ i, ∑ j : Fin (n i), (s i j).toFun (z.1 i j)) | F]

variable [DecidableEq ι]

/-- Covariance of the projected score of one client. -/
def projectedClientFisher (i : ι) :=
  operatorMatrix p (fisherInformation (kernelScore (S i) (P.averagedSiteMechanism laws i).kernel))

/-- The canonical allocation for the actual contribution, supported on
the range of the raw Fisher matrix. -/
def clientAllocation (i : ι) :=
  informationAllocation (clientFisher_posSemidef μ s i) (P.projectedClientFisher μ s i)

variable {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsTranscriptZCDP ρ)
    {Q : Measure (PublicSeed × (ℕ → ι × Message))} (t : Score Q p) (ht : P.IsIndependentTranscriptScore μ s t)
include hρ hP ht

/-- III.3, the A form. Privacy of the complete transcript gives both
matrix domination and the normalized trace bound client by client. -/
theorem matrix_contraction :
    operatorMatrix p (fisherInformation t) = ∑ i, P.projectedClientFisher μ s i ∧
    ∀ i, let A := P.projectedClientFisher μ s i
         A.PosSemidef ∧ (clientFisher μ s i - A).PosSemidef ∧
           Matrix.trace (rangeInverse (clientFisher_posSemidef μ s i).isHermitian * A) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  constructor
  · rw [P.fisher_eq_sum_site_information laws t S ht.1 ht.2, map_sum]
    rfl
  · intro i
    have h := singleClient_matrix_zcdp_information (μ i) (s i)
      (P.averagedSiteMechanism laws i).kernel (hρ i)
      (P.averagedSiteMechanism_zCDP laws hP i).toProductZCDP
    rw [Fintype.card_fin] at h
    exact h

/-- III.3, the B form. These are pointwise formulas in the parameter.
The product of each allocation with the two raw square roots recovers
the corresponding information contribution exactly. -/
theorem matrix_allocation :
    operatorMatrix p (fisherInformation t) =
      ∑ i, CFC.sqrt (clientFisher μ s i) * P.clientAllocation μ s i *
        CFC.sqrt (clientFisher μ s i) ∧
    ∀ i, let B := P.clientAllocation μ s i
         B.PosSemidef ∧ (informationProjection (clientFisher_posSemidef μ s i) - B).PosSemidef ∧
           Matrix.trace B ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  obtain ⟨he, ha⟩ := P.matrix_contraction μ s hρ hP t ht
  have hb (i : ι) := informationAllocation_spec (clientFisher_posSemidef μ s i)
    (ha i).1 (ha i).2.1
  constructor
  · rw [he]
    exact Finset.sum_congr rfl fun i _ => (hb i).2.2.1.symm
  · intro i
    exact ⟨(hb i).1, (hb i).2.1, (hb i).2.2.2.trans_le (ha i).2.2⟩

end FederatedProtocol
end FormalDP
end
