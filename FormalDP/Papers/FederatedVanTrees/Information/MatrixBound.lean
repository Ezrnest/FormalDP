import FormalDP.Statistics.VanTrees.Functional
import FormalDP.LinearAlgebra.Variational
import FormalDP.Papers.FederatedVanTrees.Information.Measurability
import FormalDP.Papers.FederatedVanTrees.Information.MatrixRisk

/-!
# Matrix federated van Trees inequality

The feasible class depends only on the raw information field and the
budgets. The protocol provides an admissible family, so the lower bound
requires no measurable selection of minimizers.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise NNReal ENNReal RealInnerProductSpace
namespace FormalDP
variable {Θ ι : Type*} [MeasurableSpace Θ] {p : ℕ}
    {J : Θ → ι → Matrix (Fin p) (Fin p) ℝ} (hJ : ∀ θ i, (J θ i).PosSemidef)
    (n : ι → ℕ) (ρ : ι → ℝ)
    (B : Θ → ι → Matrix (Fin p) (Fin p) ℝ)

/-- The feasible class in `eq:main-matrix-information-allocation`. -/
def IsFeasibleAllocation : Prop :=
  ∀ i, StronglyMeasurable (fun θ => B θ i) ∧ ∀ θ,
    (B θ i).PosSemidef ∧ (informationProjection (hJ θ i) - B θ i).PosSemidef ∧
      Matrix.trace (B θ i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ)

variable [Fintype ι]

/-- Total experiment information at a parameter for a given allocation. -/
def allocatedFisher (J B : Θ → ι → Matrix (Fin p) (Fin p) ℝ) (θ : Θ) :=
  ∑ i, CFC.sqrt (J θ i) * B θ i * CFC.sqrt (J θ i)

/-- M(B), with each entry integrated against the prior. -/
def allocationInformation (π : Measure Θ) (Jπ : Matrix (Fin p) (Fin p) ℝ)
    (J B : Θ → ι → Matrix (Fin p) (Fin p) ℝ) :=
  Jπ + Matrix.of (fun i j => ∫ θ, allocatedFisher J B θ i j ∂π)

/-- Every feasible family gives an integrable matrix, including fields of
nonconstant rank. The uniform bound follows from Loewner domination. -/
theorem allocatedFisher_integrable (π : Measure Θ)
    (hi : ∀ i, Integrable (fun θ => ‖J θ i‖) π)
    (hm : ∀ i, StronglyMeasurable (fun θ => J θ i))
    (hb : IsFeasibleAllocation hJ n ρ B) (a b : Fin p) :
    Integrable (fun θ => allocatedFisher J B θ a b) π := by
  simp only [allocatedFisher, Matrix.sum_apply]
  apply integrable_finsetSum
  intro i _
  have hr := informationSqrt_stronglyMeasurable (fun θ => hJ θ i) (hm i)
  have hc : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ => M a b) :=
    (continuous_apply b).comp (continuous_apply a)
  apply (hi i).mono' (hc.comp_stronglyMeasurable ((hr.mul (hb i).1).mul hr)).aestronglyMeasurable
  filter_upwards [] with θ
  obtain ⟨hl, hu, ht⟩ := (hb i).2 θ
  have ha := (informationAllocation_iff (A := CFC.sqrt (J θ i) * B θ i * CFC.sqrt (J θ i))
    (hJ θ i) _).mpr ⟨B θ i, hl, hu, ht, rfl⟩
  let M := CFC.sqrt (J θ i) * B θ i * CFC.sqrt (J θ i)
  exact (norm_le_pi_norm (M a) b).trans ((norm_le_pi_norm M a).trans
    (posSemidef_norm_le_of_difference ha.1 ha.2.1))

/-- The infimum of the extended trace inverse over all measurable families
in III.4. No prior positive definiteness is required. -/
def federatedMatrixValue (π : Measure Θ) (Jπ : Matrix (Fin p) (Fin p) ℝ)
    (J : Θ → ι → Matrix (Fin p) (Fin p) ℝ) (hJ : ∀ θ i, (J θ i).PosSemidef)
    (n : ι → ℕ) (ρ : ι → ℝ) : ℝ≥0∞ :=
  ⨅ B, ⨅ _ : IsFeasibleAllocation hJ n ρ B, extendedInverseLoss 1 (allocationInformation π Jπ J B)

namespace FederatedProtocol
variable {n : ι → ℕ} {ρ : ι → ℝ} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    [MeasurableSpace.CountableOrCountablyGenerated (E p) (PublicSeed × (ℕ → ι × Message))]
    (P : FederatedProtocol PublicSeed PrivateSeed X Message n)
    (μ : (i : ι) → Fin (n i) → Kernel (E p) (X i)) [∀ i j, IsMarkovKernel (μ i j)]
    (s : ∀ θ i j, Score (μ i j θ) p)
    (hs : ∀ i j, Measurable (fun z : E p × X i => (s z.1 i j).toFun z.2))
    (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsTranscriptZCDP ρ)

local notation "laws" => (fun θ i j => μ i j θ)
local notation "raw" => (fun θ => clientFisher (laws θ) (s θ))
local notation "psd" => (fun θ => clientFisher_posSemidef (laws θ) (s θ))
local notation "G" => PublicSeed × (ℕ → ι × Message)
include hs hρ hP

omit hρ hP [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Raw operator integrability suffices for the entrywise norm used in
the matrix allocation problem. -/
theorem integrable_clientFisher (π : Measure (E p))
    (hi : ∀ i, Integrable (fun θ => ‖fisherInformation
      (independentScore (laws θ i) (s θ i))‖) π)
    (i : ι) : Integrable (fun θ => ‖raw θ i‖) π := by
  apply (hi i).mono' (clientFisher_stronglyMeasurable μ s hs i).norm.aestronglyMeasurable
  filter_upwards [] with θ
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  let I := fisherInformation (independentScore (laws θ i) (s θ i))
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg I)).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg I)).mpr
  intro b
  change ‖operatorMatrix p I a b‖ ≤ ‖I‖
  rw [operatorMatrix_apply]
  apply (norm_inner_le_norm (𝕜 := ℝ) (e a) (I (e b))).trans
  rw [e.norm_eq_one, one_mul]
  simpa only [e.norm_eq_one, mul_one] using I.le_opNorm (e b)

/-- Feasibility at every parameter follows directly from A.2, without
assuming that a particular version of the transcript score is measurable. -/
theorem clientAllocation_feasible :
    IsFeasibleAllocation psd n ρ (fun θ => P.clientAllocation (laws θ) (s θ)) := by
  intro i
  refine ⟨P.clientAllocation_stronglyMeasurable μ s hs i, ?_⟩
  intro θ
  let ν := fun l => Measure.pi (laws θ l)
  have h := singleClient_matrix_zcdp_information (laws θ i) (s θ i)
    (P.averagedSiteMechanism ν i).kernel (hρ i)
    (P.averagedSiteMechanism_zCDP ν hP i).toProductZCDP
  rw [Fintype.card_fin] at h
  obtain ⟨hb, hp, _, he⟩ := informationAllocation_spec (psd θ i) h.1 h.2.1
  exact ⟨hb, hp, he.trans_le h.2.2⟩

variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (K : Kernel (E p) (PublicSeed × (ℕ → ι × Message))) [IsMarkovKernel K]
    (t : ∀ θ, Score (K θ) p)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))

omit [IsMarkovKernel K] in
/-- The actual allocation reproduces the integrated Fisher matrix and
yields integrable transcript trace, independently of the choice of target. -/
theorem clientAllocation_realizes (π : Measure (E p)) (J₀ : Matrix (Fin p) (Fin p) ℝ)
    (hi : ∀ i, Integrable (fun θ => ‖fisherInformation
      (independentScore (laws θ i) (s θ i))‖) π)
    (ht : ∀ᵐ θ ∂π, P.IsIndependentTranscriptScore (laws θ) (s θ) (t θ)) :
    IsFeasibleAllocation psd n ρ (fun θ => P.clientAllocation (laws θ) (s θ)) ∧
    Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (t θ)))) π ∧
    allocationInformation π J₀ raw (fun θ => P.clientAllocation (laws θ) (s θ)) =
      J₀ + averageFisherMatrix K π t := by
  let C := fun θ => P.clientAllocation (laws θ) (s θ)
  have hb : IsFeasibleAllocation psd n ρ C := P.clientAllocation_feasible μ s hs hρ hP
  have he : ∀ᵐ θ ∂π, allocatedFisher raw C θ =
      operatorMatrix p (fisherInformation (t θ)) := by
    filter_upwards [ht] with θ hθ
    exact (P.matrix_allocation (laws θ) (s θ) hρ hP (t θ) hθ).1.symm
  have hj := integrable_clientFisher μ s hs π hi
  have ha := allocatedFisher_integrable psd n ρ C π hj
    (clientFisher_stronglyMeasurable μ s hs) hb
  have htr : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (t θ)))) π := by
    apply Integrable.congr (integrable_finsetSum Finset.univ (fun i _ => ha i i))
    filter_upwards [he] with θ hθ
    exact congrArg Matrix.trace hθ
  have heq : allocationInformation π J₀ raw C = J₀ + averageFisherMatrix K π t := by
    unfold allocationInformation
    congr 1
    ext i j
    apply integral_congr_ae
    filter_upwards [he] with θ hθ
    exact congrArg (fun M => M i j) hθ
  exact ⟨hb, htr, heq⟩

/-- `thm:matrix-fed-dp-vantrees` (III.4) for independent seeded protocols
under dominated density regularity. Only the raw operators need a supplied
integrable norm. Both the score identity and the actual law are used only
almost everywhere under the prior. -/
theorem matrixVanTrees {ν : Measure G} [SFinite ν]
    (hi : ∀ i, Integrable (fun θ => ‖fisherInformation
      (independentScore (laws θ i) (s θ i))‖) πq)
    (ht : ∀ᵐ θ ∂πq, P.IsIndependentTranscriptScore (laws θ) (s θ) (t θ))
    (hm : Measurable (fun z : E p × G => (t z.1).toFun z.2))
    (f : E p → G → ℝ≥0) (hf : Measurable (fun z : E p × G => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport q, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(t θ).toFun y, b⟫) θ b)
    (T : G → E p) (hT : Measurable T) :
    federatedMatrixValue πq Jπ raw psd n ρ ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂K θ ∂πq := by
  let C := fun θ => P.clientAllocation (laws θ) (s θ)
  obtain ⟨hb, htr, heq⟩ := P.clientAllocation_realizes μ s hs hρ hP K t πq Jπ hi ht
  unfold federatedMatrixValue
  refine iInf_le_of_le C (iInf_le_of_le hb ?_)
  rw [heq]
  exact vanTrees_extended_trace_inverse K q hc hI t hm.aestronglyMeasurable htr f hf hl hd T hT

/-- Primal inequality of `thm:functional-federated-vt` (B.2). The target
can be rectangular. The positive definite prior information is the one
required by that theorem. -/
theorem functionalVanTrees {ν : Measure G} [SFinite ν] {d : ℕ}
    (hi : ∀ i, Integrable (fun θ => ‖fisherInformation
      (independentScore (laws θ i) (s θ i))‖) πq)
    (ht : ∀ᵐ θ ∂πq, P.IsIndependentTranscriptScore (laws θ) (s θ) (t θ))
    (hm : Measurable (fun z : E p × G => (t z.1).toFun z.2))
    (f : E p → G → ℝ≥0) (hf : Measurable (fun z : E p × G => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport q, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(t θ).toFun y, b⟫) θ b)
    (hJπ : (Jπ).PosDef) (ψ : E p → E d) (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ)
    (hψm : Measurable ψ) (hD : Integrable (fderiv ℝ ψ) πq)
    (T : G → E d) (hT : Measurable T) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    (⨅ B, ⨅ _ : IsFeasibleAllocation psd n ρ B,
      ENNReal.ofReal (Matrix.trace (D * (allocationInformation πq Jπ raw B)⁻¹ * D.transpose))) ≤
        ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - ψ θ‖^2) ∂K θ ∂πq := by
  intro D
  let C := fun θ => P.clientAllocation (laws θ) (s θ)
  obtain ⟨hb, htr, heq⟩ := P.clientAllocation_realizes μ s hs hρ hP K t πq Jπ hi ht
  refine iInf_le_of_le C (iInf_le_of_le hb ?_)
  rw [heq]
  exact c1Prior_vanTrees_functional_trace K q hc hI t hm.aestronglyMeasurable htr
    f hf hl hd ψ hψ hD T hJπ hψm hT

end FederatedProtocol
end FormalDP
end
