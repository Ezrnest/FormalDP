import FormalDP.PrivateStatistics.FederatedScores
import FormalDP.Papers.FederatedVanTrees.Information.SingleClient
import FormalDP.Papers.FederatedVanTrees.Information.Trace

/-!
# Homogeneous federated estimation

All clients draw from the same observation law. Sample sizes and budgets
can differ, and privacy is imposed once on the entire interactive transcript.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace FormalDP

variable {ι : Type*} [Fintype ι] {p : ℕ} {n : ι → ℕ} {ρ : ι → ℝ}

/-- Integrability of the trace envelope from the individual client Fisher
fields in Assumption 1(iii), including the case of empty local samples. -/
theorem integrable_federatedTraceBudget (π : Measure (E p)) (n : ι → ℕ) (ρ : ι → ℝ)
    (I : E p → E p →L[ℝ] E p) (hJ : ∀ i, Integrable (fun θ => (n i : ℝ) • I θ) π) :
    Integrable (fun θ => federatedTraceBudget n ρ (I θ)) π := by
  let tr : (E p →L[ℝ] E p) →L[ℝ] ℝ :=
    { toFun := fun A => Matrix.trace (operatorMatrix p A)
      map_add' := by simp
      map_smul' := by simp
      cont := continuous_trace_operatorMatrix }
  apply integrable_finsetSum
  intro i _
  have h := ((hJ i).norm.const_mul ((Real.exp (2 * ρ i) - 1) * (n i : ℝ))).inf
    (tr.integrable_comp (hJ i))
  change Integrable (fun θ => min
    ((Real.exp (2 * ρ i) - 1) * (n i : ℝ) * ‖(n i : ℝ) • I θ‖)
    (Matrix.trace (operatorMatrix p ((n i : ℝ) • I θ)))) π at h
  simpa only [norm_smul, Real.norm_natCast, map_smul, Matrix.trace_smul, smul_eq_mul,
    pow_two, mul_assoc] using h

namespace FederatedProtocol
variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {PublicSeed Message X : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  [MeasurableSpace X] {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
  (P : FederatedProtocol PublicSeed PrivateSeed (fun _ : ι => X) Message n)

local notation "G" => PublicSeed × (ℕ → ι × Message)
local notation "Sample" => ExperimentSpace PublicSeed PrivateSeed (fun _ : ι => X) n

/-- The output law and the projection identity of Assumption 1(vii) at a
fixed parameter. The right side projects the sum over all individual records. -/
def IsIIDTranscriptScore {μ : Measure X} [IsProbabilityMeasure μ] (s : Score μ p)
    {Q : Measure G} (t : Score Q p) : Prop :=
  let ν := fun i => iidLaw μ (n i)
  let R := (Measure.pi ν).prod P.seedLaw
  let F := MeasurableSpace.comap P.fullTranscript inferInstance
  Q = P.outputLaw ν ∧
    t.toFun ∘ P.fullTranscript =ᵐ[R]
      R[(fun z : Sample => ∑ i, ∑ j : Fin (n i), s.toFun (z.1 i j)) | F]

variable [DecidableEq ι] (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsTranscriptZCDP ρ)
include hρ hP

/-- The individual contributions of the actual public transcript in
`lem:transcript-information-contraction` at a fixed parameter. -/
theorem iid_client_traces {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) {Q : Measure G} (t : Score Q p) (ht : P.IsIIDTranscriptScore s t) :
    ∃ a : ι → ℝ, Matrix.trace (operatorMatrix p (fisherInformation t)) = ∑ i, a i ∧
      ∀ i, a i ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖fisherInformation s‖ ∧
        a i ≤ (n i : ℝ) * Matrix.trace (operatorMatrix p (fisherInformation s)) := by
  let ν := fun i => iidLaw μ (n i)
  let U := fun i => kernelScore (iidScore s (n i)) (P.averagedSiteMechanism ν i).kernel
  refine ⟨fun i => Matrix.trace (operatorMatrix p (fisherInformation (U i))), ?_, ?_⟩
  · rw [P.fisher_eq_sum_site_information ν t (fun i => iidScore s (n i)) ht.1 ht.2,
      map_sum, Matrix.trace_sum]
  · intro i
    exact le_min_iff.mp (singleClient_zcdp_information_min
      (P.averagedSiteMechanism ν i) s (hρ i) (P.averagedSiteMechanism_zCDP ν hP i))

/-- `prop:trace-transcript-information-contraction` (III.1) and
`lem:transcript-information-contraction` (A.5). No prior or integration
in the parameter is needed for this pointwise inequality. -/
theorem trace_contraction {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) {Q : Measure G} (t : Score Q p) (ht : P.IsIIDTranscriptScore s t) :
    Matrix.trace (operatorMatrix p (fisherInformation t)) ≤
      federatedTraceBudget n ρ (fisherInformation s) := by
  obtain ⟨a, ha, hb⟩ := P.iid_client_traces hρ hP s t ht
  rw [ha]
  exact Finset.sum_le_sum fun i _ => le_min (hb i).1 (hb i).2

variable {M : E p → Measure X} [∀ θ, IsProbabilityMeasure (M θ)]
  (s : ∀ θ, Score (M θ) p)
  (K : ProbabilityTheory.Kernel (E p) (PublicSeed × (ℕ → ι × Message))) [IsMarkovKernel K]
  (t : ∀ θ, Score (K θ) p) (q : E p → ℝ≥0)
  [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
  (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
  (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))

/-- `thm:general-fed-dp-vantrees` (III.2) for independent seeded interactive
protocols. The dominated transcript score satisfies the projection identity of
Assumption 1(vii). The only information integrability data are the raw client
fields. The estimator can have infinite squared risk. -/
theorem vanTrees {ν : Measure G} [SFinite ν]
    (hJ : ∀ i, Integrable (fun θ => (n i : ℝ) • fisherInformation (s θ)) πq)
    (ht : ∀ᵐ θ ∂πq, P.IsIIDTranscriptScore (s θ) (t θ))
    (hm : Measurable (fun z : E p × G => (t z.1).toFun z.2))
    (f : E p → G → ℝ≥0) (hf : Measurable (fun z : E p × G => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport q, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(t θ).toFun y, b⟫) θ b)
    (T : G → E p) (hT : Measurable T) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (fisherInformation (s θ)) ∂πq) +
        Matrix.trace (operatorMatrix p (fisherInformation (c1PriorScore q hc hI))))) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂K θ ∂πq := by
  have hb : ∀ᵐ θ ∂πq, Matrix.trace (operatorMatrix p (fisherInformation (t θ))) ≤
      federatedTraceBudget n ρ (fisherInformation (s θ)) := by
    filter_upwards [ht] with θ hθ
    exact P.trace_contraction hρ hP (s θ) (t θ) hθ
  have hi := integrable_federatedTraceBudget πq n ρ (fun θ => fisherInformation (s θ)) hJ
  refine vanTrees_trace_of_density_envelope K q hc hI t f hf hl hd hm.aestronglyMeasurable
    ?_ _ hi hb T hT
  apply hi.mono' (continuous_trace_operatorMatrix.comp_stronglyMeasurable
    (fisherInformation_stronglyMeasurable K t hm)).aestronglyMeasurable
  filter_upwards [hb] with θ hθ
  rwa [Real.norm_eq_abs, abs_of_nonneg
    ((operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite (t θ))).trace_nonneg]

end FederatedProtocol
end FormalDP
end
