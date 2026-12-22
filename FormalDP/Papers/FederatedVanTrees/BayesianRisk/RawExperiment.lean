import FormalDP.Statistics.VanTrees.ProjectedRisk
import FormalDP.Statistics.DensityModels.RegularExperiment
import FormalDP.Papers.FederatedVanTrees.Allocation.ScalarFunctional

/-!
# Federated van Trees from the unprivatized experiment

The score identity and joint measurability on the output space are derived
by disintegration. Differentiation is confined to the individual record laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP

/-- Independent observations, allowing a different law for every record. -/
abbrev FederatedSample {p : ℕ} {ι : Type*} (U : Set (E p)) (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] (n : ι → ℕ) :=
  (i : ι) → Fin (n i) → RegularExperiment U (X i)

namespace FederatedSample
open scoped AllocationData
variable {p d : ℕ} {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {U : Set (E p)}
    (F : FederatedSample U X n)

def law (θ : E p) (i : ι) : Measure (Dataset (X i) (n i)) :=
  Measure.pi (fun j => (F i j).law θ)

instance (θ : E p) (i : ι) : IsProbabilityMeasure (F.law θ i) := by
  unfold law
  infer_instance

def info (θ : E p) (i : ι) : Matrix (Fin p) (Fin p) ℝ :=
  operatorMatrix p (fisherInformation ((RegularExperiment.independent (F i)).score θ))

omit [Fintype ι] in
theorem info_eq_sum (θ : E p) (i : ι) :
    F.info θ i = ∑ j, operatorMatrix p (fisherInformation ((F i j).score θ)) := by
  rw [info, RegularExperiment.independent_fisher, map_sum]

omit [Fintype ι] in
theorem info_posSemidef (θ : E p) (i : ι) : (F.info θ i).PosSemidef :=
  (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)

omit [Fintype ι] in
/-- Uniform domination on a prior-full set suffices for Assumption 1(iii).
There is no bound required outside that set. -/
theorem integrable_info_of_ae_bound (π : Measure (E p)) [IsFiniteMeasure π]
    (i : ι) (C : Matrix (Fin p) (Fin p) ℝ)
    (h : ∀ᵐ θ ∂π, (C - F.info θ i).PosSemidef) :
    Integrable (fun θ => F.info θ i) π := by
  have hm : StronglyMeasurable (fun θ => F.info θ i) :=
    FederatedProtocol.clientFisher_stronglyMeasurable (fun i j => (F i j).law)
      (fun θ i j => (F i j).score θ) (fun i j => (F i j).measurable_score) i
  apply (integrable_const ‖C‖).mono' hm.aestronglyMeasurable
  filter_upwards [h] with θ hθ
  exact posSemidef_norm_le_of_difference (F.info_posSemidef θ i) hθ

local notation "μR" => (fun i j => RegularExperiment.law (F i j))
local notation "sR" => (fun θ i j => RegularExperiment.score (F i j) θ)

variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (hρ : ∀ i, 0 ≤ ρ i)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))
variable (hi : ∀ i, Integrable (fun θ => F.info θ i)
  (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))

omit [Fintype ι] [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))] in
include hi in
theorem integrable_operator (i : ι) : Integrable (fun θ =>
    ‖fisherInformation ((RegularExperiment.independent (F i)).score θ)‖) πq :=
  ((operatorMatrix p).integrable_comp_iff.mp (hi i)).norm

/-- Raw input to the allocation problem of B.2. -/
def problem : AllocationData (E p) ι p :=
  FederatedProtocol.allocationProblem μR sR q hc hI
    (fun i j => (F i j).measurable_score) hρ (F.integrable_operator q hi)

variable [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)]
    [MeasurableSpace.CountableOrCountablyGenerated (E p) (PublicSeed × (ℕ → ι × Message))]
    (P : FederatedProtocol PublicSeed PrivateSeed X Message n)
    (hP : P.IsTranscriptZCDP ρ)
local notation "G" => PublicSeed × (ℕ → ι × Message)

include hP

/-- B.2, obtained directly from the independent raw records and privacy
of the full transcript. No density or score of the transcript is an input. -/
theorem vanTrees (hs : tsupport q ⊆ U) (hp : (Jπ).PosDef) (ψ : E p → E d)
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ) (hm : Measurable ψ)
    (hD : Integrable (fderiv ℝ ψ) πq) (T : G → E d) (hT : Measurable T) :
    let D := F.problem q hc hI hρ hi
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - ψ θ‖^2) ∂P.outputLaw (F.law θ) ∂πq := by
  intro D L
  let R := (RegularExperiment.independent (fun i =>
    RegularExperiment.independent (F i))).withSeed P.seedLaw
  let K := R.law.map P.fullTranscript
  letI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ P.measurable_fullTranscript
  have he (θ) : (R.law θ).map P.fullTranscript = K θ :=
    (Kernel.map_apply _ P.measurable_fullTranscript θ).symm
  have hK (θ) : K θ = P.outputLaw (F.law θ) :=
    (he θ).symm.trans (P.outputLaw_eq_map (F.law θ)).symm
  obtain ⟨t, ht, hcond⟩ := exists_measurable_observedScore R.law R.score R.measurable_score
    P.measurable_fullTranscript K he
  obtain ⟨hb, ht', hA⟩ := P.clientAllocation_realizes μR sR
    (fun i j => (F i j).measurable_score) hρ hP K t πq Jπ (F.integrable_operator q hi)
    (Filter.Eventually.of_forall fun θ => ⟨hK θ, hcond θ⟩)
  have htr : Integrable (fun θ => Matrix.trace
      (operatorMatrix p (fisherInformation (R.score θ)))) πq := by
    simp only [R, RegularExperiment.withSeed_fisher, RegularExperiment.independent_fisher,
      map_sum, Matrix.trace_sum]
    apply integrable_finsetSum
    intro i _
    have ht₀ := (Matrix.traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap.integrable_comp (hi i)
    change Integrable (fun θ => Matrix.trace (F.info θ i)) πq at ht₀
    simpa only [info_eq_sum, Matrix.trace_sum] using ht₀
  simp_rw [← hK]
  refine le_trans (iInf₂_le _ hb) ?_
  unfold AllocationData.loss AllocationData.total
  erw [hA]
  exact c1Prior_vanTrees_observation_trace R.law q hc hI R.score
    R.measurable_score.aestronglyMeasurable htr R.density R.measurable_density R.withDensity
    (fun b => Filter.Eventually.of_forall fun y θ hθ => R.deriv θ (hs hθ) y b)
    ψ hψ hD P.measurable_fullTranscript K he t ht hcond ht' T hT hp hm

/-- Linear targets and worst-case risk over any parameter set containing
the support. The parameter set need not carry a measurable structure. -/
theorem linear_worst_case (hs : tsupport (fun θ => (q θ : ℝ)) ⊆ U)
    (hp : (Jπ).PosDef) (L : E p →L[ℝ] E d) (T : G → E d) (hT : Measurable T) :
    let D := F.problem q hc hI hρ hi
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss (rectangularOperatorMatrix L) B)) ≤
      ⨆ θ ∈ U, ∫⁻ y, ENNReal.ofReal (‖T y - L θ‖^2) ∂P.outputLaw (F.law θ) := by
  intro D
  have hs' : tsupport q ⊆ U := by
    refine Set.Subset.trans (closure_mono ?_) hs
    intro θ hθ
    simpa using hθ
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have hh := F.vanTrees q hc hI hρ hi P hP hs' hp L (fun θ _ => L.differentiableAt)
    L.continuous.measurable (by rw [he]; exact integrable_const _) T hT
  simp only [he, integral_const, probReal_univ, one_smul] at hh
  refine hh.trans ?_
  let r (θ : E p) := ∫⁻ y, ENNReal.ofReal (‖T y - L θ‖^2) ∂P.outputLaw (F.law θ)
  have hq : Measurable q := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  calc
    _ ≤ ∫⁻ _θ, (⨆ θ ∈ U, r θ) ∂πq := by
      apply lintegral_mono_ae
      filter_upwards [prior_ae_mem_of_tsupport_subset q hq hs] with θ hθ
      exact le_iSup₂_of_le θ hθ le_rfl
    _ = _ := by simp [r]

end FederatedSample
end FormalDP
end
