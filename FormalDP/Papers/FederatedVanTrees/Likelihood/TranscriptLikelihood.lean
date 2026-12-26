import FormalDP.Papers.FederatedVanTrees.Records.RecordExperiment
import FormalDP.Papers.FederatedVanTrees.Records.RecordRisk

/-!
# Fisher information of an actual transcript density

The reference and density may be given independently of the raw model.
The score is the gradient of its logarithm. The hypothesis on this
gradient is precisely the joint equality of Assumption 1(vii). We also
derive it under additional sufficient conditions on the input.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace RecordSample

variable {p d : ℕ} {ι : Type*} {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] {Θ : Set (E p)} {ρ : ι → ℝ}
    (F : RecordSample Θ D)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ
open Filter Topology
variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (RecordData D) V) [IsMarkovKernel K]

/-- A representation of the induced laws, with no restriction on
the dominating measure and with the given support at every parameter. -/
structure Likelihood where
  ref : Measure V
  density : E p → V → ℝ≥0
  measurable : ∀ θ ∈ Θ, Measurable (density θ)
  law : ∀ θ ∈ Θ,
    ref.withDensity (fun y => (density θ y : ℝ≥0∞)) = (Measure.pi (F.law θ)).bind K

variable [∀ i j, StandardBorelSpace (D i j)]

/-- One canonical choice from the sampling model. -/
def likelihood (hΘ : MeasurableSet Θ) (hne : Θ.Nonempty) : F.Likelihood K where
  ref := (F.samplingDensity hΘ hne).ref.bind K
  density := F.outputDensity K hΘ hne
  measurable θ _ := Measurable.of_uncurry_left (f := F.outputDensity K hΘ hne)
    (x := θ) (F.measurable_density K hΘ hne)
  law _ := F.output_law K hΘ hne

namespace Likelihood
variable {F K} (L : F.Likelihood K) {θ : E p}

def score (θ : E p) (y : V) := gradient (fun t => Real.log (L.density t y : ℝ)) θ

def information (θ : E p) :=
  operatorMatrix p (scoreInformation ((Measure.pi (F.law θ)).bind K) (L.score θ))

def Differentiable (θ : E p) : Prop :=
  ∀ᵐ y ∂(Measure.pi (F.law θ)).bind K, DifferentiableAt ℝ (fun t => (L.density t y : ℝ)) θ

/-- The first equality in `eq:transcript-score-projection`. -/
def Projects (θ : E p) : Prop :=
  let R := Measure.pi (F.law θ) ⊗ₘ K
  L.score θ ∘ Prod.snd =ᵐ[R] R[F.fullGradient θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd
    ‹MeasurableSpace V›]

theorem projects_iff (hθ : θ ∈ Θ) : L.Projects θ ↔ F.HasProjection K θ (L.score θ) :=
  (F.hasProjection_iff K hθ _).symm

omit [∀ i j, StandardBorelSpace (D i j)] [IsMarkovKernel K] in
theorem local_law (hθ : θ ∈ interior Θ) :
    ∀ᶠ t in 𝓝 θ, Measurable (L.density t) ∧
      L.ref.withDensity (fun y => (L.density t y : ℝ≥0∞)) = (Measure.pi (F.law t)).bind K :=
  (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hθ)).mono fun t ht =>
    ⟨L.measurable t ht,L.law t ht⟩

variable (h : F.HasFiniteInformation)
include h

theorem projects_of_bounded (hΘ : MeasurableSet Θ) (hθ : θ ∈ interior Θ)
    (hd : L.Differentiable θ) (hb : F.LocallyBoundedInformation θ) : L.Projects θ :=
  (L.projects_iff (interior_subset hθ)).mpr
    (F.projection_of_local_bound h hΘ hθ K hb L.ref L.density (L.local_law hθ) hd)

theorem projects_of_tests (hΘ : MeasurableSet Θ) (hθ : θ ∈ interior Θ)
    (hd : L.Differentiable θ) (ht : F.RecordTestsAt θ) : L.Projects θ :=
  (L.projects_iff (interior_subset hθ)).mpr
    (F.projection_of_record_tests h hΘ hθ K ht L.ref L.density (L.local_law hθ) hd)

section
variable (hr : F.RegularAt θ) (hp : L.Projects θ)
include hr hp

theorem regular :
    MemLp (L.score θ) 2 ((Measure.pi (F.law θ)).bind K) ∧
      ∫ y, L.score θ y ∂(Measure.pi (F.law θ)).bind K = 0 :=
  F.projection_regular K h hr ((L.projects_iff hr.mem).mp hp)

/-- The second equality in `eq:transcript-score-projection` follows
from the first one, at any regular parameter. -/
theorem information_eq :
    let R := Measure.pi (F.law θ) ⊗ₘ K
    L.information θ = operatorMatrix p (scoreInformation R
      (R[F.fullGradient θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›])) :=
  F.projection_moment K h hr ((L.projects_iff hr.mem).mp hp)

/-- Two possibly unrelated representations of a regular output law
have the same actual score and Fisher matrix. -/
theorem unique (M : F.Likelihood K) (hm : M.Projects θ) :
    L.score θ =ᵐ[(Measure.pi (F.law θ)).bind K] M.score θ ∧ L.information θ = M.information θ :=
  ⟨F.projection_unique K h hr ((L.projects_iff hr.mem).mp hp) ((M.projects_iff hr.mem).mp hm),
    (L.information_eq h hr hp).trans (M.information_eq h hr hm).symm⟩

/-- A.4 for a given likelihood requires only the posterior
factorization at the parameter under consideration. -/
theorem score_decomposition
    (ha : letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hr.mem
          HasProductPosterior (F.law θ) K) :
    L.information θ = ∑ i, F.contribution K θ i := by
  classical
  exact F.score_decomposition K h hr ((L.projects_iff hr.mem).mp hp) ha

/-- III.3 using the ordinary Fisher information of the given density. -/
theorem matrix_contraction (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    L.information θ = ∑ i, F.contribution K θ i ∧
    ∀ i, let M := F.contribution K θ i
         M.PosSemidef ∧ (F.info θ i - M).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef h hr i).isHermitian * M) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  classical
  exact F.matrix_contraction K h hr ((L.projects_iff hr.mem).mp hp) hρ hK

/-- The equivalent range-restricted form of III.3. All the individual
terms are represented by the same allocations as in the total. -/
theorem matrix_allocation (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    ∃ B : ι → Mat, L.information θ =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, F.contribution K θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef h hr i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  classical
  exact F.matrix_allocation K h hr ((L.projects_iff hr.mem).mp hp) hρ hK

/-- A.5 for the Fisher matrix computed directly from the likelihood. -/
theorem heterogeneous_trace (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    Matrix.trace (L.information θ) ≤ heterogeneousTraceBudget n ρ (F.info θ) := by
  classical
  exact F.heterogeneous_trace K h hr ((L.projects_iff hr.mem).mp hp) hρ hK

end

variable (π : CompactPrior Θ) (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    (hu : ∀ᵐ θ ∂π.law, L.Projects θ)

omit h in
include hu in
theorem ae_projection :
    ∀ᵐ θ ∂π.law, F.HasProjection K θ (L.score θ) := by
  filter_upwards [π.ae_interior,hu] with θ hθ hp
  exact (L.projects_iff (interior_subset hθ)).mp hp

theorem ae_projects_of_tests
    (hd : ∀ᵐ θ ∂π.law, L.Differentiable θ)
    (ht : ∀ᵐ θ ∂π.law, F.RecordTestsAt θ ∨ F.LocallyBoundedInformation θ) :
    ∀ᵐ θ ∂π.law, L.Projects θ := by
  filter_upwards [π.ae_interior, hd, ht] with θ hθ hd' ht'
  exact ht'.elim (L.projects_of_tests h π.compact.measurableSet hθ hd')
    (L.projects_of_bounded h π.compact.measurableSet hθ hd')

include hi hu
variable [MeasurableSpace.CountablyGenerated V]

theorem integrable_information : Integrable L.information π.law :=
  F.transcript_integrable K h π hi (s := L.score) (L.ae_projection π hu)

/-- B.1 in the notation of the actual likelihood. No privacy
hypothesis is needed. The matrix of errors requires a finite trace. -/
theorem vanTrees (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f)
    (hrisk : (∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law) ≠ ∞) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let R := Matrix.of fun i j => ∫ θ, ∫ y,
      (f y - ψ θ) i * (f y - ψ θ) j ∂(Measure.pi (F.law θ)).bind K ∂π.law
    (R - D * (π.information + ∫ θ, L.information θ ∂π.law)⁻¹ * Dᵀ).PosSemidef :=
  F.transcript_matrix K h π hi (u := L.score) (L.ae_projection π hu) ψ hψ f hf hrisk

/-- Directional formulation of B.1 for arbitrary extended risks.
It applies even if some entries of the error matrix fail to exist. -/
theorem vanTrees_contrast (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) {r : ℕ} (R : E d →L[ℝ] E r) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let A := rectangularOperatorMatrix R
    ENNReal.ofReal (Matrix.trace
      (A * (D * (π.information + ∫ θ, L.information θ ∂π.law)⁻¹ * Dᵀ) * Aᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖R (f y - ψ θ)‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law :=
  F.transcript_contrast K h π hi (u := L.score) (L.ae_projection π hu) ψ hψ f hf R

/-- B.1 after taking the trace. Infinite Bayes risk is allowed. -/
theorem vanTrees_trace (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (Matrix.trace (D * (π.information + ∫ θ, L.information θ ∂π.law)⁻¹ * Dᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law :=
  F.transcript_trace K h π hi (u := L.score) (L.ae_projection π hu) ψ hψ f hf

/-- The actual Fisher information is attained by the same feasible
allocation for every choice of estimator and functional. -/
theorem allocation (hρ : ∀ i, 0 ≤ ρ i) (hK : IsRecordTranscript K ρ) :
    IsAllocationOn Θ F.info n ρ (F.allocation K h π) ∧
    F.total π (F.allocation K h π) =
      π.information + ∫ θ, L.information θ ∂π.law := by
  classical
  exact ⟨F.allocation_feasible K h π hi hρ hK,
    F.allocation_total K h π hi hρ hK (s := L.score) (L.ae_projection π hu)⟩

end Likelihood
/-- The conditional-density construction realizes both requirements
when differentiation under the reference posterior is justified. -/
theorem likelihood_regular (h : F.HasFiniteInformation) (hΘ : MeasurableSet Θ)
    (hne : Θ.Nonempty) {θ} (hθ : θ ∈ interior Θ) (hd : F.OutputInterchange K hΘ hne θ) :
    (F.likelihood K hΘ hne).Differentiable θ ∧ (F.likelihood K hΘ hne).Projects θ := by
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  let A := F.samplingDensity hΘ hne
  refine ⟨?_, ((F.likelihood K hΘ hne).projects_iff (interior_subset hθ)).mpr
    (F.likelihood_projection K hΘ hne hθ (F.gradient_integrable
      (F.regularAt_of_interior h hΘ hθ)) hd)⟩
  have hh : A.OutputInterchange K θ := hd
  filter_upwards [hh] with y hy
  change DifferentiableAt ℝ (fun t => (A.outputDensity K t y : ℝ)) θ
  simp only [SamplingDensity.outputDensity_coe]
  exact hy.differentiableAt

theorem likelihood_regular_of_dominated (h : F.HasFiniteInformation) (hΘ : MeasurableSet Θ)
    (hne : Θ.Nonempty) {θ} (hθ : θ ∈ interior Θ)
    (hd : (F.samplingDensity hΘ hne).DominatedAt θ) :
    (F.likelihood K hΘ hne).Differentiable θ ∧ (F.likelihood K hΘ hne).Projects θ :=
  F.likelihood_regular K h hΘ hne hθ (F.outputInterchange_of_dominated K hΘ hne hθ hd)

section Finite
variable [∀ i j, Finite (D i j)]

omit [Fintype ι] in
theorem finite_information : F.HasFiniteInformation := by
  intro i θ hθ j
  letI : IsProbabilityMeasure ((F i).law θ) := F.probability (interior_subset hθ) i
  exact Integrable.of_finite

variable (hΘ : MeasurableSet Θ) (hne : Θ.Nonempty)

/-- The output density is smooth on the entire parameter set, for
each output, including values outside the support of a fixed law. -/
theorem finite_likelihood_smooth (y : V) :
    ContDiffOn ℝ 1 (fun t => ((F.likelihood K hΘ hne).density t y : ℝ)) Θ := by
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  exact (F.samplingDensity hΘ hne).finite_output_smooth K y

/-- Finite record spaces imply (vii) at every interior point for
all channels. The record alphabets may differ within each client. -/
theorem finite_likelihood_regular {θ} (hθ : θ ∈ interior Θ) :
    (F.likelihood K hΘ hne).Differentiable θ ∧ (F.likelihood K hΘ hne).Projects θ := by
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (F.samplingDensity hΘ hne).ref
  exact F.likelihood_regular K F.finite_information hΘ hne hθ
    ((F.samplingDensity hΘ hne).outputInterchange_of_finite K hθ)

/-- A single actual likelihood for all parameter laws, with no
differentiation assumptions on the induced transcript distribution. -/
theorem finite_likelihood (π : CompactPrior Θ) :
    ∃ L : F.Likelihood K, Measurable (fun z : E p × V => L.density z.1 z.2) ∧
      (∀ y, ContDiffOn ℝ 1 (fun t => (L.density t y : ℝ)) Θ) ∧
      ∀ᵐ θ ∂π.law, L.Differentiable θ ∧ L.Projects θ := by
  have hm := π.compact.measurableSet
  have hn := π.nonempty.mono interior_subset
  exact ⟨F.likelihood K hm hn, F.measurable_density K hm hn, F.finite_likelihood_smooth K hm hn,
    π.ae_interior.mono (fun _ => F.finite_likelihood_regular K hm hn)⟩

end Finite

end RecordSample
end FormalDP
end
