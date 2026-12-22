import FormalDP.Statistics.DensityModels.FisherDifferentiation
import FormalDP.Statistics.Scores.TestLikelihood
import FormalDP.Statistics.Scores.TestProducts
import FormalDP.Papers.FederatedVanTrees.Records.RecordLikelihood

/-!
# Product experiments and likelihoods under local Fisher bounds

A local bound on each quadratic form of the total raw information
suffices to differentiate all bounded tests. Thus any differentiable
output likelihood has the score in Assumption 1(vii). The argument
is independent of the chosen reference for the output and requires
no common envelope for its density derivatives.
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
variable (h : F.HasFiniteInformation) (hΘ : MeasurableSet Θ) (hne : (interior Θ).Nonempty)

def single (i : ι) (j : Fin (n i)) : RegularExperiment (interior Θ) (D i j) :=
  (((F i).record (h i) j).compactModel hΘ).experiment hne

def siteExperiment (i : ι) : RegularExperiment (interior Θ) (∀ j, D i j) :=
  RegularExperiment.independent (F.single h hΘ hne i)

variable {θ : E p} (hθ : θ ∈ interior Θ)
include hθ

theorem siteExperiment_law (i : ι) : (F.siteExperiment h hΘ hne i).law θ = F.law θ i := by
  apply congrArg Measure.pi
  funext j
  let M := (F i).record (h i) j
  exact ((M.compactModel hΘ).experiment_law hne hθ).trans
    (M.compactModel_law hΘ (interior_subset hθ))

theorem siteExperiment_score (i : ι) :
    ((F.siteExperiment h hΘ hne i).score θ).toFun =ᵐ[F.law θ i] (F i).gradientSum θ := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i).recordLaw θ j) :=
    (F i).probability j θ (interior_subset hθ)
  have he (j : Fin (n i)) : ((F.single h hΘ hne i j).score θ).toFun =ᵐ[(F i).recordLaw θ j]
      (F i).recordGradient θ j := by
    let M := (F i).record (h i) j
    have hu := (M.compactModel hΘ).experiment_score hne hθ
    rw [M.compactModel_law hΘ (interior_subset hθ)] at hu
    exact hu.trans (M.compactModel_score hΘ hθ)
  have ha (j) := (Measure.quasiMeasurePreserving_eval ((F i).recordLaw θ) j).ae_eq (he j)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  change (∑ j, ((F.single h hΘ hne i j).score θ).toFun (x j)) =
    ∑ j, (F i).recordGradient θ j (x j)
  exact Finset.sum_congr rfl fun j _ => hx j

theorem siteExperiment_information (i : ι) :
    fisherInformation ((F.siteExperiment h hΘ hne i).score θ) = (F i).information θ := by
  rw [siteExperiment, RegularExperiment.independent_fisher, (F i).information_eq_sum (h i) hΘ hθ]
  refine Finset.sum_congr rfl fun j _ => ?_
  let M := (F i).record (h i) j
  exact ((M.compactModel hΘ).experiment_fisher hne hθ).trans (M.compactModel_fisher hΘ hθ)

variable [Fintype ι] {V : Type*} [MeasurableSpace V]
    (K : Kernel (RecordData D) V) [IsMarkovKernel K]

def experiment : RegularExperiment (interior Θ) (RecordData D) :=
  RegularExperiment.independent (F.siteExperiment h hΘ hne)

theorem experiment_law : (F.experiment h hΘ hne).law θ = Measure.pi (F.law θ) :=
  congrArg Measure.pi (funext (F.siteExperiment_law h hΘ hne hθ))

theorem experiment_score :
    ((F.experiment h hΘ hne).score θ).toFun =ᵐ[Measure.pi (F.law θ)] F.fullGradient θ := by
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability (interior_subset hθ)
  have ha (i : ι) := (Measure.quasiMeasurePreserving_eval (F.law θ) i).ae_eq
    (F.siteExperiment_score h hΘ hne hθ i)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem experiment_information :
    fisherInformation ((F.experiment h hΘ hne).score θ) = ∑ i, (F i).information θ := by
  rw [experiment, RegularExperiment.independent_fisher]
  exact Finset.sum_congr rfl fun i _ => F.siteExperiment_information h hΘ hne hθ i

def LocallyBoundedInformation (θ : E p) : Prop :=
  ∀ a : E p, ∃ B : ℝ, ∀ᶠ t in 𝓝 θ, ⟪a, (∑ i, (F i).information t) a⟫ ≤ B

theorem hasTestScore (hb : F.LocallyBoundedInformation θ) :
    HasTestScoreAt (F.experiment h hΘ hne).law θ ((F.experiment h hΘ hne).score θ) := by
  apply (F.experiment h hΘ hne).hasTestScoreAt (isOpen_interior.mem_nhds hθ)
  intro a
  obtain ⟨B,hB⟩ := hb a
  refine ⟨B, ?_⟩
  filter_upwards [hB, isOpen_interior.mem_nhds hθ] with t ht hu
  rw [F.experiment_information h hΘ hne hu]
  exact ht

omit hθ in
theorem locallyBoundedInformation_of_continuous
    (hc : ∀ i, ContinuousAt (fun t => (F i).information t) θ) :
    F.LocallyBoundedInformation θ := by
  intro a
  let J := fun t => ∑ i, (F i).information t
  have hh : ContinuousAt J θ := tendsto_finsetSum Finset.univ (fun i _ => (hc i).tendsto)
  have he : ContinuousAt (fun t => ⟪a, J t a⟫) θ :=
    continuousAt_const.inner (hh.clm_apply continuousAt_const)
  exact ⟨⟪a, J θ a⟫ + 1,
    (he.tendsto.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ ht => le_of_lt ht⟩

/-- Differentiation for bounded tests, stated separately on each
input law with its own original score. -/
def RecordTestsAt (θ : E p) : Prop :=
  ∀ i j (f : D i j → ℝ), Measurable f → ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) → ∀ a : E p,
    HasLineDerivAt ℝ (fun t => ∫ x, f x ∂(F i).recordLaw t j)
      (∫ x, f x * ⟪(F i).recordGradient θ j x, a⟫ ∂(F i).recordLaw θ j) θ a

omit [Fintype ι] in
theorem single_testScore (ht : F.RecordTestsAt θ) (i : ι) (j : Fin (n i)) :
    HasTestScoreAt (F.single h hΘ hne i j).law θ ((F.single h hΘ hne i j).score θ) := by
  let M := (F i).record (h i) j
  let R := F.single h hΘ hne i j
  have he (t : E p) (hu : t ∈ interior Θ) : R.law t = (F i).recordLaw t j :=
    ((M.compactModel hΘ).experiment_law hne hu).trans
      (M.compactModel_law hΘ (interior_subset hu))
  have hs : (R.score θ).toFun =ᵐ[(F i).recordLaw θ j] (F i).recordGradient θ j := by
    have hu := (M.compactModel hΘ).experiment_score hne hθ
    rw [M.compactModel_law hΘ (interior_subset hθ)] at hu
    exact hu.trans (M.compactModel_score hΘ hθ)
  intro f hf C hC a
  let v := (R.score θ).toFun
  have hi : (∫ x, f x * ⟪v x, a⟫ ∂R.law θ) =
      ∫ x, f x * ⟪(F i).recordGradient θ j x, a⟫ ∂(F i).recordLaw θ j := by
    rw [he θ hθ]
    exact integral_congr_ae (hs.mono fun x hx => congrArg (fun w => f x * ⟪w, a⟫) hx)
  change HasLineDerivAt ℝ (fun t => ∫ x, f x ∂R.law t) (∫ x, f x * ⟪v x, a⟫ ∂R.law θ) θ a
  rw [hi]
  apply (ht i j f hf C hC a).congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hθ] with t hu
  rw [he t hu]

theorem hasTestScore_of_records (ht : F.RecordTestsAt θ) :
    HasTestScoreAt (F.experiment h hΘ hne).law θ ((F.experiment h hΘ hne).score θ) :=
  HasTestScoreAt.independent (fun i => (F.siteExperiment h hΘ hne i).law)
    (fun i => (F.siteExperiment h hΘ hne i).score θ) fun i =>
    HasTestScoreAt.independent (fun j => (F.single h hΘ hne i j).law)
      (fun j => (F.single h hΘ hne i j).score θ) (F.single_testScore h hΘ hne hθ ht i)

variable [∀ i j, StandardBorelSpace (D i j)]

/-- A supplied density only needs to represent the output laws
locally. Its reference measure may be arbitrary. -/
theorem projection_of_tests
    (hs : HasTestScoreAt (F.experiment h hΘ hne).law θ ((F.experiment h hΘ hne).score θ))
    (ν : Measure V) (q : E p → V → ℝ≥0)
    (hl : ∀ᶠ t in 𝓝 θ, Measurable (q t) ∧
      ν.withDensity (fun y => (q t y : ℝ≥0∞)) = (Measure.pi (F.law t)).bind K)
    (hd : ∀ᵐ y ∂(Measure.pi (F.law θ)).bind K, DifferentiableAt ℝ (fun t => (q t y : ℝ)) θ) :
    F.HasProjection K θ (fun y => gradient (fun t => Real.log (q t y : ℝ)) θ) := by
  let R := F.experiment h hΘ hne
  have he : R.law θ = Measure.pi (F.law θ) := F.experiment_law h hΘ hne hθ
  have hl' : ∀ᶠ t in 𝓝 θ, Measurable (q t) ∧
      ν.withDensity (fun y => (q t y : ℝ≥0∞)) = (R.law t).bind K := by
    filter_upwards [hl, isOpen_interior.mem_nhds hθ] with t ht hu
    rw [show R.law t = _ from F.experiment_law h hΘ hne hu]
    exact ht
  have hd' : ∀ᵐ y ∂(R.law θ).bind K, DifferentiableAt ℝ (fun t => (q t y : ℝ)) θ := he.symm ▸ hd
  have hp := hs.kernel_log_projection K ν q hl' hd'
  generalize hu : ((F.experiment h hΘ hne).score θ).toFun = u at hp
  rw [F.experiment_law h hΘ hne hθ, ← hu] at hp
  letI := F.data_probability (interior_subset hθ)
  have hm : MeasurePreserving Prod.fst (Measure.pi (F.law θ) ⊗ₘ K) (Measure.pi (F.law θ)) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  exact (F.hasProjection_iff K (interior_subset hθ) _).mpr
    (hp.trans (condExp_congr_ae (hm.quasiMeasurePreserving.ae_eq (F.experiment_score h hΘ hne hθ))))

include h hΘ in
/-- Derive the score projection using a local raw information bound.
There is no uniform bound on the derivative of the output density. -/
theorem projection_of_local_bound (hb : F.LocallyBoundedInformation θ)
    (ν : Measure V) (q : E p → V → ℝ≥0)
    (hl : ∀ᶠ t in 𝓝 θ, Measurable (q t) ∧
      ν.withDensity (fun y => (q t y : ℝ≥0∞)) = (Measure.pi (F.law t)).bind K)
    (hd : ∀ᵐ y ∂(Measure.pi (F.law θ)).bind K, DifferentiableAt ℝ (fun t => (q t y : ℝ)) θ) :
    F.HasProjection K θ (fun y => gradient (fun t => Real.log (q t y : ℝ)) θ) :=
  F.projection_of_tests h hΘ ⟨θ,hθ⟩ hθ K
    (F.hasTestScore h hΘ ⟨θ,hθ⟩ hθ hb) ν q hl hd

include h hΘ in
theorem projection_of_record_tests (ht : F.RecordTestsAt θ)
    (ν : Measure V) (q : E p → V → ℝ≥0)
    (hl : ∀ᶠ t in 𝓝 θ, Measurable (q t) ∧
      ν.withDensity (fun y => (q t y : ℝ≥0∞)) = (Measure.pi (F.law t)).bind K)
    (hd : ∀ᵐ y ∂(Measure.pi (F.law θ)).bind K, DifferentiableAt ℝ (fun t => (q t y : ℝ)) θ) :
    F.HasProjection K θ (fun y => gradient (fun t => Real.log (q t y : ℝ)) θ) :=
  F.projection_of_tests h hΘ ⟨θ,hθ⟩ hθ K
    (F.hasTestScore_of_records h hΘ ⟨θ,hθ⟩ hθ ht) ν q hl hd

end RecordSample
end FormalDP
end
