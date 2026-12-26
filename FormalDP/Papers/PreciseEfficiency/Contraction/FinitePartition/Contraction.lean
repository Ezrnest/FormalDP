import FormalDP.Analysis.Asymptotics
import FormalDP.Papers.PreciseEfficiency.Contraction.FinitePartition.Approximation
import FormalDP.Probability.MatrixMoments
import FormalDP.Statistics.DQM.Experiments.ProductKernel
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Region

/-!
# Papers / PreciseEfficiency / Contraction / FinitePartition / Contraction

Finite-alphabet Gaussian comparisons bound Fisher information after a finite partition.
-/

section

/-! Finite-alphabet Gaussian contraction realized by an original-space statistic,
with the Fisher information of any actual frozen DQM output model. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP.DQMDensityModel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {p d : ℕ} {U : Set (E p)}

/-- A fixed positive partition gives a uniform Gaussian information bound expressed
entirely in the original score and a pulled-back diameter-one statistic. The output
model may use any dominating measure, provided it realizes the whole frozen family. -/
theorem exists_partitionGaussian_contraction (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ : U)
    (hp : ∀ a, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {a}) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall θ₀.val δ ⊆ U ∧
      ∀ ρ : ℕ → ℝ, Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
      ∀ lam : ℝ, Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ F : Mechanism (Option (Fin d)) Y n, IsZCDP F (ρ n) →
        ∀ ν : Measure Y, ∀ A : DQMDensityModel ν U,
          (∀ η : U, ν.withDensity (fun y => A.density η.val y) =
            F.kernel ∘ₘ iidLaw ((μ.withDensity (fun x => M.density η.val x)).map f) n) →
        ∀ θ : U, dist θ.val θ₀.val ≤ δ → ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d),
          let Ψ := Φ.comap f hf
          let G := statisticScoreMatrix (M.score θ) Ψ
          (G.transpose * (statisticCovarianceMatrix Ψ
              (μ.withDensity (fun x => M.density θ.val x)) +
            (2 * ((n : ℝ) * ρ n))⁻¹ • 1)⁻¹ * G + ε • 1 -
            (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation (A.score θ))).PosSemidef := by
  obtain ⟨V, hV, hVU, hq, δ, hδ, hball, hb⟩ :=
    (M.toC1DensityScoreModel hC1).exists_partitionChart_gaussian_contraction
      (Y := Y) f hf θ₀ hp
  refine ⟨δ, hδ, hball.trans hVU, ?_⟩
  intro ρ hρ lam hlam ε hε
  obtain ⟨N, hN⟩ := hb ρ hρ lam hlam ε hε
  refine ⟨N, ?_⟩
  intro n hn F hF ν A hA θ hdist
  have hθV : θ.val ∈ V := hball hdist
  obtain ⟨Φ, hΦ⟩ := hN n hn F hF ⟨θ.val, hθV⟩ hdist
  refine ⟨Φ, ?_⟩
  dsimp only at hΦ ⊢
  rw [M.partitionStatistic_scoreMatrix hC1 f hf hV hVU hq Φ ⟨θ.val, hθV⟩,
    M.partitionStatistic_covariance hC1 f hf hVU hq Φ ⟨θ.val, hθV⟩]
  rwa [(M.toC1DensityScoreModel hC1).partitionChartOutput_fisher f hf hV hVU hq
    F A hA ⟨θ.val, hθV⟩] at hΦ

end FormalDP.DQMDensityModel
end

end

section

/-! Centered Gram contraction for actual frozen output families. A single feasible
Gram is retained through the finite-alphabet bound and uniform center replacement. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP.C1DensityScoreModel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {p d : ℕ} {U : Set (E p)}

/-- On every shrinking window the actual frozen Fisher is controlled by the fixed
center information of one feasible Gram, with mechanism-uniform vanishing error. -/
theorem partition_centerGram_contraction (M : C1DensityScoreModel μ U)
    (f : X → Option (Fin d)) (hf : Measurable f) (θ₀ : U)
    (hp : ∀ a, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {a}) ≠ 0)
    (r ρ : ℕ → ℝ) (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hρ : Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)))
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hnρ : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ F : Mechanism (Option (Fin d)) Y n, IsZCDP F (ρ n) →
      ∀ ν : Measure Y, ∀ A : DQMDensityModel ν U,
        (∀ η : U, ν.withDensity (fun y => A.density η.val y) =
          F.kernel ∘ₘ iidLaw ((μ.withDensity (fun x => M.density η.val x)).map f) n) →
      ∀ θ : U, dist θ.val θ₀.val ≤ r n → ∃ J ∈ categoricalGramRegion d,
        (categoricalSubmodelInformation (M.partitionCoordinates f hf θ₀.val) lam J
            (rectangularOperatorMatrix (fderiv ℝ (M.partitionCoordinates f hf) θ₀.val)) +
          ε • 1 - (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation (A.score θ))).PosSemidef := by
  obtain ⟨V, hV, hVU, hq, δ, hδ, hball, K, hK, B, hb⟩ := M.exists_partitionChart f hf θ₀ hp
  have hθ₀V : θ₀.val ∈ V := hball (by simpa using hδ.le)
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := categoricalSubmodel_transition_contraction (Y := Y)
    hV (M.partitionCoordinates f hf) hq
    (fun θ : V => fderiv ℝ (M.partitionCoordinates f hf) θ.val)
    (fun θ => (M.partitionCoordinates_hasFDerivAt f hf ⟨θ.val, hVU θ.property⟩).differentiableAt.hasFDerivAt)
    {θ : V | dist θ.val θ₀.val ≤ δ} K hK (fun θ hθ => (hb θ hθ).1)
    B (fun θ hθ => (hb θ hθ).2) ρ hρ hnρ (ε / 2) hhalf
  have hc := M.partitionInformation_uniform_shrinking f hf hVU hq ⟨θ₀.val, hθ₀V⟩
    r (fun n : ℕ => (n : ℝ) * ρ n) hr hlam hnρ hhalf
  filter_upwards [hc, hr.eventually (gt_mem_nhds hδ), Filter.eventually_ge_atTop N]
    with n hcn hrn hNn
  intro F hF ν A hA θ hθ
  have hθV : θ.val ∈ V := hball (hθ.trans hrn.le)
  obtain ⟨J, hJ, hbound⟩ := hN n hNn F hF ⟨θ.val, hθV⟩ (hθ.trans hrn.le)
  have herr := hcn ⟨θ.val, hθV⟩ hθ J hJ
  let I := fun (η : V) (t : ℝ) => categoricalSubmodelInformation
    (M.partitionCoordinates f hf η.val) t J
    (rectangularOperatorMatrix (fderiv ℝ (M.partitionCoordinates f hf) η.val))
  have hs (η : V) (t : ℝ) : (I η t).IsHermitian :=
    categoricalSubmodelInformation_isHermitian _ (hq η.property).1 (hq η.property).2 t hJ.1.isHermitian _
  have he : ‖(operatorMatrix p).symm
      (I ⟨θ₀.val, hθ₀V⟩ lam - I ⟨θ.val, hθV⟩ ((n : ℝ) * ρ n))‖ ≤ ε / 2 := by
    rw [map_sub, norm_sub_rev, ← map_sub]
    exact herr.le
  have hpert := matrix_perturbation_add_identity
    ((hs ⟨θ₀.val, hθ₀V⟩ lam).sub (hs ⟨θ.val, hθV⟩ ((n : ℝ) * ρ n))) he
  have hsum := hbound.add hpert
  have hI := M.partitionChartOutput_fisher f hf hV hVU hq F A hA ⟨θ.val, hθV⟩
  change fisherInformation ((F.categoricalCountOutput.submodel _ _ _ _ hV).score _) = _ at hI
  rw [hI] at hsum
  refine ⟨J, hJ, ?_⟩
  convert hsum using 1
  dsimp only [I]
  module

end FormalDP.C1DensityScoreModel
end

end

section

/-! Transfer finite-alphabet Gaussian contraction to the original private experiment.
The partition is fixed before the window, budget sequence, sample size and mechanism.
The centered Gram form includes uniform center replacement; prior averaging remains separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP.DQMDensityModel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [SigmaFinite μ] {p : ℕ} {U : Set (E p)}

/-- The original private output admits an original-space Gaussian information bound
with explicit partition error and arbitrarily small uniform finite-alphabet error.
Every actual DQM realization of the output family has the same bound. -/
theorem exists_fixed_partition_originalGaussian_bound (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∃ f : X → Option (Fin d), ∃ hf : Measurable f,
      (∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {c}) ≠ 0) ∧
      ∀ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) →
      ∀ ρ : ℕ → ℝ, Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
      ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam) →
      ∀ η : ℝ, 0 < η →
        ∀ᶠ n in Filter.atTop, ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
          ∀ ν : Measure Y, ∀ A : DQMDensityModel ν U,
            (∀ t : U, ν.withDensity (fun y => A.density t.val y) =
              N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density t.val x)) n) →
          ∀ θ : U, dist θ.val θ₀.val ≤ r n → ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d),
            let Ψ := Φ.comap f hf
            let G := statisticScoreMatrix (M.score θ) Ψ
            (G.transpose * (statisticCovarianceMatrix Ψ
                (μ.withDensity (fun x => M.density θ.val x)) +
              (2 * ((n : ℝ) * ρ n))⁻¹ • 1)⁻¹ * G +
              (η + (4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε) • 1 -
              (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation (A.score θ))).PosSemidef := by
  obtain ⟨d, f, hf, hp, he⟩ := M.exists_fixed_partition_uniform_frozenDQM_error
    (Y := Y) hC1 θ₀ hε
  obtain ⟨δ, hδ, _, hg⟩ := M.exists_partitionGaussian_contraction (Y := Y) hC1 f hf θ₀ hp
  refine ⟨d, f, hf, hp, ?_⟩
  intro r hr ρ hρ lam hlam hnρ η hη
  obtain ⟨n₀, hn₀⟩ := hg ρ hρ lam hnρ η hη
  filter_upwards [he r hr ρ hρ lam hlam hnρ, hr.eventually (gt_mem_nhds hδ),
    Filter.eventually_ge_atTop n₀] with n hn hrn hnn
  intro N hN ν A hA θ hθ
  obtain ⟨F, ν₀, νF, A₀, AF, hF, _, hA₀, hAF, _, herr⟩ := hn θ hθ N hN
  have hI : fisherInformation (A₀.score θ) = fisherInformation (A.score θ) := by
    apply A₀.fisher_eq_of_law A θ θ.property
    intro t ht
    rw [hA₀ ⟨t, ht.1⟩, hA ⟨t, ht.2⟩]
  rw [hI] at herr
  obtain ⟨Φ, hΦ⟩ := hn₀ n hnn F hF νF AF hAF θ (hθ.trans hrn.le)
  refine ⟨Φ, ?_⟩
  dsimp only at hΦ ⊢
  have hpert := operator_error_posSemidef (fisherInformation (A.score θ))
    (fisherInformation (AF.score θ)) (fisherInformation_selfAdjoint _)
    (fisherInformation_selfAdjoint _) herr
  have hsum := hΦ.add hpert
  convert hsum using 1
  simp only [add_smul]
  abel

/-- The fixed-center Gram bound for the original private output. All model dependence
in the dominating matrix is frozen at θ₀ and λ, while J remains in the same compact
convex region. The partition is chosen before all asymptotic sequences. -/
theorem exists_fixed_partition_centerGram_bound (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∃ f : X → Option (Fin d), ∃ hf : Measurable f,
      (∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {c}) ≠ 0) ∧
      ∀ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) →
      ∀ ρ : ℕ → ℝ, Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
      ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam) →
      ∀ η : ℝ, 0 < η →
        ∀ᶠ n in Filter.atTop, ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
          ∀ ν : Measure Y, ∀ A : DQMDensityModel ν U,
            (∀ t : U, ν.withDensity (fun y => A.density t.val y) =
              N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density t.val x)) n) →
          ∀ θ : U, dist θ.val θ₀.val ≤ r n → ∃ J ∈ categoricalGramRegion d,
            (categoricalSubmodelInformation
                ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ₀.val) lam J
                (rectangularOperatorMatrix (fderiv ℝ
                  ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) θ₀.val)) +
              (η + (4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε) • 1 -
              (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation (A.score θ))).PosSemidef := by
  obtain ⟨d, f, hf, hp, he⟩ := M.exists_fixed_partition_uniform_frozenDQM_error
    (Y := Y) hC1 θ₀ hε
  refine ⟨d, f, hf, hp, ?_⟩
  intro r hr ρ hρ lam hlam hnρ η hη
  have hc := (M.toC1DensityScoreModel hC1).partition_centerGram_contraction
    (Y := Y) f hf θ₀ hp r ρ hr hρ hlam hnρ hη
  filter_upwards [he r hr ρ hρ lam hlam hnρ, hc] with n hn hcn
  intro N hN ν A hA θ hθ
  obtain ⟨F, ν₀, νF, A₀, AF, hF, _, hA₀, hAF, _, herr⟩ := hn θ hθ N hN
  have hI : fisherInformation (A₀.score θ) = fisherInformation (A.score θ) := by
    apply A₀.fisher_eq_of_law A θ θ.property
    intro t ht
    rw [hA₀ ⟨t, ht.1⟩, hA ⟨t, ht.2⟩]
  rw [hI] at herr
  obtain ⟨J, hJ, hbound⟩ := hcn F hF νF AF hAF θ hθ
  have hpert := operator_error_posSemidef (fisherInformation (A.score θ))
    (fisherInformation (AF.score θ)) (fisherInformation_selfAdjoint _)
    (fisherInformation_selfAdjoint _) herr
  refine ⟨J, hJ, ?_⟩
  have hsum := hbound.add hpert
  convert hsum using 1
  simp only [add_smul]
  abel

end FormalDP.DQMDensityModel
end

end

section

/-! One fixed-center Gram dominates the actual prior-averaged information.
The proof uses a closed convex information envelope rather than a measurable selection. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {d p : ℕ}

local instance : ContinuousENorm (Matrix (Fin p) (Fin p) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- Pointwise fixed-center categorical bounds average to one feasible Gram, with
exactly the same deterministic error, for any integrable information field. -/
theorem categoricalInformation_average {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π] (q : CategoricalParameter d)
    {lam : ℝ} (hlam : 0 ≤ lam) (D : Matrix (Fin d) (Fin p) ℝ)
    (I : Ω → Matrix (Fin p) (Fin p) ℝ) (hI : Integrable I π) (e : ℝ)
    (hb : ∀ᵐ θ ∂π, ∃ J ∈ categoricalGramRegion d,
      (categoricalSubmodelInformation q.val lam J D + e • 1 - I θ).PosSemidef) :
    ∃ J ∈ categoricalGramRegion d,
      (categoricalSubmodelInformation q.val lam J D + e • 1 - ∫ θ, I θ ∂π).PosSemidef := by
  let F := fun J => categoricalSubmodelInformation q.val lam J D
  have hc : ContinuousOn F (categoricalGramRegion d) :=
    categoricalSubmodelInformation_continuousOn_gram q hlam D
  have hconc : ∀ J ∈ categoricalGramRegion d, ∀ L ∈ categoricalGramRegion d,
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (F (a • J + b • L) - (a • F J + b • F L)).PosSemidef := by
    intro J hJ L hL a b ha hb hab
    exact categoricalSubmodelInformation_concave q.val q.property.1 q.property.2
      hlam hJ.1 hL.1 ha hb hab D
  obtain ⟨J, hJ, hbound⟩ := integral_dominated_by_concave_information π
    (categoricalGramRegion d) (categoricalGramRegion_isCompact d) (categoricalGramRegion_convex d)
    F hc hconc (fun θ => I θ - e • 1) (hI.sub (integrable_const _)) (by
      filter_upwards [hb] with θ hθ
      obtain ⟨J, hJ, h⟩ := hθ
      refine ⟨J, hJ, ?_⟩
      convert h using 1
      dsimp only [F]
      abel)
  refine ⟨J, hJ, ?_⟩
  rw [integral_sub hI (integrable_const _), integral_const] at hbound
  simpa only [probReal_univ, one_smul, sub_sub_eq_add_sub, F, add_comm, add_left_comm,
    add_assoc] using hbound

namespace DQMDensityModel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [SigmaFinite μ] {U : Set (E p)}

/-- The actual original Fisher, averaged under any probability prior carried by
the shrinking window, is dominated by one fixed-center Gram. Intrinsic DQM measurability and compact domination supply the required
integrability; no measurable Gram selection is assumed. -/
theorem exists_fixed_partition_averagedGram_bound (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∃ f : X → Option (Fin d), ∃ hf : Measurable f,
      (∀ c, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {c}) ≠ 0) ∧
      ∀ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) →
      ∀ ρ : ℕ → ℝ, Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
      ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam) →
      ∀ η : ℝ, 0 < η →
        ∀ᶠ n in Filter.atTop, ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
          ∀ ν : Measure Y, ∀ A : DQMDensityModel ν U,
            (∀ t : U, ν.withDensity (fun y => A.density t.val y) =
              N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density t.val x)) n) →
          ∀ π : Measure U, IsProbabilityMeasure π →
            (∀ᵐ θ ∂π, dist θ.val θ₀.val ≤ r n) →
            Integrable (fun θ => operatorMatrix p (fisherInformation (A.score θ))) π ∧
            ∃ J ∈ categoricalGramRegion d,
              (categoricalSubmodelInformation
                  ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ₀.val) lam J
                  (rectangularOperatorMatrix (fderiv ℝ
                    ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) θ₀.val)) +
                (η + (4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε) • 1 -
                (n : ℝ)⁻¹ • ∫ θ, operatorMatrix p (fisherInformation (A.score θ)) ∂π).PosSemidef := by
  obtain ⟨d, f, hf, hp, hb⟩ := M.exists_fixed_partition_centerGram_bound (Y := Y) hC1 θ₀ hε
  refine ⟨d, f, hf, hp, ?_⟩
  intro r hr ρ hρ lam hlam hnρ η hη
  filter_upwards [hb r hr ρ hρ lam hlam hnρ η hη,
    Filter.eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro N hN ν A hA π hπ hwindow
  letI : IsProbabilityMeasure π := hπ
  let q : CategoricalParameter d :=
    ⟨(M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ₀.val,
      (M.toC1DensityScoreModel hC1).partitionCoordinates_mem f hf θ₀ hp⟩
  let D := rectangularOperatorMatrix (fderiv ℝ
    ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) θ₀.val)
  let e := η + (4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)) * ε
  let I := fun θ : U => (n : ℝ)⁻¹ • operatorMatrix p (fisherInformation (A.score θ))
  have hbound : ∀ᵐ θ ∂π, ∃ J ∈ categoricalGramRegion d,
      (categoricalSubmodelInformation q.val lam J D + e • 1 - I θ).PosSemidef := by
    filter_upwards [hwindow] with θ hθ
    exact hn N hN ν A hA θ hθ
  have hIm : AEStronglyMeasurable I π :=
    (((operatorMatrix p).continuous.comp_stronglyMeasurable A.fisherInformation_stronglyMeasurable).const_smul
      ((n : ℝ)⁻¹)).aestronglyMeasurable
  have hIp : ∀ᵐ θ ∂π, (I θ).PosSemidef := Filter.Eventually.of_forall fun θ =>
    ((operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)).smul (by positivity)
  have hI : Integrable I π := integrable_of_compact_information_domination π
    (categoricalGramRegion d) (categoricalGramRegion_isCompact d)
    (fun J => categoricalSubmodelInformation q.val lam J D + e • 1)
    ((categoricalSubmodelInformation_continuousOn_gram q hlam D).add continuousOn_const)
    I hIm hIp hbound
  have ha := categoricalInformation_average π q hlam D I hI e hbound
  refine ⟨?_, ?_⟩
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have hi := hI.smul (n : ℝ)
    change Integrable (fun θ => (n : ℝ) • ((n : ℝ)⁻¹ •
      operatorMatrix p (fisherInformation (A.score θ)))) π at hi
    simpa only [smul_smul, mul_inv_cancel₀ hn0, one_smul] using hi
  · simpa only [I, integral_smul, q, D, e] using ha

end DQMDensityModel

end FormalDP
end

end

section

/-! Realize the prior-averaged center Gram in the original model's unified
information region, using one statistic for the derivative and covariance. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}

/-- A feasible center Gram has one actual original-space statistic realizing every
positive-budget Gaussian information formula. The statistic is chosen before λ. -/
theorem partition_centerGram_exists_statistic (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (f : X → Option (Fin d)) (hf : Measurable f)
    (θ₀ : U) (hp : ∀ a, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {a}) ≠ 0)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : J ∈ categoricalGramRegion d) :
    ∃ Ψ : UnitDiameterStatistic X (E d), ∀ lam : ℝ, 0 < lam →
      categoricalSubmodelInformation
          ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ₀.val) lam J
          (rectangularOperatorMatrix (fderiv ℝ
            ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) θ₀.val)) =
        (statisticScoreMatrix (M.score θ₀) Ψ).transpose *
          (statisticCovarianceMatrix Ψ (μ.withDensity (fun x => M.density θ₀.val x)) +
            (2 * lam)⁻¹ • 1)⁻¹ * statisticScoreMatrix (M.score θ₀) Ψ := by
  obtain ⟨Φ, hΦ⟩ := categoricalGram_exists_gaussianStatistic_submodel (r := p) hJ
  obtain ⟨V, hV, hVU, hq, δ, hδ, hball, _⟩ :=
    (M.toC1DensityScoreModel hC1).exists_partitionChart f hf θ₀ hp
  have hθV : θ₀.val ∈ V := hball (by simpa using hδ.le)
  refine ⟨Φ.comap f hf, ?_⟩
  intro lam hlam
  rw [M.partitionStatistic_scoreMatrix hC1 f hf hV hVU hq Φ ⟨θ₀.val, hθV⟩,
    M.partitionStatistic_covariance hC1 f hf hVU hq Φ ⟨θ₀.val, hθV⟩]
  exact hΦ ⟨_, hq hθV⟩ lam hlam _

/-- Nonnegative finite transition information of a feasible center Gram lies in β times
the original model's unified information region. -/
theorem partition_centerGram_mem_scaled_unified (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (f : X → Option (Fin d)) (hf : Measurable f)
    (θ₀ : U) (hp : ∀ a, (μ.withDensity (fun x => M.density θ₀.val x)) (f ⁻¹' {a}) ≠ 0)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : J ∈ categoricalGramRegion d)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (he : β = lam / (1 + lam)) :
    ∃ H ∈ unifiedInformationRegion (M.score θ₀) hβ,
      categoricalSubmodelInformation
          ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ₀.val) lam J
          (rectangularOperatorMatrix (fderiv ℝ
            ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) θ₀.val)) = β • H := by
  rcases eq_or_lt_of_le hlam with hz | hpos
  · subst lam
    refine ⟨0, zero_mem_unifiedInformationRegion _ hβ, ?_⟩
    have hq := (M.toC1DensityScoreModel hC1).partitionCoordinates_mem f hf θ₀ hp
    rw [categoricalSubmodelInformation_zero _ hq.1 hq.2, smul_zero]
  · obtain ⟨Ψ, hΨ⟩ := M.partition_centerGram_exists_statistic hC1 f hf θ₀ hp hJ
    refine ⟨unifiedStatisticInformation (M.score θ₀) Ψ hβ, subset_closure ⟨d, Ψ, rfl⟩, ?_⟩
    rw [hΨ lam hpos]
    exact gaussianInformation_eq_scaled_unified _ (statisticCovarianceMatrix_posSemidef Ψ) hpos hβ he

variable {Y : Type*} [MeasurableSpace Y] [SigmaFinite μ]
local instance : ContinuousENorm (Matrix (Fin p) (Fin p) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- `eq:trans-averaged-info-bound`, in uniform arbitrary-tolerance form. The actual
prior-averaged output Fisher is dominated by the fixed-center scaled unified region.
All mechanisms and all window-supported probability priors share the same threshold. -/
theorem averagedFisher_eventually_unified_bound (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (r ρ : ℕ → ℝ) (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hρ : Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0)))
    {lam β : ℝ} (hlam : 0 ≤ lam)
    (hnρ : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam))
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (he : β = lam / (1 + lam))
    {e : ℝ} (hepos : 0 < e) :
    ∀ᶠ n in Filter.atTop, ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
      ∀ ν : Measure Y, ∀ A : DQMDensityModel ν U,
        (∀ t : U, ν.withDensity (fun y => A.density t.val y) =
          N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density t.val x)) n) →
      ∀ π : Measure U, IsProbabilityMeasure π →
        (∀ᵐ θ ∂π, dist θ.val θ₀.val ≤ r n) →
        Integrable (fun θ => operatorMatrix p (fisherInformation (A.score θ))) π ∧
        ∃ H ∈ unifiedInformationRegion (M.score θ₀) hβ,
          (β • H + e • 1 -
            (n : ℝ)⁻¹ • ∫ θ, operatorMatrix p (fisherInformation (A.score θ)) ∂π).PosSemidef := by
  let C := 4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)
  have hC : 0 < C := by
    have hs := scoreNormMean_nonneg (M.score θ₀)
    dsimp only [C]
    positivity
  let ε := e / (2 * C)
  have hε : 0 < ε := div_pos hepos (mul_pos (by norm_num) hC)
  obtain ⟨d, f, hf, hp, hb⟩ := M.exists_fixed_partition_averagedGram_bound (Y := Y) hC1 θ₀ hε
  filter_upwards [hb r hr ρ hρ lam hlam hnρ (e / 2) (half_pos hepos)] with n hn
  intro N hN ν A hA π hπ hwindow
  obtain ⟨hI, J, hJ, hbound⟩ := hn N hN ν A hA π hπ hwindow
  obtain ⟨H, hH, hJH⟩ := M.partition_centerGram_mem_scaled_unified hC1 f hf θ₀ hp hJ hlam hβ he
  refine ⟨hI, H, hH, ?_⟩
  rw [hJH] at hbound
  have hc : e / 2 + C * ε = e := by
    dsimp only [ε]
    field_simp
    ring
  change (β • H + (e / 2 + C * ε) • 1 - _).PosSemidef at hbound
  rwa [hc] at hbound


open Filter
open scoped Topology

/-- `lem:trans-averaged-information`: one model/λ constant and one deterministic
vanishing remainder for each fixed approximation accuracy. The same threshold
works for every mechanism, output representation, and window-supported prior. -/
theorem exists_averagedFisher_unified_remainder
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SigmaFinite μ] {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (θ₀ : U) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (r ρ : ℕ → ℝ), Tendsto r atTop (𝓝 0) →
        Tendsto ρ atTop (nhdsWithin 0 (Set.Ioi 0)) →
        Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam) →
        ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1), β = lam / (1 + lam) →
        ∀ ε : ℝ, 0 < ε →
          ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
              ∀ ν : Measure Y, ∀ A : DQMDensityModel ν U,
                (∀ t : U, ν.withDensity (fun y => A.density t.val y) =
                  N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density t.val x)) n) →
                ∀ π : Measure U, IsProbabilityMeasure π →
                  (∀ᵐ θ ∂π, dist θ.val θ₀.val ≤ r n) →
                  Integrable (fun θ => operatorMatrix p (fisherInformation (A.score θ))) π ∧
                  ∃ H ∈ unifiedInformationRegion (M.score θ₀) hβ,
                    (β • H + (C * (ε + ε ^ 2) + e n) • 1 -
                      (n : ℝ)⁻¹ • ∫ θ, operatorMatrix p (fisherInformation (A.score θ)) ∂π).PosSemidef := by
  classical
  let C := 4 * (2 * lam + 1) * (scoreNormMean (M.score θ₀) + 1)
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [scoreNormMean_nonneg (M.score θ₀),
      mul_nonneg hlam (scoreNormMean_nonneg (M.score θ₀))]
  refine ⟨C, hC, ?_⟩
  intro r ρ hr hρ hnρ β hβ he ε hε
  obtain ⟨d, f, hf, hp, hb⟩ := M.exists_fixed_partition_averagedGram_bound (Y := Y) hC1 θ₀ hε
  let Q : ℕ → ℕ → Prop := fun j n =>
    ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
      ∀ ν : Measure Y, ∀ A : DQMDensityModel ν U,
        (∀ t : U, ν.withDensity (fun y => A.density t.val y) =
          N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density t.val x)) n) →
        ∀ π : Measure U, IsProbabilityMeasure π →
          (∀ᵐ θ ∂π, dist θ.val θ₀.val ≤ r n) →
          Integrable (fun θ => operatorMatrix p (fisherInformation (A.score θ))) π ∧
          ∃ G ∈ categoricalGramRegion d,
            (categoricalSubmodelInformation
                ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf θ₀.val) lam G
                (rectangularOperatorMatrix (fderiv ℝ
                  ((M.toC1DensityScoreModel hC1).partitionCoordinates f hf) θ₀.val)) +
              (1 / ((j : ℝ) + 1) + C * ε) • 1 -
              (n : ℝ)⁻¹ • ∫ θ, operatorMatrix p (fisherInformation (A.score θ)) ∂π).PosSemidef
  have hQ : ∀ j, ∀ᶠ n in atTop, Q j n := fun j =>
    hb r hr ρ hρ lam hlam hnρ (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨k, hk, hbound⟩ := exists_eventual_diagonal Q hQ
  refine ⟨fun n => 1 / ((k n : ℝ) + 1), fun n => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk, ?_⟩
  filter_upwards [hbound] with n hn
  intro N hN ν A hA π hπ hwindow
  obtain ⟨hI, G, hG, hmat⟩ := hn N hN ν A hA π hπ hwindow
  obtain ⟨H, hH, heq⟩ := M.partition_centerGram_mem_scaled_unified
    hC1 f hf θ₀ hp hG hlam hβ he
  refine ⟨hI, H, hH, ?_⟩
  rw [heq] at hmat
  have hpos : (0 : ℝ) ≤ C * ε ^ 2 := mul_nonneg (le_trans zero_le_one hC) (sq_nonneg ε)
  have hadd := hmat.add (Matrix.PosSemidef.one.smul hpos)
  rw [sub_add_eq_add_sub, add_assoc, ← add_smul] at hadd
  have hcoeff : 1 / ((k n : ℝ) + 1) + C * ε + C * ε ^ 2 =
      C * (ε + ε ^ 2) + 1 / ((k n : ℝ) + 1) := by ring
  rwa [hcoeff] at hadd


/-- The same uniform remainder bound for actual private outputs. The output
DQM model and a jointly measurable score are constructed once per mechanism,
before the prior; neither a Fisher field nor an output-law certificate is supplied. -/
theorem exists_actualAveragedFisher_unified_remainder
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    {μ : Measure X} [SigmaFinite μ] {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (θ₀ : U) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (r ρ : ℕ → ℝ), Tendsto r atTop (𝓝 0) →
        Tendsto ρ atTop (nhdsWithin 0 (Set.Ioi 0)) →
        Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam) →
        ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1), β = lam / (1 + lam) →
        ∀ ε : ℝ, 0 < ε →
          ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, ∀ N : Mechanism X Y n, IsZCDP N (ρ n) →
              ∃ A : DQMDensityModel (((iidLaw μ n).toFinite ⊗ₘ N.kernel).map Prod.snd) U,
                (∀ t : U,
                  (((iidLaw μ n).toFinite ⊗ₘ N.kernel).map Prod.snd).withDensity
                    (fun y => A.density t.val y) =
                    N.kernel ∘ₘ iidLaw (μ.withDensity (fun x => M.density t.val x)) n) ∧
                Measurable (fun z : U × Y => (A.score z.1).toFun z.2) ∧
                ∀ π : Measure U, IsProbabilityMeasure π →
                  (∀ᵐ θ ∂π, dist θ.val θ₀.val ≤ r n) →
                  Integrable (fun θ => operatorMatrix p (fisherInformation (A.score θ))) π ∧
                  ∃ H ∈ unifiedInformationRegion (M.score θ₀) hβ,
                    (β • H + (C * (ε + ε ^ 2) + e n) • 1 -
                      (n : ℝ)⁻¹ • ∫ θ, operatorMatrix p (fisherInformation (A.score θ)) ∂π).PosSemidef := by
  obtain ⟨C, hC, hb⟩ := M.exists_averagedFisher_unified_remainder (Y := Y) hC1 θ₀ hlam
  refine ⟨C, hC, ?_⟩
  intro r ρ hr hρ hnρ β hβ he ε hε
  obtain ⟨e, henn, helim, hbound⟩ := hb r ρ hr hρ hnρ β hβ he ε hε
  refine ⟨e, henn, helim, ?_⟩
  filter_upwards [hbound] with n hn
  intro N hN
  obtain ⟨A, hlaw, _hF, hscore, _hprivacy⟩ := M.exists_privateIIDOutput_information N θ₀
  exact ⟨A, hlaw, hscore, fun π hπ hwindow => hn N hN _ A hlaw π hπ hwindow⟩


end FormalDP.DQMDensityModel
end

end
