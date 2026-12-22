import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Region
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.FisherBounds
import FormalDP.LinearAlgebra.Variational
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region

/-!
# Papers / PreciseEfficiency / Geometry / Unified / Representation

Normal equations and Rayleigh quotients characterize information from a fixed statistic.
-/

section

/-! Same-statistic transformations and normal equations for
`prop:unified-region-geometry` (i), (ii). -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d m p : ℕ}

theorem centeredStatistic_map (Φ : UnitDiameterStatistic X (E d)) (T : E d →L[ℝ] E m)
    (hT : ‖T‖ ≤ 1) (x : X) :
    centeredStatistic (Φ.map T hT) μ x = T (centeredStatistic Φ μ x) := by
  unfold centeredStatistic UnitDiameterStatistic.map
  dsimp only
  rw [T.integral_comp_comm ((Φ.memLp μ 2).integrable (by norm_num)), map_sub]

/-- The covariance is transformed by the same map as the statistic. -/
theorem statisticCovarianceOperator_map (Φ : UnitDiameterStatistic X (E d)) (T : E d →L[ℝ] E m)
    (hT : ‖T‖ ≤ 1) :
    statisticCovarianceOperator (Φ.map T hT) μ =
      T.comp ((statisticCovarianceOperator Φ μ).comp T.adjoint) := by
  apply ContinuousLinearMap.ext
  intro h
  simp only [statisticCovarianceOperator_apply, centeredStatistic_map,
    ContinuousLinearMap.comp_apply]
  have hint : Integrable (fun x => ⟪centeredStatistic Φ μ x, T.adjoint h⟫ •
      centeredStatistic Φ μ x) μ := score_integrand_integrable (statisticCenteredL2 Φ μ)
        (centeredStatistic_memLp Φ) (T.adjoint h)
  rw [← T.integral_comp_comm hint]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [map_smul, ContinuousLinearMap.adjoint_inner_right]

/-- Every mixed-covariance kernel direction is also a score-statistic null direction. -/
theorem statisticMixedCovariance_kernel_score_adjoint (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {u : E d} (hu : statisticMixedCovarianceOperator Φ μ β u = 0) :
    (scoreOperator s Φ.toFun (Φ.memLp μ 2)).adjoint u = 0 := by
  have hb := (statisticMixedCovarianceOperator_ge_scaled_covariance (μ := μ) Φ hβ.2).2 u
  change 0 ≤ ⟪u, statisticMixedCovarianceOperator Φ μ β u -
    (2 - β) • statisticCovarianceOperator Φ μ u⟫ at hb
  rw [hu, inner_sub_right, inner_zero_right, inner_smul_right] at hb
  have hp := (statisticCovarianceOperator_positiveSemidefinite (μ := μ) Φ).2 u
  have hc : 0 < 2 - β := by linarith [hβ.2]
  have hz : ⟪u, statisticCovarianceOperator Φ μ u⟫ = 0 := by nlinarith
  exact statisticCovariance_kernel_score_adjoint s Φ
    ((positiveSemidefinite_quadratic_zero_iff
      (statisticCovarianceOperator_positiveSemidefinite (μ := μ) Φ) u).mp hz)

/-- Mixed normal equations are solvable at all β, even with singular covariance. -/
theorem unified_score_mem_covariance_range (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    ∃ u, statisticMixedCovarianceOperator Φ μ β u = scoreOperator s Φ.toFun (Φ.memLp μ 2) h := by
  let S := statisticMixedCovarianceOperator Φ μ β
  have hs : S.toLinearMap.adjoint = S.toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    exact congrArg ContinuousLinearMap.toLinearMap
      (statisticMixedCovarianceOperator_positiveSemidefinite (μ := μ) Φ hβ).1
  have hr : S.toLinearMap.range = S.toLinearMap.kerᗮ := by
    rw [LinearMap.orthogonal_ker, hs]
  have hm : scoreOperator s Φ.toFun (Φ.memLp μ 2) h ∈ S.toLinearMap.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left,
      statisticMixedCovariance_kernel_score_adjoint s Φ hβ hu, inner_zero_left]
  rw [← hr] at hm
  exact hm

theorem unified_rangeInverse_normal_equation (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    statisticMixedCovarianceOperator Φ μ β
      (operatorRangeInverse (statisticMixedCovarianceOperator_positiveSemidefinite
        (μ := μ) Φ hβ) (scoreOperator s Φ.toFun (Φ.memLp μ 2) h)) =
      scoreOperator s Φ.toFun (Φ.memLp μ 2) h :=
  operatorRangeInverse_solve _ (unified_score_mem_covariance_range s Φ hβ h)

/-- Any mixed normal solution yields the same information quadratic form. -/
theorem unifiedInformationOperator_quadratic_of_normal (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h : E p) {u : E d}
    (hu : statisticMixedCovarianceOperator Φ μ β u = scoreOperator s Φ.toFun (Φ.memLp μ 2) h) :
    ⟪h, unifiedInformationOperator s Φ hβ h⟫ =
      ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ := by
  rw [unifiedInformationOperator_quadratic]
  exact operatorRangeInverse_inner_of_solve _ hu

/-- Translation leaves the actual unified matrix unchanged, including β=1. -/
theorem unifiedStatisticInformation_translate (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (c : E d) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedStatisticInformation s (Φ.translate c) hβ = unifiedStatisticInformation s Φ hβ := by
  simp only [unifiedStatisticInformation, unifiedMatrixInformation, statisticScoreMatrix_translate]
  rw [rangeInverse_congr _ (mixedCovariance_posSemidef
    (statisticCovarianceMatrix_posSemidef (μ := μ) Φ) hβ).isHermitian
    (congrArg (fun V => mixedCovariance V β) (statisticCovarianceMatrix_translate Φ c))]

/-- Linear map of mixed normal coefficients; its range is the compression subspace. -/
def unifiedNormalCoefficient (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) : E p →L[ℝ] E d :=
  (operatorRangeInverse (statisticMixedCovarianceOperator_positiveSemidefinite
    (μ := μ) Φ hβ)).comp (scoreOperator s Φ.toFun (Φ.memLp μ 2))

/-- A contraction preserving every normal coefficient preserves the full information matrix. -/
theorem unifiedInformationOperator_map_of_preserves_normal (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) (T : E d →L[ℝ] E m) (hT : ‖T‖ ≤ 1)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hpres : ∀ h, T.adjoint (T (unifiedNormalCoefficient s Φ hβ h)) =
      unifiedNormalCoefficient s Φ hβ h) :
    unifiedInformationOperator s (Φ.map T hT) hβ = unifiedInformationOperator s Φ hβ := by
  apply selfAdjoint_eq_of_quadratic_eq
    (unifiedInformationOperator_positiveSemidefinite s (Φ.map T hT) hβ).1
    (unifiedInformationOperator_positiveSemidefinite s Φ hβ).1
  intro h
  let u := operatorRangeInverse
    (statisticMixedCovarianceOperator_positiveSemidefinite (μ := μ) Φ hβ)
    (scoreOperator s Φ.toFun (Φ.memLp μ 2) h)
  have hTu : T.adjoint (T u) = u := hpres h
  have hn : statisticMixedCovarianceOperator Φ μ β u =
      scoreOperator s Φ.toFun (Φ.memLp μ 2) h := unified_rangeInverse_normal_equation s Φ hβ h
  have hA : scoreOperator s (Φ.map T hT).toFun ((Φ.map T hT).memLp μ 2) =
      T.comp (scoreOperator s Φ.toFun (Φ.memLp μ 2)) := scoreOperator_map s (Φ.memLp μ 2) T
  have hn' : statisticMixedCovarianceOperator (Φ.map T hT) μ β (T u) =
      scoreOperator s (Φ.map T hT).toFun ((Φ.map T hT).memLp μ 2) h := by
    rw [hA]
    simp only [statisticMixedCovarianceOperator, statisticCovarianceOperator_map,
      add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hTu]
    change β • T (statisticCovarianceOperator Φ μ u) + ((1 - β) / 2) • T u = _
    rw [← map_smul T β, ← map_smul T ((1 - β) / 2), ← map_add]
    exact congrArg T hn
  rw [unifiedInformationOperator_quadratic_of_normal s (Φ.map T hT) hβ h hn',
    unifiedInformationOperator_quadratic_of_normal s Φ hβ h hn, hA]
  change ⟪T u, T (scoreOperator s Φ.toFun (Φ.memLp μ 2) h)⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, hTu]

/-- Linear isometries may increase the statistic dimension; surjectivity is not assumed. -/
theorem unifiedStatisticInformation_isometry (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (Q : E d →ₗᵢ[ℝ] E m) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedStatisticInformation s (Φ.map Q.toContinuousLinearMap Q.norm_toContinuousLinearMap_le) hβ =
      unifiedStatisticInformation s Φ hβ := by
  rw [← unifiedInformationOperator_matrix, ← unifiedInformationOperator_matrix]
  congr 1
  apply unifiedInformationOperator_map_of_preserves_normal
  intro h
  exact congrArg (fun T : E d →L[ℝ] E d => T _) Q.adjoint_comp_self
end FormalDP
end

end

section

/-! Compactness and positive-definite feasibility for `prop:unified-region-geometry`
(iii), (v). No convexity or downward-closure hypothesis is used. -/
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

theorem unifiedInformationRegion_norm_le (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J ∈ unifiedInformationRegion s hβ) :
    ‖J‖ ≤ ‖(2 - β)⁻¹ • operatorMatrix p (fisherInformation s)‖ :=
  posSemidef_norm_le_of_difference (unifiedInformationRegion_posSemidef s hβ hJ)
    (unifiedInformationRegion_le_scaled_fisher s hβ hJ)

/-- Compactness holds at both endpoints, without assuming Fisher invertibility. -/
theorem unifiedInformationRegion_isCompact (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) : IsCompact (unifiedInformationRegion s hβ) := by
  apply Metric.isCompact_of_isClosed_isBounded (unifiedInformationRegion_closed s hβ)
  exact isBounded_iff_forall_norm_le.mpr
    ⟨‖(2 - β)⁻¹ • operatorMatrix p (fisherInformation s)‖,
      fun _ hJ => unifiedInformationRegion_norm_le s hβ hJ⟩

/-- A positive-definite point of the unified region excludes singular Fisher information. -/
theorem fisher_posDef_of_unifiedInformationRegion (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J ∈ unifiedInformationRegion s hβ) (hp : J.PosDef) :
    (operatorMatrix p (fisherInformation s)).PosDef := by
  have hc : 0 < 2 - β := by linarith [hβ.2]
  have hscaled : ((2 - β)⁻¹ • operatorMatrix p (fisherInformation s)).PosDef := by
    have ht := hp.add_posSemidef (unifiedInformationRegion_le_scaled_fisher s hβ hJ)
    simpa only [add_sub_cancel] using ht
  have ht := hscaled.smul hc
  simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using ht

/-- Below β=1 the bounded-score statistic supplies a positive-definite generator. -/
theorem boundedScore_unifiedInformation_posDef (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    (unifiedStatisticInformation s (boundedScoreStatistic s) hβ).PosDef := by
  have hzero : (unifiedStatisticInformation s (boundedScoreStatistic s)
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).PosDef := by
    rw [unifiedStatisticInformation_zero]
    exact ((operatorMatrix_posDef_iff _).mpr
      (boundedScoreGram_positiveDefinite s ((operatorMatrix_posDef_iff _).mp hI))).smul
      (by norm_num)
  have ht := hzero.add_posSemidef
    (unifiedStatisticInformation_mono s (boundedScoreStatistic s)
      (by constructor <;> norm_num) hβ hβ.1 hlt)
  simpa only [add_sub_cancel] using ht

/-- Positive-definite feasibility of the full closed unified region, for every β∈[0,1]. -/
theorem exists_posDef_unifiedInformation_iff (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∃ J ∈ unifiedInformationRegion s hβ, J.PosDef) ↔
      (operatorMatrix p (fisherInformation s)).PosDef := by
  constructor
  · rintro ⟨J, hJ, hp⟩
    exact fisher_posDef_of_unifiedInformationRegion s hβ hJ hp
  · intro hI
    rcases lt_or_eq_of_le hβ.2 with hlt | rfl
    · exact ⟨_, subset_closure ⟨p, boundedScoreStatistic s, rfl⟩,
        boundedScore_unifiedInformation_posDef s hβ hlt hI⟩
    · exact ⟨_, fisher_mem_unifiedInformationRegion_one s hI, hI⟩

/-- The extended loss attains its infimum even when that infimum is infinite. -/
theorem unifiedInformationRegion_exists_loss_min (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ J ∈ unifiedInformationRegion s hβ,
      IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) J :=
  extendedInverseLoss_exists_min W (unifiedInformationRegion_nonempty s hβ)
    (unifiedInformationRegion_isCompact s hβ)
    (fun _ hJ => unifiedInformationRegion_posSemidef s hβ hJ)

/-- For PSD weights and positive Fisher information the attained minimum is finite. -/
theorem unifiedInformationRegion_exists_finite_loss_min (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    ∃ J ∈ unifiedInformationRegion s hβ,
      IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) J ∧
        extendedInverseLoss W J ≠ ⊤ := by
  obtain ⟨A, hA, hp⟩ := (exists_posDef_unifiedInformation_iff s hβ).mpr hI
  obtain ⟨J, hJ, hm⟩ := unifiedInformationRegion_exists_loss_min s W hβ
  exact ⟨J, hJ, hm,
    ne_top_of_le_ne_top (extendedInverseLoss_ne_top hW hp) (isMinOn_iff.mp hm A hA)⟩

theorem unifiedEfficiencyConstant_ne_top (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    unifiedEfficiencyConstant s W hβ ≠ ⊤ := by
  obtain ⟨J, hJ, hm, hf⟩ := unifiedInformationRegion_exists_finite_loss_min s hW hβ hI
  rw [unifiedEfficiencyConstant_eq_of_min s W hβ hJ hm]
  exact hf

/-- The β₂=1 case of constant monotonicity in `lem:unified-beta-monotonicity`. -/
theorem unifiedEfficiencyConstant_sampling_le (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    unifiedEfficiencyConstant s W
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) ≤
      unifiedEfficiencyConstant s W hβ := by
  rw [unifiedEfficiencyConstant_one_eq_fisher s hW hI]
  have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 - β) := by
    rw [ENNReal.one_le_ofReal]
    linarith [hβ.2]
  exact (le_mul_of_one_le_left' hc).trans (unifiedEfficiencyConstant_ge_scaled_fisher s hW hβ)
end FormalDP
end

end

section

/-! Exact parameter-dimensional compression for `prop:unified-region-geometry` (ii).
Compress the range of Σ†A, rather than the range of A used for Gram information. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d p : ℕ}

/-- The projection preserves the actual unified information and has norm at most one. -/
theorem exists_unified_information_compression (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (T : E d →L[ℝ] E p) (hT : ‖T‖ ≤ 1),
      unifiedStatisticInformation s (Φ.map T hT) hβ = unifiedStatisticInformation s Φ hβ := by
  obtain ⟨T, hT, hpres⟩ := exists_range_preserving_compression (unifiedNormalCoefficient s Φ hβ)
  refine ⟨T, hT, ?_⟩
  rw [← unifiedInformationOperator_matrix, ← unifiedInformationOperator_matrix,
    unifiedInformationOperator_map_of_preserves_normal s Φ T hT hβ hpres]

/-- Compression preserves the extended global diameter bound of the original function. -/
theorem unified_statistic_compression (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Ψ : UnitDiameterStatistic X (E p), diameter Ψ.toFun ≤ diameter Φ.toFun ∧
      unifiedStatisticInformation s Ψ hβ = unifiedStatisticInformation s Φ hβ := by
  obtain ⟨T, hT, heq⟩ := exists_unified_information_compression s Φ hβ
  refine ⟨Φ.map T hT, ?_, heq⟩
  exact diameter_linear_contraction Φ.toFun T hT

/-- Every generating matrix already has a representative in parameter dimension. -/
theorem unifiedInformationGenerators_fixed_dimension (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedInformationGenerators s hβ =
      {J | ∃ Φ : UnitDiameterStatistic X (E p), J = unifiedStatisticInformation s Φ hβ} := by
  ext J
  constructor
  · rintro ⟨d, Φ, rfl⟩
    obtain ⟨Ψ, _, heq⟩ := unified_statistic_compression s Φ hβ
    exact ⟨Ψ, heq.symm⟩
  · rintro ⟨Φ, rfl⟩
    exact ⟨p, Φ, rfl⟩

/-- Parameter-dimensional generators give exactly the same closed region, for all β∈[0,1]. -/
theorem unifiedInformationRegion_fixed_dimension (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedInformationRegion s hβ =
      closure {J | ∃ Φ : UnitDiameterStatistic X (E p), J = unifiedStatisticInformation s Φ hβ} := by
  rw [unifiedInformationRegion, unifiedInformationGenerators_fixed_dimension]
end FormalDP
end

end

section

/-! Variational information formulas used in `prop:unified-region-geometry` (iv).
Normal-equation solvability, not positive definiteness, supplies attainment. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d p : ℕ}

/-- The exact covariance-plus-isotropic quadratic penalty. -/
theorem statisticMixedCovarianceOperator_quadratic (Φ : UnitDiameterStatistic X (E d)) (β : ℝ) (u : E d) :
    ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫ =
      β * ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ + ((1 - β) / 2) * ‖u‖ ^ 2 := by
  simp only [statisticMixedCovarianceOperator, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
    statisticCovariance_quadratic_eq_variance, real_inner_self_eq_norm_sq]

/-- Every test coefficient gives a lower bound on the actual information quadratic form. -/
theorem unifiedInformation_variational_le (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) (u : E d) :
    2 * ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ -
      ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫ ≤
        ⟪h, unifiedInformationOperator s Φ hβ h⟫ := by
  rw [unifiedInformationOperator_quadratic]
  exact quadratic_variational_le (statisticMixedCovarianceOperator_positiveSemidefinite Φ hβ)
    (unified_rangeInverse_normal_equation s Φ hβ h) u

/-- The lower bound is tight precisely at mixed normal coefficients. -/
theorem unifiedInformation_variational_eq_iff (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) (u : E d) :
    2 * ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ -
      ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫ =
        ⟪h, unifiedInformationOperator s Φ hβ h⟫ ↔
      statisticMixedCovarianceOperator Φ μ β u = scoreOperator s Φ.toFun (Φ.memLp μ 2) h := by
  rw [unifiedInformationOperator_quadratic]
  exact quadratic_variational_eq_iff (statisticMixedCovarianceOperator_positiveSemidefinite Φ hβ)
    (unified_rangeInverse_normal_equation s Φ hβ h) u

/-- The variational range has the actual unified information as its attained maximum. -/
theorem unifiedInformation_variational_isGreatest (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    IsGreatest (Set.range (fun u : E d =>
      2 * ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ -
        ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫))
      ⟪h, unifiedInformationOperator s Φ hβ h⟫ := by
  rw [unifiedInformationOperator_quadratic]
  exact quadratic_variational_isGreatest (statisticMixedCovarianceOperator_positiveSemidefinite Φ hβ)
    (unified_rangeInverse_normal_equation s Φ hβ h)
end FormalDP
end

end

section

/-! Exact linear score recovery implies full sampling information, including singular covariance.
This supplies the nonconstant-statistic step of `rem:unified-sampling-regime-geometry`. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {d p : ℕ}

theorem samplingInformation_quadratic_eq_of_recovery (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (h : E p) (u : E d)
    (hr : (fun x => ⟪s.toFun x, h⟫) =ᵐ[μ] (fun x => ⟪centeredStatistic Φ μ x, u⟫)) :
    ⟪h, samplingInformationOperator s Φ h⟫ = ⟪h, fisherInformation s h⟫ := by
  have hz : (∫ x, (⟪s.toFun x, h⟫ - ⟪centeredStatistic Φ μ x, u⟫)^2 ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hr] with x hx
    simp [hx]
  rw [sampling_regression_residual] at hz
  have hl := quadratic_variational_le (statisticCovarianceOperator_positiveSemidefinite (μ := μ) Φ)
    (sampling_rangeInverse_normal_equation s Φ h) u
  rw [← samplingInformationOperator_quadratic] at hl
  have hu := (samplingInformationOperator_le_fisher s Φ).2 h
  change 0 ≤ ⟪h, fisherInformation s h - samplingInformationOperator s Φ h⟫ at hu
  rw [inner_sub_right] at hu
  linarith

theorem samplingInformation_eq_fisher_of_recovery (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (hr : ∀ h : E p, ∃ u : E d,
      (fun x => ⟪s.toFun x, h⟫) =ᵐ[μ] (fun x => ⟪centeredStatistic Φ μ x, u⟫)) :
    samplingInformationOperator s Φ = fisherInformation s := by
  apply selfAdjoint_eq_of_quadratic_eq (samplingInformationOperator_positiveSemidefinite s Φ).1
    (fisherInformation_selfAdjoint s)
  intro h
  obtain ⟨u, hu⟩ := hr h
  exact samplingInformation_quadratic_eq_of_recovery s Φ h u hu

theorem unifiedStatisticInformation_one_eq_fisher_of_recovery (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (hr : ∀ h : E p, ∃ u : E d,
      (fun x => ⟪s.toFun x, h⟫) =ᵐ[μ] (fun x => ⟪centeredStatistic Φ μ x, u⟫)) :
    unifiedStatisticInformation s Φ (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      operatorMatrix p (fisherInformation s) := by
  rw [← samplingInformationOperator_matrix, samplingInformation_eq_fisher_of_recovery s Φ hr]
end FormalDP
end

end

section

/-! The fixed-statistic Rayleigh step of `lem:unified-directional-envelope`.
All beta endpoints and singular covariances are included. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d p : ℕ}

/-- A zero mixed variance has zero score pairing, including the sampling endpoint. -/
theorem unifiedInformation_pairing_zero (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) (u : E d)
    (hu : ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫ = 0) :
    ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ = 0 :=
  normal_pairing_zero_of_energy_zero (statisticMixedCovarianceOperator_positiveSemidefinite Φ hβ)
    (unified_rangeInverse_normal_equation s Φ hβ h) hu

/-- Every coefficient gives a Rayleigh lower bound on unified information. -/
theorem unifiedInformation_rayleigh_le (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) (u : E d) :
    ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ ^ 2 /
      ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫ ≤
        ⟪h, unifiedInformationOperator s Φ hβ h⟫ := by
  rw [unifiedInformationOperator_quadratic]
  exact normal_rayleigh_le (statisticMixedCovarianceOperator_positiveSemidefinite Φ hβ)
    (unified_rangeInverse_normal_equation s Φ hβ h) u

/-- The normal coefficient attains the Rayleigh maximum, even when its value is zero. -/
theorem unifiedInformation_rayleigh_isGreatest (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    IsGreatest (Set.range (fun u : E d =>
      ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ ^ 2 /
        ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫))
      ⟪h, unifiedInformationOperator s Φ hβ h⟫ := by
  rw [unifiedInformationOperator_quadratic]
  exact normal_rayleigh_isGreatest (statisticMixedCovarianceOperator_positiveSemidefinite Φ hβ)
    (unified_rangeInverse_normal_equation s Φ hβ h)

/-- The same maximum written with the actual scalar projection variance. -/
theorem unifiedInformation_projection_rayleigh_isGreatest (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    IsGreatest (Set.range (fun u : E d =>
      ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ ^ 2 /
        (β * ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ +
          ((1 - β) / 2) * ‖u‖ ^ 2)))
      ⟪h, unifiedInformationOperator s Φ hβ h⟫ := by
  simpa only [statisticMixedCovarianceOperator_quadratic] using
    unifiedInformation_rayleigh_isGreatest s Φ hβ h
end FormalDP
end

end
