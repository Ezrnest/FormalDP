import FormalDP.Statistics.DQM.Basic
import FormalDP.Statistics.DensityModels.Score
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import FormalDP.Papers.PreciseEfficiency.Geometry.Convexity
import FormalDP.Papers.PreciseEfficiency.Geometry.Directional
import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.UniformContinuity

/-!
# Information geometry of the actual dominated model

Manuscript `def:diameter-score`, `eq:score-stat-operator`, and
`prop:dc-info-prop`, `def:unified-info`, `prop:unified-region-geometry`, and
`lem:unified-info-identification`. The integral-defined generators use the actual observation
law. Their equality with the existing score interface transfers the complete
fixed-distribution geometry without adding model regularity assumptions.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology Matrix.Norms.Elementwise
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The existing score operator is the manuscript's actual observation integral. -/
theorem scoreOperator_observation_integral (θ : U) {d : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (h : E p) :
    scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2) h =
      ∫ x, ⟪(M.score θ).toFun x, h⟫ • Φ.toFun x
        ∂μ.withDensity (fun x => M.density θ.val x) :=
  scoreOperator_apply _ _ _ _

/-- The same operator can be computed under the common dominating measure,
even where the observation density vanishes. -/
theorem scoreOperator_dominating_integral (θ : U) {d : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (h : E p) :
    scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2) h =
      ∫ x, ⟪(M.density θ.val x : ℝ) • (M.score θ).toFun x, h⟫ • Φ.toFun x ∂μ :=
  scoreOperator_eq_density_integral _ (M.measurable_density θ) _ _ _ _

/-- Exact generator equality for all finite output dimensions. Continuity of
the integral operator follows from L² and is not a separate certificate. -/
theorem diameterInformationGenerators_eq_model_integrals (θ : U) :
    diameterInformationGenerators (M.score θ) =
      {J | ∃ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)) (A : E p →L[ℝ] E d),
        (∀ h, A h = ∫ x, ⟪(M.score θ).toFun x, h⟫ • Φ.toFun x
          ∂μ.withDensity (fun x => M.density θ.val x)) ∧ J = gram A} := by
  ext J
  constructor
  · rintro ⟨d, Φ, rfl⟩
    exact ⟨d, Φ, scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2),
      M.scoreOperator_observation_integral θ Φ, rfl⟩
  · rintro ⟨d, Φ, A, hA, rfl⟩
    have he : A = scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2) := by
      apply ContinuousLinearMap.ext
      intro h
      exact (hA h).trans (M.scoreOperator_observation_integral θ Φ h).symm
    exact ⟨d, Φ, congrArg gram he⟩

/-- The paper's closure of actual integral Gram matrices is the existing region. -/
theorem diameterMatrixInformationRegion_eq_model_integrals (θ : U) :
    diameterMatrixInformationRegion (M.score θ) = closure
      {J | ∃ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)) (A : E p →L[ℝ] E d),
        (∀ h, A h = ∫ x, ⟪(M.score θ).toFun x, h⟫ • Φ.toFun x
          ∂μ.withDensity (fun x => M.density θ.val x)) ∧ J = operatorMatrix p (gram A)} := by
  unfold diameterMatrixInformationRegion
  rw [M.diameterInformationGenerators_eq_model_integrals θ]
  congr 1
  ext J
  constructor
  · rintro ⟨B, ⟨d, Φ, A, hA, rfl⟩, rfl⟩
    exact ⟨d, Φ, A, hA, rfl⟩
  · rintro ⟨d, Φ, A, hA, rfl⟩
    exact ⟨gram A, ⟨d, Φ, A, hA, rfl⟩, rfl⟩

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Translation preserves both global diameter and the actual model operator. -/
theorem statistic_translation (θ : U) {Φ : X → H}
    (hΦ : MemLp Φ 2 (μ.withDensity (fun x => M.density θ.val x))) (c : H) :
    diameter (fun x => Φ x + c) = diameter Φ ∧
    scoreOperator (M.score θ) (fun x => Φ x + c) (hΦ.add (memLp_const c)) =
      scoreOperator (M.score θ) Φ hΦ :=
  ⟨diameter_translate Φ c, scoreOperator_translate (M.score θ) hΦ c⟩

/-- `lem:hilbert-compression` for the actual observation law, without an
ambient separability assumption. The diameter bound holds on all inputs. -/
theorem hilbert_compression [MeasurableSpace H] [BorelSpace H]
    (θ : U) {Φ : X → H} (hm : Measurable Φ)
    (hΦ : MemLp Φ 2 (μ.withDensity (fun x => M.density θ.val x))) :
    ∃ (Ψ : X → E p) (hΨ : MemLp Ψ 2 (μ.withDensity (fun x => M.density θ.val x))),
      Measurable Ψ ∧ diameter Ψ ≤ diameter Φ ∧
      gram (scoreOperator (M.score θ) Ψ hΨ) = gram (scoreOperator (M.score θ) Φ hΦ) :=
  FormalDP.hilbert_compression (M.score θ) hm hΦ

end Hilbert

/-- Compression to the parameter dimension preserves the actual model region. -/
theorem diameterInformationRegion_model_compression (θ : U) :
    diameterInformationRegion (M.score θ) = closure
      {J | ∃ Φ : UnitDiameterStatistic X (E p),
        J = gram (scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2))} :=
  diameterInformationRegion_fixed_dimension (M.score θ)

/-- Nonempty compact convex PSD geometry and downward closure for the actual
model, together with the exact Fisher positive-definiteness criterion. -/
theorem diameterMatrixInformationRegion_model_geometry (θ : U) :
    (diameterMatrixInformationRegion (M.score θ)).Nonempty ∧
    IsCompact (diameterMatrixInformationRegion (M.score θ)) ∧
    Convex ℝ (diameterMatrixInformationRegion (M.score θ)) ∧
    (∀ J ∈ diameterMatrixInformationRegion (M.score θ), J.PosSemidef) ∧
    (∀ J ∈ diameterMatrixInformationRegion (M.score θ), ∀ K, K.PosSemidef →
      (J-K).PosSemidef → K ∈ diameterMatrixInformationRegion (M.score θ)) ∧
    ((∃ J ∈ diameterMatrixInformationRegion (M.score θ), J.PosDef) ↔
      (operatorMatrix p (fisherInformation (M.score θ))).PosDef) := by
  obtain ⟨hne, hc, hv, hp, hd⟩ := diameterMatrixInformationRegion_geometry (M.score θ)
  exact ⟨hne, hc, hv, hp, hd, exists_posDef_matrixInformation_iff (M.score θ)⟩

/-- Attainment does not require positive Fisher information; the minimum may
be infinite when the loss detects a nonidentifiable direction. -/
theorem privateEfficiencyConstant_model_attained (θ : U)
    (W : Matrix (Fin p) (Fin p) ℝ) :
    ∃ J ∈ diameterMatrixInformationRegion (M.score θ),
      IsMinOn (extendedInverseLoss W) (diameterMatrixInformationRegion (M.score θ)) J ∧
      privateEfficiencyConstant (M.score θ) W = (2 : ℝ≥0∞)⁻¹ * extendedInverseLoss W J := by
  obtain ⟨J, hJ, hm⟩ := diameterMatrixInformationRegion_exists_loss_min (M.score θ) W
  exact ⟨J, hJ, hm, privateEfficiencyConstant_eq_of_min (M.score θ) W hJ hm⟩

/-- The actual model privacy constant is attained, and is finite under
positive Fisher information and a PSD (possibly singular or zero) loss. -/
theorem privateEfficiencyConstant_model_minimum (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    ∃ J ∈ diameterMatrixInformationRegion (M.score θ),
      IsMinOn (extendedInverseLoss W) (diameterMatrixInformationRegion (M.score θ)) J ∧
      extendedInverseLoss W J ≠ ⊤ ∧
      privateEfficiencyConstant (M.score θ) W = (2 : ℝ≥0∞)⁻¹ * extendedInverseLoss W J := by
  obtain ⟨J, hJ, hm, hf⟩ := diameterMatrixInformationRegion_exists_finite_loss_min (M.score θ) hW hI
  exact ⟨J, hJ, hm, hf, privateEfficiencyConstant_eq_of_min (M.score θ) W hJ hm⟩

/-! Unified information uses the score and covariance of the same statistic. -/

/-- Rectangular score matrix entries are actual model cross moments. -/
theorem statisticScoreMatrix_model_integral (θ : U) {d : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (i : Fin d) (j : Fin p) :
    statisticScoreMatrix (M.score θ) Φ i j =
      ∫ x, Φ.toFun x i * (M.score θ).toFun x j
        ∂μ.withDensity (fun x => M.density θ.val x) := by
  have he : statisticScoreMatrix (M.score θ) Φ i j =
      ⟪EuclideanSpace.basisFun (Fin d) ℝ i,
        scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2)
          (EuclideanSpace.basisFun (Fin p) ℝ j)⟫ := by
    simp [statisticScoreMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
  rw [he, scoreOperator_apply, ← integral_inner
    (score_integrand_integrable (M.score θ) (Φ.memLp _ 2) _)]
  simp only [inner_smul_right, EuclideanSpace.basisFun_inner,
    EuclideanSpace.inner_basisFun_real, mul_comm]

/-- Covariance entries are centered second moments under the same model law. -/
theorem statisticCovarianceMatrix_model_integral (θ : U) {d : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (i j : Fin d) :
    statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ.val x)) i j =
      ∫ x, (Φ.toFun x - ∫ y, Φ.toFun y ∂μ.withDensity (fun y => M.density θ.val y)) i *
        (Φ.toFun x - ∫ y, Φ.toFun y ∂μ.withDensity (fun y => M.density θ.val y)) j
        ∂μ.withDensity (fun x => M.density θ.val x) := by
  simpa only [centeredStatistic, EuclideanSpace.basisFun_inner,
    EuclideanSpace.inner_basisFun_real] using
    statisticCovarianceMatrix_apply (μ := μ.withDensity (fun x => M.density θ.val x)) Φ i j

/-- Exact integral-matrix description of the unified region, including singular
sampling covariance. The same Φ supplies A and V in every generator. -/
theorem unifiedInformationRegion_eq_model_integrals (θ : U)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    unifiedInformationRegion (M.score θ) hβ = closure
      {J | ∃ (d : ℕ) (Φ : UnitDiameterStatistic X (E d))
        (A : Matrix (Fin d) (Fin p) ℝ) (V : Matrix (Fin d) (Fin d) ℝ)
        (hV : V.PosSemidef),
        (∀ i j, A i j = ∫ x, Φ.toFun x i * (M.score θ).toFun x j
          ∂μ.withDensity (fun x => M.density θ.val x)) ∧
        (∀ i j, V i j = ∫ x,
          (Φ.toFun x - ∫ y, Φ.toFun y ∂μ.withDensity (fun y => M.density θ.val y)) i *
          (Φ.toFun x - ∫ y, Φ.toFun y ∂μ.withDensity (fun y => M.density θ.val y)) j
          ∂μ.withDensity (fun x => M.density θ.val x)) ∧
        J = unifiedMatrixInformation A hV hβ} := by
  unfold unifiedInformationRegion
  congr 1
  ext J
  constructor
  · rintro ⟨d, Φ, rfl⟩
    exact ⟨d, Φ, statisticScoreMatrix (M.score θ) Φ,
      statisticCovarianceMatrix Φ _, statisticCovarianceMatrix_posSemidef Φ,
      M.statisticScoreMatrix_model_integral θ Φ,
      M.statisticCovarianceMatrix_model_integral θ Φ, rfl⟩
  · rintro ⟨d, Φ, A, V, hV, hA, hC, rfl⟩
    have heA : A = statisticScoreMatrix (M.score θ) Φ := by
      ext i j
      exact (hA i j).trans (M.statisticScoreMatrix_model_integral θ Φ i j).symm
    have heV : V = statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ.val x)) := by
      ext i j
      exact (hC i j).trans (M.statisticCovarianceMatrix_model_integral θ Φ i j).symm
    subst A V
    exact ⟨d, Φ, rfl⟩

/-- Translation and arbitrary finite-dimensional linear isometries preserve
actual unified information, including the sampling endpoint. -/
theorem unifiedStatisticInformation_model_invariance (θ : U) {d m : ℕ}
    (Φ : UnitDiameterStatistic X (E d)) (c : E d) (Q : E d →ₗᵢ[ℝ] E m)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    unifiedStatisticInformation (M.score θ) (Φ.translate c) hβ =
      unifiedStatisticInformation (M.score θ) Φ hβ ∧
    unifiedStatisticInformation (M.score θ)
      (Φ.map Q.toContinuousLinearMap Q.norm_toContinuousLinearMap_le) hβ =
      unifiedStatisticInformation (M.score θ) Φ hβ :=
  ⟨unifiedStatisticInformation_translate (M.score θ) Φ c hβ,
    unifiedStatisticInformation_isometry (M.score θ) Φ Q hβ⟩

/-- Each actual generator has a parameter-dimensional representative with no
larger global diameter; the same reduction preserves the entire closed region. -/
theorem unifiedInformationRegion_model_compression (θ : U)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    (∀ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)),
      ∃ Ψ : UnitDiameterStatistic X (E p), diameter Ψ.toFun ≤ diameter Φ.toFun ∧
        unifiedStatisticInformation (M.score θ) Ψ hβ =
          unifiedStatisticInformation (M.score θ) Φ hβ) ∧
    unifiedInformationRegion (M.score θ) hβ = closure
      {J | ∃ Φ : UnitDiameterStatistic X (E p),
        J = unifiedStatisticInformation (M.score θ) Φ hβ} :=
  ⟨fun _ Φ => unified_statistic_compression (M.score θ) Φ hβ,
    unifiedInformationRegion_fixed_dimension (M.score θ) hβ⟩

/-- Compact PSD geometry, the sharp Fisher envelope, and exact positive
feasibility hold for the actual model at every β in the closed unit interval. -/
theorem unifiedInformationRegion_model_geometry (θ : U)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    (unifiedInformationRegion (M.score θ) hβ).Nonempty ∧
    IsCompact (unifiedInformationRegion (M.score θ) hβ) ∧
    (∀ J ∈ unifiedInformationRegion (M.score θ) hβ,
      J.PosSemidef ∧ ((2 - β)⁻¹ • operatorMatrix p (fisherInformation (M.score θ)) - J).PosSemidef) ∧
    ((∃ J ∈ unifiedInformationRegion (M.score θ) hβ, J.PosDef) ↔
      (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :=
  ⟨unifiedInformationRegion_nonempty (M.score θ) hβ,
    unifiedInformationRegion_isCompact (M.score θ) hβ,
    fun _ hJ => ⟨unifiedInformationRegion_posSemidef (M.score θ) hβ hJ,
      unifiedInformationRegion_le_scaled_fisher (M.score θ) hβ hJ⟩,
    exists_posDef_unifiedInformation_iff (M.score θ) hβ⟩

/-- Convexity and full Loewner downward closure below the sampling endpoint. -/
theorem unifiedInformationRegion_model_convex_downward (θ : U)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hlt : β < 1) :
    Convex ℝ (unifiedInformationRegion (M.score θ) hβ) ∧
    (∀ J ∈ unifiedInformationRegion (M.score θ) hβ, ∀ K, K.PosSemidef →
      (J - K).PosSemidef → K ∈ unifiedInformationRegion (M.score θ) hβ) :=
  ⟨unifiedInformationRegion_convex (M.score θ) hβ hlt,
    fun _ hJ _ hK hKJ => unifiedInformationRegion_downward_closed (M.score θ) hβ hlt hJ hK hKJ⟩

/-- Model-level attainment, without a nonsingularity assumption. -/
theorem unifiedEfficiencyConstant_model_attained (θ : U)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∃ J ∈ unifiedInformationRegion (M.score θ) hβ,
      IsMinOn (extendedInverseLoss W) (unifiedInformationRegion (M.score θ) hβ) J ∧
      unifiedEfficiencyConstant (M.score θ) W hβ = extendedInverseLoss W J := by
  obtain ⟨J, hJ, hm⟩ := unifiedInformationRegion_exists_loss_min (M.score θ) W hβ
  exact ⟨J, hJ, hm, unifiedEfficiencyConstant_eq_of_min (M.score θ) W hβ hJ hm⟩

/-- Finite actual-model minimum for every PSD loss under positive Fisher information. -/
theorem unifiedEfficiencyConstant_model_minimum (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    ∃ J ∈ unifiedInformationRegion (M.score θ) hβ,
      IsMinOn (extendedInverseLoss W) (unifiedInformationRegion (M.score θ) hβ) J ∧
      extendedInverseLoss W J ≠ ⊤ ∧
      unifiedEfficiencyConstant (M.score θ) W hβ = extendedInverseLoss W J := by
  obtain ⟨J, hJ, hm, hf⟩ := unifiedInformationRegion_exists_finite_loss_min (M.score θ) hW hβ hI
  exact ⟨J, hJ, hm, hf, unifiedEfficiencyConstant_eq_of_min (M.score θ) W hβ hJ hm⟩

/-- At β=0 the actual unified region is twice the diameter region, with exactly
its privacy constant. No positive Fisher assumption is needed at this endpoint. -/
theorem unifiedInformationRegion_model_privacy_endpoint (θ : U)
    (W : Matrix (Fin p) (Fin p) ℝ) :
    unifiedInformationRegion (M.score θ) (by norm_num : (0 : ℝ) ∈ Icc 0 1) =
      (fun J => (2 : ℝ) • J) '' diameterMatrixInformationRegion (M.score θ) ∧
    unifiedEfficiencyConstant (M.score θ) W (by norm_num : (0 : ℝ) ∈ Icc 0 1) =
      privateEfficiencyConstant (M.score θ) W :=
  ⟨unifiedInformationRegion_zero (M.score θ), unifiedEfficiencyConstant_zero (M.score θ) W⟩

/-- At β=1 Fisher is a feasible minimizer of the closed model region and gives
the finite Fisher loss. This does not assert that the region is a singleton. -/
theorem unifiedInformationRegion_model_sampling_endpoint (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    operatorMatrix p (fisherInformation (M.score θ)) ∈
      unifiedInformationRegion (M.score θ) (by norm_num : (1 : ℝ) ∈ Icc 0 1) ∧
    IsMinOn (extendedInverseLoss W)
      (unifiedInformationRegion (M.score θ) (by norm_num : (1 : ℝ) ∈ Icc 0 1))
      (operatorMatrix p (fisherInformation (M.score θ))) ∧
    unifiedEfficiencyConstant (M.score θ) W (by norm_num : (1 : ℝ) ∈ Icc 0 1) =
      ENNReal.ofReal (finiteInverseLoss W (operatorMatrix p (fisherInformation (M.score θ)))) := by
  obtain ⟨hJ, hm⟩ := fisher_minimizes_sampling_loss (M.score θ) hW hI
  exact ⟨hJ, hm, unifiedEfficiencyConstant_one_eq_finite_fisher (M.score θ) hW hI⟩

/-- The actual model directional envelope is the full scalar integral quotient.
Lean's real division gives the manuscript's zero-over-zero convention at β=1. -/
theorem unified_directional_model_integral (θ : U) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (h : E p) :
    sSup (unifiedDirectionalValues (M.score θ) hβ h) =
      sSup (Set.range (fun φ : UnitDiameterStatistic X ℝ =>
        (∫ x, φ.toFun x * ⟪(M.score θ).toFun x, h⟫
          ∂μ.withDensity (fun x => M.density θ.val x)) ^ 2 /
        (β * ProbabilityTheory.variance φ.toFun (μ.withDensity (fun x => M.density θ.val x)) +
          (1 - β) / 2))) :=
  unified_directional_envelope_integral (M.score θ) hβ h

/-- Both directional endpoints for the actual model, without positive Fisher
information and with the zero direction retained. -/
theorem unified_directional_model_endpoints (θ : U) (h : E p) :
    sSup (unifiedDirectionalValues (M.score θ) (by norm_num : (0 : ℝ) ∈ Icc 0 1) h) =
      (∫ x, |⟪(M.score θ).toFun x, h⟫| ∂μ.withDensity (fun x => M.density θ.val x)) ^ 2 / 2 ∧
    sSup (unifiedDirectionalValues (M.score θ) (by norm_num : (1 : ℝ) ∈ Icc 0 1) h) =
      ⟪h, fisherInformation (M.score θ) h⟫ :=
  ⟨unified_directional_privacy_endpoint (M.score θ) h,
    unified_directional_sampling_endpoint (M.score θ) h⟩

/-- Increasing the sampling share enlarges the actual matrix region below one. -/
theorem unifiedInformationRegion_model_mono (θ : U)
    {β γ : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hβγ : β ≤ γ) (hγ1 : γ < 1) :
    unifiedInformationRegion (M.score θ) hβ ⊆ unifiedInformationRegion (M.score θ) hγ :=
  unifiedInformationRegion_mono (M.score θ) hβ hγ hβγ hγ1

/-- Local Hausdorff Lipschitz continuity of the actual matrix region on [0,1),
including the relative neighborhood at zero. -/
theorem unifiedInformationRegion_model_locally_lipschitz (θ : U)
    {β₀ : ℝ} (h₀ : β₀ ∈ Ico (0 : ℝ) 1) :
    ∃ b C : ℝ, β₀ < b ∧ b < 1 ∧ 0 ≤ C ∧
      ∀ (β γ : Icc (0 : ℝ) 1), (β : ℝ) ≤ b → (γ : ℝ) ≤ b →
        Metric.hausdorffDist (unifiedInformationRegion (M.score θ) β.property)
          (unifiedInformationRegion (M.score θ) γ.property) ≤ C * dist (β : ℝ) (γ : ℝ) :=
  unifiedInformationRegion_matrix_locally_lipschitz (M.score θ) h₀

/-- Model constant monotonicity includes the sampling endpoint under exactly
positive Fisher information and a PSD loss. -/
theorem unifiedEfficiencyConstant_model_antitone (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β γ : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hβγ : β ≤ γ) (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    unifiedEfficiencyConstant (M.score θ) W hγ ≤ unifiedEfficiencyConstant (M.score θ) W hβ :=
  unifiedEfficiencyConstant_antitone (M.score θ) hW hβ hγ hβγ hI

/-- The actual model constant tends to its finite Fisher benchmark as the
sampling share approaches one within the closed unit interval. -/
theorem unifiedEfficiencyConstant_model_sampling_limit (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    Filter.Tendsto (fun b : Icc (0 : ℝ) 1 => unifiedEfficiencyConstant (M.score θ) W b.property)
      (nhds (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1))
      (nhds (ENNReal.ofReal (finiteInverseLoss W (operatorMatrix p (fisherInformation (M.score θ)))))) :=
  unifiedEfficiencyConstant_tendsto_sampling (M.score θ) hW hI

end FormalDP.DQMDensityModel
end
