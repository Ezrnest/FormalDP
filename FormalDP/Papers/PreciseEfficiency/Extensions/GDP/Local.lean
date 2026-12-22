import FormalDP.Papers.PreciseEfficiency.Efficiency.Attainment
import FormalDP.PrivateStatistics.Risk.GDP

/-!
# Local efficiency and attainment under GDP

Manuscript `cor:gdp-unified-efficiency`, local part. All original affine
windows and every β∈[0,1] are retained, with ρ_n=b_n²/2.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The same local inverse sequence attains the original constant with GDP at every index. -/
theorem exists_unifiedLocal_gdp_attaining_sequence (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ((b n)^2/2)) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2)))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ((b n)^2/2) / (1 + (n : ℝ) * ((b n)^2/2))) atTop (𝓝 β)) :
    ∃ K : (n : ℕ) → EstimatorKernel X n p,
      (∀ n, IsGDP (K n) (b n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hm : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (((b n)^2/2))).postprocess F hm) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2)))⁻¹) *
      worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id (K n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2))) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) := by
  obtain ⟨K, _, hrep, hrisk⟩ := M.exists_unifiedLocal_attaining_sequence θ₀ hC1 W hW hI
    R (fun n => (b n)^2/2) (fun n => by have := hb n; positivity)
    hR hbudget hradius hβ hshare
  refine ⟨K, ?_, hrep, hrisk⟩
  intro n
  obtain ⟨Φ, F, hm, _, he⟩ := hrep n
  rw [he]
  exact gaussianEmpiricalMean_postprocess_isGDP Φ n (b n) (hb n) F hm

/-- Full local GDP minimax efficiency on the original expanding affine windows. -/
theorem unifiedLocal_gdpMinimax_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ((b n)^2/2)) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2)))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ((b n)^2/2) / (1 + (n : ℝ) * ((b n)^2/2))) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2)))⁻¹) *
      gdpMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (b n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2))) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) := by
  have hl := M.unifiedLocal_minimax_tendsto θ₀ hC1 W hW hI R
    (fun n => (b n)^2/2) (fun n => by have := hb n; positivity)
    hR hbudget hradius hβ hshare
  obtain ⟨K, hK, _, hu⟩ := M.exists_unifiedLocal_gdp_attaining_sequence θ₀ hC1 W hW hI
    R b hb hR hbudget hradius hβ hshare
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro n
    exact mul_le_mul_right (privateMinimaxRisk_le_gdpMinimaxRisk _ id n (b n) W _) _
  · intro n
    exact mul_le_mul_right (gdpMinimaxRisk_le _ id (K n) (hK n) W _) _

/-- One GDP sequence has both exact local risk and the original uniform Gaussian limit. -/
theorem exists_optimalGaussian_gdp_attaining_sequence (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : (operatorMatrix p W).PosDef)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ((b n)^2/2)) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2)))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ((b n)^2/2) / (1 + (n : ℝ) * ((b n)^2/2))) atTop (𝓝 β)) :
    ∃ K : (n : ℕ) → EstimatorKernel X n p,
      (∀ n, IsGDP (K n) (b n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hF : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (((b n)^2/2))).postprocess F hF) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2)))⁻¹) *
        worstCaseQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id (K n) W
          {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
            Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2))) • u}) atTop
        (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) ∧
      Tendsto (fun n => ⨆ θ : {θ : U | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2))) • u},
        boundedLipschitzDist
          (normalizedEstimatorLaw (K n) (μ.withDensity (fun x => M.density θ.val.val x))
            θ.val.val (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ((b n)^2/2))))
          (matrixGaussianLaw (optimalUnifiedInformation (M.score θ₀) hW hβ hI)⁻¹
            (optimalUnifiedInformation_posDef (M.score θ₀) hW hβ hI).inv.posSemidef)) atTop (𝓝 0) := by
  obtain ⟨K, _, hrep, hrisk, hdist⟩ := M.exists_optimalGaussian_attaining_sequence θ₀ hC1 W hW hI
    R (fun n => (b n)^2/2) (fun n => by have := hb n; positivity)
    hR hbudget hradius hβ hshare
  refine ⟨K, ?_, hrep, hrisk, hdist⟩
  intro n
  obtain ⟨Φ, F, hm, _, he⟩ := hrep n
  rw [he]
  exact gaussianEmpiricalMean_postprocess_isGDP Φ n (b n) (hb n) F hm

end FormalDP.DQMDensityModel
end
