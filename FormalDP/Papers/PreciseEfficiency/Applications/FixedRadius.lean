import FormalDP.Papers.PreciseEfficiency.Reductions.FixedRadius
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local

/-!
# Fixed-radius score models

Manuscript `prop:fixed-radius-score-reduction` and `eq:trans-fixed-radius-constant`.
The full local minimax limit and one beta-independent actual mean-inverse mechanism.
-/
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)
theorem fixedRadius_local_minimax (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ᵐ x ∂μ.withDensity (fun x => M.density θ₀.val x),
      ‖(M.score θ₀).toFun x‖^2 = (p : ℝ)*κ)
    (hI : fisherInformation (M.score θ₀) = κ • ContinuousLinearMap.id ℝ (E p))
    (hs : ProbabilityTheory.IdentDistrib (M.score θ₀).toFun (fun x => -(M.score θ₀).toFun x)
      (μ.withDensity (fun x => M.density θ₀.val x)) (μ.withDensity (fun x => M.density θ₀.val x)))
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E p))
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal ((β*p+2*(1-β)*(p : ℝ)^2)/κ))) := by
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hi : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef := by
    rw [hI, map_smul, hid]
    exact Matrix.PosDef.one.smul hκ
  have ht := M.unifiedLocal_minimax_tendsto θ₀ hC1 _ hw hi R ρ hρ hR hbudget hradius hβ hshare
  rw [hid, fixedRadius_unifiedEfficiencyConstant (M.score θ₀) hp hκ hr hI hs hβ] at ht
  exact ht
end FormalDP.DQMDensityModel

namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (E p)} (M : DQMDensityModel μ U)
theorem fixedRadius_exists_uniformRisk
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ᵐ x ∂μ.withDensity (fun x => M.density θ₀.val x),
      ‖(M.score θ₀).toFun x‖^2 = (p : ℝ)*κ)
    (hI : fisherInformation (M.score θ₀) = κ • ContinuousLinearMap.id ℝ (E p)) :
    let Φ := fixedRadiusStatistic (M.score θ₀) hp κ hκ
    ∃ (F : E p → E p) (hm : Measurable F),
      M.IsStatisticMeanInverse θ₀ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (t : U), quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hm)
        (iidLaw (μ.withDensity (fun x => M.density t.val x)) n)
        (ContinuousLinearMap.id ℝ (E p)) t.val ≠ ⊤) ∧
      ∀ (β : ℝ) (_ : β ∈ Set.Icc (0 : ℝ) 1) (A : ℕ → Set U) (ρ : ℕ → ℝ),
        (∀ V ∈ 𝓝 θ₀, ∀ᶠ n in atTop, ∀ t ∈ A n, t ∈ V) →
        (∀ᶠ n in atTop, 0 < ρ n) →
        Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => samplingShare (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 β) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ A n,
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
            (iidLaw (μ.withDensity (fun x => M.density t.val x)) n)
            (ContinuousLinearMap.id ℝ (E p)) t.val).toReal /
            commonVarianceScale (n : ℝ) (((n : ℝ)*Real.sqrt (ρ n))^2) -
              (β*p+2*(1-β)*(p : ℝ)^2)/κ| < ε := by
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  apply M.exists_fixedStatistic_allShares_uniformRisk hC1 θ₀ _ _ hw
    (fun β => (β*p+2*(1-β)*(p : ℝ)^2)/κ)
  · intro β hβ
    exact div_nonneg (add_nonneg (mul_nonneg hβ.1 (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hβ.2)) (sq_nonneg _))) hκ.le
  · intro β hβ
    rw [fixedRadiusStatistic_unifiedInformation (M.score θ₀) hp hκ hr hI hβ]
    exact Matrix.PosDef.one.smul (div_pos hκ (fixedRadius_unified_denominator_pos hp hβ))
  · intro β hβ
    rw [hid]
    exact fixedRadiusStatistic_unifiedLoss (M.score θ₀) hp hκ hr hI hβ
end FormalDP.DQMDensityModel
