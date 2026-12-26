import FormalDP.Statistics.Models.PoissonRegression.Regularity
import FormalDP.Statistics.Models.LogisticRegression
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Statistics.Models.GaussianDesign
import FormalDP.Papers.PreciseEfficiency.Reductions.Spherical
/-!
# Canonical GLM constants under Gaussian design

`prop:gauss-design-glm`, `eq:glm-unified-threshold`, and `eq:glm-unified-constant`:
fixed-score variational constants and actual statistic optimality at the null.
Response normalization supplies L² and the cumulant Fisher identity. The DQM model
constant is identified with this score and yields the original-window local
minimax limit under the manuscript DQM / L¹-C¹ assumptions.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
variable {T : Y → ℝ} {B : ℝ → ℝ} {κ : ℝ}
variable (hT : Measurable T)
variable (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1)
local notation "S" => canonicalGaussianNullScore (p := p) T B κ (deriv B 0) hT
  (canonicalResponse_amplitude_memLp hnorm (deriv B 0))
local notation "μ₀" => canonicalGaussianLaw ν T B κ (0 : E p)

theorem canonicalGLM_secondMoment :
    (∫ z, ‖(S).toFun z‖^2 ∂μ₀) = (p : ℝ) * (iteratedDeriv 2 B 0 / κ) := by
  rw [canonicalGaussianNullScore_secondMoment, canonicalResponse_amplitude_secondMoment hnorm]

theorem canonicalGLM_secondMoment_pos (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) : 0 < ∫ z, ‖(S).toFun z‖^2 ∂μ₀ := by
  rw [canonicalGLM_secondMoment hT hnorm]
  exact mul_pos (Nat.cast_pos.mpr hp) (div_pos hB hκ)

theorem canonicalGLM_unique_threshold (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! t : ℝ, 0 < t ∧ (∫ z, max (‖(S).toFun z‖/t-1) 0 ∂μ₀) =
      2*(p : ℝ)*(1-β)/β := by
  apply existsUnique_radial_threshold_of_secondMoment (S).memLp.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (canonicalGLM_secondMoment_pos hT hnorm hp hκ hB)
  exact div_pos (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hp)) (sub_pos.mpr hβ1)) hβ0

theorem canonicalGLM_unifiedConstant (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (hroot : (∫ z, max (‖(S).toFun z‖/t-1) 0 ∂μ₀) = 2*(p : ℝ)*(1-β)/β) :
    unifiedEfficiencyConstant S (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ =
      ENNReal.ofReal (β*(p : ℝ)^2/(∫ z, ‖(S).toFun z‖*min ‖(S).toFun z‖ t ∂μ₀)) := by
  exact spherical_unifiedEfficiencyConstant S
    (canonicalGaussianNullScore_isSpherical _ _ _ _ _ _)
    (canonicalGLM_secondMoment_pos hT hnorm hp hκ hB) hβ0 hβ1 ht hroot

theorem canonicalGLM_clipped_optimal (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (hroot : (∫ z, max (‖(S).toFun z‖/t-1) 0 ∂μ₀) = 2*(p : ℝ)*(1-β)/β) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation S (clippedScoreStatistic S t ht) ⟨hβ0.le, hβ1.le⟩) =
      unifiedEfficiencyConstant S (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  exact clippedScoreStatistic_unified_optimal S
    (canonicalGaussianNullScore_isSpherical _ _ _ _ _ _)
    (canonicalGLM_secondMoment_pos hT hnorm hp hκ hB) hβ0 hβ1 ht hroot

theorem canonicalGLM_privateConstant (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) :
    privateEfficiencyConstant S (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (2*(p : ℝ)^3/((∫ x : E p, ‖x‖ ∂stdGaussian (E p))^2 *
        (∫ y, |(T y-deriv B 0)/κ| ∂ν)^2)) := by
  rw [spherical_privateEfficiencyConstant S
    (canonicalGaussianNullScore_isSpherical _ _ _ _ _ _)
    (canonicalGLM_secondMoment_pos hT hnorm hp hκ hB), canonicalGaussianNullScore_norm_mean, mul_pow]

theorem canonicalGLM_direction_optimal (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation S (directionStatistic S)
        (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      privateEfficiencyConstant S (1 : Matrix (Fin p) (Fin p) ℝ) := by
  exact directionStatistic_private_optimal S
    (canonicalGaussianNullScore_isSpherical _ _ _ _ _ _)
    (canonicalGLM_secondMoment_pos hT hnorm hp hκ hB)

theorem canonicalGLM_samplingConstant (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) :
    unifiedEfficiencyConstant S (1 : Matrix (Fin p) (Fin p) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal ((p : ℝ)*κ/iteratedDeriv 2 B 0) := by
  have hI := (canonicalGaussianNullScore_isSpherical T B κ (deriv B 0) hT
    (canonicalResponse_amplitude_memLp hnorm (deriv B 0)) (p := p)).fisherMatrix_posDef
      (canonicalGLM_secondMoment_pos hT hnorm hp hκ hB)
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ Matrix.PosSemidef.one hI,
    canonicalGaussianNullScore_fisher_cumulant hp hT hnorm, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) =
      (1 : Matrix (Fin p) (Fin p) ℝ) := LinearMap.toMatrix_id _
  rw [hid, finiteInverseLoss_smul_information _ Matrix.PosDef.one (div_pos hB hκ)]
  simp [finiteInverseLoss, inv_one, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem canonicalGLM_clipped_sampling_tendsto (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hlim : Tendsto t atTop atTop) :
    Tendsto (fun n => extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation S (clippedScoreStatistic S (t n) (ht n))
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)*κ/iteratedDeriv 2 B 0))) := by
  have h := clippedScoreStatistic_samplingLoss_tendsto S
    (canonicalGaussianNullScore_isSpherical _ _ _ _ _ _)
    (canonicalGLM_secondMoment_pos hT hnorm hp hκ hB) t ht hlim
  rw [canonicalGLM_secondMoment hT hnorm] at h
  have he : (p : ℝ)^2 / ((p : ℝ) * (iteratedDeriv 2 B 0 / κ)) =
      (p : ℝ)*κ/iteratedDeriv 2 B 0 := by
    have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
    field_simp
  rwa [he] at h

/-- The original radius `R₀ = |A₀| χₚ`, under the actual independent null law. -/
theorem canonicalGLM_radius_integral (f : ℝ → ℝ) :
    (∫ z, f ‖(S).toFun z‖ ∂μ₀) =
      ∫ z : E p × Y, f (|(T z.2-deriv B 0)/κ| * ‖z.1‖) ∂gaussianDesignLaw p ν := by
  simp only [canonicalGaussianNullScore, norm_smul, Real.norm_eq_abs]
  rw [canonicalGaussianLaw_zero]

/-- The assumed DQM model has the same null variational constant as the explicit score. -/
theorem canonicalGaussianDQM_unifiedConstant
    (M : DQMDensityModel (gaussianDesignLaw p ν) (Set.univ : Set (E p)))
    (hden : ∀ θ z, (M.density θ z : ℝ) = canonicalGaussianWeight T B κ θ z)
    (hT : Measurable T) (hκ : κ ≠ 0)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant (M.score ⟨0, Set.mem_univ _⟩) W hβ =
      unifiedEfficiencyConstant (canonicalGaussianNullScore (p := p) T B κ (deriv B 0) hT
        (canonicalResponse_amplitude_memLp hnorm (deriv B 0))) W hβ := by
  have htransport {μ₁ μ₂ : Measure (E p × Y)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (s : Score μ₁ p) (t : Score μ₂ p) (hl : μ₁ = μ₂) (he : s.toFun =ᵐ[μ₁] t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst μ₂
    exact unifiedEfficiencyConstant_score_ae s t he W hβ
  letI := M.probability ⟨0, Set.mem_univ _⟩
  apply htransport _ _ (canonicalGaussianDQM_law M hden 0)
  have hzero : (gaussianDesignLaw p ν).withDensity (fun z => (M.density 0 z : ENNReal)) =
      gaussianDesignLaw p ν := (canonicalGaussianDQM_law M hden 0).trans
        (canonicalGaussianLaw_zero T B κ)
  change (M.score ⟨0, Set.mem_univ _⟩).toFun =ᵐ[(gaussianDesignLaw p ν).withDensity
    (fun z => (M.density 0 z : ENNReal))] (fun z => ((T z.2-deriv B 0)/κ) • z.1)
  exact (canonicalGaussianDQM_score_ae M hden hκ hnorm).filter_mono (by rw [hzero])

/-- Original-window local minimax equality under the stated DQM and L¹-C¹
regularity, at every privacy share and for arbitrary PSD loss. -/
theorem canonicalGLM_local_minimax_tendsto
    (M : DQMDensityModel (gaussianDesignLaw p ν) (Set.univ : Set (E p)))
    (hden : ∀ θ z, (M.density θ z : ℝ) = canonicalGaussianWeight T B κ θ z)
    (hT : Measurable T) (hp : 0 < p) (hκ : 0 < κ)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1)
    (hB : 0 < iteratedDeriv 2 B 0) (hC1 : ContDiffOn ℝ 1 M.densityL1Map Set.univ)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (canonicalGaussianLaw ν T B κ) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ =
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (canonicalGaussianNullScore T B κ (deriv B 0) hT
        (canonicalResponse_amplitude_memLp hnorm (deriv B 0))) (operatorMatrix p W) hβ)) := by
  have hh := M.unifiedLocal_minimax_tendsto ⟨0, Set.mem_univ _⟩ hC1 W hW
    (canonicalGaussianDQM_fisher_posDef M hden hT hp hκ hnorm hB)
    R ρ hρ hR hbudget hradius hβ hshare
  rw [canonicalGaussianDQM_unifiedConstant M hden hT hκ.ne' hnorm] at hh
  simpa only [canonicalGaussianDQM_law M hden, zero_add] using hh

/-- Original GLM score direction on every input, including zero-score inputs. -/
def canonicalGLMDirectionStatistic (T : Y → ℝ) (κ c : ℝ) (hT : Measurable T) :
    UnitDiameterStatistic (E p × Y) (E p) where
  toFun z := (1/2 : ℝ) • unitDirection (((T z.2-c)/κ) • z.1)
  measurable_toFun := (measurable_const (a := (1/2 : ℝ))).fun_smul (unitDirection_measurable.comp
    (gaussianDesignScoreValue_measurable ((hT.sub_const c).div_const κ)))
  diameter_le z w := by
    have hb (x : E p) : ‖(1/2 : ℝ) • unitDirection x‖ ≤ 1/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
      linarith [unitDirection_norm_le x]
    exact (norm_sub_le _ _).trans (by linarith [hb (((T z.2-c)/κ) • z.1), hb (((T w.2-c)/κ) • w.1)])

/-- Original GLM radial clipping on every input, with a global diameter bound. -/
def canonicalGLMClippedStatistic (T : Y → ℝ) (κ c t : ℝ) (hT : Measurable T) (ht : 0 < t) :
    UnitDiameterStatistic (E p × Y) (E p) where
  toFun z := clippedScoreVector t (((T z.2-c)/κ) • z.1)
  measurable_toFun := (continuous_clippedScoreVector ht).measurable.comp
    (gaussianDesignScoreValue_measurable ((hT.sub_const c).div_const κ))
  diameter_le z w := (norm_sub_le _ _).trans (by
    linarith [clippedScoreVector_norm_le ht (((T z.2-c)/κ) • z.1),
      clippedScoreVector_norm_le ht (((T w.2-c)/κ) • w.1)])

theorem canonicalGLMDirectionStatistic_ae :
    (canonicalGLMDirectionStatistic (p := p) T κ (deriv B 0) hT).toFun =ᵐ[canonicalGaussianLaw ν T B κ 0]
      (directionStatistic S).toFun := (directionStatistic_ae_eq S).symm

theorem canonicalGLMClippedStatistic_ae {t : ℝ} (ht : 0 < t) :
    (canonicalGLMClippedStatistic (p := p) T κ (deriv B 0) t hT ht).toFun =ᵐ[canonicalGaussianLaw ν T B κ 0]
      (clippedScoreStatistic S t ht).toFun := (clippedScoreStatistic_ae_eq S ht).symm

theorem canonicalGLMDirectionStatistic_optimal (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation S (canonicalGLMDirectionStatistic T κ (deriv B 0) hT)
        (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      privateEfficiencyConstant S (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [unifiedStatisticInformation_congr_ae S _ _ (canonicalGLMDirectionStatistic_ae hT hnorm)]
  exact canonicalGLM_direction_optimal hT hnorm hp hκ hB

theorem canonicalGLMClippedStatistic_optimal (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (hroot : (∫ z, max (‖(S).toFun z‖/t-1) 0 ∂canonicalGaussianLaw ν T B κ 0) =
      2*(p : ℝ)*(1-β)/β) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation S (canonicalGLMClippedStatistic T κ (deriv B 0) t hT ht)
        ⟨hβ0.le, hβ1.le⟩) =
      unifiedEfficiencyConstant S (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  rw [unifiedStatisticInformation_congr_ae S _ _ (canonicalGLMClippedStatistic_ae hT hnorm ht)]
  exact canonicalGLM_clipped_optimal hT hnorm hp hκ hB hβ0 hβ1 ht hroot

theorem canonicalGLM_statistics_zero (κ c t : ℝ) (ht : 0 < t) (z : E p × Y)
    (hz : ((T z.2-c)/κ) • z.1 = 0) :
    (canonicalGLMDirectionStatistic T κ c hT).toFun z = 0 ∧
      (canonicalGLMClippedStatistic T κ c t hT ht).toFun z = 0 := by
  simp [canonicalGLMDirectionStatistic, canonicalGLMClippedStatistic, hz, unitDirection,
    clippedScoreVector_zero]

theorem canonicalGLMClippedStatistic_sampling_tendsto (hp : 0 < p) (hκ : 0 < κ)
    (hB : 0 < iteratedDeriv 2 B 0) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hlim : Tendsto t atTop atTop) :
    Tendsto (fun n => extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation S (canonicalGLMClippedStatistic T κ (deriv B 0) (t n) hT (ht n))
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)*κ/iteratedDeriv 2 B 0))) := by
  have he (n : ℕ) := unifiedStatisticInformation_congr_ae S _ _
    (canonicalGLMClippedStatistic_ae hT hnorm (ht n)) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  simp_rw [he]
  exact canonicalGLM_clipped_sampling_tendsto hT hnorm hp hκ hB t ht hlim

/-! `tab:glm-regime-constants`: logistic null-score constants. -/
theorem logisticRegression_privateConstant (hp : 0 < p) :
    privateEfficiencyConstant (logisticRegressionNullScore p) (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (8*(p : ℝ)^3/(∫ x : E p, ‖x‖ ∂stdGaussian (E p))^2) := by
  have hh := canonicalGLM_privateConstant (measurable_of_finite binaryResponse) logisticResponse_normalized
    hp (by norm_num) (by rw [logisticCumulant_secondDeriv_zero]; norm_num)
  rw [logisticResponse_abs_mean] at hh
  convert! hh using 1
  congr 1
  simp [div_eq_mul_inv]
  ring

theorem logisticRegression_samplingConstant (hp : 0 < p) :
    unifiedEfficiencyConstant (logisticRegressionNullScore p) (1 : Matrix (Fin p) (Fin p) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (4*(p : ℝ)) := by
  have hh := canonicalGLM_samplingConstant (measurable_of_finite binaryResponse) logisticResponse_normalized
    hp (by norm_num) (by rw [logisticCumulant_secondDeriv_zero]; norm_num)
  rw [logisticCumulant_secondDeriv_zero] at hh
  convert! hh using 1
  congr 1
  ring

/-- Concrete logistic regression local efficiency, with all model regularity
discharged and the original windows and privacy shares retained. -/
theorem logisticRegression_local_minimax_tendsto (hp : 0 < p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (logisticRegressionLaw (p := p)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ =
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (logisticRegressionNullScore p) (operatorMatrix p W) hβ)) := by
  exact canonicalGLM_local_minimax_tendsto (logisticRegressionDQM p) logisticRegressionDQM_density
    (measurable_of_finite binaryResponse) hp (by norm_num) logisticResponse_normalized
    (by rw [logisticCumulant_secondDeriv_zero]; norm_num) logisticRegressionDQM_densityL1_contDiff.contDiffOn
    W hW R ρ hρ hR hbudget hradius hβ hshare

/-! `tab:glm-regime-constants`: Poisson log-linear null-score constants. -/
theorem poissonRegression_privateConstant (hp : 0 < p) :
    privateEfficiencyConstant (poissonRegressionNullScore p) (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal ((Real.exp 1)^2*(p : ℝ)^3/(2*(∫ x : E p, ‖x‖ ∂stdGaussian (E p))^2)) := by
  have hh := canonicalGLM_privateConstant (measurable_of_countable (fun n : ℕ => (n : ℝ)))
    poissonLogResponse_normalized hp (by norm_num) (by rw [poissonLogCumulant_secondDeriv_zero]; norm_num)
  rw [poissonLogResponse_abs_mean] at hh
  convert! hh using 1
  congr 1
  simp [div_eq_mul_inv, mul_pow]
  ring

theorem poissonRegression_samplingConstant (hp : 0 < p) :
    unifiedEfficiencyConstant (poissonRegressionNullScore p) (1 : Matrix (Fin p) (Fin p) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (p : ℝ) := by
  have hh := canonicalGLM_samplingConstant (measurable_of_countable (fun n : ℕ => (n : ℝ)))
    poissonLogResponse_normalized hp (by norm_num) (by rw [poissonLogCumulant_secondDeriv_zero]; norm_num)
  rw [poissonLogCumulant_secondDeriv_zero, div_one, mul_one] at hh
  exact hh
/-- The actual DQM null score gives exactly the previously computed Poisson constants. -/
theorem poissonRegressionDQM_unifiedConstant
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant ((poissonRegressionDQM p).score ⟨0, Set.mem_univ _⟩) W hβ =
      unifiedEfficiencyConstant (poissonRegressionNullScore p) W hβ := by
  have htransport {μ₁ μ₂ : Measure (E p × ℕ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (s : Score μ₁ p) (t : Score μ₂ p) (hl : μ₁ = μ₂) (he : s.toFun =ᵐ[μ₁] t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst μ₂
    exact unifiedEfficiencyConstant_score_ae s t he W hβ
  apply htransport _ _ (poissonRegressionDQM_law ⟨0, Set.mem_univ _⟩)
  apply Eventually.of_forall
  intro z
  rw [poissonRegressionDQM_score, poissonRegressionNullScore_value]
  simp only [inner_zero_right, Real.exp_zero]

/-- `tab:glm-regime-constants`: Poisson regression, with actual joint DQM and
L¹-C¹ proved internally, on every original admissible null window and all β. -/
theorem poissonRegression_local_minimax_tendsto (hp : 0 < p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (poissonRegressionLaw (p := p)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ =
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (poissonRegressionNullScore p) (operatorMatrix p W) hβ)) := by
  have hI : (operatorMatrix p (fisherInformation ((poissonRegressionDQM p).score ⟨0, Set.mem_univ _⟩))).PosDef := by
    rw [poissonRegressionDQM_fisher_zero hp]
    have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = (1 : Matrix (Fin p) (Fin p) ℝ) :=
      LinearMap.toMatrix_id _
    rw [hid]
    exact Matrix.PosDef.one
  have hh := (poissonRegressionDQM p).unifiedLocal_minimax_tendsto ⟨0, Set.mem_univ _⟩
    poissonRegressionDQM_densityL1_contDiff.contDiffOn W hW hI R ρ hρ hR hbudget hradius hβ hshare
  rw [poissonRegressionDQM_unifiedConstant] at hh
  have hl (θ : E p) := poissonRegressionDQM_law (⟨θ, Set.mem_univ _⟩ : (Set.univ : Set (E p)))
  simpa only [hl, zero_add] using hh

end FormalDP
