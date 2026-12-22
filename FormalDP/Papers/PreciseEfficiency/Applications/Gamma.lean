import FormalDP.Statistics.Models.Gamma.Regularity
import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.PrivateStatistics.Risk.AffineTarget

/-!
# Known-shape Gamma and exponential information constants

The Gamma scale/mean and exponential rate/mean rows of `tab:exact-constants`,
using the actual probability laws and scores in `Statistics/Models/Gamma`.
The proved DQM and L¹-C¹ models connect these constants to actual local
minimax risk on every original admissible window, at all positive centers.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP

private theorem gamma_privateConstant_algebra {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    1/(2*(a^a*Real.exp (-a)/(t*Real.Gamma a))^2) =
      t^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a)) := by
  have hp : a^(2*a) = (a^a)^2 := by
    rw [mul_comm (2 : ℝ) a, Real.rpow_mul ha.le, Real.rpow_two]
  rw [hp, two_mul a, Real.exp_add, Real.exp_neg]
  field_simp [(Real.rpow_pos_of_pos ha a).ne', (Real.exp_pos a).ne',
    (Real.Gamma_pos_of_pos ha).ne']

private theorem gamma_privateConstant_of_absMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (s : Score μ 1) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (habs : (∫ x, |s.toFun x 0| ∂μ) = 2*a^a*Real.exp (-a)/(t*Real.Gamma a)) :
    privateEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (t^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) := by
  have hp : 0 < a^a*Real.exp (-a)/(t*Real.Gamma a) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos ha a) (Real.exp_pos _))
      (mul_pos ht (Real.Gamma_pos_of_pos ha))
  rw [scalar_privateConstant_of_absMean s hp.ne' (by rw [habs, abs_of_pos hp]; ring),
    gamma_privateConstant_algebra ha ht]

/-- Exact information interval, including both endpoints, in rate coordinates. -/
theorem gammaRate_diameterMatrixInformationRegion_iff {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (J : Matrix (Fin 1) (Fin 1) ℝ) :
     letI := isProbabilityMeasure_gammaMeasure ha hr
   J ∈ diameterMatrixInformationRegion (gammaRateScore a r ha hr) ↔
      J 0 0 ∈ Set.Icc 0 ((a^a*Real.exp (-a)/(r*Real.Gamma a))^2) := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  rw [oneDimensional_diameterInformationRegion_iff]
  simp_rw [gammaRateScore_apply, gammaRateScoreValue_absMean ha hr]
  ring_nf

theorem gammaScale_diameterMatrixInformationRegion_iff {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (J : Matrix (Fin 1) (Fin 1) ℝ) :
     letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
   J ∈ diameterMatrixInformationRegion (gammaScaleScore a b ha hb) ↔
      J 0 0 ∈ Set.Icc 0 ((a^a*Real.exp (-a)/(b*Real.Gamma a))^2) := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
  rw [oneDimensional_diameterInformationRegion_iff]
  simp_rw [gammaScaleScore_apply, gammaScaleScoreValue_absMean ha hb]
  ring_nf

theorem gammaMean_diameterMatrixInformationRegion_iff {a m : ℝ}
    (ha : 0 < a) (hm : 0 < m) (J : Matrix (Fin 1) (Fin 1) ℝ) :
     letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha hm)
   J ∈ diameterMatrixInformationRegion (gammaMeanScore a m ha hm) ↔
      J 0 0 ∈ Set.Icc 0 ((a^a*Real.exp (-a)/(m*Real.Gamma a))^2) := by
  letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha hm)
  rw [oneDimensional_diameterInformationRegion_iff]
  simp_rw [gammaMeanScore_apply, gammaMeanScoreValue_absMean ha hm]
  ring_nf

theorem gammaRate_privateConstant {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
     letI := isProbabilityMeasure_gammaMeasure ha hr
   privateEfficiencyConstant (gammaRateScore a r ha hr) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (r^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  apply gamma_privateConstant_of_absMean _ ha hr
  simp_rw [gammaRateScore_apply, gammaRateScoreValue_absMean ha hr]

/-- The Gamma scale row of `tab:exact-constants`, for every positive shape. -/
theorem gammaScale_privateConstant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
     letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
   privateEfficiencyConstant (gammaScaleScore a b ha hb) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (b^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
  apply gamma_privateConstant_of_absMean _ ha hb
  simp_rw [gammaScaleScore_apply, gammaScaleScoreValue_absMean ha hb]

/-- The Gamma mean row with the actual law parametrized by its mean. -/
theorem gammaMean_privateConstant {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
     letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha hm)
   privateEfficiencyConstant (gammaMeanScore a m ha hm) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (m^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) := by
  letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha hm)
  apply gamma_privateConstant_of_absMean _ ha hm
  simp_rw [gammaMeanScore_apply, gammaMeanScoreValue_absMean ha hm]

/-- The same mean target in the manuscript's scale parametrization: the
pullback weight is the square of the derivative a of b ↦ a*b. -/
theorem gammaScale_meanTarget_privateConstant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
     letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
   privateEfficiencyConstant (gammaScaleScore a b ha hb)
      (a^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      ENNReal.ofReal ((a*b)^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
  rw [privateEfficiencyConstant_smul_weight _ _ (sq_nonneg a), gammaScale_privateConstant ha hb,
    ← ENNReal.ofReal_mul (sq_nonneg a)]
  congr 1
  ring

private theorem gamma_samplingConstant_of_fisher {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (s : Score μ 1) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hf : operatorMatrix 1 (fisherInformation s) = (a/t^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (t^2/a) := by
  have hI : (operatorMatrix 1 (fisherInformation s)).PosDef := by
    rw [hf]
    exact Matrix.PosDef.one.smul (by positivity)
  have hh := scalar_unifiedConstant_eq_information s 1 hI (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  simp only [one_pow, one_smul] at hh
  rw [hh, scalarUnifiedInformation_sampling, hf]
  simp

/-- Sampling endpoints are computed from the same actual scores. -/
theorem gammaRate_unifiedConstant_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
     letI := isProbabilityMeasure_gammaMeasure ha hr
   unifiedEfficiencyConstant (gammaRateScore a r ha hr) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (r^2/a) := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  exact gamma_samplingConstant_of_fisher _ ha hr (gammaRateScore_fisher ha hr)

theorem gammaScale_unifiedConstant_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
     letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
   unifiedEfficiencyConstant (gammaScaleScore a b ha hb) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (b^2/a) := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
  exact gamma_samplingConstant_of_fisher _ ha hb (gammaScaleScore_fisher ha hb)

theorem gammaMean_unifiedConstant_one {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
     letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha hm)
   unifiedEfficiencyConstant (gammaMeanScore a m ha hm) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (m^2/a) := by
  letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha hm)
  exact gamma_samplingConstant_of_fisher _ ha hm (gammaMeanScore_fisher ha hm)

theorem exponentialRate_privateConstant {r : ℝ} (hr : 0 < r) :
     letI := isProbabilityMeasure_expMeasure hr
   privateEfficiencyConstant (exponentialRateScore r hr) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (Real.exp 2*r^2/2) := by
  simpa only [expMeasure, exponentialRateScore, mul_one, Real.Gamma_one, one_pow, Real.one_rpow,
    mul_comm (r^2)] using gammaRate_privateConstant zero_lt_one hr

theorem exponentialMean_privateConstant {m : ℝ} (hm : 0 < m) :
     letI := isProbabilityMeasure_expMeasure (inv_pos.mpr hm)
   privateEfficiencyConstant (exponentialMeanScore m hm) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (Real.exp 2*m^2/2) := by
  simpa only [expMeasure, exponentialMeanScore, mul_one, Real.Gamma_one, one_pow, Real.one_rpow,
    mul_comm (m^2)] using gammaScale_privateConstant zero_lt_one hm

theorem exponentialRate_unifiedConstant_one {r : ℝ} (hr : 0 < r) :
     letI := isProbabilityMeasure_expMeasure hr
   unifiedEfficiencyConstant (exponentialRateScore r hr) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (r^2) := by
  simpa only [expMeasure, exponentialRateScore, div_one] using gammaRate_unifiedConstant_one zero_lt_one hr

theorem exponentialMean_unifiedConstant_one {m : ℝ} (hm : 0 < m) :
     letI := isProbabilityMeasure_expMeasure (inv_pos.mpr hm)
   unifiedEfficiencyConstant (exponentialMeanScore m hm) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (m^2) := by
  simpa only [expMeasure, exponentialMeanScore, div_one] using gammaScale_unifiedConstant_one zero_lt_one hm


private theorem gamma_constant_transport {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Score μ 1) (t : Score ν 1)
    (hμ : μ = ν) (hf : s.toFun = t.toFun) (W : Matrix (Fin 1) (Fin 1) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
  subst ν
  have he : s = t := by cases s; cases t; cases hf; rfl
  rw [he]

theorem gammaRateDQM_unifiedConstant {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain)
    (W : Matrix (Fin 1) (Fin 1) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := isProbabilityMeasure_gammaMeasure ha (θ.property)
    unifiedEfficiencyConstant ((gammaRateDQM a ha).score θ) W hβ =
      unifiedEfficiencyConstant (gammaRateScore a (θ.val 0) ha θ.property) W hβ := by
  letI := isProbabilityMeasure_gammaMeasure ha (θ.property)
  exact gamma_constant_transport _ _ (gammaRateDQM_law ha θ.val) (gammaRateDQM_score ha θ) W hβ

theorem gammaRateDQM_privateConstant {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    privateEfficiencyConstant ((gammaRateDQM a ha).score θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal ((θ.val 0)^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) := by
  letI := isProbabilityMeasure_gammaMeasure ha (θ.property)
  rw [← unifiedEfficiencyConstant_zero, gammaRateDQM_unifiedConstant,
    unifiedEfficiencyConstant_zero, gammaRate_privateConstant ha θ.property]

theorem gammaScaleDQM_unifiedConstant {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain)
    (W : Matrix (Fin 1) (Fin 1) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr θ.property)
    unifiedEfficiencyConstant ((gammaScaleDQM a ha).score θ) W hβ =
      unifiedEfficiencyConstant (gammaScaleScore a (θ.val 0) ha θ.property) W hβ := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr θ.property)
  exact gamma_constant_transport _ _ (gammaScaleDQM_law ha θ.val) (gammaScaleDQM_score ha θ) W hβ

theorem gammaScaleDQM_privateConstant {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    privateEfficiencyConstant ((gammaScaleDQM a ha).score θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal ((θ.val 0)^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr θ.property)
  rw [← unifiedEfficiencyConstant_zero, gammaScaleDQM_unifiedConstant,
    unifiedEfficiencyConstant_zero, gammaScale_privateConstant ha θ.property]

theorem gammaMeanDQM_unifiedConstant {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain)
    (W : Matrix (Fin 1) (Fin 1) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha θ.property)
    unifiedEfficiencyConstant ((gammaMeanDQM a ha).score θ) W hβ =
      unifiedEfficiencyConstant (gammaMeanScore a (θ.val 0) ha θ.property) W hβ := by
  letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha θ.property)
  exact gamma_constant_transport _ _ (gammaMeanDQM_law ha θ.val) (gammaMeanDQM_score ha θ) W hβ

theorem gammaMeanDQM_privateConstant {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    privateEfficiencyConstant ((gammaMeanDQM a ha).score θ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal ((θ.val 0)^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) := by
  letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha θ.property)
  rw [← unifiedEfficiencyConstant_zero, gammaMeanDQM_unifiedConstant,
    unifiedEfficiencyConstant_zero, gammaMean_privateConstant ha θ.property]

section UnifiedRisk
variable {a : ℝ} (ha : 0 < a) (θ₀ : gammaPositiveDomain)
    (W : E 1 →L[ℝ] E 1) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β))
include hW hρ hR hbudget hradius hshare

/-- Full actual-law local minimax limit in rate coordinates, including both endpoints. -/
theorem gammaRate_local_minimax_tendsto :
    letI := isProbabilityMeasure_gammaMeasure ha (θ₀.property)
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => gammaMeasure a (θ 0)) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (gammaRateScore a (θ₀.val 0) ha θ₀.property)
        (operatorMatrix 1 W) hβ)) := by
  letI := isProbabilityMeasure_gammaMeasure ha (θ₀.property)
  have hh := (gammaRateDQM a ha).unifiedLocal_minimax_tendsto θ₀
    (gammaRateDQM_densityL1_contDiff ha) W hW (gammaRateDQM_fisher_posDef ha θ₀)
    R ρ hρ hR hbudget hradius hβ hshare
  rw [gammaRateDQM_unifiedConstant] at hh
  simpa only [gammaRateDQM_law] using hh

/-- Full actual-law local minimax limit in scale coordinates, including both endpoints. -/
theorem gammaScale_local_minimax_tendsto :
    letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr θ₀.property)
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => gammaMeasure a ((θ 0)⁻¹)) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (gammaScaleScore a (θ₀.val 0) ha θ₀.property)
        (operatorMatrix 1 W) hβ)) := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr θ₀.property)
  have hh := (gammaScaleDQM a ha).unifiedLocal_minimax_tendsto θ₀
    (gammaScaleDQM_densityL1_contDiff ha) W hW (gammaScaleDQM_fisher_posDef ha θ₀)
    R ρ hρ hR hbudget hradius hβ hshare
  rw [gammaScaleDQM_unifiedConstant] at hh
  simpa only [gammaScaleDQM_law] using hh

/-- Full actual-law local minimax limit in mean coordinates, including both endpoints. -/
theorem gammaMean_local_minimax_tendsto :
    letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha θ₀.property)
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => gammaMeasure a (a/(θ 0))) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (gammaMeanScore a (θ₀.val 0) ha θ₀.property)
        (operatorMatrix 1 W) hβ)) := by
  letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha θ₀.property)
  have hh := (gammaMeanDQM a ha).unifiedLocal_minimax_tendsto θ₀
    (gammaMeanDQM_densityL1_contDiff ha) W hW (gammaMeanDQM_fisher_posDef ha θ₀)
    R ρ hρ hR hbudget hradius hβ hshare
  rw [gammaMeanDQM_unifiedConstant] at hh
  simpa only [gammaMeanDQM_law] using hh

/-- All privacy shares for the same actual exponential rate family. -/
theorem exponentialRate_local_minimax_tendsto :
    letI := isProbabilityMeasure_expMeasure (θ₀.property)
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => expMeasure (θ 0)) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (exponentialRateScore (θ₀.val 0) θ₀.property)
        (operatorMatrix 1 W) hβ)) := by
  simpa only [expMeasure, exponentialRateScore] using
    gammaRate_local_minimax_tendsto zero_lt_one θ₀ W hW R ρ hρ hR hbudget hradius hβ hshare

/-- All privacy shares for the same actual exponential mean family. -/
theorem exponentialMean_local_minimax_tendsto :
    letI := isProbabilityMeasure_expMeasure (inv_pos.mpr θ₀.property)
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (fun θ : E 1 => expMeasure ((θ 0)⁻¹)) id n (ρ n) W
        {θ | ∃ u : E 1, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (exponentialMeanScore (θ₀.val 0) θ₀.property)
        (operatorMatrix 1 W) hβ)) := by
  simpa only [expMeasure, exponentialMeanScore] using
    gammaScale_local_minimax_tendsto zero_lt_one θ₀ W hW R ρ hρ hR hbudget hradius hβ hshare

end UnifiedRisk

section PrivacyRisk
variable {a : ℝ} (ha : 0 < a) (θ₀ : gammaPositiveDomain)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ)*ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ)/privacyLocalRate n (ρ n)) atTop (𝓝 0))

include ha hρ hR hratio hτ hlocal

/-- The numerical privacy constant is the limit over all private sample mechanisms. -/
theorem gammaRate_private_minimax_tendsto :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (fun θ : E 1 => gammaMeasure a (θ 0)) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((θ₀.val 0)^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))))) := by
  have hh := (gammaRateDQM a ha).privateLocal_minimax_tendsto_of_C1 θ₀
    (gammaRateDQM_densityL1_contDiff ha) (ContinuousLinearMap.id ℝ (E 1)) (by
      constructor
      · simp only [ContinuousLinearMap.adjoint_id]
      · intro x; exact real_inner_self_nonneg)
    (gammaRateDQM_fisher_posDef ha θ₀) R ρ hρ hR hratio hτ hlocal
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  rw [hid, gammaRateDQM_privateConstant] at hh
  simpa only [gammaRateDQM_law] using hh

/-- The numerical privacy constant is the limit over all private sample mechanisms. -/
theorem gammaScale_private_minimax_tendsto :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (fun θ : E 1 => gammaMeasure a ((θ 0)⁻¹)) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((θ₀.val 0)^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))))) := by
  have hh := (gammaScaleDQM a ha).privateLocal_minimax_tendsto_of_C1 θ₀
    (gammaScaleDQM_densityL1_contDiff ha) (ContinuousLinearMap.id ℝ (E 1)) (by
      constructor
      · simp only [ContinuousLinearMap.adjoint_id]
      · intro x; exact real_inner_self_nonneg)
    (gammaScaleDQM_fisher_posDef ha θ₀) R ρ hρ hR hratio hτ hlocal
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  rw [hid, gammaScaleDQM_privateConstant] at hh
  simpa only [gammaScaleDQM_law] using hh

/-- The numerical privacy constant is the limit over all private sample mechanisms. -/
theorem gammaMean_private_minimax_tendsto :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (fun θ : E 1 => gammaMeasure a (a/(θ 0))) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((θ₀.val 0)^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))))) := by
  have hh := (gammaMeanDQM a ha).privateLocal_minimax_tendsto_of_C1 θ₀
    (gammaMeanDQM_densityL1_contDiff ha) (ContinuousLinearMap.id ℝ (E 1)) (by
      constructor
      · simp only [ContinuousLinearMap.adjoint_id]
      · intro x; exact real_inner_self_nonneg)
    (gammaMeanDQM_fisher_posDef ha θ₀) R ρ hρ hR hratio hτ hlocal
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  rw [hid, gammaMeanDQM_privateConstant] at hh
  simpa only [gammaMeanDQM_law] using hh

/-- The original scale-parametrized experiment with mean target a*b, retaining
its original parameter windows rather than changing them to mean windows. -/
theorem gammaScale_meanTarget_private_minimax_tendsto :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (fun θ : E 1 => gammaMeasure a (θ 0)⁻¹) (fun θ => a • θ) n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal ((a*(θ₀.val 0))^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))))) := by
  let B : E 1 →L[ℝ] E 1 := a • ContinuousLinearMap.id ℝ (E 1)
  have hId : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    constructor
    · simp only [ContinuousLinearMap.adjoint_id]
    · intro x; exact real_inner_self_nonneg
  have hh := (gammaScaleDQM a ha).privateLocal_minimax_tendsto_of_C1 θ₀
    (gammaScaleDQM_densityL1_contDiff ha) (pullbackWeight B (ContinuousLinearMap.id ℝ (E 1)))
    (pullbackWeight_positiveSemidefinite B hId) (gammaScaleDQM_fisher_posDef ha θ₀)
    R ρ hρ hR hratio hτ hlocal
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  have hw : pullbackWeight B (ContinuousLinearMap.id ℝ (E 1)) =
      a^2 • ContinuousLinearMap.id ℝ (E 1) := by
    ext x i
    simp [B, pullbackWeight, pow_two, mul_assoc]
  rw [hw, map_smul, hid, privateEfficiencyConstant_smul_weight _ _ (sq_nonneg a),
    gammaScaleDQM_privateConstant, ← ENNReal.ofReal_mul (sq_nonneg a)] at hh
  have hc : a^2*((θ₀.val 0)^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a))) =
      (a*(θ₀.val 0))^2*Real.exp (2*a)*Real.Gamma a^2/(2*a^(2*a)) := by ring
  rw [hc] at hh
  simp_rw [gammaScaleDQM_law] at hh
  have he (n : ℕ) := privateMinimaxRisk_affine (fun θ : E 1 => gammaMeasure a (θ 0)⁻¹)
    B hId (0 : E 1) n (ρ n) (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))
  simp only [B, zero_add, smul_apply, ContinuousLinearMap.id_apply, hw] at he
  simp_rw [he]
  exact hh

end PrivacyRisk

section ExponentialRisk
variable (θ₀ : gammaPositiveDomain) (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ)*ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ)/privacyLocalRate n (ρ n)) atTop (𝓝 0))

include hρ hR hratio hτ hlocal

/-- The exponential rate row, for the actual iid exponential experiment. -/
theorem exponentialRate_private_minimax_tendsto :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (fun θ : E 1 => expMeasure (θ 0)) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp 2*(θ₀.val 0)^2/2))) := by
  simpa only [expMeasure, mul_one, Real.Gamma_one, one_pow, Real.one_rpow,
    mul_comm ((θ₀.val 0)^2)] using
    gammaRate_private_minimax_tendsto zero_lt_one θ₀ R ρ hρ hR hratio hτ hlocal

/-- The exponential mean row, for the actual iid exponential experiment. -/
theorem exponentialMean_private_minimax_tendsto :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (fun θ : E 1 => expMeasure ((θ 0)⁻¹)) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp 2*(θ₀.val 0)^2/2))) := by
  simpa only [expMeasure, mul_one, Real.Gamma_one, one_pow, Real.one_rpow,
    mul_comm ((θ₀.val 0)^2)] using
    gammaScale_private_minimax_tendsto zero_lt_one θ₀ R ρ hρ hR hratio hτ hlocal

end ExponentialRisk
end FormalDP
