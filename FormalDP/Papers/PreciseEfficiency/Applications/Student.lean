import FormalDP.Statistics.Models.Student.Regularity
import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax
import FormalDP.Papers.PreciseEfficiency.Reductions.Spherical
import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information

/-!
# Student and multivariate Cauchy score constants

The original Student probability law yields the privacy table constant,
Fisher sampling endpoint, unique interior clipping root and optimal statistic.
The scalar information interval and ν = 1 multivariate Cauchy row are exact
specializations. The proved DQM/L¹-C¹ bridge below connects these same laws
to original-window full-share local minimax and compact relative efficiency.
Manuscript: `tab:exact-constants`, `subsubsec:spherical-location-models`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- The Student row of the privacy table, for the original actual probability law. -/
theorem student_privateConstant (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    letI := studentLocationLaw_probability hp hν hσ θ
    privateEfficiencyConstant (studentScore hp hν hσ θ) (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (ν*σ^2*(p : ℝ)^3/2 *
        (Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2) /
          (Real.Gamma (((p : ℝ)+1)/2)*Real.Gamma ((ν+1)/2)))^2) := by
  letI := studentLocationLaw_probability hp hν hσ θ
  rw [spherical_privateEfficiencyConstant _ (studentScore_isSpherical hp hν hσ θ)
    (studentScore_norm_sq_mean_pos hp hν hσ θ), studentScore_norm_mean hp hν hσ θ]
  congr 1
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hν.le]
  field_simp

/-- Exact Fisher sampling endpoint of the same actual Student score. -/
theorem student_samplingConstant (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    letI := studentLocationLaw_probability hp hν hσ θ
    unifiedEfficiencyConstant (studentScore hp hν hσ θ) (1 : Matrix (Fin p) (Fin p) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      ENNReal.ofReal ((p : ℝ)*σ^2*(ν+(p : ℝ)+2)/(ν+(p : ℝ))) := by
  letI := studentLocationLaw_probability hp hν hσ θ
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ Matrix.PosSemidef.one
    (studentScore_fisher_posDef hp hν hσ θ), studentScore_fisherInformation hp hν hσ θ, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  rw [hid, finiteInverseLoss_smul_information _ Matrix.PosDef.one (by positivity)]
  simp only [finiteInverseLoss, inv_one, one_mul, Matrix.trace_one, Fintype.card_fin]
  congr 1
  field_simp

/-- The original direction statistic attains the privacy endpoint. -/
theorem student_direction_optimal (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    letI := studentLocationLaw_probability hp hν hσ θ
    let s := studentScore hp hν hσ θ
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (directionStatistic s) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) := by
  letI := studentLocationLaw_probability hp hν hσ θ
  exact directionStatistic_private_optimal _ (studentScore_isSpherical hp hν hσ θ)
    (studentScore_norm_sq_mean_pos hp hν hσ θ)

/-- Unique positive threshold under the original Fisher-integrable shape condition. -/
theorem student_existsUnique_clipping (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! t : ℝ, 0 < t ∧
      (∫ x, max (‖studentScoreValue ν σ θ x‖/t-1) 0
        ∂studentLocationLaw ν σ θ) = 2*(p : ℝ)*(1-β)/β := by
  letI := studentLocationLaw_probability hp hν hσ θ
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  exact existsUnique_radial_threshold_of_secondMoment
    (studentScore hp hν hσ θ).memLp.norm
    (Eventually.of_forall fun _ => norm_nonneg _)
    (studentScore_norm_sq_mean_pos hp hν hσ θ) (by positivity)

/-- The root gives the complete interior constant and an actual optimal statistic. -/
theorem student_clipped_optimal (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖studentScoreValue ν σ θ x‖/t-1) 0
      ∂studentLocationLaw ν σ θ) = 2*(p : ℝ)*(1-β)/β) :
    letI := studentLocationLaw_probability hp hν hσ θ
    let s := studentScore hp hν hσ θ
    unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ =
      ENNReal.ofReal (β*(p : ℝ)^2 / (∫ x,
        ‖s.toFun x‖*min ‖s.toFun x‖ t ∂studentLocationLaw ν σ θ)) ∧
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
      unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  letI := studentLocationLaw_probability hp hν hσ θ
  exact ⟨spherical_unifiedEfficiencyConstant _ (studentScore_isSpherical hp hν hσ θ)
      (studentScore_norm_sq_mean_pos hp hν hσ θ) hβ0 hβ1 ht htail,
    clippedScoreStatistic_unified_optimal _ (studentScore_isSpherical hp hν hσ θ)
      (studentScore_norm_sq_mean_pos hp hν hσ θ) hβ0 hβ1 ht htail⟩


/-- The one-dimensional Student privacy constant in the manuscript parameterization. -/
theorem student_oneDimensional_privateConstant {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E 1) :
    letI := studentLocationLaw_probability (by norm_num : 0 < 1) hν hσ θ
    privateEfficiencyConstant (studentScore (p := 1) (by norm_num) hν hσ θ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (ν*Real.pi*σ^2/2 * (Real.Gamma (ν/2)/Real.Gamma ((ν+1)/2))^2) := by
  rw [student_privateConstant]
  norm_num only [Nat.cast_one, one_pow, mul_one, show (1+1 : ℝ)/2 = 1 by norm_num,
    Real.Gamma_one, Real.Gamma_one_half_eq, one_mul]
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_nonneg, div_pow]
  ring

/-- The multivariate Cauchy row is the ν = 1 Student model with the same scale. -/
theorem multivariateCauchy_privateConstant (hp : 0 < p) {σ : ℝ}
    (hσ : 0 < σ) (θ : E p) :
    letI := studentLocationLaw_probability hp (by norm_num : (0 : ℝ) < 1) hσ θ
    privateEfficiencyConstant (studentScore hp (by norm_num : (0 : ℝ) < 1) hσ θ)
      (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (Real.pi*σ^2*(p : ℝ)^3/2 *
        (Real.Gamma ((p : ℝ)/2)/Real.Gamma (((p : ℝ)+1)/2))^2) := by
  rw [student_privateConstant]
  norm_num only [one_mul, show (1+1 : ℝ)/2 = 1 by norm_num,
    Real.Gamma_one, Real.Gamma_one_half_eq, mul_one]
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_nonneg, div_pow]
  ring


/-- The complete scalar information interval, including both endpoints. -/
theorem student_oneDimensional_informationRegion {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E 1) (J : Matrix (Fin 1) (Fin 1) ℝ) :
    letI := studentLocationLaw_probability (by norm_num : 0 < 1) hν hσ θ
    J ∈ diameterMatrixInformationRegion (studentScore (p := 1) (by norm_num) hν hσ θ) ↔
      J 0 0 ∈ Set.Icc 0 ((Real.Gamma ((ν+1)/2) /
        (σ*Real.sqrt ν*Real.sqrt Real.pi*Real.Gamma (ν/2)))^2) := by
  letI := studentLocationLaw_probability (by norm_num : 0 < 1) hν hσ θ
  have hn (x : E 1) : |x 0| = ‖x‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [oneDimensional_diameterInformationRegion_iff]
  simp_rw [hn]
  rw [studentScore_norm_mean]
  norm_num only [Nat.cast_one, show (1+1 : ℝ)/2 = 1 by norm_num, Real.Gamma_one,
    Real.Gamma_one_half_eq, one_mul]
  convert! Iff.rfl using 2
  congr 1
  ring

/-- Exact transport from the constructed DQM representation to the same actual score. -/
theorem studentDQM_unifiedConstant (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ)
    (θ : Set.univ (α := E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := studentLocationLaw_probability hp hν hσ θ.val
    unifiedEfficiencyConstant ((studentDQM hp hν hσ).score θ) W hβ =
      unifiedEfficiencyConstant (studentScore hp hν hσ θ.val) W hβ := by
  letI := studentLocationLaw_probability hp hν hσ θ.val
  have htransport {μ ν : Measure (E p)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Score μ p) (t : Score ν p) (he : μ = ν) (hf : s.toFun = t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have hh : s = t := by cases s; cases t; cases hf; rfl
    rw [hh]
  exact htransport _ _ (studentDQM_law hp hν hσ θ)
    (studentDQM_score hp hν hσ θ)

/-- All shares, actual laws, PSD losses and every original admissible affine window. -/
theorem student_local_minimax_tendsto (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ₀ : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    letI := studentLocationLaw_probability hp hν hσ θ₀
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (studentLocationLaw ν σ) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (studentScore hp hν hσ θ₀)
        (operatorMatrix p W) hβ)) := by
  letI := studentLocationLaw_probability hp hν hσ θ₀
  have hh := (studentDQM hp hν hσ).unifiedLocal_minimax_tendsto ⟨θ₀, Set.mem_univ _⟩
    (studentDQM_densityL1_contDiff hp hν hσ).contDiffOn W hW
    (studentDQM_fisher_posDef hp hν hσ _) R ρ hρ hR hbudget hradius hβ hshare
  rw [studentDQM_unifiedConstant hp hν hσ] at hh
  have hlaw (θ : E p) : volume.withDensity
      (fun x => ((studentDQM hp hν hσ).density θ x : ℝ≥0∞)) =
      studentLocationLaw ν σ θ := studentDensity_law hp hν hσ θ
  simpa only [hlaw] using hh

/-- Privacy table constant as an actual local minimax limit in common-variance units. -/
theorem student_local_private_minimax_tendsto (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ₀ : E p)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (studentLocationLaw ν σ) id n (ρ n) (ContinuousLinearMap.id ℝ (E p))
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal (ν*σ^2*(p : ℝ)^3/2 *
        (Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2) /
          (Real.Gamma (((p : ℝ)+1)/2)*Real.Gamma ((ν+1)/2)))^2))) := by
  letI := studentLocationLaw_probability hp hν hσ θ₀
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hh := student_local_minimax_tendsto hp hν hσ θ₀ _ hw
    R ρ hρ hR hbudget hradius (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) hshare
  rwa [hid, unifiedEfficiencyConstant_zero, student_privateConstant] at hh

/-- Compact relative efficiency, including nonzero singular PSD losses. -/
theorem student_compact_relative_tendsto (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hregular : K = closure (interior K))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => (studentDQM hp hν hσ).compactRelativeMinimaxRisk K W hβ ρ n)
      atTop (𝓝 1) :=
  (studentDQM hp hν hσ).compactRelativeMinimax_tendsto
    (studentDQM_densityL1_contDiff hp hν hσ).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => studentDQM_fisher_posDef hp hν hσ θ)
    ((studentDQM_injOn hp hν hσ).mono (Set.subset_univ K))
    (studentDQM_fisher_continuous hp hν hσ).continuousOn ρ hρ hbudget hshare

/-- The table constant in the original privacy-rate normalization and window. -/
theorem student_private_minimax_tendsto (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ₀ : E p)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ)*ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ)/privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (studentLocationLaw ν σ) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E p))
        (localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal (ν*σ^2*(p : ℝ)^3/2 *
        (Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2) /
          (Real.Gamma (((p : ℝ)+1)/2)*Real.Gamma ((ν+1)/2)))^2))) := by
  letI := studentLocationLaw_probability hp hν hσ θ₀
  have hh := (studentDQM hp hν hσ).privateLocal_minimax_tendsto_of_C1
    ⟨θ₀, Set.mem_univ _⟩ (studentDQM_densityL1_contDiff hp hν hσ).contDiffOn
    (ContinuousLinearMap.id ℝ (E p)) (by
      constructor
      · simp only [ContinuousLinearMap.adjoint_id]
      · intro x; exact real_inner_self_nonneg)
    (studentDQM_fisher_posDef hp hν hσ _) R ρ hρ hR hratio hτ hlocal
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  rw [hid, ← unifiedEfficiencyConstant_zero, studentDQM_unifiedConstant,
    unifiedEfficiencyConstant_zero, student_privateConstant] at hh
  have hlaw (θ : E p) : volume.withDensity
      (fun x => ((studentDQM hp hν hσ).density θ x : ℝ≥0∞)) =
      studentLocationLaw ν σ θ := studentDensity_law hp hν hσ θ
  simpa only [hlaw] using hh


/-- The scalar Student table constant is the original-window actual minimax limit. -/
theorem student_oneDimensional_private_minimax_tendsto {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ₀ : E 1)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ)*ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ)/privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (studentLocationLaw ν σ) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal (ν*Real.pi*σ^2/2 * (Real.Gamma (ν/2)/Real.Gamma ((ν+1)/2))^2))) := by
  have hh := student_private_minimax_tendsto (by norm_num : 0 < 1) hν hσ θ₀ R ρ hρ hR hratio hτ hlocal
  have he := (student_privateConstant (by norm_num : 0 < 1) hν hσ θ₀).symm.trans
    (student_oneDimensional_privateConstant hν hσ θ₀)
  rwa [he] at hh

/-- The multivariate Cauchy table row as an actual risk limit, with no observation moments. -/
theorem multivariateCauchy_private_minimax_tendsto (hp : 0 < p) {σ : ℝ}
    (hσ : 0 < σ) (θ₀ : E p)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ)*ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ)/privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (studentLocationLaw 1 σ) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E p))
        (localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal (Real.pi*σ^2*(p : ℝ)^3/2 *
        (Real.Gamma ((p : ℝ)/2)/Real.Gamma (((p : ℝ)+1)/2))^2))) := by
  have hh := student_private_minimax_tendsto hp (by norm_num : (0 : ℝ) < 1) hσ θ₀ R ρ hρ hR hratio hτ hlocal
  have he := (student_privateConstant hp (by norm_num : (0 : ℝ) < 1) hσ θ₀).symm.trans
    (multivariateCauchy_privateConstant hp hσ θ₀)
  rwa [he] at hh

end FormalDP
