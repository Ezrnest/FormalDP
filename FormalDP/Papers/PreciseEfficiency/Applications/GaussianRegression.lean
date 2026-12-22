import FormalDP.Statistics.Models.GaussianRegression
import FormalDP.Papers.PreciseEfficiency.Efficiency.Local
import FormalDP.Papers.PreciseEfficiency.Reductions.Spherical

/-!
# Gaussian regression at every local center

`tab:glm-regime-constants`, `subsec:regression-explicit-constants`:
known positive noise variance, standard Gaussian design, exact constants and
original-window local minimax limits. The joint regularity and residual-score
law are proved in the model library.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
local notation "M" => gaussianRegressionDQM hσ (stdGaussian (E p)) IsGaussian.memLp_two_id
local notation "S" => DQMDensityModel.score (gaussianRegressionDQM hσ (stdGaussian (E p)) IsGaussian.memLp_two_id)
local notation "μ" => gaussianRegressionLaw (stdGaussian (E p)) σ

/-- Positive Fisher energy at every center. -/
theorem gaussianRegression_secondMoment_pos (hp : 0 < p) (θ : (Set.univ : Set (E p))) :
    0 < ∫ z, ‖(S θ).toFun z‖^2 ∂(gaussianRegressionReference (stdGaussian (E p))).withDensity
      (fun z => (M).density θ.val z) := by
  change 0 < ∫ z, ‖(S θ).toFun z‖^2 ∂μ θ.val
  rw [gaussianRegressionDQM_secondMoment hσ θ]
  exact mul_pos (Nat.cast_pos.mpr hp) (sq_pos_of_pos (inv_pos.mpr hσ))

/-- Gaussian linear regression privacy constant πσ²p³/(Eχ_p)². -/
theorem gaussianRegression_privateConstant (hp : 0 < p) (θ : (Set.univ : Set (E p))) :
    privateEfficiencyConstant (S θ) (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (Real.pi*σ^2*(p : ℝ)^3/(∫ x : E p, ‖x‖ ∂stdGaussian (E p))^2) := by
  rw [spherical_privateEfficiencyConstant _ (gaussianRegressionDQM_isSpherical hσ θ)
    (gaussianRegression_secondMoment_pos hσ hp θ)]
  change ENNReal.ofReal (2*(p : ℝ)^3/(∫ z, ‖(S θ).toFun z‖ ∂μ θ.val)^2) = _
  rw [gaussianRegressionDQM_norm_mean hσ θ, mul_pow, mul_pow, standardNormal_abs_mean_sq]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv]
  ring

/-- Sampling endpoint pσ². -/
theorem gaussianRegression_samplingConstant (hp : 0 < p) (θ : (Set.univ : Set (E p))) :
    unifiedEfficiencyConstant (S θ) (1 : Matrix (Fin p) (Fin p) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal ((p : ℝ)*σ^2) := by
  have hI := (gaussianRegressionDQM_isSpherical hσ θ).fisherMatrix_posDef
    (gaussianRegression_secondMoment_pos hσ hp θ)
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ Matrix.PosSemidef.one hI,
    gaussianRegressionDQM_fisher hσ hp θ, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) =
      (1 : Matrix (Fin p) (Fin p) ℝ) := LinearMap.toMatrix_id _
  rw [hid, finiteInverseLoss_smul_information _ Matrix.PosDef.one (by positivity)]
  simp [finiteInverseLoss, inv_one, mul_comm]

/-- Unique interior threshold and the exact attained variational constant. -/
theorem gaussianRegression_clipped_optimum (hp : 0 < p) (θ : (Set.univ : Set (E p)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (t : ℝ) (ht : 0 < t),
      (∫ z, max (‖(S θ).toFun z‖/t-1) 0 ∂μ θ.val) = 2*(p : ℝ)*(1-β)/β ∧
      unifiedEfficiencyConstant (S θ) (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le,hβ1.le⟩ =
        ENNReal.ofReal (β*(p : ℝ)^2/(∫ z, ‖(S θ).toFun z‖*min ‖(S θ).toFun z‖ t ∂μ θ.val)) ∧
      extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
        (unifiedStatisticInformation (S θ) (clippedScoreStatistic (S θ) t ht) ⟨hβ0.le,hβ1.le⟩) =
        unifiedEfficiencyConstant (S θ) (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le,hβ1.le⟩ := by
  exact exists_spherical_clipped_optimum (S θ) (gaussianRegressionDQM_isSpherical hσ θ)
    (gaussianRegression_secondMoment_pos hσ hp θ) hβ0 hβ1

/-- Every original admissible window, privacy share, center and PSD loss. -/
theorem gaussianRegression_local_minimax_tendsto (hp : 0 < p) (θ₀ : E p)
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
      privateMinimaxRisk (gaussianRegressionLaw (stdGaussian (E p)) σ) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (S ⟨θ₀,Set.mem_univ _⟩) (operatorMatrix p W) hβ)) := by
  have hI := (gaussianRegressionDQM_isSpherical hσ ⟨θ₀,Set.mem_univ _⟩).fisherMatrix_posDef
    (gaussianRegression_secondMoment_pos hσ hp ⟨θ₀,Set.mem_univ _⟩)
  have hh := (M).unifiedLocal_minimax_tendsto ⟨θ₀,Set.mem_univ _⟩
    (gaussianRegressionDQM_densityL1_contDiff hσ _ _).contDiffOn W hW hI R ρ hρ hR hbudget hradius hβ hshare
  have hl (θ : E p) := gaussianRegressionDQM_law hσ (stdGaussian (E p)) IsGaussian.memLp_two_id
    (⟨θ,Set.mem_univ _⟩ : (Set.univ : Set (E p)))
  simpa only [hl] using hh


/-- The displayed threshold is unique, not just a stationary candidate. -/
theorem gaussianRegression_unique_threshold (hp : 0 < p) (θ : (Set.univ : Set (E p)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! t : ℝ, 0 < t ∧ (∫ z, max (‖(S θ).toFun z‖/t-1) 0 ∂μ θ.val) =
      2*(p : ℝ)*(1-β)/β := by
  exact existsUnique_radial_threshold_of_secondMoment (S θ).memLp.norm
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (gaussianRegression_secondMoment_pos hσ hp θ)
    (div_pos (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hp)) (sub_pos.mpr hβ1)) hβ0)

/-- Spatial signs attain the privacy endpoint at every regression center. -/
theorem gaussianRegression_direction_optimal (hp : 0 < p) (θ : (Set.univ : Set (E p))) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation (S θ) (directionStatistic (S θ))
        (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      privateEfficiencyConstant (S θ) (1 : Matrix (Fin p) (Fin p) ℝ) :=
  directionStatistic_private_optimal _ (gaussianRegressionDQM_isSpherical hσ θ)
    (gaussianRegression_secondMoment_pos hσ hp θ)

end FormalDP
