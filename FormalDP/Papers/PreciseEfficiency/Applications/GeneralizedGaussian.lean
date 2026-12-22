import FormalDP.Statistics.Models.GeneralizedGaussian.Regularity
import FormalDP.Papers.PreciseEfficiency.Efficiency.Compact.Minimax
import FormalDP.Papers.PreciseEfficiency.Reductions.Spherical
import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information

/-!
# Generalized Gaussian score geometry and constants

The generalized Gaussian rows of `tab:exact-constants` and
`subsubsec:spherical-location-models`: actual score-radius moments give the
privacy endpoint, sampling endpoint and unique optimal clipping threshold.
The shape range is exactly α > max 0 (1 − p/2). These fixed-model optimization
results are connected below to proved DQM/L¹-C¹ regularity and the actual
original-sample minimax risk on every admissible affine window.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Privacy constant in the original scale b, for the actual normalized law. -/
theorem generalizedGaussian_privateConstant (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    letI := generalizedGaussianLocationLaw_probability hp hb hα θ
    privateEfficiencyConstant (generalizedGaussianScore hp hb hα hF θ)
      (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (2*(p : ℝ)^3*b^2*Real.Gamma ((p : ℝ)/α)^2 /
        (α^2*Real.Gamma (((p : ℝ)+α-1)/α)^2)) := by
  letI := generalizedGaussianLocationLaw_probability hp hb hα θ
  rw [spherical_privateEfficiencyConstant _ (generalizedGaussianScore_isSpherical hp hb hα hF θ)
    (generalizedGaussianScore_norm_sq_mean_pos hp hb hα hF θ),
    generalizedGaussianScore_norm_mean hp hb hα hF θ]
  congr 1
  field_simp

/-- The original direction statistic attains the privacy endpoint. -/
theorem generalizedGaussian_direction_optimal (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    letI := generalizedGaussianLocationLaw_probability hp hb hα θ
    let s := generalizedGaussianScore hp hb hα hF θ
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (directionStatistic s) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) := by
  letI := generalizedGaussianLocationLaw_probability hp hb hα θ
  exact directionStatistic_private_optimal _ (generalizedGaussianScore_isSpherical hp hb hα hF θ)
    (generalizedGaussianScore_norm_sq_mean_pos hp hb hα hF θ)

/-- Sampling endpoint obtained from the same score and its exact Fisher matrix. -/
theorem generalizedGaussian_samplingConstant (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    letI := generalizedGaussianLocationLaw_probability hp hb hα θ
    unifiedEfficiencyConstant (generalizedGaussianScore hp hb hα hF θ)
      (1 : Matrix (Fin p) (Fin p) ℝ) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      ENNReal.ofReal ((p : ℝ)^2*b^2*Real.Gamma ((p : ℝ)/α) /
        (α^2*Real.Gamma (((p : ℝ)+2*α-2)/α))) := by
  letI := generalizedGaussianLocationLaw_probability hp hb hα θ
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hg1 := Real.Gamma_pos_of_pos (div_pos hF hα)
  have hg2 := Real.Gamma_pos_of_pos (div_pos hp' hα)
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ Matrix.PosSemidef.one
    (generalizedGaussianScore_fisher_posDef hp hb hα hF θ),
    generalizedGaussianScore_fisherInformation hp hb hα hF θ, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  rw [hid, finiteInverseLoss_smul_information _ Matrix.PosDef.one (by positivity)]
  simp only [finiteInverseLoss, inv_one, one_mul, Matrix.trace_one, Fintype.card_fin]
  congr 1
  field_simp

/-- Unique positive threshold under the original Fisher-integrable shape condition. -/
theorem generalizedGaussian_existsUnique_clipping (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! t : ℝ, 0 < t ∧
      (∫ x, max (‖generalizedGaussianScoreValue b α θ x‖/t-1) 0
        ∂generalizedGaussianLocationLaw b α θ) = 2*(p : ℝ)*(1-β)/β := by
  letI := generalizedGaussianLocationLaw_probability hp hb hα θ
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  exact existsUnique_radial_threshold_of_secondMoment
    (generalizedGaussianScore hp hb hα hF θ).memLp.norm
    (Eventually.of_forall fun _ => norm_nonneg _)
    (generalizedGaussianScore_norm_sq_mean_pos hp hb hα hF θ) (by positivity)

/-- The root gives the complete interior constant and an actual optimal statistic. -/
theorem generalizedGaussian_clipped_optimal (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖generalizedGaussianScoreValue b α θ x‖/t-1) 0
      ∂generalizedGaussianLocationLaw b α θ) = 2*(p : ℝ)*(1-β)/β) :
    letI := generalizedGaussianLocationLaw_probability hp hb hα θ
    let s := generalizedGaussianScore hp hb hα hF θ
    unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ =
      ENNReal.ofReal (β*(p : ℝ)^2 / (∫ x,
        ‖s.toFun x‖*min ‖s.toFun x‖ t ∂generalizedGaussianLocationLaw b α θ)) ∧
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
      unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  letI := generalizedGaussianLocationLaw_probability hp hb hα θ
  exact ⟨spherical_unifiedEfficiencyConstant _ (generalizedGaussianScore_isSpherical hp hb hα hF θ)
      (generalizedGaussianScore_norm_sq_mean_pos hp hb hα hF θ) hβ0 hβ1 ht htail,
    clippedScoreStatistic_unified_optimal _ (generalizedGaussianScore_isSpherical hp hb hα hF θ)
      (generalizedGaussianScore_norm_sq_mean_pos hp hb hα hF θ) hβ0 hβ1 ht htail⟩

/-- The scalar table row, with precisely α > 1/2. -/
theorem generalizedGaussian_oneDimensional_privateConstant {b α : ℝ}
    (hb : 0 < b) (hα : 1/2 < α) (θ : E 1) :
    let ha : 0 < α := by linarith
    let hf : 0 < ((1 : ℕ) : ℝ)+2*α-2 := by norm_num; linarith
    letI := generalizedGaussianLocationLaw_probability (by norm_num : 0 < 1) hb ha θ
    privateEfficiencyConstant (generalizedGaussianScore (p := 1) (by norm_num) hb ha hf θ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (2*b^2*Real.Gamma (1/α)^2/α^2) := by
  dsimp only
  rw [generalizedGaussian_privateConstant]
  have ha : α ≠ 0 := ne_of_gt (by linarith : 0 < α)
  norm_num only [Nat.cast_one, one_pow, mul_one, one_mul]
  rw [show 1+α-1 = α by ring, div_self ha, Real.Gamma_one]
  simp

/-- The full scalar information interval, with both endpoints included. -/
theorem generalizedGaussian_oneDimensional_informationRegion {b α : ℝ}
    (hb : 0 < b) (hα : 1/2 < α) (θ : E 1) (J : Matrix (Fin 1) (Fin 1) ℝ) :
    let ha : 0 < α := by linarith
    let hf : 0 < ((1 : ℕ) : ℝ)+2*α-2 := by norm_num; linarith
    letI := generalizedGaussianLocationLaw_probability (by norm_num : 0 < 1) hb ha θ
    J ∈ diameterMatrixInformationRegion (generalizedGaussianScore (p := 1) (by norm_num) hb ha hf θ) ↔
      J 0 0 ∈ Set.Icc 0 ((α/(2*b*Real.Gamma (1/α)))^2) := by
  dsimp only
  let ha : 0 < α := by linarith
  let hf : 0 < ((1 : ℕ) : ℝ)+2*α-2 := by norm_num; linarith
  letI := generalizedGaussianLocationLaw_probability (by norm_num : 0 < 1) hb ha θ
  have hn (x : E 1) : |x 0| = ‖x‖ := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [oneDimensional_diameterInformationRegion_iff]
  simp_rw [hn]
  rw [generalizedGaussianScore_norm_mean]
  norm_num only [Nat.cast_one]
  rw [show 1+α-1 = α by ring, div_self ha.ne', Real.Gamma_one, mul_one]
  convert! Iff.rfl using 2
  congr 1
  ring

/-- Exact transport from the constructed DQM representation to the same actual score. -/
theorem generalizedGaussianDQM_unifiedConstant (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2)
    (θ : Set.univ (α := E p)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    letI := generalizedGaussianLocationLaw_probability hp hb ha θ.val
    unifiedEfficiencyConstant ((generalizedGaussianDQM hp hb ha hF).score θ) W hβ =
      unifiedEfficiencyConstant (generalizedGaussianScore hp hb ha hF θ.val) W hβ := by
  letI := generalizedGaussianLocationLaw_probability hp hb ha θ.val
  have htransport {μ ν : Measure (E p)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Score μ p) (t : Score ν p) (he : μ = ν) (hf : s.toFun = t.toFun) :
      unifiedEfficiencyConstant s W hβ = unifiedEfficiencyConstant t W hβ := by
    subst ν
    have hh : s = t := by cases s; cases t; cases hf; rfl
    rw [hh]
  exact htransport _ _ (generalizedGaussianDQM_law hp hb ha hF θ)
    (generalizedGaussianDQM_score hp hb ha hF θ)

/-- All shares, actual laws, PSD losses and every original admissible affine window. -/
theorem generalizedGaussian_local_minimax_tendsto (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ₀ : E p)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    letI := generalizedGaussianLocationLaw_probability hp hb ha θ₀
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (generalizedGaussianLocationLaw b α) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (generalizedGaussianScore hp hb ha hF θ₀)
        (operatorMatrix p W) hβ)) := by
  letI := generalizedGaussianLocationLaw_probability hp hb ha θ₀
  have hh := (generalizedGaussianDQM hp hb ha hF).unifiedLocal_minimax_tendsto ⟨θ₀, Set.mem_univ _⟩
    (generalizedGaussianDQM_densityL1_contDiff hp hb ha hF).contDiffOn W hW
    (generalizedGaussianDQM_fisher_posDef hp hb ha hF _) R ρ hρ hR hbudget hradius hβ hshare
  rw [generalizedGaussianDQM_unifiedConstant hp hb ha hF] at hh
  have hlaw (θ : E p) : volume.withDensity
      (fun x => ((generalizedGaussianDQM hp hb ha hF).density θ x : ℝ≥0∞)) =
      generalizedGaussianLocationLaw b α θ := generalizedGaussianDensity_law hp hb ha θ
  simpa only [hlaw] using hh

/-- Privacy table constant as an actual local minimax limit in common-variance units. -/
theorem generalizedGaussian_local_private_minimax_tendsto (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ₀ : E p)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ)*
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n))⁻¹)*
      privateMinimaxRisk (generalizedGaussianLocationLaw b α) id n (ρ n) (ContinuousLinearMap.id ℝ (E p))
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀+
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2*ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal (2*(p : ℝ)^3*b^2*Real.Gamma ((p : ℝ)/α)^2 /
        (α^2*Real.Gamma (((p : ℝ)+α-1)/α)^2)))) := by
  letI := generalizedGaussianLocationLaw_probability hp hb ha θ₀
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E p)) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [hid]
    exact Matrix.PosSemidef.one
  have hh := generalizedGaussian_local_minimax_tendsto hp hb ha hF θ₀ _ hw
    R ρ hρ hR hbudget hradius (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) hshare
  rwa [hid, unifiedEfficiencyConstant_zero, generalizedGaussian_privateConstant] at hh

/-- Compact relative efficiency, including nonzero singular PSD losses. -/
theorem generalizedGaussian_compact_relative_tendsto (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hregular : K = closure (interior K))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2*ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ)*ρ n/(1+(n : ℝ)*ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n => (generalizedGaussianDQM hp hb ha hF).compactRelativeMinimaxRisk K W hβ ρ n)
      atTop (𝓝 1) :=
  (generalizedGaussianDQM hp hb ha hF).compactRelativeMinimax_tendsto
    (generalizedGaussianDQM_densityL1_contDiff hp hb ha hF).contDiffOn hK hne (Set.subset_univ K) hregular
    hW hW0 hβ (fun θ _ => generalizedGaussianDQM_fisher_posDef hp hb ha hF θ)
    ((generalizedGaussianDQM_injOn hp hb ha hF).mono (Set.subset_univ K))
    (generalizedGaussianDQM_fisher_continuous hp hb ha hF).continuousOn ρ hρ hbudget hshare

/-- The table constant in the original privacy-rate normalization and window. -/
theorem generalizedGaussian_private_minimax_tendsto (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ₀ : E p)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ)*ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ)/privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2)*
      privateMinimaxRisk (generalizedGaussianLocationLaw b α) id n (ρ n)
        (ContinuousLinearMap.id ℝ (E p))
        (localParameterWindow θ₀ (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal (2*(p : ℝ)^3*b^2*Real.Gamma ((p : ℝ)/α)^2 /
        (α^2*Real.Gamma (((p : ℝ)+α-1)/α)^2)))) := by
  letI := generalizedGaussianLocationLaw_probability hp hb ha θ₀
  have hh := (generalizedGaussianDQM hp hb ha hF).privateLocal_minimax_tendsto_of_C1
    ⟨θ₀, Set.mem_univ _⟩ (generalizedGaussianDQM_densityL1_contDiff hp hb ha hF).contDiffOn
    (ContinuousLinearMap.id ℝ (E p)) (by
      constructor
      · simp only [ContinuousLinearMap.adjoint_id]
      · intro x; exact real_inner_self_nonneg)
    (generalizedGaussianDQM_fisher_posDef hp hb ha hF _) R ρ hρ hR hratio hτ hlocal
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  rw [hid, ← unifiedEfficiencyConstant_zero, generalizedGaussianDQM_unifiedConstant,
    unifiedEfficiencyConstant_zero, generalizedGaussian_privateConstant] at hh
  have hlaw (θ : E p) : volume.withDensity
      (fun x => ((generalizedGaussianDQM hp hb ha hF).density θ x : ℝ≥0∞)) =
      generalizedGaussianLocationLaw b α θ := generalizedGaussianDensity_law hp hb ha θ
  simpa only [hlaw] using hh

end FormalDP
