import FormalDP.Statistics.Scores.Spherical
import FormalDP.Papers.PreciseEfficiency.Reductions.FixedStatistic
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization

/-!
# Exact spherical clipped-score reduction

Manuscript `prop:trans-spherical-clipping`, including the unique radial
threshold, exact unified constant and actual attaining statistic. The lower
bound uses a direct head/tail pairing estimate and actual inverse influences;
no Haar averaging or existence of an optimal arbitrary statistic is assumed.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

theorem clippedScoreStatistic_scoreMatrix (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    statisticScoreMatrix s (clippedScoreStatistic s t ht) =
      ((∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ)/(2*(p : ℝ))) •
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  change operatorMatrix p (scoreOperator s (clippedScoreStatistic s t ht).toFun
    ((clippedScoreStatistic s t ht).memLp μ 2)) = _
  rw [clippedScoreStatistic_scoreOperator s hs hp ht, map_smul]
  congr 1
  exact LinearMap.toMatrix_id _

theorem clippedScoreStatistic_covarianceMatrix (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    statisticCovarianceMatrix (clippedScoreStatistic s t ht) μ =
      ((∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ)/(4*(p : ℝ))) •
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [statisticCovarianceMatrix, clippedScoreStatistic_covariance s hs hp ht, map_smul]
  congr 1
  exact LinearMap.toMatrix_id _

/-- Positive radius calibration forces a positive clipped second moment. -/
theorem clippedScore_secondMoment_pos (s : Score μ p) {t : ℝ}
    (hcross : 0 < ∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ) :
    0 < ∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ := by
  have hf : MemLp (fun x => unitClip (‖s.toFun x‖/t)) 2 μ := by
    simpa only [zero_add, one_div, div_eq_mul_inv, mul_comm, mul_one] using
      unitClip_affine_memLp s.memLp.norm 0 (1/t)
  apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
  intro hz
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sq_nonneg (unitClip (‖s.toFun x‖/t)))
    hf.integrable_sq).mp hz.symm
  have he : (∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ) = 0 := by
    calc
      _ = ∫ x : X, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        rw [sq_eq_zero_iff.mp hx, mul_zero]
      _ = 0 := integral_zero _ _
  linarith

/-- At the unique threshold, the actual clipped statistic has the scalar
information matrix specified by the spherical formula. -/
theorem clippedScoreStatistic_unifiedInformation (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β) :
    unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩ =
      ((∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)/(β*(p : ℝ))) •
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  let K := ∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ
  let F := ∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc : 0 < 2*(p : ℝ)*(1-β)/β := by positivity
  have hR0 : ∀ᵐ x ∂μ, 0 ≤ ‖s.toFun x‖ := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hK : 0 < K := (radialClip_quotient_eq s.memLp.norm hR0 hc ht htail).1
  have hF : 0 < F := clippedScore_secondMoment_pos s hK
  have hm := integral_radialClip_balance s.memLp.norm hR0 ht htail
  change F+2*(p : ℝ)*(1-β)/β = K/t at hm
  unfold unifiedStatisticInformation
  rw [clippedScoreStatistic_scoreMatrix s hs hp ht]
  have aux (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosSemidef)
      (he : V = (F/(4*(p : ℝ))) • 1) :
      unifiedMatrixInformation ((K/(2*(p : ℝ))) • (1 : Matrix (Fin p) (Fin p) ℝ)) hV
        ⟨hβ0.le, hβ1.le⟩ =
      ((K/(2*(p : ℝ)))^2/(β*(F/(4*(p : ℝ)))+(1-β)/2)) • 1 := by
    subst V
    exact unifiedMatrixInformation_scalar _ (by positivity) ⟨hβ0.le, hβ1.le⟩
  rw [aux _ _ (clippedScoreStatistic_covarianceMatrix s hs hp ht)]
  rw [integral_radius_min hR0 ht]
  change ((K/(2*(p : ℝ)))^2/(β*(F/(4*(p : ℝ)))+(1-β)/2)) • _ =
    (t*K/(β*(p : ℝ))) • _
  congr 1
  have hd : β*(F/(4*(p : ℝ)))+(1-β)/2 = β*K/(4*(p : ℝ)*t) := by
    have hm' := (eq_div_iff (ne_of_gt ht)).mp hm
    field_simp at hm' ⊢
    nlinarith
  rw [hd]
  field_simp
  ring

/-- Exact inverse-information loss of the actual spherical clipped statistic.
This computes an attainable value; it does not assume global optimality. -/
theorem clippedScoreStatistic_unifiedLoss (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
      ENNReal.ofReal (β*(p : ℝ)^2/(∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)) := by
  let M := ∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc : 0 < 2*(p : ℝ)*(1-β)/β := by positivity
  have hR0 : ∀ᵐ x ∂μ, 0 ≤ ‖s.toFun x‖ := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hK := (radialClip_quotient_eq s.memLp.norm hR0 hc ht htail).1
  have hM : 0 < M := by
    dsimp [M]
    rw [integral_radius_min hR0 ht]
    exact mul_pos ht hK
  rw [clippedScoreStatistic_unifiedInformation s hs hp hβ0 hβ1 ht htail]
  have hJ : ((M/(β*(p : ℝ))) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hinv : ((M/(β*(p : ℝ))) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (β*(p : ℝ)/M) • 1 := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    have he : β*(p : ℝ)/M*(M/(β*(p : ℝ))) = 1 := by field_simp
    rw [he, one_smul]
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hJ]
  unfold finiteInverseLoss
  rw [one_mul, hinv, Matrix.trace_smul]
  simp only [Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  congr 1
  change β*(p : ℝ)/M*(p : ℝ) = β*(p : ℝ)^2/M
  ring

/-- Constructive side of `eq:trans-spherical-constant`, with the original
positive second-moment hypothesis and an actual globally valid statistic. -/
theorem exists_spherical_clipped_upper (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (t : ℝ) (ht : 0 < t),
      (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β ∧
      extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
        (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
        ENNReal.ofReal (β*(p : ℝ)^2/(∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)) ∧
      unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ ≤
        ENNReal.ofReal (β*(p : ℝ)^2/(∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)) := by
  have hp := s.pos_dimension_of_secondMoment hsecond
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc : 0 < 2*(p : ℝ)*(1-β)/β := by positivity
  obtain ⟨t, ht, _⟩ := existsUnique_radial_threshold_of_secondMoment s.memLp.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hsecond hc
  have he := clippedScoreStatistic_unifiedLoss s hs hp hβ0 hβ1 ht.1 ht.2
  refine ⟨t, ht.1, ht.2, he, ?_⟩
  have hh := unifiedEfficiencyConstant_le_statistic s (clippedScoreStatistic s t ht.1)
    (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩
  rw [he] at hh
  exact hh

/-- Every nonsingular competing statistic satisfies the sharp spherical
lower bound, using its actual centered inverse influence. -/
theorem spherical_invertibleStatistic_loss_lower (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) (Φ : InvertibleScoreStatistic s) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β) :
    β*(p : ℝ)^2/(∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ) ≤
      Φ.loss (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  let M := ∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc : 0 < 2*(p : ℝ)*(1-β)/β := by positivity
  have hR0 : ∀ᵐ x ∂μ, 0 ≤ ‖s.toFun x‖ := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hK := (radialClip_quotient_eq s.memLp.norm hR0 hc ht htail).1
  have hM : 0 < M := by
    dsimp [M]
    rw [integral_radius_min hR0 ht]
    exact mul_pos ht hK
  have hh := sphericalScore_calibration_bound s hs hp Φ.centered Φ.inverseScoreOperator
    hc ht htail Φ.inverseScoreOperator_calibration
  change (p : ℝ)^2 ≤ M*((∫ x, ‖Φ.inverseScoreOperator (Φ.centered.toFun x)‖^2 ∂μ)+
    (2*(p : ℝ)*(1-β)/β)*hilbertSchmidtNorm Φ.inverseScoreOperator^2/(4*(p : ℝ))) at hh
  apply (div_le_iff₀ hM).mpr
  rw [Φ.loss_eq_influence]
  have he (v w : ℝ) : β*(M*(v+(2*(p : ℝ)*(1-β)/β)*w^2/(4*(p : ℝ)))) =
      (β*v+(1-β)/2*w^2)*M := by
    field_simp
    ring
  exact (mul_le_mul_of_nonneg_left hh hβ0.le).trans_eq (he _ _)

/-- `eq:trans-spherical-constant`: the matching lower bound ranges over all
statistics through the established nonsingular approximation theorem. -/
theorem spherical_unifiedEfficiencyConstant (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β) :
    unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ =
      ENNReal.ofReal (β*(p : ℝ)^2/(∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)) := by
  have hp := s.pos_dimension_of_secondMoment hsecond
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have he : operatorMatrix p (fisherInformation s) =
      ((∫ x, ‖s.toFun x‖^2 ∂μ)/(p : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [hs.fisher_eq_scalar hp, map_smul]
    congr 1
    exact LinearMap.toMatrix_id _
  have hI : (operatorMatrix p (fisherInformation s)).PosDef := by
    rw [he]
    exact Matrix.PosDef.one.smul (div_pos hsecond hp')
  have hupper := unifiedEfficiencyConstant_le_statistic s (clippedScoreStatistic s t ht)
    (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩
  rw [clippedScoreStatistic_unifiedLoss s hs hp hβ0 hβ1 ht htail] at hupper
  apply le_antisymm hupper
  have hlower : β*(p : ℝ)^2/(∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ) ≤
      (unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩).toReal := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨Φ, hΦ⟩ := exists_nearOptimal_invertibleScoreStatistic s Matrix.PosSemidef.one
      hI ⟨hβ0.le, hβ1.le⟩ hε
    exact (spherical_invertibleStatistic_loss_lower s hs hp Φ hβ0 hβ1 ht htail).trans hΦ.le
  have hh := ENNReal.ofReal_le_ofReal hlower
  rwa [ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top s Matrix.PosSemidef.one
    ⟨hβ0.le, hβ1.le⟩ hI)] at hh

/-- The globally valid clipped statistic attains the true spherical constant. -/
theorem clippedScoreStatistic_unified_optimal (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
      unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  rw [clippedScoreStatistic_unifiedLoss s hs (s.pos_dimension_of_secondMoment hsecond)
    hβ0 hβ1 ht htail, spherical_unifiedEfficiencyConstant s hs hsecond hβ0 hβ1 ht htail]

/-- The scalar-target pullback factor, also valid for a scaled identity loss
in any dimension. Nonlinear risk transfer remains a separate model theorem. -/
theorem spherical_scaled_unifiedEfficiencyConstant (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) (a : ℝ) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β) :
    unifiedEfficiencyConstant s (a^2 • (1 : Matrix (Fin p) (Fin p) ℝ)) ⟨hβ0.le, hβ1.le⟩ =
      ENNReal.ofReal (a^2*β*(p : ℝ)^2/(∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)) := by
  rw [unifiedEfficiencyConstant_smul_weight s _ (sq_nonneg a),
    spherical_unifiedEfficiencyConstant s hs hsecond hβ0 hβ1 ht htail,
    ← ENNReal.ofReal_mul (sq_nonneg a)]
  congr 1
  ring

/-- `prop:trans-spherical-clipping`: an actual positive threshold gives the
explicit constant and a globally valid statistic attaining it. Uniqueness of
the threshold is `existsUnique_radial_threshold_of_secondMoment`. -/
theorem exists_spherical_clipped_optimum (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (t : ℝ) (ht : 0 < t),
      (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β ∧
      unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ =
        ENNReal.ofReal (β*(p : ℝ)^2/(∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)) ∧
      extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
        (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
        unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  obtain ⟨t, ht, htail, _, _⟩ := exists_spherical_clipped_upper s hs hsecond hβ0 hβ1
  exact ⟨t, ht, htail, spherical_unifiedEfficiencyConstant s hs hsecond hβ0 hβ1 ht htail,
    clippedScoreStatistic_unified_optimal s hs hsecond hβ0 hβ1 ht htail⟩

/-- The same statistic also attains every nonnegative scalar multiple of the
identity loss, including the scalar-target squared derivative pullback. -/
theorem clippedScoreStatistic_scaled_optimal (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) (a : ℝ) {β t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (htail : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β) :
    extendedInverseLoss (a^2 • (1 : Matrix (Fin p) (Fin p) ℝ))
      (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
      unifiedEfficiencyConstant s (a^2 • (1 : Matrix (Fin p) (Fin p) ℝ)) ⟨hβ0.le, hβ1.le⟩ := by
  rw [extendedInverseLoss_smul_weight _ _ (sq_nonneg a),
    unifiedEfficiencyConstant_smul_weight s _ (sq_nonneg a),
    clippedScoreStatistic_unified_optimal s hs hsecond hβ0 hβ1 ht htail]

/-- The normalized score direction realizes the sharp privacy-endpoint loss. -/
theorem directionStatistic_privateLoss (s : Score μ p) (hs : s.IsSpherical) (hp : 0 < p)
    (hmean : 0 < ∫ x, ‖s.toFun x‖ ∂μ) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (directionStatistic s) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      ENNReal.ofReal (2*(p : ℝ)^3/(∫ x, ‖s.toFun x‖ ∂μ)^2) := by
  let a := (∫ x, ‖s.toFun x‖ ∂μ)/(2*(p : ℝ))
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have ha : 0 < a := by dsimp [a]; positivity
  have hid : operatorMatrix p (gram (ContinuousLinearMap.id ℝ (E p))) =
      (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have he : gram (ContinuousLinearMap.id ℝ (E p)) = ContinuousLinearMap.id ℝ (E p) := by
      simp [gram]
    rw [he]
    exact LinearMap.toMatrix_id _
  rw [unifiedStatisticInformation_zero, directionStatistic_scoreOperator s hs hp,
    gram_real_smul, map_smul, hid, smul_smul]
  change extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ) ((2*a^2) • 1) = _
  have hJ : ((2*a^2) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hJ,
    finiteInverseLoss_smul_information _ Matrix.PosDef.one (by positivity)]
  simp only [finiteInverseLoss, inv_one, one_mul, Matrix.trace_one, Fintype.card_fin]
  congr 1
  dsimp [a]
  field_simp

/-- The first-radius-moment contraction gives the endpoint lower bound for
an arbitrary actual nonsingular statistic. -/
theorem spherical_invertibleStatistic_private_lower (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) (hmean : 0 < ∫ x, ‖s.toFun x‖ ∂μ) (Φ : InvertibleScoreStatistic s) :
    2*(p : ℝ)^3/(∫ x, ‖s.toFun x‖ ∂μ)^2 ≤
      Φ.loss (1 : Matrix (Fin p) (Fin p) ℝ) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hpair := symmetricScore_pairing_le s hs.centralSymmetry Φ.centered Φ.inverseScoreOperator.adjoint
  simp only [ContinuousLinearMap.adjoint_inner_left, Φ.inverseScoreOperator_calibration] at hpair
  have hn := sphericalScore_linear_norm_mean_le s hs hp Φ.inverseScoreOperator.adjoint
  rw [hilbertSchmidtNorm_adjoint] at hn
  have hle : (p : ℝ) ≤ (∫ x, ‖s.toFun x‖ ∂μ)*hilbertSchmidtNorm Φ.inverseScoreOperator/
      (2*Real.sqrt (p : ℝ)) := by
    have hh := hpair.trans (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 1/2))
    calc
      _ ≤ (1/2 : ℝ)*((∫ x, ‖s.toFun x‖ ∂μ)*hilbertSchmidtNorm Φ.inverseScoreOperator/
        Real.sqrt (p : ℝ)) := hh
      _ = _ := by ring
  have hr : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp'
  have hm := (le_div_iff₀ (mul_pos (by norm_num) hr)).mp hle
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (p : ℝ)*(2*Real.sqrt (p : ℝ))) hm 2
  simp only [mul_pow, Real.sq_sqrt hp'.le] at hsq
  rw [Φ.loss_eq_influence]
  norm_num
  apply (div_le_iff₀ (sq_pos_of_pos hmean)).mpr
  nlinarith

/-- The spherical privacy constant depends only on the mean radius. -/
theorem spherical_privateEfficiencyConstant (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) :
    privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (2*(p : ℝ)^3/(∫ x, ‖s.toFun x‖ ∂μ)^2) := by
  have hp := s.pos_dimension_of_secondMoment hsecond
  have hm := s.norm_mean_pos_of_secondMoment hsecond
  have hI := hs.fisherMatrix_posDef hsecond
  rw [← unifiedEfficiencyConstant_zero s (1 : Matrix (Fin p) (Fin p) ℝ)]
  have hupper := unifiedEfficiencyConstant_le_statistic s (directionStatistic s)
    (1 : Matrix (Fin p) (Fin p) ℝ) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
  rw [directionStatistic_privateLoss s hs hp hm] at hupper
  apply le_antisymm hupper
  have hlower : 2*(p : ℝ)^3/(∫ x, ‖s.toFun x‖ ∂μ)^2 ≤
      (unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ)
        (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨Φ, hΦ⟩ := exists_nearOptimal_invertibleScoreStatistic s Matrix.PosSemidef.one hI
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) hε
    exact (spherical_invertibleStatistic_private_lower s hs hp hm Φ).trans hΦ.le
  have hh := ENNReal.ofReal_le_ofReal hlower
  rwa [ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top s Matrix.PosSemidef.one
    (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) hI)] at hh

/-- The direction statistic attains the actual privacy endpoint. -/
theorem directionStatistic_private_optimal (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (directionStatistic s) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
      privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [directionStatistic_privateLoss s hs (s.pos_dimension_of_secondMoment hsecond)
    (s.norm_mean_pos_of_secondMoment hsecond), spherical_privateEfficiencyConstant s hs hsecond]

/-- `cor:trans-factorized-spherical-score`: the factorized score has the
claimed threshold, exact interior constant and actual attaining statistic.
The sphere law is the canonical normalized Gaussian, not an assumed symmetry
property of the product score. -/
theorem factorized_spherical_optimum (s : Score μ p) (hp : 0 < p)
    {A R : X → ℝ} {U : X → E p} (hA : AEMeasurable A μ) (hR : AEMeasurable R μ)
    (hU : ProbabilityTheory.HasLaw U (uniformSphereLaw p) μ)
    (hInd : ProbabilityTheory.IndepFun (fun x => (A x, R x)) U μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hS : s.toFun =ᵐ[μ] fun x => (A x*R x) • U x)
    (hsecond : 0 < ∫ x, (A x)^2*(R x)^2 ∂μ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (t : ℝ) (ht : 0 < t),
      (∫ x, max ((|A x| * R x)/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β ∧
      unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ =
        ENNReal.ofReal (β*(p : ℝ)^2/(∫ x, (|A x| * R x)*min (|A x| * R x) t ∂μ)) ∧
      extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
        (unifiedStatisticInformation s (clippedScoreStatistic s t ht) ⟨hβ0.le, hβ1.le⟩) =
        unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  have hs := factorizedScore_isSpherical s hA hR hU hInd hS
  have hn := factorizedScore_norm s hU hp hR0 hS
  have henergy : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ := by
    rw [factorizedScore_secondMoment s hU hp hR0 hS]
    exact hsecond
  have hrad (f : ℝ → ℝ) : (∫ x, f ‖s.toFun x‖ ∂μ) = ∫ x, f (|A x| * R x) ∂μ :=
    integral_congr_ae (hn.fun_comp f)
  obtain ⟨t, ht, htail, hc, hopt⟩ := exists_spherical_clipped_optimum s hs henergy hβ0 hβ1
  rw [hrad (fun r => max (r/t-1) 0)] at htail
  rw [hrad (fun r => r*min r t)] at hc
  exact ⟨t, ht, htail, hc, hopt⟩

/-- The privacy constant in the factorized model depends only on E(|A|R).
Positive first radius moment follows from the energy condition. -/
theorem factorized_spherical_privateConstant (s : Score μ p) (hp : 0 < p)
    {A R : X → ℝ} {U : X → E p} (hA : AEMeasurable A μ) (hR : AEMeasurable R μ)
    (hU : ProbabilityTheory.HasLaw U (uniformSphereLaw p) μ)
    (hInd : ProbabilityTheory.IndepFun (fun x => (A x, R x)) U μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hS : s.toFun =ᵐ[μ] fun x => (A x*R x) • U x)
    (hsecond : 0 < ∫ x, (A x)^2*(R x)^2 ∂μ) :
    (0 < ∫ x, |A x| * R x ∂μ) ∧
    privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (2*(p : ℝ)^3/(∫ x, |A x| * R x ∂μ)^2) := by
  have hs := factorizedScore_isSpherical s hA hR hU hInd hS
  have henergy : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ := by
    rw [factorizedScore_secondMoment s hU hp hR0 hS]
    exact hsecond
  have he := integral_congr_ae (factorizedScore_norm s hU hp hR0 hS)
  have hm := s.norm_mean_pos_of_secondMoment henergy
  have hc := spherical_privateEfficiencyConstant s hs henergy
  rw [he] at hm hc
  exact ⟨hm, hc⟩

/-- The factorized radial equation has a unique positive solution. -/
theorem factorized_spherical_unique_threshold (s : Score μ p) (hp : 0 < p)
    {A R : X → ℝ} {U : X → E p}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereLaw p) μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hS : s.toFun =ᵐ[μ] fun x => (A x*R x) • U x)
    (hsecond : 0 < ∫ x, (A x)^2*(R x)^2 ∂μ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃! t : ℝ, 0 < t ∧ (∫ x, max ((|A x| * R x)/t-1) 0 ∂μ) = 2*(p : ℝ)*(1-β)/β := by
  have henergy : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ := by
    rw [factorizedScore_secondMoment s hU hp hR0 hS]
    exact hsecond
  have hn := factorizedScore_norm s hU hp hR0 hS
  have he (t : ℝ) : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) =
      ∫ x, max ((|A x| * R x)/t-1) 0 ∂μ :=
    integral_congr_ae (hn.fun_comp (fun r => max (r/t-1) 0))
  have hc : 0 < 2*(p : ℝ)*(1-β)/β := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    positivity
  simpa only [he] using existsUnique_radial_threshold_of_secondMoment s.memLp.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) henergy hc

/-- Interior spherical constants are determined by the full radius law,
independently of the sample space or a chosen factorization. -/
theorem spherical_constant_eq_of_radiusLaw {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (s : Score μ p) (q : Score ν p)
    (hs : s.IsSpherical) (hq : q.IsSpherical) (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ)
    (hrad : ProbabilityTheory.IdentDistrib (fun x => ‖s.toFun x‖) (fun y => ‖q.toFun y‖) μ ν)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ =
      unifiedEfficiencyConstant q (1 : Matrix (Fin p) (Fin p) ℝ) ⟨hβ0.le, hβ1.le⟩ := by
  have hsq := (hrad.comp ((continuous_id.pow 2).measurable : Measurable (fun r : ℝ => r^2))).integral_eq
  simp only [Function.comp_def, id_eq] at hsq
  have hsecondq : 0 < ∫ y, ‖q.toFun y‖^2 ∂ν := by rw [← hsq]; exact hsecond
  obtain ⟨t, ht, htail, hc, _⟩ := exists_spherical_clipped_optimum s hs hsecond hβ0 hβ1
  have htailEq := (hrad.comp
    ((((continuous_id.div_const t).sub continuous_const).max continuous_const).measurable :
      Measurable (fun r : ℝ => max (r/t-1) 0))).integral_eq
  have hdenEq := (hrad.comp
    ((continuous_id.mul (continuous_id.min continuous_const)).measurable :
      Measurable (fun r : ℝ => r*min r t))).integral_eq
  simp only [Function.comp_def, Pi.mul_apply, id_eq] at htailEq hdenEq
  rw [htailEq] at htail
  rw [hc, spherical_unifiedEfficiencyConstant q hq hsecondq hβ0 hβ1 ht htail, hdenEq]

/-- Exact radial loss of every nondegenerate clipped statistic in all regimes,
without requiring a threshold balance equation. -/
theorem clippedScoreStatistic_loss_eq_radial (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) {t β : ℝ} (ht : 0 < t) (hβ : β ∈ Set.Icc 0 1)
    (hcross : 0 < ∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (clippedScoreStatistic s t ht)
        hβ) =
      ENNReal.ofReal ((p : ℝ)^2*(β*(∫ x, (min ‖s.toFun x‖ t)^2 ∂μ)+2*(p : ℝ)*(1-β)*t^2)/
        (∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)^2) := by
  let K := ∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ
  let F := ∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hK : 0 < K := hcross
  have hF : 0 < F := clippedScore_secondMoment_pos s hcross
  have hinfo : unifiedStatisticInformation s (clippedScoreStatistic s t ht)
      hβ =
      ((K/(2*(p : ℝ)))^2/(β*(F/(4*(p : ℝ)))+(1-β)/2)) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    unfold unifiedStatisticInformation
    rw [clippedScoreStatistic_scoreMatrix s hs hp ht]
    have aux (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosSemidef)
        (he : V = (F/(4*(p : ℝ))) • 1) :
        unifiedMatrixInformation ((K/(2*(p : ℝ))) • (1 : Matrix (Fin p) (Fin p) ℝ)) hV
          hβ =
          ((K/(2*(p : ℝ)))^2/(β*(F/(4*(p : ℝ)))+(1-β)/2)) • 1 := by
      subst V
      exact unifiedMatrixInformation_scalar (K/(2*(p : ℝ)))
        (by positivity : 0 < F/(4*(p : ℝ))) hβ
    exact aux _ _ (clippedScoreStatistic_covarianceMatrix s hs hp ht)
  have hd : 0 < β*(F/(4*(p : ℝ)))+(1-β)/2 := by
    rcases eq_or_lt_of_le hβ.1 with he | hb
    · rw [← he]
      norm_num
    · have hh : 0 < β*(F/(4*(p : ℝ))) := by positivity
      linarith [hβ.2]
  rw [hinfo, extendedInverseLoss_eq_finite Matrix.PosSemidef.one
    (Matrix.PosDef.one.smul (by positivity)),
    finiteInverseLoss_smul_information _ Matrix.PosDef.one (by positivity)]
  have hR0 : ∀ᵐ x ∂μ, 0 ≤ ‖s.toFun x‖ := Eventually.of_forall fun _ => norm_nonneg _
  rw [integral_radial_min_sq hR0 ht, integral_radius_min hR0 ht]
  simp only [finiteInverseLoss, inv_one, one_mul, Matrix.trace_one, Fintype.card_fin]
  change ENNReal.ofReal (((K/(2*(p : ℝ)))^2/(β*(F/(4*(p : ℝ)))+(1-β)/2))⁻¹*(p : ℝ)) =
    ENNReal.ofReal ((p : ℝ)^2*(β*(t^2*F)+2*(p : ℝ)*(1-β)*t^2)/(t*K)^2)
  congr 1
  field_simp
  ring

/-- The sampling specialization of the full radial loss formula. -/
theorem clippedScoreStatistic_samplingLoss (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) {t : ℝ} (ht : 0 < t)
    (hcross : 0 < ∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (clippedScoreStatistic s t ht)
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) =
      ENNReal.ofReal ((p : ℝ)^2*(∫ x, (min ‖s.toFun x‖ t)^2 ∂μ)/
        (∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ)^2) := by
  simpa using clippedScoreStatistic_loss_eq_radial s hs hp ht
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hcross

/-- Every positive diverging clipping sequence recovers the spherical Fisher
benchmark through the actual unit-diameter statistics. -/
theorem clippedScoreStatistic_samplingLoss_tendsto (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hlim : Tendsto t atTop atTop) :
    Tendsto (fun n => extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (clippedScoreStatistic s (t n) (ht n))
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)^2/(∫ x, ‖s.toFun x‖^2 ∂μ)))) := by
  have hp := s.pos_dimension_of_secondMoment hsecond
  have hR0 : ∀ᵐ x ∂μ, 0 ≤ ‖s.toFun x‖ := Eventually.of_forall fun _ => norm_nonneg _
  have hM := integral_radius_min_tendsto s.memLp.norm hR0 t (fun n => (ht n).le) hlim
  have hF := integral_radial_min_sq_tendsto s.memLp.norm hR0 t (fun n => (ht n).le) hlim
  have hreal := (hF.const_mul ((p : ℝ)^2)).div (hM.pow 2) (pow_ne_zero 2 hsecond.ne')
  have hval : (p : ℝ)^2*(∫ x, ‖s.toFun x‖^2 ∂μ)/(∫ x, ‖s.toFun x‖^2 ∂μ)^2 =
      (p : ℝ)^2/(∫ x, ‖s.toFun x‖^2 ∂μ) := by field_simp
  rw [hval] at hreal
  have hpos : ∀ᶠ n in atTop, 0 < ∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ (t n) ∂μ :=
    hM.eventually (lt_mem_nhds hsecond)
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp hreal).congr'
  filter_upwards [hpos] with n hn
  have hcross : 0 < ∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/(t n)) ∂μ := by
    rw [integral_radius_min hR0 (ht n)] at hn
    exact (mul_pos_iff_of_pos_left (ht n)).mp hn
  exact (clippedScoreStatistic_samplingLoss s hs hp (ht n) hcross).symm

/-- Diverging clipping recovers Fisher information as the sampling share tends
to one, provided the residual privacy noise times the squared radius vanishes. -/
theorem clippedScoreStatistic_loss_tendsto (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hlim : Tendsto t atTop atTop) (β : ℕ → ℝ) (hβ : ∀ n, β n ∈ Set.Icc 0 1)
    (hshare : Tendsto β atTop (𝓝 1))
    (hnoise : Tendsto (fun n => (1-β n)*(t n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (clippedScoreStatistic s (t n) (ht n))
        (hβ n))) atTop
      (𝓝 (ENNReal.ofReal ((p : ℝ)^2/(∫ x, ‖s.toFun x‖^2 ∂μ)))) := by
  have hp := s.pos_dimension_of_secondMoment hsecond
  have hR0 : ∀ᵐ x ∂μ, 0 ≤ ‖s.toFun x‖ := Eventually.of_forall fun _ => norm_nonneg _
  have hM := integral_radius_min_tendsto s.memLp.norm hR0 t (fun n => (ht n).le) hlim
  have hF := integral_radial_min_sq_tendsto s.memLp.norm hR0 t (fun n => (ht n).le) hlim
  have hnum : Tendsto (fun n => β n*(∫ x, (min ‖s.toFun x‖ (t n))^2 ∂μ)+
      2*(p : ℝ)*(1-β n)*(t n)^2) atTop (𝓝 (∫ x, ‖s.toFun x‖^2 ∂μ)) := by
    simpa only [mul_assoc, one_mul, mul_zero, add_zero] using
      (hshare.mul hF).add (hnoise.const_mul (2*(p : ℝ)))
  have hreal := (hnum.const_mul ((p : ℝ)^2)).div (hM.pow 2) (pow_ne_zero 2 hsecond.ne')
  have hval : (p : ℝ)^2*(∫ x, ‖s.toFun x‖^2 ∂μ)/(∫ x, ‖s.toFun x‖^2 ∂μ)^2 =
      (p : ℝ)^2/(∫ x, ‖s.toFun x‖^2 ∂μ) := by field_simp
  rw [hval] at hreal
  have hpos : ∀ᶠ n in atTop, 0 < ∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ (t n) ∂μ :=
    hM.eventually (lt_mem_nhds hsecond)
  apply (ENNReal.continuous_ofReal.tendsto _ |>.comp hreal).congr'
  filter_upwards [hpos] with n hn
  have hcross : 0 < ∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/(t n)) ∂μ := by
    rw [integral_radius_min hR0 (ht n)] at hn
    exact (mul_pos_iff_of_pos_left (ht n)).mp hn
  exact (clippedScoreStatistic_loss_eq_radial s hs hp (ht n) (hβ n) hcross).symm


/-- Every positive spherical clipping threshold has positive definite
information, including the sampling endpoint. -/
theorem clippedScoreStatistic_information_posDef (s : Score μ p) (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) {t β : ℝ} (ht : 0 < t)
    (hβ : β ∈ Set.Icc 0 1) :
    (unifiedStatisticInformation s (clippedScoreStatistic s t ht) hβ).PosDef := by
  have hp := s.pos_dimension_of_secondMoment hsecond
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hK := integral_radius_unitClip_pos s.memLp.norm
    (Eventually.of_forall fun _ => norm_nonneg _) hsecond ht
  have hF := clippedScore_secondMoment_pos s hK
  have hA : (statisticScoreMatrix s (clippedScoreStatistic s t ht)).det ≠ 0 := by
    rw [clippedScoreStatistic_scoreMatrix s hs hp ht]
    exact (Matrix.PosDef.one.smul (div_pos hK (by positivity))).det_pos.ne'
  have hV : (statisticCovarianceMatrix (clippedScoreStatistic s t ht) μ).PosDef := by
    rw [clippedScoreStatistic_covarianceMatrix s hs hp ht]
    exact Matrix.PosDef.one.smul (div_pos hF (by positivity))
  exact unifiedMatrixInformation_posDef_of_invertible hA hV hβ

end FormalDP
