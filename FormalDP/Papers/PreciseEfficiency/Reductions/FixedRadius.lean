import FormalDP.Statistics.Scores.Symmetry
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization

/-!
# Fixed-radius score statistics

The constructive part of `prop:fixed-radius-score-reduction`: normalize a score
of almost-sure radius √(pκ) using a globally measurable, diameter-one version.
Isotropy gives its derivative, covariance and feasible Gram information.
The constructive identities do not require central symmetry. With symmetry
in distribution, the sharp information coefficient and private variational
constant and simultaneous optimality for all beta are proved below. Actual
parametric-model and minimax connections remain separate.
-/

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {p : ℕ}

/-- Radius positivity keeps the zero-dimensional case out of a division by zero. -/
theorem fixedRadius_pos (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ) :
    0 < Real.sqrt ((p : ℝ) * κ) := by positivity

def fixedRadiusStatistic (s : Score μ p) (hp : 0 < p) (κ : ℝ) (hκ : 0 < κ) :
    UnitDiameterStatistic X (E p) :=
  normalizedScoreStatistic s (Real.sqrt ((p : ℝ) * κ)) (fixedRadius_pos hp hκ)

omit [IsProbabilityMeasure μ] in
theorem fixedRadius_norm_ae (s : Score μ p) (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ) :
    ∀ᵐ x ∂μ, ‖s.toFun x‖ ≤ Real.sqrt ((p : ℝ) * κ) := by
  filter_upwards [hr] with x hx
  have hs := Real.sq_sqrt (show 0 ≤ (p : ℝ) * κ by positivity)
  have hn := norm_nonneg (s.toFun x)
  have hroot := (fixedRadius_pos hp hκ).le
  nlinarith

omit [IsProbabilityMeasure μ] in
theorem fixedRadiusStatistic_ae_eq (s : Score μ p) (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ) :
    (fixedRadiusStatistic s hp κ hκ).toFun =ᵐ[μ]
      fun x => (2 * Real.sqrt ((p : ℝ) * κ))⁻¹ • s.toFun x :=
  normalizedScoreStatistic_ae_eq s (fixedRadius_pos hp hκ) (fixedRadius_norm_ae s hp hκ hr)

omit [IsProbabilityMeasure μ] in
theorem fixedRadiusStatistic_integral (s : Score μ p) (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ) :
    ∫ x, (fixedRadiusStatistic s hp κ hκ).toFun x ∂μ = 0 :=
  normalizedScoreStatistic_integral s (fixedRadius_pos hp hκ) (fixedRadius_norm_ae s hp hκ hr)

theorem fixedRadiusStatistic_scoreOperator (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    scoreOperator s (fixedRadiusStatistic s hp κ hκ).toFun
      ((fixedRadiusStatistic s hp κ hκ).memLp μ 2) =
        (κ / (2 * Real.sqrt ((p : ℝ) * κ))) • ContinuousLinearMap.id ℝ (E p) := by
  rw [fixedRadiusStatistic, normalizedScoreStatistic_scoreOperator s (fixedRadius_pos hp hκ)
    (fixedRadius_norm_ae s hp hκ hr), hI, smul_smul]
  congr 1
  ring

theorem fixedRadiusStatistic_covariance (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    statisticCovarianceOperator (fixedRadiusStatistic s hp κ hκ) μ =
      (1 / (4 * (p : ℝ))) • ContinuousLinearMap.id ℝ (E p) := by
  rw [fixedRadiusStatistic, normalizedScoreStatistic_covariance s (fixedRadius_pos hp hκ)
    (fixedRadius_norm_ae s hp hκ hr), hI, smul_smul]
  congr 1
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt ((p : ℝ) * κ) ≠ 0 := ne_of_gt (fixedRadius_pos hp hκ)
  have he := Real.sq_sqrt (show 0 ≤ (p : ℝ) * κ by positivity)
  field_simp
  nlinarith

theorem fixedRadiusStatistic_gram (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    gram (scoreOperator s (fixedRadiusStatistic s hp κ hκ).toFun
      ((fixedRadiusStatistic s hp κ hκ).memLp μ 2)) =
        (κ / (4 * (p : ℝ))) • ContinuousLinearMap.id ℝ (E p) := by
  rw [fixedRadiusStatistic_scoreOperator s hp hκ hr hI]
  have ha : (κ / (2 * Real.sqrt ((p : ℝ) * κ))) ^ 2 = κ / (4 * (p : ℝ)) := by
    have hp' : (p : ℝ) ≠ 0 := by positivity
    have hs : Real.sqrt ((p : ℝ) * κ) ≠ 0 := ne_of_gt (fixedRadius_pos hp hκ)
    have he := Real.sq_sqrt (show 0 ≤ (p : ℝ) * κ by positivity)
    have he' := Real.sq_sqrt (show 0 ≤ κ * (p : ℝ) by positivity)
    field_simp
    nlinarith
  apply ContinuousLinearMap.ext
  intro h
  apply ext_inner_left ℝ
  intro k
  simp only [gram_inner, smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [← mul_assoc, ← pow_two, ha]

theorem fixedRadius_information_mem (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    (κ / (4 * (p : ℝ))) • ContinuousLinearMap.id ℝ (E p) ∈ diameterInformationRegion s := by
  apply subset_closure
  exact ⟨p, fixedRadiusStatistic s hp κ hκ, (fixedRadiusStatistic_gram s hp hκ hr hI).symm⟩


theorem fixedRadius_matrix_information_mem (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    (κ / (4 * (p : ℝ))) • (1 : Matrix (Fin p) (Fin p) ℝ) ∈
      diameterMatrixInformationRegion s := by
  rw [diameterMatrixInformationRegion_eq_image]
  refine ⟨_, fixedRadius_information_mem s hp hκ hr hI, ?_⟩
  rw [map_smul]
  congr 1
  ext i j
  simp [operatorMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, Matrix.one_apply]

/-- The actual normalized statistic attains trace κ/4. This is the lower
bound on Γ, not the symmetry-based upper bound over all statistics. -/
theorem fixedRadius_informationCoefficient_lower (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    ENNReal.ofReal (κ / 4) ≤ informationCoefficient s := by
  have hj := fixedRadius_information_mem s hp hκ hr hI
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := by
    ext i j
    simp [operatorMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, Matrix.one_apply]
  have ht : Matrix.trace (operatorMatrix p
      ((κ / (4 * (p : ℝ))) • ContinuousLinearMap.id ℝ (E p))) = κ / 4 := by
    rw [map_smul, hid, Matrix.trace_smul]
    simp only [Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
  rw [← ht]
  exact le_iSup_of_le ⟨_, hj⟩ le_rfl

/-- Loss of the isotropic feasible matrix, before the privacy normalization. -/
theorem fixedRadius_inverseLoss (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      ((κ / (4 * (p : ℝ))) • 1) = ENNReal.ofReal (4 * (p : ℝ)^2 / κ) := by
  let J : Matrix (Fin p) (Fin p) ℝ := (κ / (4 * (p : ℝ))) • 1
  have hJ : J.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hinv : J⁻¹ = (4 * (p : ℝ) / κ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    apply Matrix.inv_eq_right_inv
    dsimp [J]
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    have hc : κ / (4 * (p : ℝ)) * (4 * (p : ℝ) / κ) = 1 := by field_simp
    rw [mul_comm, hc, one_smul]
  change extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ) J = _
  rw [extendedInverseLoss_eq_finite (W := (1 : Matrix (Fin p) (Fin p) ℝ))
    (J := J) Matrix.PosSemidef.one hJ]
  unfold finiteInverseLoss
  rw [one_mul, hinv, Matrix.trace_smul]
  simp only [Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  congr 1
  ring

/-- Constructive upper bound on the private efficiency constant. Equality
still needs the central-symmetry information bound. -/
theorem fixedRadius_privateEfficiencyConstant_upper (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ≤
      ENNReal.ofReal (2 * (p : ℝ)^2 / κ) := by
  have hm := iInf_le (fun K : diameterMatrixInformationRegion s =>
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ) K.val)
    ⟨_, fixedRadius_matrix_information_mem s hp hκ hr hI⟩
  rw [fixedRadius_inverseLoss hp hκ] at hm
  have hb := mul_le_mul_right hm ((2 : ℝ≥0∞)⁻¹)
  change privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) ≤ _ at hb
  convert hb using 1
  have hc : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- Central symmetry gives the sharp coefficient bound in every dimension. -/
theorem symmetricScore_informationCoefficient_le (s : Score μ p)
    (hs : ProbabilityTheory.IdentDistrib s.toFun (fun x => -s.toFun x) μ μ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    informationCoefficient s ≤ ENNReal.ofReal (κ / 4) :=
  informationCoefficient_le s _ fun _ Φ => symmetricScore_hilbertSchmidt_sq_le s hs hI hκ Φ

theorem symmetricScore_matrix_trace_le (s : Score μ p)
    (hs : ProbabilityTheory.IdentDistrib s.toFun (fun x => -s.toFun x) μ μ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J ∈ diameterMatrixInformationRegion s) :
    J.trace ≤ κ / 4 := by
  rw [diameterMatrixInformationRegion_eq_image] at hJ
  obtain ⟨A, hA, rfl⟩ := hJ
  have ht := diameterInformationRegion_trace_le_envelope s hA
  rw [← informationCoefficient_toReal_eq_traceEnvelope] at ht
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (symmetricScore_informationCoefficient_le s hs hκ hI)
  rw [ENNReal.toReal_ofReal (by positivity)] at hc
  exact ht.trans hc

/-- `prop:fixed-radius-score-reduction`: exact information coefficient. -/
theorem fixedRadius_informationCoefficient (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    (hs : ProbabilityTheory.IdentDistrib s.toFun (fun x => -s.toFun x) μ μ) :
    informationCoefficient s = ENNReal.ofReal (κ / 4) :=
  le_antisymm (symmetricScore_informationCoefficient_le s hs hκ.le hI)
    (fixedRadius_informationCoefficient_lower s hp hκ hr hI)

/-- `prop:fixed-radius-score-reduction`: the exact private variational constant.
Singular feasible matrices are handled through the extended loss. -/
theorem fixedRadius_privateEfficiencyConstant (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    (hs : ProbabilityTheory.IdentDistrib s.toFun (fun x => -s.toFun x) μ μ) :
    privateEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal (2 * (p : ℝ)^2 / κ) := by
  apply le_antisymm (fixedRadius_privateEfficiencyConstant_upper s hp hκ hr hI)
  have hl : ENNReal.ofReal (4 * (p : ℝ)^2 / κ) ≤
      ⨅ J : diameterMatrixInformationRegion s, extendedInverseLoss 1 J.val := by
    apply le_iInf
    intro J
    by_cases hf : extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ) J.val = ⊤
    · rw [hf]; exact le_top
    have hj := posDef_of_extendedInverseLoss_ne_top Matrix.PosDef.one
      (diameterMatrixInformationRegion_posSemidef s J.property) hf
    rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hj]
    apply ENNReal.ofReal_le_ofReal
    have ht := symmetricScore_matrix_trace_le s hs hκ.le hI J.property
    have ha : 0 < κ / (4 * (p : ℝ)) := by positivity
    have hc : (p : ℝ) * (κ / (4 * (p : ℝ))) = κ / 4 := by field_simp
    have hb := finiteInverseLoss_one_lower_of_trace hj ha (by rw [hc]; exact ht)
    convert hb using 1
    field_simp
  have hb := mul_le_mul_right hl ((2 : ℝ≥0∞)⁻¹)
  have he : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (4 * (p : ℝ)^2 / κ) =
      ENNReal.ofReal (2 * (p : ℝ)^2 / κ) := by
    have hc : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [hc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [he] at hb
  exact hb


/-- Exact score matrix of the same fixed statistic at every beta. -/
theorem fixedRadiusStatistic_scoreMatrix (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    statisticScoreMatrix s (fixedRadiusStatistic s hp κ hκ) =
      (κ / (2 * Real.sqrt ((p : ℝ) * κ))) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  change operatorMatrix p (scoreOperator s (fixedRadiusStatistic s hp κ hκ).toFun
    ((fixedRadiusStatistic s hp κ hκ).memLp μ 2)) = _
  rw [fixedRadiusStatistic_scoreOperator s hp hκ hr hI, map_smul]
  congr 1
  change LinearMap.toMatrix _ _ LinearMap.id = _
  exact LinearMap.toMatrix_id _

theorem fixedRadiusStatistic_covarianceMatrix (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p)) :
    statisticCovarianceMatrix (fixedRadiusStatistic s hp κ hκ) μ =
      (1 / (4 * (p : ℝ))) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [statisticCovarianceMatrix, fixedRadiusStatistic_covariance s hp hκ hr hI, map_smul]
  congr 1
  change LinearMap.toMatrix _ _ LinearMap.id = _
  exact LinearMap.toMatrix_id _

/-- The denominator remains positive at both endpoints. -/
theorem fixedRadius_unified_denominator_pos (hp : 0 < p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : 0 < β + 2 * (1 - β) * (p : ℝ) := by
  rcases eq_or_lt_of_le hβ.1 with he | hb
  · rw [← he]; positivity
  · have hb1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
    have ht : 0 ≤ 2 * (1 - β) * (p : ℝ) := by positivity
    linarith

/-- The same globally valid statistic supplies this isotropic unified
information matrix for all beta, with no beta-dependent choice. -/
theorem fixedRadiusStatistic_unifiedInformation (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedStatisticInformation s (fixedRadiusStatistic s hp κ hκ) hβ =
      (κ / (β + 2 * (1 - β) * (p : ℝ))) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  unfold unifiedStatisticInformation
  have hV := fixedRadiusStatistic_covarianceMatrix s hp hκ hr hI
  have hA := fixedRadiusStatistic_scoreMatrix s hp hκ hr hI
  rw [hA]
  have aux (V : Matrix (Fin p) (Fin p) ℝ) (hcov : V.PosSemidef)
      (he : V = (1 / (4 * (p : ℝ))) • 1) :
      unifiedMatrixInformation ((κ / (2 * Real.sqrt ((p : ℝ) * κ))) •
        (1 : Matrix (Fin p) (Fin p) ℝ)) hcov hβ =
        ((κ / (2 * Real.sqrt ((p : ℝ) * κ)))^2 /
          (β * (1 / (4 * (p : ℝ))) + (1 - β) / 2)) • 1 := by
    subst V
    exact unifiedMatrixInformation_scalar _ (by positivity) hβ
  rw [aux _ _ hV]
  have ha : (κ / (2 * Real.sqrt ((p : ℝ) * κ))) ^ 2 = κ / (4 * (p : ℝ)) := by
    have hp' : (p : ℝ) ≠ 0 := by positivity
    have hs : Real.sqrt ((p : ℝ) * κ) ≠ 0 := ne_of_gt (fixedRadius_pos hp hκ)
    have he := Real.sq_sqrt (show 0 ≤ (p : ℝ) * κ by positivity)
    have he' := Real.sq_sqrt (show 0 ≤ κ * (p : ℝ) by positivity)
    field_simp
    nlinarith
  rw [ha]
  congr 1
  rw [div_div]
  congr 1
  field_simp
  ring

/-- Exact loss achieved by the fixed statistic throughout the closed interval.
This statement computes its loss; global optimality is a separate lower bound. -/
theorem fixedRadiusStatistic_unifiedLoss (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (fixedRadiusStatistic s hp κ hκ) hβ) =
        ENNReal.ofReal ((β * (p : ℝ) + 2 * (1 - β) * (p : ℝ)^2) / κ) := by
  rw [fixedRadiusStatistic_unifiedInformation s hp hκ hr hI hβ]
  let t := β + 2 * (1 - β) * (p : ℝ)
  have ht : 0 < t := fixedRadius_unified_denominator_pos hp hβ
  have hJ : ((κ / t) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hinv : ((κ / t) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = (t / κ) • 1 := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    have hc : t / κ * (κ / t) = 1 := by field_simp
    rw [hc, one_smul]
  rw [extendedInverseLoss_eq_finite (W := (1 : Matrix (Fin p) (Fin p) ℝ))
    Matrix.PosSemidef.one hJ]
  unfold finiteInverseLoss
  rw [one_mul, hinv, Matrix.trace_smul]
  simp only [Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  congr 1
  dsimp [t]
  ring

/-- Constructive bound for the all-beta constant, attained by one fixed statistic. -/
theorem fixedRadius_unifiedEfficiencyConstant_upper (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) hβ ≤
      ENNReal.ofReal ((β * (p : ℝ) + 2 * (1 - β) * (p : ℝ)^2) / κ) := by
  have h := unifiedEfficiencyConstant_le_statistic s (fixedRadiusStatistic s hp κ hκ)
    (1 : Matrix (Fin p) (Fin p) ℝ) hβ
  rw [fixedRadiusStatistic_unifiedLoss s hp hκ hr hI hβ] at h
  exact h


/-- `eq:trans-fixed-radius-constant`: exact unified constant at every beta,
with the same actual statistic attaining it throughout the closed interval. -/
theorem fixedRadius_unifiedEfficiencyConstant (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    (hs : ProbabilityTheory.IdentDistrib s.toFun (fun x => -s.toFun x) μ μ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ) hβ =
      ENNReal.ofReal ((β * (p : ℝ) + 2 * (1 - β) * (p : ℝ)^2) / κ) := by
  apply le_antisymm (fixedRadius_unifiedEfficiencyConstant_upper s hp hκ hr hI hβ)
  have hM : operatorMatrix p (fisherInformation s) =
      κ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [hI, map_smul]
    congr 1
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  have hpos : (operatorMatrix p (fisherInformation s)).PosDef := by
    rw [hM]
    exact Matrix.PosDef.one.smul hκ
  have hone : unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ)
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal ((p : ℝ) / κ) := by
    have he : unifiedStatisticInformation s (fixedRadiusStatistic s hp κ hκ)
        (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
          operatorMatrix p (fisherInformation s) := by
      rw [fixedRadiusStatistic_unifiedInformation s hp hκ hr hI, hM]
      simp
    rw [unifiedEfficiencyConstant_one_eq_fisher s Matrix.PosSemidef.one hpos, ← he]
    simpa using fixedRadiusStatistic_unifiedLoss s hp hκ hr hI
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  have hzero : unifiedEfficiencyConstant s (1 : Matrix (Fin p) (Fin p) ℝ)
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
        ENNReal.ofReal (2 * (p : ℝ)^2 / κ) := by
    rw [unifiedEfficiencyConstant_zero, fixedRadius_privateEfficiencyConstant s hp hκ hr hI hs]
  have hb := unifiedEfficiencyConstant_toReal_ge_endpoints s Matrix.PosSemidef.one hpos hβ
  rw [hone, hzero, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hb
  apply (ENNReal.ofReal_le_iff_le_toReal
    (unifiedEfficiencyConstant_ne_top s Matrix.PosSemidef.one hβ hpos)).mpr
  convert hb using 1
  ring

/-- One beta-independent globally valid statistic attains the full variational
constant, including both endpoints. -/
theorem fixedRadiusStatistic_unified_optimal (s : Score μ p) (hp : 0 < p) {κ : ℝ}
    (hκ : 0 < κ) (hr : ∀ᵐ x ∂μ, ‖s.toFun x‖ ^ 2 = (p : ℝ) * κ)
    (hI : fisherInformation s = κ • ContinuousLinearMap.id ℝ (E p))
    (hs : ProbabilityTheory.IdentDistrib s.toFun (fun x => -s.toFun x) μ μ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    extendedInverseLoss (1 : Matrix (Fin p) (Fin p) ℝ)
      (unifiedStatisticInformation s (fixedRadiusStatistic s hp κ hκ) hβ) =
        unifiedEfficiencyConstant s 1 hβ := by
  rw [fixedRadiusStatistic_unifiedLoss s hp hκ hr hI hβ,
    fixedRadius_unifiedEfficiencyConstant s hp hκ hr hI hs hβ]

end FormalDP
