import FormalDP.Papers.PreciseEfficiency.Geometry.Directional
import FormalDP.Probability.ConditionalMoments
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation

/-! # Reductions / Scalar / Information -/

section

/-! `ex:1d-info-region`: the complete one-dimensional information interval,
with scalar information represented as the unique entry of a 1×1 matrix. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem directionalMoment_one (s : Score μ 1) :
    directionalMoment s (EuclideanSpace.basisFun (Fin 1) ℝ 0) =
      ∫ x, |s.toFun x 0| ∂μ := by
  simp [directionalMoment, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]

/-- Exact membership characterization, including both endpoints and zero score. -/
theorem oneDimensional_diameterInformationRegion_iff (s : Score μ 1)
    (J : Matrix (Fin 1) (Fin 1) ℝ) :
    J ∈ diameterMatrixInformationRegion s ↔
      J 0 0 ∈ Set.Icc 0 (((∫ x, |s.toFun x 0| ∂μ) / 2) ^ 2) := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have hr := directionalInformationRange_eq_Icc s e
  rw [show directionalMoment s e = ∫ x, |s.toFun x 0| ∂μ from directionalMoment_one s] at hr
  rw [← hr, diameterMatrixInformationRegion_eq_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hA, (operatorMatrix_apply A 0 0).symm⟩
  · rintro ⟨A, hA, heq⟩
    refine ⟨A, hA, ?_⟩
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    rw [operatorMatrix_apply]
    exact heq
end FormalDP
end

end


noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The upper endpoint of the one-dimensional diameter region determines its
privacy constant, without requiring a binary sample space. -/
theorem scalar_privateConstant_of_absMean (s : Score μ 1) {a : ℝ} (ha : a ≠ 0)
    (habs : (∫ x, |s.toFun x 0| ∂μ) = 2 * |a|) :
    privateEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ENNReal.ofReal (1 / (2 * a^2)) := by
  have he : ((∫ x, |s.toFun x 0| ∂μ) / 2)^2 = a^2 := by rw [habs]; ring_nf; simp
  have hJ : a^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ diameterMatrixInformationRegion s := by
    rw [oneDimensional_diameterInformationRegion_iff, he]
    simpa using (show a^2 ∈ Set.Icc (0 : ℝ) (a^2) from ⟨sq_nonneg _, le_rfl⟩)
  have hp : (a^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero ha)
  have hm : IsMinOn (extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (diameterMatrixInformationRegion s) (a^2 • 1) := by
    intro J hJ'
    have hbound := (oneDimensional_diameterInformationRegion_iff s J).mp hJ'
    rw [he] at hbound
    apply extendedInverseLoss_antitone Matrix.PosSemidef.one
      (diameterMatrixInformationRegion_posSemidef s hJ') hp.posSemidef
    have hscalar : J = J 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i j
      simp
    rw [hscalar, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hbound.2)
  rw [privateEfficiencyConstant_eq_of_min s _ hJ hm, extendedInverseLoss_eq_finite Matrix.PosSemidef.one hp]
  have hi : (a^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (a^2)⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [ha]
  have hl : finiteInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) (a^2 • 1) = (a^2)⁻¹ := by
    simp [finiteInverseLoss, hi, Matrix.trace_smul]
  rw [hl]
  have ht : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [ht, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Scalar inverse-information quotient. Zero score covariance is excluded
explicitly in the variational statements below. -/
def scalarVarianceObjective (μ : Measure X) (S f : X → ℝ) (β : ℝ) : ℝ :=
  (β * variance f μ + (1-β)/2) / (∫ x, S x * f x ∂μ)^2

/-- The first step of `prop:trans-scalar-clipping`: a single statistic of the
score preserves both moments and improves every nonnegative-beta quotient. -/
theorem exists_scalar_score_statistic (S : X → ℝ) (hS : Measurable S) (hSLp : MemLp S 2 μ)
    (Φ : UnitDiameterStatistic X ℝ) :
    ∃ ψ : UnitDiameterStatistic ℝ ℝ,
      (∫ x, (ψ.comap S hS).toFun x ∂μ) = ∫ x, Φ.toFun x ∂μ ∧
      (∫ x, S x * (ψ.comap S hS).toFun x ∂μ) = ∫ x, S x * Φ.toFun x ∂μ ∧
      variance (ψ.comap S hS).toFun μ ≤ variance Φ.toFun μ ∧
      ∀ β : ℝ, 0 ≤ β → scalarVarianceObjective μ S (ψ.comap S hS).toFun β ≤
        scalarVarianceObjective μ S Φ.toFun β := by
  obtain ⟨ψ, hm, hc, hv⟩ := exists_scalarStatistic_conditioned_moments Φ S hS hSLp
  refine ⟨ψ, hm, hc, hv, ?_⟩
  intro β hβ
  unfold scalarVarianceObjective
  change (β * variance (fun x => ψ.toFun (S x)) μ + (1-β)/2) /
    (∫ x, S x * ψ.toFun (S x) ∂μ)^2 ≤ _
  rw [hc]
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hv hβ) le_rfl) (sq_nonneg _)

/-- Conditioning on the score preserves the entire scalar variational infimum.
Both sides omit zero covariance; infima over empty admissible classes are ∞. -/
theorem scalarVarianceObjective_iInf_eq_score_functions (S : X → ℝ)
    (hS : Measurable S) (hSLp : MemLp S 2 μ) {β : ℝ} (hβ : 0 ≤ β) :
    (⨅ Φ : UnitDiameterStatistic X ℝ, ⨅ (_ : (∫ x, S x * Φ.toFun x ∂μ) ≠ 0),
      ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β)) =
    ⨅ ψ : UnitDiameterStatistic ℝ ℝ, ⨅ (_ : (∫ x, S x * (ψ.comap S hS).toFun x ∂μ) ≠ 0),
      ENNReal.ofReal (scalarVarianceObjective μ S (ψ.comap S hS).toFun β) := by
  apply le_antisymm
  · apply le_iInf
    intro ψ
    apply le_iInf
    intro hψ
    exact iInf_le_of_le (ψ.comap S hS) (iInf_le_of_le hψ le_rfl)
  · apply le_iInf
    intro Φ
    apply le_iInf
    intro hΦ
    obtain ⟨ψ, _, hc, _, hobj⟩ := exists_scalar_score_statistic S hS hSLp Φ
    have hψ : (∫ x, S x * (ψ.comap S hS).toFun x ∂μ) ≠ 0 := by rwa [hc]
    exact iInf_le_of_le ψ (iInf_le_of_le hψ (ENNReal.ofReal_le_ofReal (hobj β hβ)))

/-- The measurable score representative retains the original L² score, so
conditioning does not impose an extra pointwise measurability hypothesis. -/
theorem scalarScore_variational_reduction (s : Score μ 1) {β : ℝ} (hβ : 0 ≤ β) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    (⨅ Φ : UnitDiameterStatistic X ℝ, ⨅ (_ : (∫ x, S x * Φ.toFun x ∂μ) ≠ 0),
      ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β)) =
    ⨅ ψ : UnitDiameterStatistic ℝ ℝ,
      ⨅ (_ : (∫ x, S x * (ψ.comap S (measurable_directionalScore s _)).toFun x ∂μ) ≠ 0),
      ENNReal.ofReal (scalarVarianceObjective μ S
        (ψ.comap S (measurable_directionalScore s _)).toFun β) := by
  apply scalarVarianceObjective_iInf_eq_score_functions _ (measurable_directionalScore s _) _ hβ
  exact MemLp.ae_eq (directionalScore_ae_eq s _) (s.memLp.inner_const _)

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- `lem:scalar-score-reduction`: the actual half-sign statistic attains the
upper endpoint, with sign(0)=0 and a globally measurable representative. -/
theorem scalar_sign_information (s : Score μ 1) :
    operatorMatrix 1 (gram (scoreOperator s
      (signStatistic s (EuclideanSpace.basisFun (Fin 1) ℝ 0)).toFun
      ((signStatistic s (EuclideanSpace.basisFun (Fin 1) ℝ 0)).memLp μ 2))) =
      (((∫ x, |s.toFun x 0| ∂μ)/2)^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [operatorMatrix_apply, gram_inner, scoreOperator_signStatistic, directionalMoment_one,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  simp

/-- The displayed sign information is a genuine generator, not only a closure point. -/
theorem scalar_sign_information_mem (s : Score μ 1) :
    (((∫ x, |s.toFun x 0| ∂μ)/2)^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈
      diameterMatrixInformationRegion s := by
  rw [← scalar_sign_information s, diameterMatrixInformationRegion_eq_image]
  refine ⟨_, subset_closure ?_, rfl⟩
  let Φ := signStatistic s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  exact ⟨_, Φ.euclidean, (gram_euclidean s Φ).symm⟩

/-- `eq:scalar-score-reduction`: arbitrary scalar target derivative d enters
through its exact squared weight; the positive absolute-score moment is retained. -/
theorem scalar_privateConstant (s : Score μ 1) (d : ℝ)
    (hpos : 0 < (∫ x, |s.toFun x 0| ∂μ)/2) :
    privateEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      ENNReal.ofReal (d^2 / (2 * ((∫ x, |s.toFun x 0| ∂μ)/2)^2)) := by
  have habs : (∫ x, |s.toFun x 0| ∂μ) = 2 * |(∫ x, |s.toFun x 0| ∂μ)/2| := by
    rw [abs_of_pos hpos]
    ring
  rw [privateEfficiencyConstant_smul_weight s _ (sq_nonneg d),
    scalar_privateConstant_of_absMean s hpos.ne' habs,
    ← ENNReal.ofReal_mul (sq_nonneg d)]
  congr 1
  ring

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Scalar information expressed through the actual measurable score representative. -/
theorem scalarInformationRatio_eq_score_ratio (s : Score μ 1)
    (Φ : UnitDiameterStatistic X ℝ) (β : ℝ) :
    scalarInformationRatio s Φ β (EuclideanSpace.basisFun (Fin 1) ℝ 0) =
      (∫ x, measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x * Φ.toFun x ∂μ)^2 /
        (β * variance Φ.toFun μ + (1-β)/2) := by
  unfold scalarInformationRatio
  rw [scoreOperator_apply]
  congr 2
  apply integral_congr_ae
  filter_upwards [directionalScore_ae_eq s (EuclideanSpace.basisFun (Fin 1) ℝ 0)] with x hx
  simp only [smul_eq_mul, hx]

omit [IsProbabilityMeasure μ] in
/-- Strictly below the sampling endpoint the scalar denominator is positive,
without a positive-variance hypothesis. -/
theorem scalarVariance_denominator_pos (Φ : UnitDiameterStatistic X ℝ)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    0 < β * variance Φ.toFun μ + (1-β)/2 :=
  add_pos_of_nonneg_of_pos (mul_nonneg hb0 (variance_nonneg _ _)) (by linarith)

/-- Every nonzero-covariance scalar quotient bounds the true unified constant. -/
theorem unifiedEfficiencyConstant_le_scalarVarianceObjective (s : Score μ 1)
    (Φ : UnitDiameterStatistic X ℝ) {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1)
    (hc : (∫ x, measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x * Φ.toFun x ∂μ) ≠ 0) :
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hb0, hb1.le⟩ ≤
      ENNReal.ofReal (scalarVarianceObjective μ
        (measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)) Φ.toFun β) := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  obtain ⟨J, hJ, hbound⟩ := scalarInformationRatio_le_generator s Φ ⟨hb0, hb1.le⟩ e
  have he : ⟪e, (operatorMatrix 1).symm J e⟫ = J 0 0 := by
    rw [← operatorMatrix_apply, (operatorMatrix 1).apply_symm_apply]
  rw [he, scalarInformationRatio_eq_score_ratio] at hbound
  have hd := scalarVariance_denominator_pos (μ := μ) Φ hb0 hb1
  have hq := div_pos (sq_pos_of_ne_zero hc) hd
  have hj : 0 < J 0 0 := hq.trans_le hbound
  have hmat : J = J 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    simp
  have hpos : J.PosDef := by rw [hmat]; exact Matrix.PosDef.one.smul hj
  calc
    _ ≤ extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) J :=
      iInf_le (fun K : unifiedInformationRegion s ⟨hb0, hb1.le⟩ =>
        extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) K.val) ⟨J, subset_closure hJ⟩
    _ = ENNReal.ofReal (1 / J 0 0) := by
      rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hpos, finiteInverseLoss_fin_one]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold scalarVarianceObjective
      apply (div_le_div_iff₀ hj (sq_pos_of_ne_zero hc)).mpr
      have hh := (div_le_iff₀ hd).mp hbound
      simpa only [one_mul, mul_comm] using hh

/-- Scalar projection of a positive generator preserves its inverse loss,
not only its information supremum. -/
theorem exists_scalarVarianceObjective_eq_loss (s : Score μ 1)
    (Φ : UnitDiameterStatistic X (E 1)) {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1)
    (hpos : (unifiedStatisticInformation s Φ ⟨hb0, hb1.le⟩).PosDef) :
    ∃ φ : UnitDiameterStatistic X ℝ,
      (∫ x, measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x * φ.toFun x ∂μ) ≠ 0 ∧
      scalarVarianceObjective μ (measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0))
        φ.toFun β = finiteInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (unifiedStatisticInformation s Φ ⟨hb0, hb1.le⟩) := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let J := unifiedStatisticInformation s Φ ⟨hb0, hb1.le⟩
  obtain ⟨φ, hφ⟩ := exists_scalarInformationRatio_eq s Φ ⟨hb0, hb1.le⟩ e
  have he : ⟪e, unifiedInformationOperator s Φ ⟨hb0, hb1.le⟩ e⟫ = J 0 0 := by
    rw [← operatorMatrix_apply, unifiedInformationOperator_matrix]
  rw [he, scalarInformationRatio_eq_score_ratio] at hφ
  have hj : 0 < J 0 0 := by
    have hh := hpos.det_pos
    simpa [Matrix.det_fin_one] using hh
  have hc : (∫ x, measurableDirectionalScore s e x * φ.toFun x ∂μ) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_div] at hφ
    exact hj.ne' hφ.symm
  refine ⟨φ, hc, ?_⟩
  rw [finiteInverseLoss_fin_one]
  simp only [Matrix.one_apply_eq]
  change _ = 1 / J 0 0
  rw [← hφ]
  unfold scalarVarianceObjective
  field_simp

/-- Exact identification of the unified constant with the full scalar quotient
infimum. Covariance-zero statistics are omitted; Fisher positivity supplies
finite near-optimal generators. Manuscript: first display in the clipping proof. -/
theorem scalar_unifiedConstant_eq_iInf (s : Score μ 1)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hb0, hb1.le⟩ =
      ⨅ Φ : UnitDiameterStatistic X ℝ,
        ⨅ (_ : (∫ x, measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0) x * Φ.toFun x ∂μ) ≠ 0),
        ENNReal.ofReal (scalarVarianceObjective μ
          (measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)) Φ.toFun β) := by
  apply le_antisymm
  · exact le_iInf fun Φ => le_iInf fun hc => unifiedEfficiencyConstant_le_scalarVarianceObjective s Φ hb0 hb1 hc
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨Φ, hp, hn⟩ := exists_nearOptimal_unified_statistic s Matrix.PosSemidef.one ⟨hb0, hb1.le⟩ hI hε'
    obtain ⟨φ, hc, he⟩ := exists_scalarVarianceObjective_eq_loss s Φ hb0 hb1 hp
    apply iInf_le_of_le φ
    apply iInf_le_of_le hc
    rw [he]
    have hh := ENNReal.ofReal_le_ofReal hn.le
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top s Matrix.PosSemidef.one ⟨hb0, hb1.le⟩ hI),
      ENNReal.ofReal_coe_nnreal] at hh
    exact hh

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The true unified constant can be optimized over functions of the score
alone. The global diameter requirement and nonzero covariance remain explicit. -/
theorem scalar_unifiedConstant_eq_score_iInf (s : Score μ 1)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hb0, hb1.le⟩ =
      ⨅ ψ : UnitDiameterStatistic ℝ ℝ,
        ⨅ (_ : (∫ x, S x * (ψ.comap S (measurable_directionalScore s _)).toFun x ∂μ) ≠ 0),
        ENNReal.ofReal (scalarVarianceObjective μ S
          (ψ.comap S (measurable_directionalScore s _)).toFun β) := by
  rw [scalar_unifiedConstant_eq_iInf s hI hb0 hb1]
  exact scalarScore_variational_reduction s hb0

/-- The scalar target derivative enters outside the complete quotient infimum,
so the expression also has an unambiguous zero-weight interpretation. -/
theorem scalar_targetConstant_eq_score_iInf (s : Score μ 1) (d : ℝ)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ⟨hb0, hb1.le⟩ =
      ENNReal.ofReal (d^2) *
      ⨅ ψ : UnitDiameterStatistic ℝ ℝ,
        ⨅ (_ : (∫ x, S x * (ψ.comap S (measurable_directionalScore s _)).toFun x ∂μ) ≠ 0),
        ENNReal.ofReal (scalarVarianceObjective μ S
          (ψ.comap S (measurable_directionalScore s _)).toFun β) := by
  rw [unifiedEfficiencyConstant_smul_weight s _ (sq_nonneg d),
    scalar_unifiedConstant_eq_score_iInf s hI hb0 hb1]

end FormalDP
end


open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
/-- The original scalar supremum, including the sampling endpoint. -/
noncomputable def scalarUnifiedInformation (s : Score μ 1) (β : ℝ) : ℝ :=
  sSup (Set.range (fun φ : UnitDiameterStatistic X ℝ =>
    scalarInformationRatio s φ β (EuclideanSpace.basisFun (Fin 1) ℝ 0)))

theorem scalarUnifiedInformation_attained (s : Score μ 1)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ J ∈ unifiedInformationRegion s hβ,
      J 0 0 = scalarUnifiedInformation s β ∧
      ∀ K ∈ unifiedInformationRegion s hβ, K 0 0 ≤ J 0 0 := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he (A : Matrix (Fin 1) (Fin 1) ℝ) : ⟪e, (operatorMatrix 1).symm A e⟫ = A 0 0 := by
    rw [← operatorMatrix_apply, (operatorMatrix 1).apply_symm_apply]
  obtain ⟨J, hJ, hj⟩ := unified_directional_region_attainment s hβ e
  refine ⟨J, hJ, by simpa only [he, scalarUnifiedInformation, e] using hj, ?_⟩
  intro K hK
  have hh := (unifiedDirectionalValues_isCompact s hβ e).bddAbove
  have hb := le_csSup hh (show ⟪e, (operatorMatrix 1).symm K e⟫ ∈
    unifiedDirectionalValues s hβ e from ⟨K, hK, rfl⟩)
  rw [unified_directional_envelope s hβ e, ← hj, he, he] at hb
  exact hb

theorem scalar_unifiedConstant_eq_information (s : Score μ 1) (d : ℝ)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hβ =
      ENNReal.ofReal (d^2 / scalarUnifiedInformation s β) := by
  have hmat (A : Matrix (Fin 1) (Fin 1) ℝ) : A = A 0 0 • 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    simp
  obtain ⟨J, hJ, he, hmax⟩ := scalarUnifiedInformation_attained s hβ
  obtain ⟨A, hA, ha⟩ := (exists_posDef_unifiedInformation_iff s hβ).mpr hI
  have hj : 0 < J 0 0 := (ha.diag_pos (i := 0)).trans_le (hmax A hA)
  have hpos : J.PosDef := by rw [hmat J]; exact Matrix.PosDef.one.smul hj
  have hw : (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg d)
  have hm : IsMinOn (extendedInverseLoss (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (unifiedInformationRegion s hβ) J := by
    apply isMinOn_iff.mpr
    intro K hK
    apply extendedInverseLoss_antitone hw (unifiedInformationRegion_posSemidef s hβ hK)
      (unifiedInformationRegion_posSemidef s hβ hJ)
    rw [hmat (J - K)]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (hmax K hK))
  rw [unifiedEfficiencyConstant_eq_of_min s _ hβ hJ hm,
    extendedInverseLoss_eq_finite hw hpos, finiteInverseLoss_fin_one]
  simp [he]
end FormalDP
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
theorem scalarUnifiedInformation_privacy (s : Score μ 1) :
    scalarUnifiedInformation s 0 = 2 * ((∫ x, |s.toFun x 0| ∂μ) / 2)^2 := by
  unfold scalarUnifiedInformation
  rw [(scalarInformationRatio_privacy_isGreatest s _).csSup_eq, directionalMoment_one]
  ring

theorem scalarUnifiedInformation_sampling (s : Score μ 1) :
    scalarUnifiedInformation s 1 = (operatorMatrix 1 (fisherInformation s)) 0 0 := by
  rw [scalarUnifiedInformation, scalarInformationRatio_sampling_supremum]
  exact (operatorMatrix_apply _ 0 0).symm

theorem scalarUnifiedInformation_pos (s : Score μ 1)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) : 0 < scalarUnifiedInformation s β := by
  obtain ⟨J, hJ, he, hmax⟩ := scalarUnifiedInformation_attained s hβ
  obtain ⟨A, hA, ha⟩ := (exists_posDef_unifiedInformation_iff s hβ).mpr hI
  rw [← he]
  exact (ha.diag_pos (i := 0)).trans_le (hmax A hA)
end FormalDP
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
theorem scalarUnifiedInformation_eq_integral (s : Score μ 1) (β : ℝ) :
    scalarUnifiedInformation s β = sSup (Set.range (fun φ : UnitDiameterStatistic X ℝ =>
      (∫ x, φ.toFun x * s.toFun x 0 ∂μ)^2 /
        (β * ProbabilityTheory.variance φ.toFun μ + (1 - β) / 2))) := by
  simp [scalarUnifiedInformation, scalarInformationRatio_eq_integral,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
end FormalDP


namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
theorem scalar_unifiedConstant_privacy (s : Score μ 1) (d : ℝ)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef) :
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
      ENNReal.ofReal (d^2 / (2 * ((∫ x, |s.toFun x 0| ∂μ) / 2)^2)) := by
  rw [scalar_unifiedConstant_eq_information s d hI, scalarUnifiedInformation_privacy]

theorem scalar_unifiedConstant_sampling (s : Score μ 1) (d : ℝ)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef) :
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      ENNReal.ofReal (d^2 / (operatorMatrix 1 (fisherInformation s)) 0 0) := by
  rw [scalar_unifiedConstant_eq_information s d hI, scalarUnifiedInformation_sampling]
end FormalDP
