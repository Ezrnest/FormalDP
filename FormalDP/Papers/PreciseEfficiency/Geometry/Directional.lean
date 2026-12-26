import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region
import FormalDP.Statistics.Scores.Truncation

/-!
# Papers / PreciseEfficiency / Geometry / Directional

Scalar projections characterize directional information, including the sampling endpoint.
-/

section

/-! Normalized scalar projections for `lem:unified-directional-envelope`.
The construction preserves the global, rather than essential, diameter. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d p : ℕ}

/-- Projection divided by the coefficient norm; the zero coefficient gives zero. -/
def normalizedProjection (u : E d) : E d →L[ℝ] ℝ := ‖u‖⁻¹ • innerSL ℝ u

@[simp] theorem normalizedProjection_apply (u z : E d) :
    normalizedProjection u z = ‖u‖⁻¹ * ⟪u, z⟫ := rfl

theorem normalizedProjection_norm_le (u : E d) : ‖normalizedProjection u‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [normalizedProjection, hu]
  · simp [normalizedProjection, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- A real statistic admissible for the scalar directional envelope. -/
def UnitDiameterStatistic.scalarProjection (Φ : UnitDiameterStatistic X (E d)) (u : E d) : UnitDiameterStatistic X ℝ :=
  Φ.map (normalizedProjection u) (normalizedProjection_norm_le u)

theorem scalarProjection_diameter (Φ : UnitDiameterStatistic X (E d)) (u : E d) :
    diameter (Φ.scalarProjection u).toFun ≤ diameter Φ.toFun :=
  diameter_linear_contraction Φ.toFun _ (normalizedProjection_norm_le u)

theorem scalarProjection_score (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (u : E d) (h : E p) :
    scoreOperator s (Φ.scalarProjection u).toFun ((Φ.scalarProjection u).memLp μ 2) h =
      ‖u‖⁻¹ * ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ := by
  change scoreOperator s (fun x => normalizedProjection u (Φ.toFun x)) _ h = _
  rw [scoreOperator_map s (Φ.memLp μ 2) (normalizedProjection u)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem scalarProjection_variance (Φ : UnitDiameterStatistic X (E d)) (u : E d) :
    ProbabilityTheory.variance (Φ.scalarProjection u).toFun μ =
      (‖u‖⁻¹)^2 * ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ := by
  change ProbabilityTheory.variance (fun x => ‖u‖⁻¹ * ⟪u, Φ.toFun x⟫) μ = _
  simp only [real_inner_comm u, ProbabilityTheory.variance_const_mul]

/-- Scalar information ratio with the manuscript's zero-over-zero convention. -/
def scalarInformationRatio (s : Score μ p) (φ : UnitDiameterStatistic X ℝ) (β : ℝ) (h : E p) : ℝ :=
  (scoreOperator s φ.toFun (φ.memLp μ 2) h)^2 /
    (β * ProbabilityTheory.variance φ.toFun μ + (1 - β) / 2)

theorem scalarProjection_ratio (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (β : ℝ) (h : E p) {u : E d} (hu : u ≠ 0) :
    scalarInformationRatio s (Φ.scalarProjection u) β h =
      ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫^2 /
        ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫ := by
  rw [scalarInformationRatio, scalarProjection_score, scalarProjection_variance,
    statisticMixedCovarianceOperator_quadratic]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hc : (‖u‖⁻¹)^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hn)
  have he : β * (‖u‖⁻¹ ^ 2 * ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ) +
      (1 - β) / 2 = ‖u‖⁻¹ ^ 2 *
      (β * ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ + (1 - β) / 2 * ‖u‖ ^ 2) := by
    field_simp
  rw [he, mul_pow, mul_div_mul_left _ _ hc]

/-- Each multivariate statistic has an exactly matching admissible scalar statistic
for a fixed direction. The choice may depend on both beta and the direction. -/
theorem exists_scalarInformationRatio_eq (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    ∃ φ : UnitDiameterStatistic X ℝ, scalarInformationRatio s φ β h =
      ⟪h, unifiedInformationOperator s Φ hβ h⟫ := by
  obtain ⟨u, hu⟩ := (unifiedInformation_rayleigh_isGreatest s Φ hβ h).1
  refine ⟨Φ.scalarProjection u, ?_⟩
  by_cases hz : u = 0
  · subst u
    rw [scalarInformationRatio, scalarProjection_score]
    simpa only [norm_zero, inv_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
      zero_div, inner_zero_left, map_zero] using hu
  · exact (scalarProjection_ratio s Φ β h hz).trans hu

/-- Agreement with the scalar expectation ratio in the manuscript. -/
theorem scalarInformationRatio_eq_integral (s : Score μ p) (φ : UnitDiameterStatistic X ℝ)
    (β : ℝ) (h : E p) :
    scalarInformationRatio s φ β h =
      (∫ x, φ.toFun x * ⟪s.toFun x, h⟫ ∂μ)^2 /
        (β * ProbabilityTheory.variance φ.toFun μ + (1 - β) / 2) := by
  simp only [scalarInformationRatio, scoreOperator_apply, smul_eq_mul, mul_comm]

theorem scalarInformationRatio_nonneg (s : Score μ p) (φ : UnitDiameterStatistic X ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    0 ≤ scalarInformationRatio s φ β h := by
  apply div_nonneg (sq_nonneg _)
  exact add_nonneg (mul_nonneg hβ.1 (ProbabilityTheory.variance_nonneg _ _))
    (div_nonneg (sub_nonneg.mpr hβ.2) (by norm_num))

/-- Every uniform scalar bound passes to the entire closed unified information region. -/
theorem unifiedInformationRegion_directional_le_of_scalar_bound (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) {C : ℝ}
    (hC : ∀ φ : UnitDiameterStatistic X ℝ, scalarInformationRatio s φ β h ≤ C)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J ∈ unifiedInformationRegion s hβ) :
    ⟪h, (operatorMatrix p).symm J h⟫ ≤ C := by
  apply closure_minimal (s := unifiedInformationGenerators s hβ)
    (t := {J | ⟪h, (operatorMatrix p).symm J h⟫ ≤ C}) ?_ ?_ hJ
  · rintro J ⟨d, Φ, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_scalarInformationRatio_eq s Φ hβ h
    have he : (operatorMatrix p).symm (unifiedStatisticInformation s Φ hβ) =
        unifiedInformationOperator s Φ hβ := by
      rw [← unifiedInformationOperator_matrix, ContinuousLinearEquiv.symm_apply_apply]
    change ⟪h, (operatorMatrix p).symm (unifiedStatisticInformation s Φ hβ) h⟫ ≤ C
    rw [he, ← hφ]
    exact hC φ
  · exact isClosed_le (continuous_const.inner (by fun_prop)) continuous_const
end FormalDP
end

end

section

/-! Scalar statistics embed into actual unified generators; the reverse comparison
for `lem:unified-directional-envelope`, including singular sampling covariance. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

def scalarTestCoefficient : E (Module.finrank ℝ ℝ) :=
  (stdOrthonormalBasis ℝ ℝ).repr 1

theorem scalarTestCoefficient_norm : ‖scalarTestCoefficient‖ = 1 := by
  simp [scalarTestCoefficient]

theorem scalarEuclidean_projection (φ : UnitDiameterStatistic X ℝ) (x : X) :
    ⟪φ.euclidean.toFun x, scalarTestCoefficient⟫ = φ.toFun x := by
  change ⟪(stdOrthonormalBasis ℝ ℝ).repr (φ.toFun x),
    (stdOrthonormalBasis ℝ ℝ).repr 1⟫ = _
  rw [LinearIsometryEquiv.inner_map_map]
  simp

theorem scalarEuclidean_score (s : Score μ p) (φ : UnitDiameterStatistic X ℝ) (h : E p) :
    ⟪scalarTestCoefficient, scoreOperator s φ.euclidean.toFun (φ.euclidean.memLp μ 2) h⟫ =
      scoreOperator s φ.toFun (φ.memLp μ 2) h := by
  have he : scoreOperator s φ.euclidean.toFun (φ.euclidean.memLp μ 2) =
      (stdOrthonormalBasis ℝ ℝ).repr.toLinearIsometry.toContinuousLinearMap.comp
        (scoreOperator s φ.toFun (φ.memLp μ 2)) := scoreOperator_map s (φ.memLp μ 2) _
  rw [he]
  change ⟪(stdOrthonormalBasis ℝ ℝ).repr 1,
    (stdOrthonormalBasis ℝ ℝ).repr _⟫ = _
  rw [LinearIsometryEquiv.inner_map_map]
  simp

theorem scalarInformationRatio_le_euclidean (s : Score μ p) (φ : UnitDiameterStatistic X ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    scalarInformationRatio s φ β h ≤ ⟪h, unifiedInformationOperator s φ.euclidean hβ h⟫ := by
  have hb := unifiedInformation_rayleigh_le s φ.euclidean hβ h scalarTestCoefficient
  simpa only [statisticMixedCovarianceOperator_quadratic, scalarEuclidean_projection,
    scalarEuclidean_score, scalarTestCoefficient_norm, one_pow, mul_one,
    scalarInformationRatio] using hb

/-- Every scalar ratio is bounded by the information of an actual admissible generator. -/
theorem scalarInformationRatio_le_generator (s : Score μ p) (φ : UnitDiameterStatistic X ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    ∃ J ∈ unifiedInformationGenerators s hβ,
      scalarInformationRatio s φ β h ≤ ⟪h, (operatorMatrix p).symm J h⟫ := by
  refine ⟨unifiedStatisticInformation s φ.euclidean hβ, ⟨_, φ.euclidean, rfl⟩, ?_⟩
  rw [← unifiedInformationOperator_matrix, ContinuousLinearEquiv.symm_apply_apply]
  exact scalarInformationRatio_le_euclidean s φ hβ h

/-- The two directional sets have precisely the same upper bounds. -/
theorem unified_directional_upperBounds_iff (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) (C : ℝ) :
    (∀ J ∈ unifiedInformationRegion s hβ, ⟪h, (operatorMatrix p).symm J h⟫ ≤ C) ↔
      (∀ φ : UnitDiameterStatistic X ℝ, scalarInformationRatio s φ β h ≤ C) := by
  constructor
  · intro hC φ
    obtain ⟨J, hJ, hb⟩ := scalarInformationRatio_le_generator s φ hβ h
    exact hb.trans (hC J (subset_closure hJ))
  · intro hC J hJ
    exact unifiedInformationRegion_directional_le_of_scalar_bound s hβ h hC hJ
end FormalDP
end

end

section

/-! The scalar supremum identity `eq:unified-directional-envelope` at a fixed distribution.
The separate privacy and sampling endpoint evaluations are not asserted here. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

def unifiedDirectionalValues (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) : Set ℝ :=
  (fun J => ⟪h, (operatorMatrix p).symm J h⟫) '' unifiedInformationRegion s hβ

theorem unifiedDirectionalValues_nonempty (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    (unifiedDirectionalValues s hβ h).Nonempty :=
  (unifiedInformationRegion_nonempty s hβ).image _

theorem unifiedDirectionalValues_isCompact (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    IsCompact (unifiedDirectionalValues s hβ h) :=
  (unifiedInformationRegion_isCompact s hβ).image (continuous_const.inner (by fun_prop))

theorem unified_directional_upperBounds_eq (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    upperBounds (unifiedDirectionalValues s hβ h) =
      upperBounds (Set.range (fun φ : UnitDiameterStatistic X ℝ => scalarInformationRatio s φ β h)) := by
  ext C
  simpa only [upperBounds, Set.mem_ofPred_eq, unifiedDirectionalValues,
    Set.forall_mem_image, Set.forall_mem_range] using unified_directional_upperBounds_iff s hβ h C

theorem scalarInformationRatio_isLUB (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    IsLUB (Set.range (fun φ : UnitDiameterStatistic X ℝ => scalarInformationRatio s φ β h))
      (sSup (unifiedDirectionalValues s hβ h)) := by
  have hl := isLUB_csSup (unifiedDirectionalValues_nonempty s hβ h)
    (unifiedDirectionalValues_isCompact s hβ h).bddAbove
  change IsLeast (upperBounds _) _ at hl ⊢
  rw [← unified_directional_upperBounds_eq s hβ h]
  exact hl

/-- Exact scalar reduction, for every direction and every beta endpoint. -/
theorem unified_directional_envelope (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    sSup (unifiedDirectionalValues s hβ h) =
      sSup (Set.range (fun φ : UnitDiameterStatistic X ℝ => scalarInformationRatio s φ β h)) := by
  exact ((scalarInformationRatio_isLUB s hβ h).csSup_eq
    ⟨_, ⟨UnitDiameterStatistic.const 0, rfl⟩⟩).symm

/-- The manuscript's integral form of the scalar supremum identity. -/
theorem unified_directional_envelope_integral (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    sSup (unifiedDirectionalValues s hβ h) =
      sSup (Set.range (fun φ : UnitDiameterStatistic X ℝ =>
        (∫ x, φ.toFun x * ⟪s.toFun x, h⟫ ∂μ)^2 /
          (β * ProbabilityTheory.variance φ.toFun μ + (1 - β) / 2))) := by
  simpa only [scalarInformationRatio_eq_integral] using unified_directional_envelope s hβ h

/-- The region supremum is attained in the closed region, with no claim that a
single statistic attains the scalar supremum. -/
theorem unified_directional_region_attainment (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (h : E p) :
    ∃ J ∈ unifiedInformationRegion s hβ,
      ⟪h, (operatorMatrix p).symm J h⟫ =
        sSup (Set.range (fun φ : UnitDiameterStatistic X ℝ => scalarInformationRatio s φ β h)) := by
  obtain ⟨J, hJ, he⟩ := (unifiedDirectionalValues_isCompact s hβ h).sSup_mem
    (unifiedDirectionalValues_nonempty s hβ h)
  exact ⟨J, hJ, he.trans (unified_directional_envelope s hβ h)⟩
end FormalDP
end

end

section

/-! `eq:unified-directional-privacy-regime`, including the zero-score case. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

theorem scalarInformationRatio_privacy_le (s : Score μ p) (φ : UnitDiameterStatistic X ℝ) (h : E p) :
    scalarInformationRatio s φ 0 h ≤ (directionalMoment s h)^2 / 2 := by
  have hb := abs_integral_mul_le_half_diameter (φ.memLp μ 2)
    (s.memLp.inner_const h) φ.diameter_le (score_mean_inner s h)
  change |scoreOperator s φ.toFun (φ.memLp μ 2) h| ≤ 1 / 2 * directionalMoment s h at hb
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (directionalMoment_nonneg s h))).mpr hb
  rw [sq_abs] at hs
  simp only [scalarInformationRatio, zero_mul, sub_zero, zero_add]
  norm_num at *
  nlinarith

theorem scalarInformationRatio_sign_privacy (s : Score μ p) (h : E p) :
    scalarInformationRatio s (signStatistic s h) 0 h = (directionalMoment s h)^2 / 2 := by
  rw [scalarInformationRatio, scoreOperator_signStatistic]
  ring

theorem scalarInformationRatio_privacy_isGreatest (s : Score μ p) (h : E p) :
    IsGreatest (Set.range (fun φ : UnitDiameterStatistic X ℝ => scalarInformationRatio s φ 0 h))
      ((directionalMoment s h)^2 / 2) :=
  ⟨⟨signStatistic s h, scalarInformationRatio_sign_privacy s h⟩,
    by rintro _ ⟨φ, rfl⟩; exact scalarInformationRatio_privacy_le s φ h⟩

/-- The privacy endpoint is half the squared first absolute directional score moment. -/
theorem unified_directional_privacy_endpoint (s : Score μ p) (h : E p) :
    sSup (unifiedDirectionalValues s (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) h) =
      (directionalMoment s h)^2 / 2 := by
  rw [unified_directional_envelope]
  exact (scalarInformationRatio_privacy_isGreatest s h).csSup_eq
end FormalDP
end

end

section

/-! Singular-safe directional sampling attainment by truncated variational tests.
No inverse Fisher matrix or nonzero directional variance is needed. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

def truncatedTestCoefficient (n : ℕ) (h : E p) : E p := (2 * ((n : ℝ) + 1)) • h

omit [IsProbabilityMeasure μ] in
theorem truncatedTest_projection (s : Score μ p) (n : ℕ) (h : E p) (x : X) :
    ⟪(truncatedScoreStatistic s n).toFun x, truncatedTestCoefficient n h⟫ =
      ⟪truncatedScore s n x, h⟫ := by
  have hn : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [truncatedScoreStatistic, truncatedTestCoefficient, real_inner_smul_left,
    inner_smul_right]
  field_simp

theorem truncatedTest_score (s : Score μ p) (n : ℕ) (h : E p) :
    ⟪truncatedTestCoefficient n h,
      scoreOperator s (truncatedScoreStatistic s n).toFun ((truncatedScoreStatistic s n).memLp μ 2) h⟫ =
      ∫ x, ⟪s.toFun x, h⟫ * ⟪truncatedScore s n x, h⟫ ∂μ := by
  rw [scoreOperator_apply, ← integral_inner
    (score_integrand_integrable s ((truncatedScoreStatistic s n).memLp μ 2) h)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [inner_smul_right, real_inner_comm ((truncatedScoreStatistic s n).toFun x) (truncatedTestCoefficient n h), truncatedTest_projection]

theorem truncatedScore_variance_tendsto (s : Score μ p) (h : E p) :
    Filter.Tendsto (fun n => ProbabilityTheory.variance (fun x => ⟪truncatedScore s n x, h⟫) μ)
      Filter.atTop (nhds ⟪h, fisherInformation s h⟫) := by
  simp only [ProbabilityTheory.variance_eq_sub ((truncatedScore_memLp s _).inner_const (𝕜 := ℝ) h),
    integral_inner_right ((truncatedScore_memLp s _).integrable (by norm_num))]
  simpa only [fisherInformation_quadratic, pow_two, Pi.mul_apply] using
    truncatedScore_centeredMomentExpression_tendsto s h h

/-- The variational tests converge to Fisher energy, even if that energy vanishes. -/
theorem truncatedTest_variational_tendsto (s : Score μ p) (h : E p) :
    Filter.Tendsto (fun n =>
      2 * ⟪truncatedTestCoefficient n h,
        scoreOperator s (truncatedScoreStatistic s n).toFun ((truncatedScoreStatistic s n).memLp μ 2) h⟫ -
      ⟪truncatedTestCoefficient n h,
        statisticMixedCovarianceOperator (truncatedScoreStatistic s n) μ 1 (truncatedTestCoefficient n h)⟫)
      Filter.atTop (nhds ⟪h, fisherInformation s h⟫) := by
  simp only [truncatedTest_score, statisticMixedCovarianceOperator_quadratic,
    truncatedTest_projection, one_mul, sub_self, zero_div, zero_mul, add_zero]
  have hc : Filter.Tendsto (fun n => ∫ x, ⟪s.toFun x, h⟫ * ⟪truncatedScore s n x, h⟫ ∂μ)
      Filter.atTop (nhds ⟪h, fisherInformation s h⟫) := by
    simpa only [fisherInformation_quadratic, pow_two] using truncatedScore_crossMoment_tendsto s h h
  have he : 2 * ⟪h, fisherInformation s h⟫ - ⟪h, fisherInformation s h⟫ =
      ⟪h, fisherInformation s h⟫ := by ring
  simpa only [he] using (hc.const_mul 2).sub (truncatedScore_variance_tendsto s h)

theorem unified_directional_sampling_le (s : Score μ p) (h : E p)
    {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J ∈ unifiedInformationRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) :
    ⟪h, (operatorMatrix p).symm J h⟫ ≤ ⟪h, fisherInformation s h⟫ := by
  have hb : LoewnerLE ((operatorMatrix p).symm J) (fisherInformation s) :=
    (loewnerLE_iff_matrix _ _).mpr (by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        unifiedInformationRegion_one_le_fisher s hJ)
  have hq := hb.2 h
  change 0 ≤ ⟪h, fisherInformation s h - (operatorMatrix p).symm J h⟫ at hq
  rw [inner_sub_right] at hq
  linarith

/-- The sampling endpoint holds without positive definiteness, including zero directions. -/
theorem unified_directional_sampling_endpoint (s : Score μ p) (h : E p) :
    sSup (unifiedDirectionalValues s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) h) =
      ⟪h, fisherInformation s h⟫ := by
  let hβ : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hn := unifiedDirectionalValues_nonempty s hβ h
  have hb := (unifiedDirectionalValues_isCompact s hβ h).bddAbove
  apply le_antisymm
  · apply csSup_le hn
    rintro _ ⟨J, hJ, rfl⟩
    exact unified_directional_sampling_le s h hJ
  · apply le_of_tendsto (truncatedTest_variational_tendsto s h)
    apply Filter.Eventually.of_forall
    intro n
    apply (unifiedInformation_variational_le s (truncatedScoreStatistic s n) hβ h
      (truncatedTestCoefficient n h)).trans
    apply le_csSup hb
    refine ⟨unifiedStatisticInformation s (truncatedScoreStatistic s n) hβ,
      subset_closure ⟨_, truncatedScoreStatistic s n, rfl⟩, ?_⟩
    dsimp only
    rw [← unifiedInformationOperator_matrix, ContinuousLinearEquiv.symm_apply_apply]

/-- Equivalent scalar supremum evaluation at the sampling endpoint. -/
theorem scalarInformationRatio_sampling_supremum (s : Score μ p) (h : E p) :
    sSup (Set.range (fun φ : UnitDiameterStatistic X ℝ => scalarInformationRatio s φ 1 h)) =
      ⟪h, fisherInformation s h⟫ := by
  rw [← unified_directional_envelope s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) h]
  exact unified_directional_sampling_endpoint s h
end FormalDP
end

end
