import FormalDP.Statistics.Scores.Basic
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region
import FormalDP.LinearAlgebra.Operators
import FormalDP.LinearAlgebra.HilbertSchmidt

/-!
# Papers / PreciseEfficiency / Geometry / Diameter / FisherBounds

Fisher information bounds the information attainable under a diameter constraint.
-/

section

/-! Fisher covariance and its null directions, for `prop:dc-info-prop` (iv).
These are fixed-distribution results; the regular-model bridge is separate. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem directionalMoment_eq_zero_of_fisher_zero (s : Score μ p) (h : E p)
    (hh : ⟪h, fisherInformation s h⟫ = 0) : directionalMoment s h = 0 := by
  have heq := (fisherInformation_quadratic_eq_zero_iff s h).mp hh
  change (∫ x, |⟪s.toFun x, h⟫| ∂μ) = 0
  calc
    _ = ∫ _ : X, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [heq] with x hx
      simp [hx]
    _ = 0 := integral_zero _ _

/-- A positive-definite feasible information matrix excludes every Fisher null direction. -/
theorem fisherInformation_positiveDefinite_of_feasible (s : Score μ p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s) (hpos : PositiveDefinite J) :
    PositiveDefinite (fisherInformation s) := by
  refine ⟨fisherInformation_selfAdjoint s, fun h hh => ?_⟩
  have hf := (fisherInformation_positiveSemidefinite s).2 h
  by_contra hn
  have hz : ⟪h, fisherInformation s h⟫ = 0 := le_antisymm (le_of_not_gt hn) hf
  have hb := diameterInformationRegion_directional_bound s h hJ
  rw [directionalMoment_eq_zero_of_fisher_zero s h hz] at hb
  have hp := hpos.2 h hh
  norm_num at hb
  linarith

theorem directionalMoment_sq_le_fisher (s : Score μ p) (h : E p) :
    directionalMoment s h ^ 2 ≤ ⟪h, fisherInformation s h⟫ := by
  rw [fisherInformation_quadratic]
  simpa only [directionalMoment, Real.norm_eq_abs, sq_abs] using
    sq_integral_le_integral_sq (s.memLp.inner_const (𝕜 := ℝ) h).norm

/-- `eq:info-region-fisher-bound`: the sharp universal Fisher upper bound. -/
theorem diameterInformationRegion_le_quarter_fisher (s : Score μ p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s) :
    LoewnerLE J ((1 / 4 : ℝ) • fisherInformation s) := by
  refine ⟨?_, fun h => ?_⟩
  · simp [(diameterInformationRegion_positiveSemidefinite s hJ).1, fisherInformation_selfAdjoint]
  · change 0 ≤ ⟪h, (1 / 4 : ℝ) • fisherInformation s h - J h⟫
    rw [inner_sub_right, inner_smul_right]
    have hb := diameterInformationRegion_directional_bound s h hJ
    have hf := directionalMoment_sq_le_fisher s h
    nlinarith

theorem diameterInformationRegion_trace_le_quarter_fisher (s : Score μ p)
    {J : E p →L[ℝ] E p} (hJ : J ∈ diameterInformationRegion s) :
    Matrix.trace (operatorMatrix p J) ≤ (1 / 4 : ℝ) * Matrix.trace (operatorMatrix p (fisherInformation s)) := by
  have hp := (loewnerLE_iff_matrix _ _).mp (diameterInformationRegion_le_quarter_fisher s hJ)
  have ht := hp.trace_nonneg
  simpa only [map_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] using ht

/-- The manuscript's trace envelope Γ at a fixed distribution. -/
def traceInformationEnvelope (s : Score μ p) : ℝ :=
  sSup ((fun J => Matrix.trace (operatorMatrix p J)) '' diameterInformationRegion s)

theorem traceInformationEnvelope_le_quarter_fisher (s : Score μ p) :
    traceInformationEnvelope s ≤ (1 / 4 : ℝ) * Matrix.trace (operatorMatrix p (fisherInformation s)) := by
  apply csSup_le ((diameterInformationRegion_nonempty s).image _)
  rintro _ ⟨J, hJ, rfl⟩
  exact diameterInformationRegion_trace_le_quarter_fisher s hJ
end FormalDP
end

end

section

/-! An explicit globally bounded score statistic for `prop:dc-info-prop` (iv).
The strictly positive radial weight avoids a truncation-limit argument. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- A strictly positive bounded radial weight. -/
def scoreWeight (z : E p) : ℝ := 1 / (2 * (1 + ‖z‖))

theorem scoreWeight_pos (z : E p) : 0 < scoreWeight z := by
  unfold scoreWeight
  positivity

/-- The image lies in the ball of radius one half. -/
def boundedScoreMap (z : E p) : E p := scoreWeight z • z

theorem boundedScoreMap_norm_le (z : E p) : ‖boundedScoreMap z‖ ≤ 1 / 2 := by
  rw [boundedScoreMap, norm_smul, Real.norm_eq_abs, abs_of_pos (scoreWeight_pos z)]
  change 1 / (2 * (1 + ‖z‖)) * ‖z‖ ≤ 1 / 2
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + ‖z‖))).mpr
  nlinarith [norm_nonneg z]

theorem boundedScoreMap_continuous : Continuous (boundedScoreMap (p := p)) := by
  unfold boundedScoreMap scoreWeight
  apply Continuous.fun_smul
  · exact continuous_const.div₀ (continuous_const.fun_mul (continuous_const.fun_add continuous_norm))
      (fun z => ne_of_gt (by positivity))
  · exact continuous_id

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A global measurable version is selected before applying the radial map. -/
def boundedScoreStatistic (s : Score μ p) : UnitDiameterStatistic X (E p) where
  toFun := fun x => boundedScoreMap (s.memLp.aestronglyMeasurable.mk s.toFun x)
  measurable_toFun := boundedScoreMap_continuous.measurable.comp
    s.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  diameter_le := by
    intro x y
    apply (norm_sub_le _ _).trans
    have hx := boundedScoreMap_norm_le (s.memLp.aestronglyMeasurable.mk s.toFun x)
    have hy := boundedScoreMap_norm_le (s.memLp.aestronglyMeasurable.mk s.toFun y)
    linarith

theorem boundedScoreStatistic_ae_eq (s : Score μ p) :
    (boundedScoreStatistic s).toFun =ᵐ[μ] fun x => scoreWeight (s.toFun x) • s.toFun x := by
  filter_upwards [s.memLp.aestronglyMeasurable.ae_eq_mk] with x hx
  change boundedScoreMap (s.memLp.aestronglyMeasurable.mk s.toFun x) = _
  rw [← hx]
  rfl

theorem boundedScore_quadratic_integrand_ae (s : Score μ p) (h : E p) :
    (fun x => ⟪h, ⟪s.toFun x, h⟫ • (boundedScoreStatistic s).toFun x⟫) =ᵐ[μ]
      (fun x => scoreWeight (s.toFun x) * ⟪s.toFun x, h⟫ ^ 2) := by
  filter_upwards [boundedScoreStatistic_ae_eq s] with x hx
  rw [hx, inner_smul_right, inner_smul_right, real_inner_comm h]
  ring

variable [IsProbabilityMeasure μ]

theorem boundedScore_quadratic_integrable (s : Score μ p) (h : E p) :
    Integrable (fun x => scoreWeight (s.toFun x) * ⟪s.toFun x, h⟫ ^ 2) μ :=
  (Integrable.const_inner h (score_integrand_integrable s ((boundedScoreStatistic s).memLp μ 2) h)).congr
    (boundedScore_quadratic_integrand_ae s h)

theorem boundedScoreOperator_quadratic (s : Score μ p) (h : E p) :
    ⟪h, scoreOperator s (boundedScoreStatistic s).toFun ((boundedScoreStatistic s).memLp μ 2) h⟫ =
      ∫ x, scoreWeight (s.toFun x) * ⟪s.toFun x, h⟫ ^ 2 ∂μ := by
  rw [scoreOperator_apply, ← integral_inner
    (score_integrand_integrable s ((boundedScoreStatistic s).memLp μ 2) h)]
  exact integral_congr_ae (boundedScore_quadratic_integrand_ae s h)

/-- Positive Fisher information gives a strictly positive weighted score form. -/
theorem boundedScoreOperator_quadratic_pos (s : Score μ p)
    (hs : PositiveDefinite (fisherInformation s)) (h : E p) (hh : h ≠ 0) :
    0 < ⟪h, scoreOperator s (boundedScoreStatistic s).toFun ((boundedScoreStatistic s).memLp μ 2) h⟫ := by
  rw [boundedScoreOperator_quadratic]
  have hn : ∀ x, 0 ≤ scoreWeight (s.toFun x) * ⟪s.toFun x, h⟫ ^ 2 :=
    fun x => mul_nonneg (scoreWeight_pos _).le (sq_nonneg _)
  apply lt_of_le_of_ne (integral_nonneg hn)
  intro hz
  have heq := (integral_eq_zero_iff_of_nonneg hn (boundedScore_quadratic_integrable s h)).mp hz.symm
  have hzero : (fun x => ⟪s.toFun x, h⟫) =ᵐ[μ] 0 := by
    filter_upwards [heq] with x hx
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (ne_of_gt (scoreWeight_pos _)))
  have hf := (fisherInformation_quadratic_eq_zero_iff s h).mpr hzero
  exact (ne_of_gt (hs.2 h hh)) hf

theorem boundedScoreGram_positiveDefinite (s : Score μ p)
    (hs : PositiveDefinite (fisherInformation s)) :
    PositiveDefinite (gram (scoreOperator s (boundedScoreStatistic s).toFun
      ((boundedScoreStatistic s).memLp μ 2))) := by
  refine ⟨gram_selfAdjoint _, fun h hh => ?_⟩
  rw [gram_inner]
  apply real_inner_self_pos.mpr
  intro hz
  have hp := boundedScoreOperator_quadratic_pos s hs h hh
  rw [hz, inner_zero_right] at hp
  exact (lt_irrefl 0) hp

/-- `prop:dc-info-prop` (iv), with a generating statistic as witness. -/
theorem exists_positiveDefinite_generator_iff (s : Score μ p) :
    (∃ J ∈ diameterInformationGenerators s, PositiveDefinite J) ↔
      PositiveDefinite (fisherInformation s) := by
  constructor
  · rintro ⟨J, hJ, hp⟩
    exact fisherInformation_positiveDefinite_of_feasible s (subset_closure hJ) hp
  · intro hs
    exact ⟨_, ⟨p, boundedScoreStatistic s, rfl⟩, boundedScoreGram_positiveDefinite s hs⟩

/-- `prop:dc-info-prop` (iv), for the closed information region. -/
theorem exists_positiveDefinite_information_iff (s : Score μ p) :
    (∃ J ∈ diameterInformationRegion s, PositiveDefinite J) ↔
      PositiveDefinite (fisherInformation s) := by
  constructor
  · rintro ⟨J, hJ, hp⟩
    exact fisherInformation_positiveDefinite_of_feasible s hJ hp
  · intro hs
    obtain ⟨J, hJ, hp⟩ := (exists_positiveDefinite_generator_iff s).mpr hs
    exact ⟨J, subset_closure hJ, hp⟩

/-- The original matrix formulation of positive-definite feasibility. -/
theorem exists_posDef_matrixInformation_iff (s : Score μ p) :
    (∃ J ∈ diameterMatrixInformationRegion s, Matrix.PosDef J) ↔
      Matrix.PosDef (operatorMatrix p (fisherInformation s)) := by
  rw [operatorMatrix_posDef_iff]
  constructor
  · rintro ⟨J, hJ, hp⟩
    rw [diameterMatrixInformationRegion_eq_image] at hJ
    obtain ⟨A, hA, rfl⟩ := hJ
    exact fisherInformation_positiveDefinite_of_feasible s hA ((operatorMatrix_posDef_iff A).mp hp)
  · intro hs
    obtain ⟨J, hJ, hp⟩ := (exists_positiveDefinite_information_iff s).mpr hs
    refine ⟨operatorMatrix p J, ?_, (operatorMatrix_posDef_iff J).mpr hp⟩
    rw [diameterMatrixInformationRegion_eq_image]
    exact ⟨J, hJ, rfl⟩
end FormalDP
end

end

section

/-! Trace coefficient Gamma, manuscript `eq:diameter-score-coefficient`. -/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {p d : ℕ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The nonnegative extended supremum of traces over the full information region. -/
def informationCoefficient (s : Score μ p) : ℝ≥0∞ :=
  ⨆ J : diameterInformationRegion s, ENNReal.ofReal (Matrix.trace (operatorMatrix p J.val))

/-- Closure does not change Gamma: this is the second formula in the manuscript definition. -/
theorem informationCoefficient_eq_iSup_hilbertSchmidt (s : Score μ p) :
    informationCoefficient s = ⨆ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)),
      ENNReal.ofReal (hilbertSchmidtNorm (scoreOperator s Φ.toFun (Φ.memLp μ 2)) ^ 2) := by
  apply le_antisymm
  · apply iSup_le
    intro J
    apply closure_minimal (t := {K | ENNReal.ofReal (Matrix.trace (operatorMatrix p K)) ≤
      ⨆ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)),
        ENNReal.ofReal (hilbertSchmidtNorm (scoreOperator s Φ.toFun (Φ.memLp μ 2)) ^ 2)}) ?_
      (isClosed_le (ENNReal.continuous_ofReal.comp continuous_trace_operatorMatrix)
        continuous_const) J.property
    rintro _ ⟨d, Φ, rfl⟩
    rw [Set.mem_ofPred_eq, trace_operatorMatrix_gram]
    exact le_iSup_of_le d (le_iSup_of_le Φ le_rfl)
  · apply iSup_le
    intro d
    apply iSup_le
    intro Φ
    rw [← trace_operatorMatrix_gram]
    exact le_iSup_of_le ⟨_, subset_closure ⟨d, Φ, rfl⟩⟩ le_rfl

/-- Compatibility with the existing real trace envelope; no duplicate notion of Gamma. -/
theorem informationCoefficient_toReal_eq_traceEnvelope (s : Score μ p) :
    (informationCoefficient s).toReal = traceInformationEnvelope s := by
  have hp : ∀ J : diameterInformationRegion s, 0 ≤ Matrix.trace (operatorMatrix p J.val) :=
    fun J => ((operatorMatrix_posSemidef_iff J.val).mpr
      (diameterInformationRegion_positiveSemidefinite s J.property)).trace_nonneg
  rw [informationCoefficient, ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _)]
  unfold traceInformationEnvelope
  rw [← sSup_range]
  congr 1
  ext a
  simp

/-- A uniform squared HS bound controls the coefficient, including its closure. -/
theorem informationCoefficient_le (s : Score μ p) (c : ℝ)
    (hc : ∀ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)),
      hilbertSchmidtNorm (scoreOperator s Φ.toFun (Φ.memLp μ 2)) ^ 2 ≤ c) :
    informationCoefficient s ≤ ENNReal.ofReal c := by
  rw [informationCoefficient_eq_iSup_hilbertSchmidt]
  exact iSup_le fun d => iSup_le fun Φ => ENNReal.ofReal_le_ofReal (hc d Φ)
/-- Every point of the information region has trace below its real trace envelope. -/
theorem diameterInformationRegion_trace_le_envelope (s : Score μ p) {J : E p →L[ℝ] E p}
    (hJ : J ∈ diameterInformationRegion s) :
    Matrix.trace (operatorMatrix p J) ≤ traceInformationEnvelope s := by
  have hb : BddAbove ((fun J => Matrix.trace (operatorMatrix p J)) '' diameterInformationRegion s) := by
    refine ⟨(1 / 4 : ℝ) * Matrix.trace (operatorMatrix p (fisherInformation s)), ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    exact diameterInformationRegion_trace_le_quarter_fisher s hK
  exact le_csSup hb ⟨J, hJ, rfl⟩

end FormalDP
end

end
