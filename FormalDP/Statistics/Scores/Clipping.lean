import FormalDP.Statistics.Scores.Symmetry
import FormalDP.Probability.RadialClipping

/-!
# Radially clipped score statistics

The continuous radial map gives a globally valid diameter-one statistic from
an a.e. score. Its radius moments and central-symmetry centering are proved
without assuming isotropic covariance or a lossless spherical reduction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Half of the radial projection onto the unit ball after scaling by t. -/
def clippedScoreVector (t : ℝ) (z : E p) : E p :=
  (2 * max t ‖z‖)⁻¹ • z

theorem continuous_clippedScoreVector {t : ℝ} (ht : 0 < t) :
    Continuous (clippedScoreVector (p := p) t) := by
  apply Continuous.fun_smul _ continuous_id
  apply Continuous.fun_inv₀ (continuous_const.fun_mul (continuous_const.max continuous_norm))
  intro z
  have hh : 0 < 2 * max t ‖z‖ := mul_pos (by norm_num) (lt_of_lt_of_le ht (le_max_left _ _))
  exact ne_of_gt hh

theorem clippedScoreVector_norm {t : ℝ} (ht : 0 < t) (z : E p) :
    ‖clippedScoreVector t z‖ = min (‖z‖/t) 1 / 2 := by
  have hm : 0 < max t ‖z‖ := lt_of_lt_of_le ht (le_max_left _ _)
  rw [clippedScoreVector, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  by_cases h : ‖z‖ ≤ t
  · rw [max_eq_left h, min_eq_left ((div_le_one ht).mpr h)]
    field_simp
  · rw [max_eq_right (le_of_not_ge h), min_eq_right ((one_le_div ht).mpr (le_of_not_ge h))]
    have hn : ‖z‖ ≠ 0 := ne_of_gt (lt_trans ht (lt_of_not_ge h))
    field_simp

theorem clippedScoreVector_norm_le {t : ℝ} (ht : 0 < t) (z : E p) :
    ‖clippedScoreVector t z‖ ≤ 1/2 := by
  rw [clippedScoreVector_norm ht]
  exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

theorem clippedScoreVector_zero (t : ℝ) : clippedScoreVector (p := p) t 0 = 0 := by
  simp [clippedScoreVector]

theorem clippedScoreVector_neg (t : ℝ) (z : E p) :
    clippedScoreVector t (-z) = -clippedScoreVector t z := by
  simp [clippedScoreVector]

/-- Equivariance holds for every orthogonal transformation, at every input. -/
theorem clippedScoreVector_isometry (t : ℝ) (G : E p ≃ₗᵢ[ℝ] E p) (z : E p) :
    clippedScoreVector t (G z) = G (clippedScoreVector t z) := by
  simp [clippedScoreVector]

/-- Agreement with the manuscript's normalized-direction formula away from zero. -/
theorem clippedScoreVector_eq_direction {t : ℝ} (ht : 0 < t) {z : E p} (hz : z ≠ 0) :
    clippedScoreVector t z = (min (‖z‖/t) 1 / (2*‖z‖)) • z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  unfold clippedScoreVector
  congr 1
  by_cases h : ‖z‖ ≤ t
  · rw [max_eq_left h, min_eq_left ((div_le_one ht).mpr h)]
    field_simp
  · rw [max_eq_right (le_of_not_ge h), min_eq_right ((one_le_div ht).mpr (le_of_not_ge h))]
    simp [one_div]

theorem clippedScoreVector_inner {t : ℝ} (ht : 0 < t) (z : E p) :
    ⟪z, clippedScoreVector t z⟫ = ‖z‖ * unitClip (‖z‖/t) / 2 := by
  rw [clippedScoreVector, inner_smul_right, real_inner_self_eq_norm_sq]
  unfold unitClip
  rw [max_eq_left (div_nonneg (norm_nonneg z) ht.le)]
  by_cases h : ‖z‖ ≤ t
  · rw [max_eq_left h, min_eq_left ((div_le_one ht).mpr h)]
    field_simp
  · rw [max_eq_right (le_of_not_ge h), min_eq_right ((one_le_div ht).mpr (le_of_not_ge h))]
    have hn : ‖z‖ ≠ 0 := ne_of_gt (lt_trans ht (lt_of_not_ge h))
    field_simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Choose a measurable score version, then clip at every input, including
null inputs. The construction is valid without a pointwise score bound. -/
def clippedScoreStatistic (s : Score μ p) (t : ℝ) (ht : 0 < t) :
    UnitDiameterStatistic X (E p) where
  toFun x := clippedScoreVector t (s.memLp.aestronglyMeasurable.mk s.toFun x)
  measurable_toFun := (continuous_clippedScoreVector ht).measurable.comp
    s.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  diameter_le x y := (norm_sub_le _ _).trans (by
    linarith [clippedScoreVector_norm_le ht (s.memLp.aestronglyMeasurable.mk s.toFun x),
      clippedScoreVector_norm_le ht (s.memLp.aestronglyMeasurable.mk s.toFun y)])

theorem clippedScoreStatistic_ae_eq (s : Score μ p) {t : ℝ} (ht : 0 < t) :
    (clippedScoreStatistic s t ht).toFun =ᵐ[μ] fun x => clippedScoreVector t (s.toFun x) := by
  filter_upwards [s.memLp.aestronglyMeasurable.ae_eq_mk] with x hx
  exact congrArg (clippedScoreVector t) hx.symm

theorem clippedScoreStatistic_norm_le (s : Score μ p) {t : ℝ} (ht : 0 < t) (x : X) :
    ‖(clippedScoreStatistic s t ht).toFun x‖ ≤ 1/2 :=
  clippedScoreVector_norm_le ht _

theorem clippedScoreStatistic_norm_sq_integral (s : Score μ p) {t : ℝ} (ht : 0 < t) :
    (∫ x, ‖(clippedScoreStatistic s t ht).toFun x‖^2 ∂μ) =
      (1/4 : ℝ)*(∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [clippedScoreStatistic_ae_eq s ht] with x hx
  rw [hx, clippedScoreVector_norm ht]
  unfold unitClip
  rw [max_eq_left (div_nonneg (norm_nonneg _) ht.le)]
  ring

theorem clippedScoreStatistic_score_pairing (s : Score μ p) {t : ℝ} (ht : 0 < t) :
    (∫ x, ⟪s.toFun x, (clippedScoreStatistic s t ht).toFun x⟫ ∂μ) =
      (∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ)/2 := by
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [clippedScoreStatistic_ae_eq s ht] with x hx
  rw [hx, clippedScoreVector_inner ht]

/-- Central symmetry in law suffices to center the actual clipped statistic. -/
theorem clippedScoreStatistic_integral (s : Score μ p)
    (hs : IdentDistrib s.toFun (fun x => -s.toFun x) μ μ) {t : ℝ} (ht : 0 < t) :
    (∫ x, (clippedScoreStatistic s t ht).toFun x ∂μ) = 0 := by
  have he := (hs.comp (continuous_clippedScoreVector ht).measurable).integral_eq
  simp only [Function.comp_apply, clippedScoreVector_neg, integral_neg] at he
  rw [integral_congr_ae (clippedScoreStatistic_ae_eq s ht)]
  have hh : (2 : ℝ) • (∫ x, clippedScoreVector t (s.toFun x) ∂μ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

variable [IsProbabilityMeasure μ]

/-- The trace of score calibration is fixed by the scalar radial moment. -/
theorem clippedScoreStatistic_score_trace (s : Score μ p) {t : ℝ} (ht : 0 < t) :
    (∑ i : Fin p, ⟪EuclideanSpace.basisFun (Fin p) ℝ i,
      scoreOperator s (clippedScoreStatistic s t ht).toFun
        ((clippedScoreStatistic s t ht).memLp μ 2) (EuclideanSpace.basisFun (Fin p) ℝ i)⟫) =
      (∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ)/2 := by
  have he := scoreOperator_hilbertSchmidt_pairing s (clippedScoreStatistic s t ht)
    (ContinuousLinearMap.id ℝ (E p))
  simpa only [ContinuousLinearMap.id_apply, clippedScoreStatistic_score_pairing s ht] using he

/-- Spherical symmetry is invariance in law, not pointwise symmetry of a
chosen score representative. -/
def Score.IsSpherical (s : Score μ p) : Prop :=
  ∀ G : E p ≃ₗᵢ[ℝ] E p, IdentDistrib s.toFun (fun x => G (s.toFun x)) μ μ

omit [IsProbabilityMeasure μ] in
theorem Score.IsSpherical.centralSymmetry {s : Score μ p} (hs : s.IsSpherical) :
    IdentDistrib s.toFun (fun x => -s.toFun x) μ μ :=
  hs (LinearIsometryEquiv.neg ℝ)

theorem clippedScoreStatistic_scoreOperator_apply (s : Score μ p) {t : ℝ} (ht : 0 < t)
    (v : E p) :
    scoreOperator s (clippedScoreStatistic s t ht).toFun
      ((clippedScoreStatistic s t ht).memLp μ 2) v =
      ∫ x, ⟪s.toFun x, v⟫ • clippedScoreVector t (s.toFun x) ∂μ := by
  rw [scoreOperator_apply]
  apply integral_congr_ae
  filter_upwards [clippedScoreStatistic_ae_eq s ht] with x hx
  rw [hx]

/-- Invariance in law and radial equivariance imply operator commutation. -/
theorem clippedScoreStatistic_scoreOperator_commutes (s : Score μ p)
    (hs : s.IsSpherical) {t : ℝ} (ht : 0 < t) (G : E p ≃ₗᵢ[ℝ] E p) (v : E p) :
    scoreOperator s (clippedScoreStatistic s t ht).toFun
      ((clippedScoreStatistic s t ht).memLp μ 2) (G v) =
    G (scoreOperator s (clippedScoreStatistic s t ht).toFun
      ((clippedScoreStatistic s t ht).memLp μ 2) v) := by
  simp only [clippedScoreStatistic_scoreOperator_apply s ht]
  have he := ((hs G).comp
    (((continuous_id.inner (𝕜 := ℝ) continuous_const).fun_smul (continuous_clippedScoreVector ht)).measurable :
      Measurable (fun z : E p => ⟪z, G v⟫ • clippedScoreVector t z))).integral_eq
  simp only [Function.comp_apply, id_eq, clippedScoreVector_isometry, G.inner_map_map] at he
  rw [he]
  simpa using G.toLinearIsometry.integral_comp_comm
    (fun x => ⟪s.toFun x, v⟫ • clippedScoreVector t (s.toFun x))

/-- Isotropy of the clipped calibration is derived from spherical symmetry. -/
theorem clippedScoreStatistic_scoreOperator_scalar (s : Score μ p)
    (hs : s.IsSpherical) {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, scoreOperator s (clippedScoreStatistic s t ht).toFun
      ((clippedScoreStatistic s t ht).memLp μ 2) = a • ContinuousLinearMap.id ℝ (E p) :=
  exists_scalar_of_commutes_isometries _ (clippedScoreStatistic_scoreOperator_commutes s hs ht)

/-- Spherical symmetry fixes the full calibration, not only its trace. -/
theorem clippedScoreStatistic_scoreOperator (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    scoreOperator s (clippedScoreStatistic s t ht).toFun
      ((clippedScoreStatistic s t ht).memLp μ 2) =
      ((∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ)/(2*(p : ℝ))) •
        ContinuousLinearMap.id ℝ (E p) := by
  obtain ⟨a, ha⟩ := clippedScoreStatistic_scoreOperator_scalar s hs ht
  have htrace := clippedScoreStatistic_score_trace s ht
  rw [ha] at htrace
  simp [inner_smul_right] at htrace
  rw [ha]
  congr 1
  have hp' : (p : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff (mul_ne_zero (by norm_num) hp')).mpr
  nlinarith

theorem clippedScoreStatistic_covariance_apply (s : Score μ p)
    (hs : IdentDistrib s.toFun (fun x => -s.toFun x) μ μ) {t : ℝ} (ht : 0 < t)
    (v : E p) :
    statisticCovarianceOperator (clippedScoreStatistic s t ht) μ v =
      ∫ x, ⟪clippedScoreVector t (s.toFun x), v⟫ • clippedScoreVector t (s.toFun x) ∂μ := by
  rw [statisticCovarianceOperator_apply]
  simp only [centeredStatistic, clippedScoreStatistic_integral s hs ht, sub_zero]
  apply integral_congr_ae
  filter_upwards [clippedScoreStatistic_ae_eq s ht] with x hx
  rw [hx]

theorem clippedScoreStatistic_covariance_commutes (s : Score μ p)
    (hs : s.IsSpherical) {t : ℝ} (ht : 0 < t) (G : E p ≃ₗᵢ[ℝ] E p) (v : E p) :
    statisticCovarianceOperator (clippedScoreStatistic s t ht) μ (G v) =
      G (statisticCovarianceOperator (clippedScoreStatistic s t ht) μ v) := by
  simp only [clippedScoreStatistic_covariance_apply s hs.centralSymmetry ht]
  have he := ((hs G).comp
    ((((continuous_clippedScoreVector ht).inner (𝕜 := ℝ) continuous_const).fun_smul
      (continuous_clippedScoreVector ht)).measurable :
      Measurable (fun z : E p => ⟪clippedScoreVector t z, G v⟫ • clippedScoreVector t z))).integral_eq
  simp only [Function.comp_apply, clippedScoreVector_isometry, G.inner_map_map] at he
  rw [he]
  simpa using G.toLinearIsometry.integral_comp_comm
    (fun x => ⟪clippedScoreVector t (s.toFun x), v⟫ • clippedScoreVector t (s.toFun x))

theorem clippedScoreStatistic_covariance_trace (s : Score μ p)
    (hs : IdentDistrib s.toFun (fun x => -s.toFun x) μ μ) {t : ℝ} (ht : 0 < t) :
    (∑ i : Fin p, ⟪EuclideanSpace.basisFun (Fin p) ℝ i,
      statisticCovarianceOperator (clippedScoreStatistic s t ht) μ
        (EuclideanSpace.basisFun (Fin p) ℝ i)⟫) =
      (1/4 : ℝ)*(∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ) := by
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  let Φ := clippedScoreStatistic s t ht
  calc
    _ = ∑ i : Fin p, ∫ x, ⟪Φ.toFun x, e i⟫^2 ∂μ := by
      simp only [statisticCovarianceOperator_quadratic, centeredStatistic, clippedScoreStatistic_integral s hs ht, sub_zero]
      rfl
    _ = ∫ x, ∑ i : Fin p, ⟪Φ.toFun x, e i⟫^2 ∂μ := by
      exact (integral_finsetSum _ (fun i _ => ((Φ.memLp μ 2).inner_const (e i)).integrable_sq)).symm
    _ = ∫ x, ‖Φ.toFun x‖^2 ∂μ := by
      congr 1
      ext x
      exact e.sum_sq_inner_left _
    _ = _ := clippedScoreStatistic_norm_sq_integral s ht

/-- The covariance coefficient follows from symmetry and the actual second
moment of the globally valid clipped statistic. -/
theorem clippedScoreStatistic_covariance (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    statisticCovarianceOperator (clippedScoreStatistic s t ht) μ =
      ((∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ)/(4*(p : ℝ))) •
        ContinuousLinearMap.id ℝ (E p) := by
  obtain ⟨a, ha⟩ := exists_scalar_of_commutes_isometries _
    (clippedScoreStatistic_covariance_commutes s hs ht)
  have htrace := clippedScoreStatistic_covariance_trace s hs.centralSymmetry ht
  rw [ha] at htrace
  simp [inner_smul_right] at htrace
  rw [ha]
  congr 1
  have hp' : (p : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff (mul_ne_zero (by norm_num) hp')).mpr
  nlinarith

omit [IsProbabilityMeasure μ] in
/-- Positive score energy excludes the zero-dimensional parameter space. -/
theorem Score.pos_dimension_of_secondMoment (s : Score μ p)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) : 0 < p := by
  by_contra hp
  have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
  subst p
  have hz (x : X) : s.toFun x = 0 := Subsingleton.elim _ _
  simp [hz] at hsecond

end FormalDP
