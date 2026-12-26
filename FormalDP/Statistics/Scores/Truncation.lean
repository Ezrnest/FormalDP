import FormalDP.Statistics.Scores.Covariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Covariance

/-!
# Statistics / Scores / Truncation

Truncation gives bounded centered score approximations with convergent covariance matrices.
-/

section

/-! Globally measurable score truncations for Fisher attainability in
`lem:unified-info-identification`. Radius n+1 avoids the zero-radius endpoint. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

def truncateScoreVector (n : ℕ) (z : E p) : E p := if ‖z‖ ≤ (n : ℝ) + 1 then z else 0

theorem truncateScoreVector_norm_le (n : ℕ) (z : E p) :
    ‖truncateScoreVector n z‖ ≤ (n : ℝ) + 1 := by
  unfold truncateScoreVector
  split_ifs with h
  · exact h
  · simp; positivity

theorem truncateScoreVector_norm_le_original (n : ℕ) (z : E p) :
    ‖truncateScoreVector n z‖ ≤ ‖z‖ := by
  unfold truncateScoreVector
  split_ifs <;> simp

theorem truncateScoreVector_measurable (n : ℕ) : Measurable (truncateScoreVector (p := p) n) := by
  unfold truncateScoreVector
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

theorem truncateScoreVector_eventually_eq (z : E p) :
    ∀ᶠ n : ℕ in Filter.atTop, truncateScoreVector n z = z := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
  simp only [truncateScoreVector, ite_eq_left (by linarith : ‖z‖ ≤ (n : ℝ) + 1)]

theorem truncateScoreVector_tendsto (z : E p) :
    Filter.Tendsto (fun n => truncateScoreVector n z) Filter.atTop (nhds z) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [truncateScoreVector_eventually_eq z] with n hn
    exact hn.symm)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The same globally measurable version is used for every truncation level. -/
def truncatedScore (s : Score μ p) (n : ℕ) : X → E p :=
  fun x => truncateScoreVector n (s.memLp.aestronglyMeasurable.mk s.toFun x)

theorem truncatedScore_measurable (s : Score μ p) (n : ℕ) : Measurable (truncatedScore s n) :=
  (truncateScoreVector_measurable n).comp
    s.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable

theorem truncatedScore_ae_eq (s : Score μ p) (n : ℕ) :
    truncatedScore s n =ᵐ[μ] fun x => truncateScoreVector n (s.toFun x) := by
  filter_upwards [s.memLp.aestronglyMeasurable.ae_eq_mk] with x hx
  simp only [truncatedScore, ← hx]

theorem truncatedScore_norm_le_ae (s : Score μ p) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖truncatedScore s n x‖ ≤ ‖s.toFun x‖ := by
  filter_upwards [truncatedScore_ae_eq s n] with x hx
  rw [hx]
  exact truncateScoreVector_norm_le_original n _

theorem truncatedScore_tendsto_ae (s : Score μ p) :
    ∀ᵐ x ∂μ, Filter.Tendsto (fun n => truncatedScore s n x) Filter.atTop (nhds (s.toFun x)) := by
  filter_upwards [s.memLp.aestronglyMeasurable.ae_eq_mk] with x hx
  simpa only [truncatedScore, ← hx] using truncateScoreVector_tendsto (s.toFun x)

variable [IsProbabilityMeasure μ]

theorem truncatedScore_memLp (s : Score μ p) (n : ℕ) : MemLp (truncatedScore s n) 2 μ :=
  MemLp.of_bound (truncatedScore_measurable s n).aestronglyMeasurable ((n : ℝ) + 1)
    (Filter.Eventually.of_forall fun x =>
      truncateScoreVector_norm_le n (s.memLp.aestronglyMeasurable.mk s.toFun x))

/-- Truncation preserves the score mean in the limit. -/
theorem truncatedScore_mean_tendsto_zero (s : Score μ p) :
    Filter.Tendsto (fun n => ∫ x, truncatedScore s n x ∂μ) Filter.atTop (nhds 0) := by
  rw [← s.centered]
  exact tendsto_integral_of_dominated_convergence (fun x => ‖s.toFun x‖)
    (fun n => (truncatedScore_measurable s n).aestronglyMeasurable)
    (s.memLp.integrable (by norm_num)).norm (truncatedScore_norm_le_ae s) (truncatedScore_tendsto_ae s)
/-- Global diameter-one statistics used by the manuscript's sampling attainment sequence. -/
def truncatedScoreStatistic (s : Score μ p) (n : ℕ) : UnitDiameterStatistic X (E p) where
  toFun := fun x => (2 * ((n : ℝ) + 1))⁻¹ • truncatedScore s n x
  measurable_toFun := measurable_const.fun_smul (truncatedScore_measurable s n)
  diameter_le := by
    intro x y
    have hn : 0 < 2 * ((n : ℝ) + 1) := by positivity
    have hx := truncateScoreVector_norm_le n (s.memLp.aestronglyMeasurable.mk s.toFun x)
    have hy := truncateScoreVector_norm_le n (s.memLp.aestronglyMeasurable.mk s.toFun y)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hn.le)).trans
    change (2 * ((n : ℝ) + 1))⁻¹ *
      (‖truncateScoreVector n _‖ + ‖truncateScoreVector n _‖) ≤ 1
    apply (inv_mul_le_iff₀ hn).mpr
    linarith

/-- Every bilinear second moment of the unnormalized truncated score converges. -/
theorem truncatedScore_secondMoment_tendsto (s : Score μ p) (h k : E p) :
    Filter.Tendsto (fun n => ∫ x, ⟪truncatedScore s n x, h⟫ * ⟪truncatedScore s n x, k⟫ ∂μ)
      Filter.atTop (nhds (∫ x, ⟪s.toFun x, h⟫ * ⟪s.toFun x, k⟫ ∂μ)) := by
  have hbound : Integrable (fun x => (‖s.toFun x‖ * ‖h‖) * (‖s.toFun x‖ * ‖k‖)) μ := by
    convert s.memLp.norm.integrable_sq.mul_const (‖h‖ * ‖k‖) using 1
    ext x
    ring
  refine tendsto_integral_of_dominated_convergence _ ?_ hbound ?_ ?_
  · intro n
    exact ((truncatedScore_memLp s n).inner_const (𝕜 := ℝ) h).aestronglyMeasurable.mul
      ((truncatedScore_memLp s n).inner_const (𝕜 := ℝ) k).aestronglyMeasurable
  · intro n
    filter_upwards [truncatedScore_norm_le_ae s n] with x hx
    rw [norm_mul]
    calc
      _ ≤ (‖truncatedScore s n x‖ * ‖h‖) * (‖truncatedScore s n x‖ * ‖k‖) :=
        mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  · filter_upwards [truncatedScore_tendsto_ae s] with x hx
    exact (hx.inner tendsto_const_nhds).mul (hx.inner tendsto_const_nhds)

theorem truncatedScore_quadratic_tendsto_fisher (s : Score μ p) (h : E p) :
    Filter.Tendsto (fun n => ∫ x, ⟪truncatedScore s n x, h⟫ ^ 2 ∂μ)
      Filter.atTop (nhds ⟪h, fisherInformation s h⟫) := by
  simpa only [fisherInformation_quadratic, pow_two] using truncatedScore_secondMoment_tendsto s h h
omit [IsProbabilityMeasure μ] in
/-- On the retained set truncation equals the score; on its complement both products vanish. -/
theorem truncatedScore_cross_eq_secondMoment (s : Score μ p) (n : ℕ) (h k : E p) :
    (∫ x, ⟪s.toFun x, h⟫ * ⟪truncatedScore s n x, k⟫ ∂μ) =
      ∫ x, ⟪truncatedScore s n x, h⟫ * ⟪truncatedScore s n x, k⟫ ∂μ := by
  apply integral_congr_ae
  filter_upwards [truncatedScore_ae_eq s n] with x hx
  rw [hx]
  unfold truncateScoreVector
  split_ifs <;> simp

theorem truncatedScore_crossMoment_tendsto (s : Score μ p) (h k : E p) :
    Filter.Tendsto (fun n => ∫ x, ⟪s.toFun x, h⟫ * ⟪truncatedScore s n x, k⟫ ∂μ)
      Filter.atTop (nhds (∫ x, ⟪s.toFun x, h⟫ * ⟪s.toFun x, k⟫ ∂μ)) := by
  simp only [truncatedScore_cross_eq_secondMoment]
  exact truncatedScore_secondMoment_tendsto s h k

/-- The second-moment expression minus the product of means has the Fisher limit. -/
theorem truncatedScore_centeredMomentExpression_tendsto (s : Score μ p) (h k : E p) :
    Filter.Tendsto (fun n =>
      (∫ x, ⟪truncatedScore s n x, h⟫ * ⟪truncatedScore s n x, k⟫ ∂μ) -
        ⟪∫ x, truncatedScore s n x ∂μ, h⟫ * ⟪∫ x, truncatedScore s n x ∂μ, k⟫)
      Filter.atTop (nhds (∫ x, ⟪s.toFun x, h⟫ * ⟪s.toFun x, k⟫ ∂μ)) := by
  have hm := truncatedScore_mean_tendsto_zero s
  simpa only [inner_zero_left, mul_zero, sub_zero] using
    (truncatedScore_secondMoment_tendsto s h k).sub
      ((hm.inner tendsto_const_nhds).mul (hm.inner tendsto_const_nhds))
end FormalDP
end

end

section

/-! Actual bounded centered score approximations for local comparison experiments.
The approximation is in mean square, strong enough to control L² tangent maps. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Center the globally measurable truncation under the actual reference law. -/
def centeredTruncatedScore (s : Score μ p) (n : ℕ) : Score μ p where
  toFun x := truncatedScore s n x - ∫ y, truncatedScore s n y ∂μ
  memLp := (truncatedScore_memLp s n).sub (memLp_const _)
  centered := by
    rw [integral_sub ((truncatedScore_memLp s n).integrable (by norm_num)) (integrable_const _)]
    simp

theorem centeredTruncatedScore_measurable (s : Score μ p) (n : ℕ) :
    Measurable (centeredTruncatedScore s n).toFun :=
  (truncatedScore_measurable s n).sub measurable_const

/-- Both the truncated value and its mean have norm at most n+1. -/
theorem centeredTruncatedScore_norm_le (s : Score μ p) (n : ℕ) (x : X) :
    ‖(centeredTruncatedScore s n).toFun x‖ ≤ 2 * ((n : ℝ) + 1) := by
  have hv : ∀ x, ‖truncatedScore s n x‖ ≤ (n : ℝ) + 1 := fun x => truncateScoreVector_norm_le n _
  have hm : ‖∫ y, truncatedScore s n y ∂μ‖ ≤ (n : ℝ) + 1 := by
    exact (norm_integral_le_integral_norm _).trans (by
      simpa using integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
        (integrable_const ((n : ℝ) + 1) (μ := μ)) (Eventually.of_forall hv))
  exact (norm_sub_le _ _).trans (by linarith [hv x])

/-- Truncation error vanishes in actual L², including unbounded original scores. -/
theorem truncatedScore_error_sq_tendsto_zero (s : Score μ p) :
    Tendsto (fun n : ℕ => ∫ x, ‖truncatedScore s n x - s.toFun x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hd : Integrable (fun x => ‖s.toFun x‖ ^ 2) μ := s.memLp.norm.integrable_sq
  have hb : ∀ n, ∀ᵐ x ∂μ, ‖truncatedScore s n x - s.toFun x‖ ^ 2 ≤ ‖s.toFun x‖ ^ 2 := by
    intro n
    filter_upwards [truncatedScore_ae_eq s n] with x hx
    rw [hx]
    unfold truncateScoreVector
    split_ifs <;> simp
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => ‖truncatedScore s n x - s.toFun x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [truncatedScore_tendsto_ae s] with x hx
    simpa using ((hx.sub_const (s.toFun x)).norm).pow 2
  have h := tendsto_integral_of_dominated_convergence (fun x => ‖s.toFun x‖ ^ 2)
    (fun n => ((truncatedScore_memLp s n).sub s.memLp).aestronglyMeasurable.norm.pow 2)
    hd (fun n => (hb n).mono fun x hx => by
      change |‖truncatedScore s n x - s.toFun x‖ ^ 2| ≤ _
      rwa [abs_of_nonneg (sq_nonneg _)]) ht
  simpa using h

/-- Centering preserves mean-square convergence to the original centered score. -/
theorem centeredTruncatedScore_error_sq_tendsto_zero (s : Score μ p) :
    Tendsto (fun n : ℕ => ∫ x, ‖(centeredTruncatedScore s n).toFun x - s.toFun x‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hb : ∀ n : ℕ,
      (∫ x, ‖(centeredTruncatedScore s n).toFun x - s.toFun x‖ ^ 2 ∂μ) ≤
        2 * (∫ x, ‖truncatedScore s n x - s.toFun x‖ ^ 2 ∂μ) +
          2 * ‖∫ x, truncatedScore s n x ∂μ‖ ^ 2 := by
    intro n
    have hi : Integrable (fun x => ‖truncatedScore s n x - s.toFun x‖ ^ 2) μ :=
      ((truncatedScore_memLp s n).sub s.memLp).norm.integrable_sq
    calc
      _ ≤ ∫ x, 2 * ‖truncatedScore s n x - s.toFun x‖ ^ 2 +
          2 * ‖∫ y, truncatedScore s n y ∂μ‖ ^ 2 ∂μ := by
        apply integral_mono (((centeredTruncatedScore s n).memLp.sub s.memLp).norm.integrable_sq)
          ((hi.const_mul 2).add (integrable_const _))
        intro x
        have he : (centeredTruncatedScore s n).toFun x - s.toFun x =
            (truncatedScore s n x - s.toFun x) - ∫ y, truncatedScore s n y ∂μ := by
          change (_ - _) - _ = (_ - _) - _
          abel
        dsimp only [Pi.sub_apply, Pi.add_apply]
        rw [he]
        have hn := norm_sub_le (truncatedScore s n x - s.toFun x) (∫ y, truncatedScore s n y ∂μ)
        nlinarith [norm_nonneg (truncatedScore s n x - s.toFun x),
          norm_nonneg (∫ y, truncatedScore s n y ∂μ),
          norm_nonneg ((truncatedScore s n x - s.toFun x) - ∫ y, truncatedScore s n y ∂μ),
          sq_nonneg (‖truncatedScore s n x - s.toFun x‖ - ‖∫ y, truncatedScore s n y ∂μ‖)]
      _ = _ := by rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul]; simp
  have ht : Tendsto (fun n : ℕ =>
      2 * (∫ x, ‖truncatedScore s n x - s.toFun x‖ ^ 2 ∂μ) +
        2 * ‖∫ x, truncatedScore s n x ∂μ‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((truncatedScore_error_sq_tendsto_zero s).const_mul 2).add
      (((truncatedScore_mean_tendsto_zero s).norm.pow 2).const_mul 2)
  exact squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) hb ht

end FormalDP
end

end

section

/-! Matrix moment convergence for the truncated-score sequence in
`lem:unified-info-identification`. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {p : ℕ}

omit [IsProbabilityMeasure μ] in
theorem integral_inner_right {F : X → E p} (hF : Integrable F μ) (u : E p) :
    (∫ x, ⟪F x, u⟫ ∂μ) = ⟪∫ x, F x ∂μ, u⟫ := by
  simpa only [real_inner_comm u] using integral_inner hF u

/-- Coordinate covariance for a vector-valued random variable, before any diameter normalization. -/
def coordinateCovarianceMatrix (F : X → E p) (μ : Measure X) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => ProbabilityTheory.covariance
    (fun x => ⟪F x, EuclideanSpace.basisFun (Fin p) ℝ i⟫)
    (fun x => ⟪F x, EuclideanSpace.basisFun (Fin p) ℝ j⟫) μ

theorem coordinateCovarianceMatrix_apply {F : X → E p} (hF : MemLp F 2 μ) (i j : Fin p) :
    coordinateCovarianceMatrix F μ i j =
      (∫ x, ⟪F x, EuclideanSpace.basisFun (Fin p) ℝ i⟫ *
        ⟪F x, EuclideanSpace.basisFun (Fin p) ℝ j⟫ ∂μ) -
      ⟪∫ x, F x ∂μ, EuclideanSpace.basisFun (Fin p) ℝ i⟫ *
        ⟪∫ x, F x ∂μ, EuclideanSpace.basisFun (Fin p) ℝ j⟫ := by
  rw [coordinateCovarianceMatrix, ProbabilityTheory.covariance_eq_sub
    (hF.inner_const (𝕜 := ℝ) _) (hF.inner_const (𝕜 := ℝ) _)]
  rw [integral_inner_right (hF.integrable (by norm_num)),
    integral_inner_right (hF.integrable (by norm_num))]
  rfl

theorem statisticCovarianceMatrix_eq_coordinate (Φ : UnitDiameterStatistic X (E p)) :
    statisticCovarianceMatrix Φ μ = coordinateCovarianceMatrix Φ.toFun μ := by
  ext i j
  rw [statisticCovarianceMatrix_apply, coordinateCovarianceMatrix, ProbabilityTheory.covariance,
    integral_inner_right ((Φ.memLp μ 2).integrable (by norm_num)),
    integral_inner_right ((Φ.memLp μ 2).integrable (by norm_num))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [centeredStatistic, inner_sub_left, inner_sub_right,
      real_inner_comm (EuclideanSpace.basisFun (Fin p) ℝ i)]

/-- Unnormalized truncated second moment I_B. -/
def truncatedSecondMomentMatrix (s : Score μ p) (n : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => ∫ x, ⟪truncatedScore s n x, EuclideanSpace.basisFun (Fin p) ℝ i⟫ *
    ⟪truncatedScore s n x, EuclideanSpace.basisFun (Fin p) ℝ j⟫ ∂μ

/-- Unnormalized covariance V_B, using the actual centered covariance integral. -/
def truncatedCovarianceMatrix (s : Score μ p) (n : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  coordinateCovarianceMatrix (truncatedScore s n) μ


theorem truncatedSecondMomentMatrix_tendsto (s : Score μ p) :
    Filter.Tendsto (truncatedSecondMomentMatrix s) Filter.atTop
      (nhds (operatorMatrix p (fisherInformation s))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  rw [fisherInformation_matrix_apply]
  exact truncatedScore_secondMoment_tendsto s _ _

theorem truncatedCovarianceMatrix_tendsto (s : Score μ p) :
    Filter.Tendsto (truncatedCovarianceMatrix s) Filter.atTop
      (nhds (operatorMatrix p (fisherInformation s))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [truncatedCovarianceMatrix, coordinateCovarianceMatrix_apply (truncatedScore_memLp s _),
    fisherInformation_matrix_apply]
  exact truncatedScore_centeredMomentExpression_tendsto s _ _
omit [IsProbabilityMeasure μ] in
theorem coordinateCovarianceMatrix_smul (F : X → E p) (c : ℝ) :
    coordinateCovarianceMatrix (fun x => c • F x) μ = (c ^ 2) • coordinateCovarianceMatrix F μ := by
  ext i j
  simp only [coordinateCovarianceMatrix, real_inner_smul_left,
    ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
    Matrix.smul_apply, smul_eq_mul, pow_two, mul_assoc]

/-- Normalizing the statistic divides its covariance by the square of 2B. -/
theorem statisticCovarianceMatrix_truncated (s : Score μ p) (n : ℕ) :
    statisticCovarianceMatrix (truncatedScoreStatistic s n) μ =
      ((2 * ((n : ℝ) + 1))⁻¹ ^ 2) • truncatedCovarianceMatrix s n := by
  rw [statisticCovarianceMatrix_eq_coordinate]
  exact coordinateCovarianceMatrix_smul (μ := μ) (truncatedScore s n) (2 * ((n : ℝ) + 1))⁻¹

theorem statisticScoreMatrix_apply (s : Score μ p) {d : ℕ} (Φ : UnitDiameterStatistic X (E d))
    (i : Fin d) (j : Fin p) :
    statisticScoreMatrix s Φ i j = ∫ x,
      ⟪s.toFun x, EuclideanSpace.basisFun (Fin p) ℝ j⟫ *
        ⟪Φ.toFun x, EuclideanSpace.basisFun (Fin d) ℝ i⟫ ∂μ := by
  have heq : statisticScoreMatrix s Φ i j =
      ⟪EuclideanSpace.basisFun (Fin d) ℝ i,
        scoreOperator s Φ.toFun (Φ.memLp μ 2) (EuclideanSpace.basisFun (Fin p) ℝ j)⟫ := by
    simp [statisticScoreMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
  rw [heq, scoreOperator_apply,
    ← integral_inner (score_integrand_integrable s (Φ.memLp μ 2) (EuclideanSpace.basisFun (Fin p) ℝ j))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [inner_smul_right, real_inner_comm (EuclideanSpace.basisFun (Fin d) ℝ i)]

/-- The cross matrix of the normalized truncation is I_B/(2B). -/
theorem statisticScoreMatrix_truncated (s : Score μ p) (n : ℕ) :
    statisticScoreMatrix s (truncatedScoreStatistic s n) =
      (2 * ((n : ℝ) + 1))⁻¹ • truncatedSecondMomentMatrix s n := by
  ext i j
  rw [statisticScoreMatrix_apply]
  simp only [truncatedScoreStatistic, real_inner_smul_left, ← mul_assoc]
  simp_rw [mul_right_comm _ (2 * ((n : ℝ) + 1))⁻¹, mul_comm _ (2 * ((n : ℝ) + 1))⁻¹]
  rw [integral_const_mul, truncatedScore_cross_eq_secondMoment]
  simp only [Matrix.smul_apply, smul_eq_mul, truncatedSecondMomentMatrix]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => mul_comm _ _
theorem truncatedCovarianceMatrix_posSemidef (s : Score μ p) (n : ℕ) :
    (truncatedCovarianceMatrix s n).PosSemidef := by
  let c : ℝ := (2 * ((n : ℝ) + 1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hp := statisticCovarianceMatrix_posSemidef (μ := μ) (truncatedScoreStatistic s n)
  rw [statisticCovarianceMatrix_truncated] at hp
  have hh := hp.smul (inv_nonneg.mpr (sq_nonneg c))
  change ((c ^ 2)⁻¹ • (c ^ 2 • truncatedCovarianceMatrix s n)).PosSemidef at hh
  simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc.ne'), one_smul] using hh

/-- Positive Fisher information makes the unnormalized truncated covariance eventually positive definite. -/
theorem truncatedCovarianceMatrix_eventually_posDef (s : Score μ p)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    ∀ᶠ n : ℕ in Filter.atTop, (truncatedCovarianceMatrix s n).PosDef := by
  have hd : Filter.Tendsto (fun n => (truncatedCovarianceMatrix s n).det) Filter.atTop
      (nhds (operatorMatrix p (fisherInformation s)).det) :=
    (continuous_id.matrix_det.tendsto _).comp (truncatedCovarianceMatrix_tendsto s)
  filter_upwards [hd.eventually (eventually_gt_nhds hI.det_pos)] with n hn
  exact (truncatedCovarianceMatrix_posSemidef s n).posDef_iff_det_ne_zero.mpr hn.ne'
end FormalDP
end

end
