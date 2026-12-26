import FormalDP.Statistics.Scores.Basic
import Mathlib.Probability.Moments.Variance
import FormalDP.LinearAlgebra.Operators

/-!
# Statistics / Scores / Covariance

Regression inequalities relate the covariance of a statistic to its score pairing.
-/

section

/-! Actual covariance of a globally measurable diameter-one statistic,
for `eq:weighted-variance` and `def:unified-info`. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d p : ℕ}

def centeredStatistic (Φ : UnitDiameterStatistic X (E d)) (μ : Measure X) : X → E d :=
  fun x => Φ.toFun x - ∫ y, Φ.toFun y ∂μ

theorem centeredStatistic_memLp (Φ : UnitDiameterStatistic X (E d)) :
    MemLp (centeredStatistic Φ μ) 2 μ :=
  (Φ.memLp μ 2).sub (memLp_const _)

theorem centeredStatistic_integral (Φ : UnitDiameterStatistic X (E d)) :
    ∫ x, centeredStatistic Φ μ x ∂μ = 0 := by
  unfold centeredStatistic
  rw [integral_sub ((Φ.memLp μ 2).integrable (by norm_num)) (integrable_const _)]
  simp

/-- Reuse the centered-L² interface; this is not a parametric score assumption. -/
def statisticCenteredL2 (Φ : UnitDiameterStatistic X (E d)) (μ : Measure X) [IsProbabilityMeasure μ] :
    Score μ d := ⟨centeredStatistic Φ μ, centeredStatistic_memLp Φ, centeredStatistic_integral Φ⟩

/-- Covariance operator constructed from the statistic's own centered second moment. -/
def statisticCovarianceOperator (Φ : UnitDiameterStatistic X (E d)) (μ : Measure X)
    [IsProbabilityMeasure μ] : E d →L[ℝ] E d :=
  fisherInformation (statisticCenteredL2 Φ μ)

theorem statisticCovarianceOperator_apply (Φ : UnitDiameterStatistic X (E d)) (h : E d) :
    statisticCovarianceOperator Φ μ h =
      ∫ x, ⟪centeredStatistic Φ μ x, h⟫ • centeredStatistic Φ μ x ∂μ := rfl

theorem statisticCovarianceOperator_quadratic (Φ : UnitDiameterStatistic X (E d)) (h : E d) :
    ⟪h, statisticCovarianceOperator Φ μ h⟫ =
      ∫ x, ⟪centeredStatistic Φ μ x, h⟫ ^ 2 ∂μ :=
  fisherInformation_quadratic (statisticCenteredL2 Φ μ) h

theorem statisticCovarianceOperator_positiveSemidefinite (Φ : UnitDiameterStatistic X (E d)) :
    PositiveSemidefinite (statisticCovarianceOperator Φ μ) :=
  fisherInformation_positiveSemidefinite (statisticCenteredL2 Φ μ)

def statisticCovarianceMatrix (Φ : UnitDiameterStatistic X (E d)) (μ : Measure X)
    [IsProbabilityMeasure μ] : Matrix (Fin d) (Fin d) ℝ :=
  operatorMatrix d (statisticCovarianceOperator Φ μ)

theorem statisticCovarianceMatrix_posSemidef (Φ : UnitDiameterStatistic X (E d)) :
    (statisticCovarianceMatrix Φ μ).PosSemidef :=
  (operatorMatrix_posSemidef_iff _).mpr (statisticCovarianceOperator_positiveSemidefinite Φ)

/-- The score-statistic map in rectangular standard orthonormal coordinates. -/
def statisticScoreMatrix (s : Score μ p) (Φ : UnitDiameterStatistic X (E d)) :
    Matrix (Fin d) (Fin p) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (scoreOperator s Φ.toFun (Φ.memLp μ 2)).toLinearMap

theorem statisticScoreMatrix_gram (s : Score μ p) (Φ : UnitDiameterStatistic X (E d)) :
    (statisticScoreMatrix s Φ).conjTranspose * statisticScoreMatrix s Φ =
      operatorMatrix p (gram (scoreOperator s Φ.toFun (Φ.memLp μ 2))) := by
  unfold statisticScoreMatrix operatorMatrix gram
  change _ = LinearMap.toMatrix _ _
    ((scoreOperator s Φ.toFun (Φ.memLp μ 2)).adjoint.toLinearMap.comp
      (scoreOperator s Φ.toFun (Φ.memLp μ 2)).toLinearMap)
  rw [LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis _, ← ContinuousLinearMap.adjoint_toLinearMap,
    LinearMap.toMatrix_adjoint]

theorem centeredStatistic_translate (Φ : UnitDiameterStatistic X (E d)) (c : E d) :
    centeredStatistic (Φ.translate c) μ = centeredStatistic Φ μ := by
  funext x
  unfold centeredStatistic UnitDiameterStatistic.translate
  dsimp only
  rw [integral_add ((Φ.memLp μ 2).integrable (by norm_num)) (integrable_const c)]
  simp

theorem statisticCenteredL2_translate (Φ : UnitDiameterStatistic X (E d)) (c : E d) :
    statisticCenteredL2 (Φ.translate c) μ = statisticCenteredL2 Φ μ := by
  unfold statisticCenteredL2
  congr 1
  exact centeredStatistic_translate Φ c

theorem statisticCovarianceMatrix_translate (Φ : UnitDiameterStatistic X (E d)) (c : E d) :
    statisticCovarianceMatrix (Φ.translate c) μ = statisticCovarianceMatrix Φ μ := by
  unfold statisticCovarianceMatrix statisticCovarianceOperator
  rw [statisticCenteredL2_translate]

theorem statisticCovarianceOperator_const (c : E d) :
    statisticCovarianceOperator (UnitDiameterStatistic.const (X := X) c) μ = 0 := by
  apply ContinuousLinearMap.ext
  intro h
  rw [statisticCovarianceOperator_apply]
  simp [centeredStatistic, UnitDiameterStatistic.const]

theorem statisticCovarianceMatrix_const (c : E d) :
    statisticCovarianceMatrix (UnitDiameterStatistic.const (X := X) c) μ = 0 := by
  rw [statisticCovarianceMatrix, statisticCovarianceOperator_const, map_zero]

/-- Matrix entries are the centered coordinate second moments, in standard orthonormal bases. -/
theorem statisticCovarianceMatrix_apply (Φ : UnitDiameterStatistic X (E d)) (i j : Fin d) :
    statisticCovarianceMatrix Φ μ i j = ∫ x,
      ⟪EuclideanSpace.basisFun (Fin d) ℝ i, centeredStatistic Φ μ x⟫ *
        ⟪centeredStatistic Φ μ x, EuclideanSpace.basisFun (Fin d) ℝ j⟫ ∂μ := by
  have hint : Integrable (fun x =>
      ⟪centeredStatistic Φ μ x, EuclideanSpace.basisFun (Fin d) ℝ j⟫ •
        centeredStatistic Φ μ x) μ :=
    score_integrand_integrable (statisticCenteredL2 Φ μ)
      (centeredStatistic_memLp Φ) (EuclideanSpace.basisFun (Fin d) ℝ j)
  rw [statisticCovarianceMatrix, operatorMatrix_apply, statisticCovarianceOperator_apply,
    ← integral_inner hint]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp [inner_smul_right, mul_comm]

/-- Translation preserves the score matrix as well as covariance. -/
theorem statisticScoreMatrix_translate (s : Score μ p) (Φ : UnitDiameterStatistic X (E d)) (c : E d) :
    statisticScoreMatrix s (Φ.translate c) = statisticScoreMatrix s Φ := by
  unfold statisticScoreMatrix UnitDiameterStatistic.translate
  dsimp only
  rw [scoreOperator_translate]
/-- Centering the statistic does not change its cross moment with a centered score. -/
theorem scoreOperator_centeredStatistic (s : Score μ p) (Φ : UnitDiameterStatistic X (E d)) :
    scoreOperator s (centeredStatistic Φ μ) (centeredStatistic_memLp Φ) =
      scoreOperator s Φ.toFun (Φ.memLp μ 2) := by
  apply ContinuousLinearMap.ext
  intro h
  simp only [scoreOperator_apply, centeredStatistic, smul_sub]
  rw [integral_sub (score_integrand_integrable s (Φ.memLp μ 2) h)
    (score_integrand_integrable s (memLp_const (∫ x, Φ.toFun x ∂μ)) h),
    integral_smul_const, score_mean_inner, zero_smul, sub_zero]
/-- Rectangular score matrices represent arbitrary square weights on the statistic space. -/
theorem scoreOperator_congruence_matrix (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (R : E d →L[ℝ] E d) :
    operatorMatrix p ((scoreOperator s Φ.toFun (Φ.memLp μ 2)).adjoint.comp
      (R.comp (scoreOperator s Φ.toFun (Φ.memLp μ 2)))) =
      (statisticScoreMatrix s Φ).conjTranspose * operatorMatrix d R * statisticScoreMatrix s Φ := by
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    ((scoreOperator s Φ.toFun (Φ.memLp μ 2)).adjoint.toLinearMap.comp
      (R.toLinearMap.comp (scoreOperator s Φ.toFun (Φ.memLp μ 2)).toLinearMap)) = _
  rw [LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis _,
    LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis _,
    ← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint]
  exact (Matrix.mul_assoc _ _ _).symm

/-- Directional covariance equals the scalar projection variance. -/
theorem statisticCovariance_quadratic_eq_variance (Φ : UnitDiameterStatistic X (E d)) (u : E d) :
    ⟪u, statisticCovarianceOperator Φ μ u⟫ =
      ProbabilityTheory.variance (fun x => ⟪Φ.toFun x, u⟫) μ := by
  have hf := (Φ.memLp μ 2).inner_const (𝕜 := ℝ) u
  have hm : (∫ x, ⟪Φ.toFun x, u⟫ ∂μ) = ⟪∫ x, Φ.toFun x ∂μ, u⟫ := by
    simpa only [real_inner_comm u] using integral_inner
      ((Φ.memLp μ 2).integrable (by norm_num)) u
  rw [statisticCovarianceOperator_quadratic,
    ProbabilityTheory.variance_eq_integral hf.aestronglyMeasurable.aemeasurable, hm]
  simp only [centeredStatistic, inner_sub_left]

end FormalDP
end

end

section

/-! Kernel compatibility and the regression inequality used in
`eq:unified-sampling-regime-upper-bound`. All moments use the same statistic. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d p : ℕ}

/-- A covariance-null direction is an almost-surely constant statistic direction. -/
theorem statisticCovariance_quadratic_zero_iff (Φ : UnitDiameterStatistic X (E d)) (u : E d) :
    ⟪u, statisticCovarianceOperator Φ μ u⟫ = 0 ↔
      (fun x => ⟪centeredStatistic Φ μ x, u⟫) =ᵐ[μ] 0 :=
  fisherInformation_quadratic_eq_zero_iff (statisticCenteredL2 Φ μ) u

/-- Covariance kernel directions are also null for the adjoint score-statistic map. -/
theorem statisticCovariance_kernel_score_adjoint (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {u : E d} (hu : statisticCovarianceOperator Φ μ u = 0) :
    (scoreOperator s Φ.toFun (Φ.memLp μ 2)).adjoint u = 0 := by
  have hz := (statisticCovariance_quadratic_zero_iff Φ u).mp (by rw [hu, inner_zero_right])
  rw [← scoreOperator_centeredStatistic s Φ,
    scoreOperator_adjoint_apply s (centeredStatistic_memLp Φ)]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  simp only [Pi.zero_apply] at hx
  simp only [hx, zero_smul, Pi.zero_apply]

/-- The centered cross moment is the original score-statistic operator pairing. -/
theorem statistic_score_cross_moment (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (h : E p) (u : E d) :
    ∫ x, ⟪s.toFun x, h⟫ * ⟪centeredStatistic Φ μ x, u⟫ ∂μ =
      ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ := by
  rw [← scoreOperator_centeredStatistic s Φ, scoreOperator_apply,
    ← integral_inner (score_integrand_integrable s (centeredStatistic_memLp Φ) h)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp [inner_smul_right, real_inner_comm u]

/-- Exact residual second-moment identity, before choosing regression coefficients. -/
theorem sampling_regression_residual (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (h : E p) (u : E d) :
    ∫ x, (⟪s.toFun x, h⟫ - ⟪centeredStatistic Φ μ x, u⟫) ^ 2 ∂μ =
      ⟪h, fisherInformation s h⟫ - 2 * ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ +
        ⟪u, statisticCovarianceOperator Φ μ u⟫ := by
  have hs := s.memLp.inner_const (𝕜 := ℝ) h
  have hv := (centeredStatistic_memLp (μ := μ) Φ).inner_const (𝕜 := ℝ) u
  have hx : Integrable (fun x => ⟪s.toFun x, h⟫ * ⟪centeredStatistic Φ μ x, u⟫) μ :=
    memLp_one_iff_integrable.mp (hs.mul hv)
  have heq : (fun x => (⟪s.toFun x, h⟫ - ⟪centeredStatistic Φ μ x, u⟫) ^ 2) =
      (fun x => ⟪s.toFun x, h⟫ ^ 2 -
        2 * (⟪s.toFun x, h⟫ * ⟪centeredStatistic Φ μ x, u⟫) +
          ⟪centeredStatistic Φ μ x, u⟫ ^ 2) := by funext x; ring
  have hdiff : Integrable (fun x => ⟪s.toFun x, h⟫ ^ 2 -
      2 * (⟪s.toFun x, h⟫ * ⟪centeredStatistic Φ μ x, u⟫)) μ :=
    hs.integrable_sq.sub (hx.const_mul 2)
  rw [heq, integral_add hdiff hv.integrable_sq,
    integral_sub hs.integrable_sq (hx.const_mul 2), integral_const_mul,
    ← fisherInformation_quadratic, statistic_score_cross_moment,
    ← statisticCovarianceOperator_quadratic]

/-- Regression cannot explain more score variance than the full Fisher information. -/
theorem sampling_regression_inequality (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (h : E p) (u : E d) :
    2 * ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ -
      ⟪u, statisticCovarianceOperator Φ μ u⟫ ≤ ⟪h, fisherInformation s h⟫ := by
  have hn : 0 ≤ ∫ x, (⟪s.toFun x, h⟫ - ⟪centeredStatistic Φ μ x, u⟫) ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [sampling_regression_residual] at hn
  linarith
/-- Every score-statistic vector lies in the covariance range, including singular covariance. -/
theorem sampling_score_mem_covariance_range (s : Score μ p) (Φ : UnitDiameterStatistic X (E d)) (h : E p) :
    ∃ u, statisticCovarianceOperator Φ μ u = scoreOperator s Φ.toFun (Φ.memLp μ 2) h := by
  let V := statisticCovarianceOperator Φ μ
  have hself : V.toLinearMap.adjoint = V.toLinearMap := by
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    exact congrArg ContinuousLinearMap.toLinearMap
      (fisherInformation_selfAdjoint (statisticCenteredL2 Φ μ))
  have hrange : V.toLinearMap.range = V.toLinearMap.kerᗮ := by
    rw [LinearMap.orthogonal_ker, hself]
  have hm : scoreOperator s Φ.toFun (Φ.memLp μ 2) h ∈ V.toLinearMap.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left,
      statisticCovariance_kernel_score_adjoint s Φ hu, inner_zero_left]
  rw [← hrange] at hm
  exact hm

/-- Solving the covariance normal equation gives the scalar information upper bound. -/
theorem sampling_normal_equation_bound (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (h : E p) {u : E d}
    (hu : statisticCovarianceOperator Φ μ u = scoreOperator s Φ.toFun (Φ.memLp μ 2) h) :
    ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ ≤ ⟪h, fisherInformation s h⟫ := by
  have hi := sampling_regression_inequality s Φ h u
  rw [hu] at hi
  linarith
theorem statisticCovariance_bilinear (Φ : UnitDiameterStatistic X (E d)) (u v : E d) :
    ∫ x, ⟪centeredStatistic Φ μ x, u⟫ * ⟪centeredStatistic Φ μ x, v⟫ ∂μ =
      ⟪v, statisticCovarianceOperator Φ μ u⟫ := by
  have hc := statistic_score_cross_moment (statisticCenteredL2 Φ μ) Φ u v
  rw [← scoreOperator_centeredStatistic (statisticCenteredL2 Φ μ) Φ] at hc
  exact hc

/-- A normal-equation residual is orthogonal to every centered statistic direction. -/
theorem sampling_normal_equation_residual_orthogonal (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (h : E p) {u : E d}
    (hu : statisticCovarianceOperator Φ μ u = scoreOperator s Φ.toFun (Φ.memLp μ 2) h)
    (v : E d) :
    ∫ x, (⟪s.toFun x, h⟫ - ⟪centeredStatistic Φ μ x, u⟫) *
      ⟪centeredStatistic Φ μ x, v⟫ ∂μ = 0 := by
  have hs := s.memLp.inner_const (𝕜 := ℝ) h
  have hu' := (centeredStatistic_memLp (μ := μ) Φ).inner_const (𝕜 := ℝ) u
  have hv := (centeredStatistic_memLp (μ := μ) Φ).inner_const (𝕜 := ℝ) v
  have h₁ : Integrable (fun x => ⟪s.toFun x, h⟫ * ⟪centeredStatistic Φ μ x, v⟫) μ :=
    memLp_one_iff_integrable.mp (hs.mul hv)
  have h₂ : Integrable (fun x => ⟪centeredStatistic Φ μ x, u⟫ *
      ⟪centeredStatistic Φ μ x, v⟫) μ := memLp_one_iff_integrable.mp (hu'.mul hv)
  simp only [sub_mul]
  rw [integral_sub h₁ h₂, statistic_score_cross_moment, statisticCovariance_bilinear, hu, sub_self]
end FormalDP
end

end

section

/-! Pull a bounded statistic back through a measurable observation without changing
its actual distribution, mean or covariance. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {d : ℕ}

/-- Observation pullback retains the global diameter bound, including empty domains. -/
def UnitDiameterStatistic.comap {H : Type*} [MeasurableSpace H] [NormedAddCommGroup H]
    (Φ : UnitDiameterStatistic C H) (f : X → C) (hf : Measurable f) :
    UnitDiameterStatistic X H :=
  ⟨Φ.toFun ∘ f, Φ.measurable_toFun.comp hf, fun x y => Φ.diameter_le (f x) (f y)⟩

/-- The pullback and observed statistic have identical complete probability laws. -/
theorem UnitDiameterStatistic.comap_law (Φ : UnitDiameterStatistic C (E d)) (f : X → C) (hf : Measurable f)
    (P : Measure X) :
    P.map (Φ.comap f hf).toFun = (P.map f).map Φ.toFun := by
  exact (Measure.map_map Φ.measurable_toFun hf).symm

/-- The same statistic on the observed law has exactly the original-space mean. -/
theorem UnitDiameterStatistic.comap_integral (Φ : UnitDiameterStatistic C (E d)) (f : X → C) (hf : Measurable f)
    (P : Measure X) :
    (∫ x, (Φ.comap f hf).toFun x ∂P) = ∫ c, Φ.toFun c ∂P.map f :=
  (integral_map hf.aemeasurable Φ.measurable_toFun.aestronglyMeasurable).symm

/-- Covariance is preserved under observation pullback. -/
theorem statisticCovarianceMatrix_comap (Φ : UnitDiameterStatistic C (E d)) (f : X → C)
    (hf : Measurable f) (P : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure (P.map f)] :
    statisticCovarianceMatrix (Φ.comap f hf) P = statisticCovarianceMatrix Φ (P.map f) := by
  unfold statisticCovarianceMatrix
  congr 1
  apply ContinuousLinearMap.ext
  intro a
  rw [statisticCovarianceOperator_apply, statisticCovarianceOperator_apply]
  unfold centeredStatistic
  rw [Φ.comap_integral f hf P]
  exact (integral_map hf.aemeasurable
    (((Φ.measurable_toFun.stronglyMeasurable.fun_sub stronglyMeasurable_const).inner (𝕜 := ℝ)
      stronglyMeasurable_const).fun_smul
        (Φ.measurable_toFun.stronglyMeasurable.fun_sub stronglyMeasurable_const)).aestronglyMeasurable).symm

end FormalDP
end

end

/-! Globally valid normalization of an almost-everywhere bounded score. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- Select a measurable score representative and set out-of-ball values to zero.
The resulting diameter bound holds at every input, including null inputs. -/
def normalizedScoreStatistic (s : Score μ p) (R : ℝ) (hR : 0 < R) :
    UnitDiameterStatistic X (E p) := by
  let f := s.memLp.aestronglyMeasurable.mk s.toFun
  have hf : Measurable f := s.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g : X → E p := fun x => if ‖f x‖ ≤ R then (2 * R)⁻¹ • f x else 0
  have hg : Measurable g := (hf.const_smul ((2 * R)⁻¹)).ite (measurableSet_le hf.norm measurable_const)
    measurable_const
  have hb (x : X) : ‖g x‖ ≤ 1 / 2 := by
    dsimp [g]
    split_ifs with hx
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2 * R)⁻¹)).trans
      have he : (2 * R)⁻¹ * R = 1 / 2 := by field_simp
      exact he.le
    · simp
  exact ⟨g, hg, fun x y => (norm_sub_le _ _).trans (by linarith [hb x, hb y])⟩

theorem normalizedScoreStatistic_ae_eq (s : Score μ p) {R : ℝ} (hR : 0 < R)
    (hb : ∀ᵐ x ∂μ, ‖s.toFun x‖ ≤ R) :
    (normalizedScoreStatistic s R hR).toFun =ᵐ[μ] fun x => (2 * R)⁻¹ • s.toFun x := by
  filter_upwards [s.memLp.aestronglyMeasurable.ae_eq_mk, hb] with x hx hbound
  change (if ‖s.memLp.aestronglyMeasurable.mk s.toFun x‖ ≤ R then
    (2 * R)⁻¹ • s.memLp.aestronglyMeasurable.mk s.toFun x else 0) = _
  rw [← hx, ite_eq_left hbound]

theorem normalizedScoreStatistic_integral (s : Score μ p) {R : ℝ} (hR : 0 < R)
    (hb : ∀ᵐ x ∂μ, ‖s.toFun x‖ ≤ R) :
    ∫ x, (normalizedScoreStatistic s R hR).toFun x ∂μ = 0 := by
  rw [integral_congr_ae (normalizedScoreStatistic_ae_eq s hR hb), integral_smul, s.centered,
    smul_zero]

variable [IsProbabilityMeasure μ]

theorem normalizedScoreStatistic_scoreOperator (s : Score μ p) {R : ℝ} (hR : 0 < R)
    (hb : ∀ᵐ x ∂μ, ‖s.toFun x‖ ≤ R) :
    scoreOperator s (normalizedScoreStatistic s R hR).toFun
      ((normalizedScoreStatistic s R hR).memLp μ 2) = (2 * R)⁻¹ • fisherInformation s := by
  apply ContinuousLinearMap.ext
  intro h
  change (∫ x, ⟪s.toFun x, h⟫ • (normalizedScoreStatistic s R hR).toFun x ∂μ) =
    (2 * R)⁻¹ • ∫ x, ⟪s.toFun x, h⟫ • s.toFun x ∂μ
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [normalizedScoreStatistic_ae_eq s hR hb] with x hx
  rw [hx, smul_comm]

theorem normalizedScoreStatistic_covariance (s : Score μ p) {R : ℝ} (hR : 0 < R)
    (hb : ∀ᵐ x ∂μ, ‖s.toFun x‖ ≤ R) :
    statisticCovarianceOperator (normalizedScoreStatistic s R hR) μ =
      ((2 * R)⁻¹)^2 • fisherInformation s := by
  apply ContinuousLinearMap.ext
  intro h
  rw [statisticCovarianceOperator_apply]
  change (∫ x, ⟪centeredStatistic (normalizedScoreStatistic s R hR) μ x, h⟫ •
    centeredStatistic (normalizedScoreStatistic s R hR) μ x ∂μ) =
      ((2 * R)⁻¹)^2 • ∫ x, ⟪s.toFun x, h⟫ • s.toFun x ∂μ
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [normalizedScoreStatistic_ae_eq s hR hb] with x hx
  simp only [centeredStatistic, normalizedScoreStatistic_integral s hR hb, sub_zero,
    hx, inner_smul_left, conj_trivial, smul_smul, pow_two]
  congr 1
  ring

end FormalDP
end

noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

open scoped Matrix

/-- An invertible square score map rules out zero-variance directions in the
same statistic. This includes the sampling endpoint without a new assumption. -/
theorem statisticCovarianceMatrix_posDef_of_score_det (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E p)) (hA : (statisticScoreMatrix s Φ).det ≠ 0) :
    (statisticCovarianceMatrix Φ μ).PosDef := by
  apply (statisticCovarianceMatrix_posSemidef Φ).posDef_iff_det_ne_zero.mpr
  intro hz
  obtain ⟨u, hu, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let v : E p := WithLp.toLp 2 u
  have hv' : statisticCovarianceOperator Φ μ v = 0 := by
    apply WithLp.ofLp_injective
    rw [← operatorMatrix_mulVec]
    exact hv
  have ha := statisticCovariance_kernel_score_adjoint s Φ hv'
  have hm : (statisticScoreMatrix s Φ).conjTranspose *ᵥ u = 0 := by
    change (operatorMatrix p (scoreOperator s Φ.toFun (Φ.memLp μ 2))).conjTranspose *ᵥ u = 0
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← operatorMatrix_adjoint]
    change (operatorMatrix p (scoreOperator s Φ.toFun (Φ.memLp μ 2)).adjoint) *ᵥ
      WithLp.ofLp v = 0
    rw [operatorMatrix_mulVec, ha]
    rfl
  have hd : ((statisticScoreMatrix s Φ).conjTranspose).det ≠ 0 := by
    simpa using hA
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  exact hu (hinj (hm.trans (Matrix.mulVec_zero _).symm))

end FormalDP
end
