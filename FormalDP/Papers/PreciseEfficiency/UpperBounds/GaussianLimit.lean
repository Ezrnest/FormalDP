import FormalDP.PrivateStatistics.Mechanisms.Convergence
import FormalDP.Statistics.MomentMaps
import FormalDP.LinearAlgebra.Factorization
import FormalDP.Papers.PreciseEfficiency.Setup.Scales
import FormalDP.Papers.PreciseEfficiency.UpperBounds.MomentInverse
import FormalDP.Probability.WeakConvergence
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import FormalDP.Probability.LimitTheorems
import FormalDP.Analysis.Asymptotics
import FormalDP.PrivateStatistics.Risk.Comparison
import FormalDP.Statistics.Decision.Risk

/-!
# Papers / PreciseEfficiency / UpperBounds / GaussianLimit

Weak limits for Gaussian releases and moment-inverse estimators in local DQM experiments.
-/

section

/-! Gaussian release limits under the original DQM model, along every parameter
sequence approaching the fixed center. Resource and covariance conditions are derived. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal RealInnerProductSpace
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Actual directional covariance converges along any convergent parameter sequence. -/
theorem statistic_direction_second_moment_tendsto (Φ : UnitDiameterStatistic X (E d)) (θ₀ : U)
    (θ : ℕ → U) (hθ : Tendsto θ atTop (𝓝 θ₀)) (t : E d) :
    Tendsto (fun n => ∫ x, ⟪centeredStatistic Φ
      (μ.withDensity (fun x => M.density (θ n).val x)) x, t⟫^2
        ∂μ.withDensity (fun x => M.density (θ n).val x)) atTop
      (𝓝 (⟪t, statisticCovarianceOperator Φ
        (μ.withDensity (fun x => M.density θ₀.val x)) t⟫)) := by
  have hc := (operatorMatrix d).symm.continuous.comp (M.statisticCovarianceMatrix_continuous Φ)
  have ho : Continuous (fun θ : U => statisticCovarianceOperator Φ
      (μ.withDensity (fun x => M.density θ.val x))) := by
    simpa only [Function.comp_def, statisticCovarianceMatrix,
      ContinuousLinearEquiv.symm_apply_apply] using hc
  have hd : Continuous (fun θ : U => ⟪t, statisticCovarianceOperator Φ
      (μ.withDensity (fun x => M.density θ.val x)) t⟫) :=
    continuous_const.inner (ho.clm_apply continuous_const)
  have hh := hd.tendsto θ₀ |>.comp hθ
  simpa only [Function.comp_def, statisticCovarianceOperator_quadratic] using hh

/-- A fixed covariance factor gives the actual Gaussian release limit for every
approaching parameter sequence and every original positive budget sequence.
No inverse covariance or additional Fisher-continuity assumption is needed. -/
theorem exists_gaussianRelease_tendsto (Φ : UnitDiameterStatistic X (E d)) (θ₀ : U) :
    ∃ A : E d →L[ℝ] E d,
      A.comp A.adjoint = statisticCovarianceOperator Φ
        (μ.withDensity (fun x => M.density θ₀.val x)) ∧
      ∀ (θ : ℕ → U), Tendsto θ atTop (𝓝 θ₀) →
      ∀ (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
      ∀ (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) 1),
      Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β) →
      Tendsto (fun n => scaledReleaseLaw Φ (μ.withDensity (fun x => M.density (θ n).val x)) n
        (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (ρ n))^2)))
        ((Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))⁻¹)) atTop
        (𝓝 (addCoordinateGaussianLaw
          ⟨(stdGaussian (E d)).map (fun z => Real.sqrt β • A z),
            (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
          ⟨(1 - β) / 2, by linarith [hβ.2]⟩)) := by
  obtain ⟨Q, hQ⟩ := positiveSemidefinite_exists_gram
    (statisticCovarianceOperator_positiveSemidefinite
      (μ := μ.withDensity (fun x => M.density θ₀.val x)) Φ)
  refine ⟨Q.adjoint, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.adjoint_adjoint, gram] using hQ
  · intro θ hθ ρ hρ β hβ hshare
    obtain ⟨hc, ha, hv⟩ := normalizedRelease_scale_limits ρ hρ hshare
    apply scaledReleaseLaw_tendsto_gaussian Φ (fun n => μ.withDensity (fun x => M.density (θ n).val x))
      _ _ hβ.1 _ hc ha Q.adjoint _ hv
    intro t
    have ht := M.statistic_direction_second_moment_tendsto Φ θ₀ θ hθ t
    rw [← hQ, gram_inner, real_inner_self_eq_norm_sq] at ht
    simpa only [ContinuousLinearMap.adjoint_adjoint] using ht
end FormalDP.DQMDensityModel
end

end

section

/-! Weak convergence of the actual moment-inverse estimator from its proved
mean-square expansion and the actual normalized release limit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {p : ℕ}

/-- The explicit centered Gaussian limit: independent sampling and privacy
Gaussians, followed by the inverse derivative. The sampling factor may be singular. -/
def momentInverseGaussianLaw (B A : E p →L[ℝ] E p) (β : ℝ)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : ProbabilityMeasure (E p) :=
  (addCoordinateGaussianLaw
    ⟨(stdGaussian (E p)).map (fun z => Real.sqrt β • A z),
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
    ⟨(1 - β) / 2, by linarith [hβ.2]⟩).map B

/-- The normalized inverse-estimator output law. -/
def momentInverseLaw (Φ : UnitDiameterStatistic X (E p)) (P : Measure X) [IsProbabilityMeasure P]
    (n : ℕ) (v : ℝ≥0) (F : E p → E p) (hF : Measurable F) (θ : E p) (s : ℝ) :
    ProbabilityMeasure (E p) :=
  ⟨(iidOutputLaw (gaussianMechanism (empiricalMean Φ n) (empiricalMean_measurable Φ n) v) P).map
      (fun y => (Real.sqrt s)⁻¹ • (F y - θ)),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- This is exactly the normalized output law of the implemented private
estimator, for every finite sample size and budget. -/
theorem momentInverseLaw_eq_estimator_output
    (Φ : UnitDiameterStatistic X (E p)) (P : Measure X) [IsProbabilityMeasure P]
    (n : ℕ) (ρ : ℝ) (F : E p → E p) (hF : Measurable F) (θ : E p) (s : ℝ) :
    (momentInverseLaw Φ P n
      (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2))) F hF θ s : Measure (E p)) =
      (iidOutputLaw ((gaussianEmpiricalMean Φ n ρ).postprocess F hF) P).map
        (fun z => (Real.sqrt s)⁻¹ • (z - θ)) := by
  rw [iidOutputLaw, Mechanism.postprocess, ← Measure.map_comp _ _ hF,
    Measure.map_map (by fun_prop) hF]
  rfl

/-- The Gaussian target has the exact inverse-transformed mixture covariance;
this characteristic function also covers singular and endpoint cases. -/
theorem charFun_momentInverseGaussianLaw (B A : E p →L[ℝ] E p)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (t : E p) :
    charFun (momentInverseGaussianLaw B A β hβ : Measure (E p)) t =
      Complex.exp (- ((β * ‖A.adjoint (B.adjoint t)‖^2 +
        (1 - β) / 2 * ‖B.adjoint t‖^2 : ℝ) : ℂ) / 2) := by
  let S : ProbabilityMeasure (E p) :=
    ⟨(stdGaussian (E p)).map (fun z => Real.sqrt β • A z),
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
  let v : ℝ≥0 := ⟨(1 - β) / 2, by linarith [hβ.2]⟩
  have hB : charFun (momentInverseGaussianLaw B A β hβ : Measure (E p)) t =
      charFun (addCoordinateGaussianLaw S v : Measure (E p)) (B.adjoint t) := by
    change charFun ((addCoordinateGaussianLaw S v : Measure (E p)).map B) t = _
    rw [charFun_apply, charFun_apply, integral_map B.measurable.aemeasurable (by fun_prop)]
    simp only [ContinuousLinearMap.adjoint_inner_right]
  have hS : charFun (S : Measure (E p)) (B.adjoint t) =
      charFun (stdGaussian (E p)) (Real.sqrt β • A.adjoint (B.adjoint t)) := by
    change charFun ((stdGaussian (E p)).map (fun z => Real.sqrt β • A z)) _ = _
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ContinuousLinearMap.adjoint_inner_right, map_smul]
  rw [hB]
  change charFun (((S : Measure (E p)).prod (coordinateGaussian (0 : E p) v)).map
    (fun z => z.1 + z.2)) (B.adjoint t) = _
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, hS, charFun_stdGaussian,
    charFun_coordinateGaussian_zero, ← Complex.exp_add]
  have hv : (v : ℝ) = (1 - β) / 2 := rfl
  rw [hv]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg β),
    mul_pow, Complex.ofReal_mul]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hβ.1]
  congr 1
  push_cast
  ring

/-- The target characteristic function uses the same actual mixed covariance
operator as the risk and information theory. -/
theorem charFun_momentInverseGaussianLaw_covariance
    (Φ : UnitDiameterStatistic X (E p)) (P : Measure X) [IsProbabilityMeasure P]
    (B A : E p →L[ℝ] E p)
    (hA : A.comp A.adjoint = statisticCovarianceOperator Φ P)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (t : E p) :
    charFun (momentInverseGaussianLaw B A β hβ : Measure (E p)) t =
      Complex.exp (- (⟪t, B (statisticMixedCovarianceOperator Φ P β (B.adjoint t))⟫ : ℂ) / 2) := by
  have he : ⟪t, B (statisticMixedCovarianceOperator Φ P β (B.adjoint t))⟫ =
      β * ‖A.adjoint (B.adjoint t)‖^2 + (1 - β) / 2 * ‖B.adjoint t‖^2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left B]
    simp only [statisticMixedCovarianceOperator, ← hA, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      inner_add_right, inner_smul_right]
    rw [← ContinuousLinearMap.adjoint_inner_left A]
    simp only [real_inner_self_eq_norm_sq]
  rw [he]
  exact charFun_momentInverseGaussianLaw B A β hβ t

/-- In coordinates the target covariance is exactly the inverse-derivative
congruence of the manuscript's mixed covariance matrix. -/
theorem momentInverseGaussian_covariance_matrix
    (Φ : UnitDiameterStatistic X (E p)) (P : Measure X) [IsProbabilityMeasure P]
    (B : E p →L[ℝ] E p) (β : ℝ) :
    operatorMatrix p (B.comp ((statisticMixedCovarianceOperator Φ P β).comp B.adjoint)) =
      operatorMatrix p B * mixedCovariance (statisticCovarianceMatrix Φ P) β *
        (operatorMatrix p B).transpose := by
  rw [operatorMatrix_comp, operatorMatrix_comp, operatorMatrix_adjoint,
    statisticMixedCovarianceOperator_matrix, Matrix.mul_assoc]

/-- All moment conditions are proved for the actual released observations. The
nonlinear estimator has the linear image of the normalized release limit. -/
theorem momentInverseLaw_tendsto
    (Φ : UnitDiameterStatistic X (E p)) {g F : E p → E p} {a : E p}
    (B : E p →L[ℝ] E p) {K : ℝ≥0} (hF : LipschitzWith K F)
    (hg : ContinuousAt g a) (hleft : ∀ᶠ θ in 𝓝 a, F (g θ) = θ)
    (hd : HasStrictFDerivAt F B (g a))
    (θ : ℕ → E p) (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (v : ℕ → ℝ≥0) (s : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 a))
    (hmean : ∀ n, ∫ x, Φ.toFun x ∂P n = g (θ n))
    (hs : Tendsto s atTop (𝓝 0)) (hsnonneg : ∀ n, 0 ≤ s n)
    (hscale : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ + v n ≤ s n)
    (Q : ProbabilityMeasure (E p))
    (hQ : Tendsto (fun n => scaledReleaseLaw Φ (P n) n (v n) ((Real.sqrt (s n))⁻¹)) atTop (𝓝 Q)) :
    Tendsto (fun n => momentInverseLaw Φ (P n) n (v n) F hF.continuous.measurable (θ n) (s n))
      atTop (𝓝 (Q.map B)) := by
  let ν := fun n => iidOutputLaw (gaussianMechanism (empiricalMean Φ n) (empiricalMean_measurable Φ n) (v n)) (P n)
  let f := fun n y => (Real.sqrt (s n))⁻¹ • (F y - θ n)
  let l := fun n y => (Real.sqrt (s n))⁻¹ • B (y - g (θ n))
  have hf (n : ℕ) : Measurable (f n) := by dsimp [f]; have := hF.continuous.measurable; fun_prop
  have hl (n : ℕ) : Measurable (l n) := by dsimp [l]; fun_prop
  have hdiff (n : ℕ) : MemLp (fun y => f n y - l n y) 2 (ν n) := by
    have hy := gaussianOutput_memLp (P := P n) Φ n (v n) 2 (by norm_num)
    have hfy := (lipschitz_memLp_two hF _ hy).sub (memLp_const (θ n))
    have hly := (hy.sub (memLp_const (g (θ n)))).continuousLinearMap_comp B
    exact (hfy.const_smul ((Real.sqrt (s n))⁻¹)).sub (hly.const_smul ((Real.sqrt (s n))⁻¹))
  have hrem₀ := momentInverse_output_meanSquare Φ hF hg hleft hd θ P id v s hθ
    (eventually_gt_atTop (0 : ℕ)) hmean hs hscale
  have hrem : Tendsto (fun n => ∫ y, ‖f n y - l n y‖^2 ∂ν n) atTop (𝓝 0) := by
    convert hrem₀ using 1
    funext n
    simp only [f, l, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inv_pow, Real.sq_sqrt (hsnonneg n), integral_const_mul]
    exact mul_comm _ _ |>.trans (div_eq_mul_inv _ _).symm
  have hlin : Tendsto (β := ProbabilityMeasure (E p))
      (fun n => ⟨(ν n).map (l n), (Measure.isProbabilityMeasure_map_iff (hl n).aemeasurable).mpr inferInstance⟩)
      atTop (𝓝 (Q.map B)) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ B.continuous
    apply ht.congr
    intro n
    apply Subtype.ext
    change ((centeredReleaseLaw Φ (P n) n (v n)).map (fun z => (Real.sqrt (s n))⁻¹ • z)).map B = _
    rw [Measure.map_map B.measurable (by fun_prop), centeredReleaseLaw_eq_centered_output,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    simp only [Function.comp_def, map_smul, hmean, l]
  exact probabilityLaw_tendsto_of_meanSquare ν f l hf hl hdiff _ hlin hrem
namespace DQMDensityModel
variable {μ : Measure X} {U : Set (E p)} (M : DQMDensityModel μ U)

/-- One actual private moment inverse has the Gaussian limit along every
approaching parameter sequence, under the original effective-budget condition.
All covariance, release-law and mean-square assumptions are derived internally. -/
theorem exists_fixedStatistic_sequential_gaussian_limit
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) (Φ : UnitDiameterStatistic X (E p))
    (hA : (statisticScoreMatrix (M.score θ₀) Φ).det ≠ 0) :
    ∃ (F : E p → E p) (hFm : Measurable F) (B A : E p →L[ℝ] E p),
      operatorMatrix p B = (statisticScoreMatrix (M.score θ₀) Φ)⁻¹ ∧
      A.comp A.adjoint = statisticCovarianceOperator Φ
        (μ.withDensity (fun x => M.density θ₀.val x)) ∧
      (∃ K : ℝ≥0, LipschitzWith K F ∧
        (∀ᶠ θ in 𝓝 θ₀.val, F (M.statisticMeanMap Φ θ) = θ) ∧
        HasStrictFDerivAt F B (M.statisticMeanMap Φ θ₀.val) ∧
        M.IsProjectedMeanReadout θ₀ Φ F) ∧
      (∀ n ρ, 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm) ρ) ∧
      ∀ (θ : ℕ → U), Tendsto θ atTop (𝓝 θ₀) →
      ∀ (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
      Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop →
      ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1),
      Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β) →
      Tendsto (fun n => momentInverseLaw Φ (μ.withDensity (fun x => M.density (θ n).val x)) n
        (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (ρ n))^2))) F hFm (θ n).val
        (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop
        (𝓝 (momentInverseGaussianLaw B A β hβ)) := by
  obtain ⟨F, K, B, hproj, hF, hm, hleft, hd, hB, hp⟩ := M.exists_private_momentInverse hC1 θ₀ Φ hA
  obtain ⟨A, hAA, hrelease⟩ := M.exists_gaussianRelease_tendsto Φ θ₀
  refine ⟨F, hm, B, A, hB, hAA, ⟨K, hF, hleft, hd, hproj⟩, ?_, ?_⟩
  · intro n ρ hρ
    exact (hp n ρ hρ).choose_spec
  · intro θ hθ ρ hρ hbudget β hβ hshare
    let T := fun n : ℕ => (n : ℝ)^2 * ρ n
    let s := fun n : ℕ => commonVarianceScale (n : ℝ) (T n)
    let v := fun n : ℕ => Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (ρ n))^2))
    have hs : Tendsto s atTop (𝓝 0) := by
      simpa only [mul_pow, Real.sq_sqrt (hρ _).le] using
        commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
    have hsnonneg (n : ℕ) : 0 ≤ s n := by have := (hρ n).le; dsimp [s, T, commonVarianceScale]; positivity
    have hscale : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ + v n ≤ s n := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hT : 0 < T n := by dsimp [T]; have := hρ n; positivity
      have hρn := (hρ n).le
      have hv : (v n : ℝ) = (2 * T n)⁻¹ := by
        change ((Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (ρ n))^2))) : ℝ) = _
        rw [Real.coe_toNNReal _ (by positivity)]
        simp only [mul_pow, Real.sq_sqrt (hρ n).le, one_div, T]
      rw [hv]
      change (n : ℝ)⁻¹ + (2 * T n)⁻¹ ≤ (n : ℝ)⁻¹ + (T n)⁻¹
      apply add_le_add_right
      exact (inv_le_inv₀ (by positivity : 0 < 2 * T n) hT).mpr (by linarith)
    exact momentInverseLaw_tendsto Φ B hF (M.statisticMeanMap_hasFDerivAt Φ θ₀).continuousAt
      hleft hd (fun n => (θ n).val) (fun n => μ.withDensity (fun x => M.density (θ n).val x)) v s
      (continuous_subtypeVal.tendsto θ₀ |>.comp hθ) (fun _ => rfl) hs hsnonneg hscale _
      (hrelease θ hθ ρ hρ β hβ hshare)
end DQMDensityModel
end FormalDP
end

end

section

/-! The actual moment-inverse Gaussian targets converge to the inverse of a
prescribed optimizing information matrix. This is the target-law half of
`lem:unified-gauss-diagonalization`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- For positive information, the actual fixed-statistic Gaussian target is
exactly the centered Gaussian with inverse information covariance. -/
theorem momentInverseGaussianLaw_eq_inverse_information
    (s : Score μ p) (Φ : UnitDiameterStatistic X (E p))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hH : (unifiedStatisticInformation s Φ hβ).PosDef)
    (B A : E p →L[ℝ] E p)
    (hB : operatorMatrix p B = (statisticScoreMatrix s Φ)⁻¹)
    (hA : A.comp A.adjoint = statisticCovarianceOperator Φ μ) :
    momentInverseGaussianLaw B A β hβ =
      matrixGaussianLaw (unifiedStatisticInformation s Φ hβ)⁻¹ hH.inv.posSemidef := by
  have hi := (unifiedMatrixInformation_posDef_inversion (statisticScoreMatrix s Φ)
    (statisticCovarianceMatrix_posSemidef (μ := μ) Φ) hβ hH).2.2
  have he : B.comp ((statisticMixedCovarianceOperator Φ μ β).comp B.adjoint) =
      (operatorMatrix p).symm (unifiedStatisticInformation s Φ hβ)⁻¹ := by
    apply (operatorMatrix p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, momentInverseGaussian_covariance_matrix, hB]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, unifiedStatisticInformation] using hi
  haveI : IsProbabilityMeasure (matrixGaussianLaw (unifiedStatisticInformation s Φ hβ)⁻¹
      hH.inv.posSemidef : Measure (E p)) := (matrixGaussianLaw _ hH.inv.posSemidef).property
  apply Subtype.ext
  apply Measure.ext_of_charFun (μ := (momentInverseGaussianLaw B A β hβ : Measure (E p)))
    (ν := (matrixGaussianLaw (unifiedStatisticInformation s Φ hβ)⁻¹ hH.inv.posSemidef : Measure (E p)))
  funext t
  rw [charFun_momentInverseGaussianLaw_covariance Φ μ B A hA,
    charFun_matrixGaussianLaw]
  simp only [← he, ContinuousLinearMap.comp_apply]

/-- Whenever the actual information matrices approach a positive target, their
actual inverse-estimator Gaussian targets approach its inverse-covariance law
in the full bounded-Lipschitz distance. -/
theorem momentInverseGaussianLaw_BL_tendsto
    (s : Score μ p) (Φ : ℕ → UnitDiameterStatistic X (E p))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hΦ : ∀ n, (unifiedStatisticInformation s (Φ n) hβ).PosDef)
    (B A : ℕ → E p →L[ℝ] E p)
    (hB : ∀ n, operatorMatrix p (B n) = (statisticScoreMatrix s (Φ n))⁻¹)
    (hA : ∀ n, (A n).comp (A n).adjoint = statisticCovarianceOperator (Φ n) μ)
    (H : Matrix (Fin p) (Fin p) ℝ) (hH : H.PosDef)
    (hlim : Tendsto (fun n => unifiedStatisticInformation s (Φ n) hβ) atTop (𝓝 H)) :
    Tendsto (fun n => boundedLipschitzDist (momentInverseGaussianLaw (B n) (A n) β hβ)
      (matrixGaussianLaw H⁻¹ hH.inv.posSemidef)) atTop (𝓝 0) := by
  simp only [momentInverseGaussianLaw_eq_inverse_information s (Φ _) hβ (hΦ _) _ _ (hB _) (hA _)]
  exact matrixGaussianLaw_BL_tendsto _ (fun n => (hΦ n).inv.posSemidef) _ hH.inv.posSemidef
    ((posDef_inverse_continuousAt hH).tendsto.comp hlim)

/-- A prescribed optimizer is approached by one sequence of actual statistics
whose inverse-estimator Gaussian targets and exact weighted covariance losses
converge together. This fixes targets before the later sample-size diagonal. -/
theorem exists_optimizer_gaussian_target_sequence (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H ∈ unifiedInformationRegion s hβ)
    (hm : IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) H) :
    ∃ (hp : H.PosDef) (Φ : ℕ → UnitDiameterStatistic X (E p)) (B A : ℕ → E p →L[ℝ] E p),
      (∀ n, (unifiedStatisticInformation s (Φ n) hβ).PosDef ∧
        (statisticScoreMatrix s (Φ n)).det ≠ 0 ∧
        operatorMatrix p (B n) = (statisticScoreMatrix s (Φ n))⁻¹ ∧
        (A n).comp (A n).adjoint = statisticCovarianceOperator (Φ n) μ) ∧
      Tendsto (fun n => unifiedStatisticInformation s (Φ n) hβ) atTop (𝓝 H) ∧
      Tendsto (fun n => boundedLipschitzDist (momentInverseGaussianLaw (B n) (A n) β hβ)
        (matrixGaussianLaw H⁻¹ hp.inv.posSemidef)) atTop (𝓝 0) ∧
      Tendsto (fun n => Matrix.trace (W * ((statisticScoreMatrix s (Φ n))⁻¹ *
          mixedCovariance (statisticCovarianceMatrix (Φ n) μ) β *
          (statisticScoreMatrix s (Φ n))⁻¹.conjTranspose))) atTop
        (𝓝 (unifiedEfficiencyConstant s W hβ).toReal) := by
  classical
  have hp := unifiedInformation_minimizer_posDef s hW hβ hI hH hm
  obtain ⟨Φ, hΦ, ht, _, hloss⟩ := exists_optimizer_inverse_statistic_sequence s hW hβ hI hH hm
  let B := fun n => (operatorMatrix p).symm (statisticScoreMatrix s (Φ n))⁻¹
  have hB (n : ℕ) : operatorMatrix p (B n) = (statisticScoreMatrix s (Φ n))⁻¹ :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hex (n : ℕ) := positiveSemidefinite_exists_gram (statisticCovarianceOperator_positiveSemidefinite (μ := μ) (Φ n))
  choose Q hQ using hex
  let A := fun n => (Q n).adjoint
  have hA (n : ℕ) : (A n).comp (A n).adjoint = statisticCovarianceOperator (Φ n) μ := by
    simpa only [A, ContinuousLinearMap.adjoint_adjoint, gram] using hQ n
  refine ⟨hp, Φ, B, A, fun n => ⟨(hΦ n).1, (hΦ n).2.1, hB n, hA n⟩, ht, ?_, hloss⟩
  exact momentInverseGaussianLaw_BL_tendsto s Φ hβ (fun n => (hΦ n).1) B A hB hA H hp ht
end FormalDP
end

end

section

/-! `eq:unified-fixed-stat-limit`: uniform bounded-Lipschitz convergence of one
actual private local inverse on arbitrary shrinking parameter windows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The original fixed-statistic distribution conclusion, in the actual real
supremum of bounded-Lipschitz distances. The same estimator is private at every
positive budget and remains a local inverse of the actual mean map. -/
theorem exists_fixedStatistic_uniform_gaussian_limit
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) (Φ : UnitDiameterStatistic X (E p))
    (hA : (statisticScoreMatrix (M.score θ₀) Φ).det ≠ 0) :
    ∃ (F : E p → E p) (hFm : Measurable F) (B A : E p →L[ℝ] E p),
      operatorMatrix p B = (statisticScoreMatrix (M.score θ₀) Φ)⁻¹ ∧
      A.comp A.adjoint = statisticCovarianceOperator Φ
        (μ.withDensity (fun x => M.density θ₀.val x)) ∧
      (∃ K : ℝ≥0, LipschitzWith K F ∧
        (∀ᶠ θ in 𝓝 θ₀.val, F (M.statisticMeanMap Φ θ) = θ) ∧
        HasStrictFDerivAt F B (M.statisticMeanMap Φ θ₀.val) ∧
        M.IsProjectedMeanReadout θ₀ Φ F) ∧
      (∀ n ρ, 0 < ρ → IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm) ρ) ∧
      ∀ (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
      Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop →
      ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1),
      Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β) →
      ∀ (T : ℕ → Set U),
      (∀ V ∈ 𝓝 θ₀, ∀ᶠ n in atTop, ∀ θ ∈ T n, θ ∈ V) →
      Tendsto (fun n => ⨆ θ : T n, boundedLipschitzDist
        (momentInverseLaw Φ (μ.withDensity (fun x => M.density θ.val.val x)) n
          (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (ρ n))^2))) F hFm θ.val.val
          (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
        (momentInverseGaussianLaw B A β hβ)) atTop (𝓝 0) ∧
      ∀ (W : E p →L[ℝ] E p), PositiveSemidefinite W →
        Tendsto (fun n => ⨆ θ : T n, ENNReal.ofReal
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hFm)
            (iidLaw (μ.withDensity (fun x => M.density θ.val.val x)) n) W θ.val.val).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) -
            Matrix.trace (operatorMatrix p W * ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹ *
              mixedCovariance (statisticCovarianceMatrix Φ
                (μ.withDensity (fun x => M.density θ₀.val x))) β *
              ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹).conjTranspose))|) atTop (𝓝 0) := by
  obtain ⟨F, hF, B, A, hB, hAA, hinverse, hprivate, hseq⟩ :=
    M.exists_fixedStatistic_sequential_gaussian_limit hC1 θ₀ Φ hA
  refine ⟨F, hF, B, A, hB, hAA, hinverse, hprivate, ?_⟩
  intro ρ hρ hbudget β hβ hshare T hT
  constructor
  · let Q := momentInverseGaussianLaw B A β hβ
    let L := fun (n : ℕ) (θ : U) => momentInverseLaw Φ
      (μ.withDensity (fun x => M.density θ.val x)) n
      (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (ρ n))^2))) F hF θ.val
      (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
    let f := fun n θ => boundedLipschitzDist (L n θ) Q
    have hs (θ : ℕ → U) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
        Tendsto (fun n => f n (θ n)) atTop (𝓝 0) :=
      boundedLipschitzDist_tendsto_zero _ Q (hseq θ hθ ρ hρ hbudget β hβ hshare)
    have hu := shrinkingWindows_uniform_of_sequences θ₀ T
      (fun δ hδ => hT (Metric.ball θ₀ δ) (Metric.ball_mem_nhds θ₀ hδ)) f hs
    have he := iSup_abs_ofReal_tendsto_zero_of_uniform f T hu
    have hr := ciSup_abs_tendsto_zero_of_extended f T he
    simpa only [f, abs_of_nonneg (boundedLipschitzDist_nonneg _ _)] using hr
  · intro W hW
    obtain ⟨K, hLip, hleft, hd, _⟩ := hinverse
    have hscale (n : ℕ) : ((n : ℝ) * Real.sqrt (ρ n))^2 = (n : ℝ)^2 * ρ n := by
      rw [mul_pow, Real.sq_sqrt (hρ n).le]
    have hs := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
    have hb : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
        (((n : ℝ) * Real.sqrt (ρ n))^2)) atTop (𝓝 β) := by
      simpa only [hscale, samplingShare_budget_eq _ (hρ _).le] using hshare
    have hu := M.momentInverse_quadraticRisk_uniform Φ B θ₀ hLip hF hleft hd W hW
      T ρ β hT (Eventually.of_forall hρ) hs hb
    have ht := iSup_abs_ofReal_tendsto_zero_of_uniform _ T hu
    simpa only [hscale, hB] using ht
end FormalDP.DQMDensityModel
end

end

section

/-! `lem:unified-gauss-diagonalization`: a single deterministic choice of
actual private moment inverses controls both risk and distribution errors. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Gaussian diagonalization around any prescribed optimizing information
matrix, with privacy at every sample size and an actual maximal-risk bound. -/
theorem exists_private_gaussian_diagonal
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : (operatorMatrix p W).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (H : Matrix (Fin p) (Fin p) ℝ)
    (hH : H ∈ unifiedInformationRegion (M.score θ₀) hβ)
    (hm : IsMinOn (extendedInverseLoss (operatorMatrix p W))
      (unifiedInformationRegion (M.score θ₀) hβ) H)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β))
    (T : ℕ → Set U)
    (hT : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n in atTop, ∀ θ ∈ T n, θ ∈ V) :
    ∃ (hp : H.PosDef) (K : (n : ℕ) → EstimatorKernel X n p),
      (∀ n, IsZCDP (K n) (ρ n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hF : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (ρ n)).postprocess F hF) ∧
      limsup (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ : U => μ.withDensity (fun x => M.density θ.val x))
          Subtype.val (K n) W (T n)) atTop ≤
        unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ ∧
      Tendsto (fun n => ⨆ θ : T n, boundedLipschitzDist
        (normalizedEstimatorLaw (K n) (μ.withDensity (fun x => M.density θ.val.val x))
          θ.val.val (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
        (matrixGaussianLaw H⁻¹ hp.inv.posSemidef)) atTop (𝓝 0) := by
  classical
  have hWp : PositiveSemidefinite W := (operatorMatrix_posSemidef_iff W).mp hW.posSemidef
  have hp := unifiedInformation_minimizer_posDef (M.score θ₀) hW hβ hI hH hm
  obtain ⟨Φ, hΦ, ht, _, hc⟩ := exists_optimizer_inverse_statistic_sequence (M.score θ₀) hW hβ hI hH hm
  have hex (k : ℕ) := M.exists_fixedStatistic_uniform_gaussian_limit hC1 θ₀ (Φ k) (hΦ k).2.1
  choose F hFm B A hB hAA hInv hprivate hBL using hex
  choose D hLip hleft hd hproj using hInv
  let E := fun k n => (gaussianEmpiricalMean (Φ k) n (ρ n)).postprocess (F k) (hFm k)
  let s := fun n : ℕ => commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)
  let P := fun θ : U => μ.withDensity (fun x => M.density θ.val x)
  let L := fun k n (θ : U) => normalizedEstimatorLaw (E k n) (P θ) θ.val (s n)
  let Q := fun k => momentInverseGaussianLaw (B k) (A k) β hβ
  let Q₀ := matrixGaussianLaw H⁻¹ hp.inv.posSemidef
  let c := fun k => Matrix.trace (operatorMatrix p W * ((statisticScoreMatrix (M.score θ₀) (Φ k))⁻¹ *
    mixedCovariance (statisticCovarianceMatrix (Φ k) (P θ₀)) β *
    (statisticScoreMatrix (M.score θ₀) (Φ k))⁻¹.conjTranspose))
  let C := (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ).toReal
  let r := fun k n (θ : U) => (quadraticRisk (E k n) (iidLaw (P θ) n) W θ.val).toReal / s n
  have he (n : ℕ) : ((n : ℝ) * Real.sqrt (ρ n))^2 = (n : ℝ)^2 * ρ n := by
    rw [mul_pow, Real.sq_sqrt (hρ n).le]
  have hs := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
  have hb : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n))^2)) atTop (𝓝 β) := by
    simpa only [he, samplingShare_budget_eq _ (hρ _).le] using hshare
  have hr : ∀ k ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ T n, |r k n θ - c k| < ε := by
    intro k ε hε
    simpa only [r, c, E, s, P, hB, he] using
      M.momentInverse_quadraticRisk_uniform (Φ k) (B k) θ₀ (hLip k) (hFm k) (hleft k) (hd k)
        W hWp T ρ β hT (Eventually.of_forall hρ) (by simpa only [he] using hs) hb ε hε
  have hLaw (k n : ℕ) (θ : U) : L k n θ =
      momentInverseLaw (Φ k) (P θ) n
        (Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (ρ n))^2))) (F k) (hFm k) θ.val (s n) := by
    apply Subtype.ext
    exact (momentInverseLaw_eq_estimator_output (Φ k) (P θ) n (ρ n) (F k) (hFm k) θ.val (s n)).symm
  have hL : ∀ k ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ T n,
      boundedLipschitzDist (L k n θ) (Q k) < ε := by
    intro k ε hε
    have hl : Tendsto (fun n => ⨆ θ : T n, boundedLipschitzDist (L k n θ.val) (Q k)) atTop (𝓝 0) := by
      simpa only [hLaw, P, s, Q] using (hBL k ρ hρ hbudget β hβ hshare T hT).1
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn θ hθ
    apply lt_of_le_of_lt ?_ hn
    have hbd : BddAbove (Set.range (fun θ : T n => boundedLipschitzDist (L k n θ.val) (Q k))) :=
      ⟨2, by rintro _ ⟨θ, rfl⟩; exact boundedLipschitzDist_le_two _ _⟩
    exact le_ciSup hbd ⟨θ, hθ⟩
  have hQ : Tendsto (fun k => boundedLipschitzDist (Q k) Q₀) atTop (𝓝 0) :=
    momentInverseGaussianLaw_BL_tendsto (M.score θ₀) Φ hβ (fun k => (hΦ k).1) B A hB hAA H hp ht
  obtain ⟨k, hk, hrisk, hdist⟩ := exists_joint_uniform_diagonal T r L c C Q Q₀ hr hL hc hQ
  refine ⟨hp, fun n => E (k n) n, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hprivate (k n) n (ρ n) (hρ n)
  · intro n
    exact ⟨Φ (k n), F (k n), hFm (k n), ⟨D (k n), B (k n), hLip (k n), hleft (k n), hd (k n), hproj (k n)⟩, rfl⟩
  · have hpos : ∀ᶠ n in atTop, 0 < s n := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      apply commonVarianceScale_pos <;> have := hρ n <;> positivity
    have hf (n : ℕ) (θ : U) : quadraticRisk (E (k n) n) (iidLaw (P θ) n) W θ.val ≠ ⊤ :=
      gaussianEstimator_quadraticRisk_ne_top (Φ (k n)) n (ρ n) (hLip (k n)) (hFm (k n)) W hWp θ.val
    have hu : ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ T n, r (k n) n θ < C + ε := by
      intro ε hε
      filter_upwards [hrisk ε hε] with n hn θ hθ
      linarith [(abs_lt.mp (hn θ hθ)).2]
    have hh := normalized_iSup_limsup_le_of_uniform
      (fun n θ => quadraticRisk (E (k n) n) (iidLaw (P θ) n) W θ.val) T s C hf hpos hu
    rw [ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top (M.score θ₀) hW.posSemidef hβ hI)] at hh
    exact hh
  · exact ciSup_nonneg_tendsto_zero_of_uniform
      (fun n θ => boundedLipschitzDist (L (k n) n θ) Q₀) T
      (fun _ _ => boundedLipschitzDist_nonneg _ _) hdist
end FormalDP.DQMDensityModel
end

end
