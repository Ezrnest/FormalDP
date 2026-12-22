import FormalDP.Probability.Gaussian
import FormalDP.Probability.BoundedStatistics
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Gaussian projection and hyperplane sign moments

The multivariate Gaussian and reflection dependencies are kept above the
coordinate-Gaussian and univariate moment interfaces in `Probability/Gaussian`.
The exact all-direction sign pairing supplies Gaussian contrast calibration.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Topology Matrix
namespace FormalDP
variable {p : ℕ}

/-- The coordinate Gaussian is the scaled actual standard Gaussian. -/
theorem coordinateGaussian_zero_eq_scaled_stdGaussian (d : ℕ) (v : NNReal) :
    coordinateGaussian (0 : E d) v =
      (stdGaussian (E d)).map (fun z => Real.sqrt (v : ℝ) • z) := by
  have he : stdGaussian (E d) = coordinateGaussian (0 : E d) 1 := by
    have hh := (map_pi_eq_stdGaussian (ι := Fin d)).symm
    exact hh
  rw [coordinateGaussian_zero_eq_scaled, ← he]

/-! Hyperplane sign moments for Gaussian linear contrasts. -/

/-- The absolute moment of every standard Gaussian projection. -/
theorem standardGaussian_inner_abs_mean (b : E p) :
    (∫ z : E p, |⟪b, z⟫| ∂stdGaussian (E p)) =
      ‖b‖ * (∫ x : ℝ, |x| ∂gaussianReal 0 1) := by
  have hproj : (stdGaussian (E p)).map (fun z => ⟪b, z⟫) =
      (gaussianReal 0 1).map (fun x : ℝ => ‖b‖ * x) := by
    change (stdGaussian (E p)).map (innerSL ℝ b) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul]
    simp
    congr 1
    apply NNReal.eq
    simp
  have hi := congrArg (fun μ : Measure ℝ => ∫ x, |x| ∂μ) hproj
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at hi
  simpa [abs_mul, abs_of_nonneg (norm_nonneg b), integral_const_mul] using hi

/-- A centered Gaussian has a centered hyperplane sign, with sign(0)=0. -/
theorem standardGaussian_sign_mean (b : E p) :
    (∫ z : E p, Real.sign ⟪b, z⟫ ∂stdGaussian (E p)) = 0 := by
  have hm : Measurable (fun z : E p => Real.sign ⟪b, z⟫) :=
    measurable_realSign.comp (by fun_prop)
  have h := congrArg (fun μ : Measure (E p) => ∫ z, Real.sign ⟪b, z⟫ ∂μ)
    (stdGaussian_map (LinearIsometryEquiv.neg ℝ : E p ≃ₗᵢ[ℝ] E p))
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable] at h
  simp only [LinearIsometryEquiv.coe_neg, inner_neg_right, Real.sign_neg, integral_neg] at h
  linarith

/-- All-direction sign pairing, derived from reflection in the projection line. -/
theorem standardGaussian_sign_pairing (b h : E p) :
    (∫ z : E p, ⟪h, z⟫ * Real.sign ⟪b, z⟫ ∂stdGaussian (E p)) =
      (⟪b, h⟫ / ‖b‖ ^ 2) * (∫ z : E p, |⟪b, z⟫| ∂stdGaussian (E p)) := by
  by_cases hb : b = 0
  · simp [hb]
  let R := (ℝ ∙ b).reflection
  have hRb : R b = b := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self b)
  have hinner (z : E p) : ⟪b, R z⟫ = ⟪b, z⟫ := by
    simpa only [hRb] using R.inner_map_map b z
  have hm : Measurable (fun z : E p => Real.sign ⟪b, z⟫) :=
    measurable_realSign.comp (by fun_prop)
  have hs : MemLp (fun z : E p => Real.sign ⟪b, z⟫) 2 (stdGaussian (E p)) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => realSign_abs_le_one _)
  have hi (v : E p) : Integrable (fun z : E p => ⟪v, z⟫ * Real.sign ⟪b, z⟫)
      (stdGaussian (E p)) :=
    (IsGaussian.memLp_two_id.continuousLinearMap_comp (innerSL ℝ v)).integrable_mul hs
  have hmeas : AEStronglyMeasurable (fun z : E p => ⟪h, z⟫ * Real.sign ⟪b, z⟫)
      ((stdGaussian (E p)).map R) := (by fun_prop : Measurable (fun z : E p => ⟪h, z⟫)).aestronglyMeasurable.mul
        hm.aestronglyMeasurable
  have he := congrArg (fun μ : Measure (E p) => ∫ z, ⟪h, z⟫ * Real.sign ⟪b, z⟫ ∂μ)
    (stdGaussian_map R)
  rw [integral_map (by fun_prop) hmeas] at he
  have heq (z : E p) : ⟪h, R z⟫ * Real.sign ⟪b, R z⟫ =
      (2 * ⟪b, h⟫ / ‖b‖ ^ 2) * |⟪b, z⟫| - ⟪h, z⟫ * Real.sign ⟪b, z⟫ := by
    rw [hinner]
    dsimp [R]
    rw [Submodule.reflection_singleton_apply]
    simp only [inner_sub_right, inner_smul_right, inner_smul_right_eq_smul,
      real_inner_comm h b]
    have hz := realSign_mul_self ⟪b, z⟫
    rw [← hz]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  simp_rw [heq] at he
  have habs : Integrable (fun z : E p => |⟪b, z⟫|) (stdGaussian (E p)) :=
    ((IsGaussian.memLp_two_id.continuousLinearMap_comp (innerSL ℝ b)).integrable (by norm_num)).abs
  rw [integral_sub (habs.const_mul _) (hi h), integral_const_mul] at he
  ring_nf at he ⊢
  linarith

/-- Positive normalization of the Gaussian sign calibration. -/
theorem standardNormal_abs_mean_pos :
    0 < ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
  have hnonneg : 0 ≤ ∫ x : ℝ, |x| ∂gaussianReal 0 1 :=
    integral_nonneg (fun x => abs_nonneg x)
  have hs := standardNormal_abs_mean_sq
  have hp : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  nlinarith

/-- The explicit normalization of every Gaussian sign pairing. -/
theorem standardGaussian_sign_pairing_normalized (b h : E p) :
    (∫ z : E p, ⟪h, z⟫ * Real.sign ⟪b, z⟫ ∂stdGaussian (E p)) =
      ((∫ x : ℝ, |x| ∂gaussianReal 0 1) / ‖b‖) * ⟪b, h⟫ := by
  rw [standardGaussian_sign_pairing, standardGaussian_inner_abs_mean]
  by_cases hb : b = 0
  · simp [hb]
  have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  field_simp

/-! Rectangular linear images and independent Gaussian projections. -/

/-- A rectangular matrix as a continuous map between its Euclidean spaces. -/
def gaussianMatrixMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  by
    classical
    exact (Matrix.toEuclideanLin A).toContinuousLinearMap

@[simp] theorem gaussianMatrixMap_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    gaussianMatrixMap A x = WithLp.toLp 2 (A *ᵥ x) := rfl

theorem gaussianMatrixMap_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ κ) :
    ⟪t, gaussianMatrixMap A x⟫ = ⟪gaussianMatrixMap A.transpose t, x⟫ := by
  simp only [gaussianMatrixMap_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Cross-covariances of rectangular images, without a nonsingularity premise. -/
theorem multivariateGaussian_matrix_covariance {ι κ ν : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ν]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) (B : Matrix ν ι ℝ)
    (t : EuclideanSpace ℝ κ) (u : EuclideanSpace ℝ ν) :
    cov[fun x => ⟪t, gaussianMatrixMap A x⟫,
      fun x => ⟪u, gaussianMatrixMap B x⟫; multivariateGaussian μ S] =
      t ⬝ᵥ ((A * S * B.transpose) *ᵥ u) := by
  simp_rw [gaussianMatrixMap_inner]
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS]
  simp only [gaussianMatrixMap_apply, WithLp.ofLp_toLp, Matrix.mulVec_transpose]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_transpose]
  simp only [Matrix.dotProduct_mulVec]

/-- A linear image has exactly the corresponding multivariate Gaussian law. -/
theorem multivariateGaussian_map_matrix {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) :
    (multivariateGaussian μ S).map (gaussianMatrixMap A) =
      multivariateGaussian (gaussianMatrixMap A μ) (A * S * A.transpose) := by
  have hAS : (A * S * A.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A
  have hG : HasGaussianLaw (gaussianMatrixMap A) (multivariateGaussian μ S) :=
    IsGaussian.hasGaussianLaw_id.map (gaussianMatrixMap A)
  apply Measure.ext_of_charFun
  ext t
  rw [hG.charFun_map_eq, charFun_multivariateGaussian hAS]
  have hm : (∫ x, ⟪t, gaussianMatrixMap A x⟫ ∂multivariateGaussian μ S) =
      ⟪t, gaussianMatrixMap A μ⟫ := by
    change (∫ x, (innerSL ℝ t) (gaussianMatrixMap A x) ∂multivariateGaussian μ S) =
      (innerSL ℝ t) (gaussianMatrixMap A μ)
    rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ t)
      hG.integrable, ContinuousLinearMap.integral_comp_comm
        (gaussianMatrixMap A) IsGaussian.integrable_fun_id,
      integral_id_multivariateGaussian]
  rw [hm, ← covariance_self (by fun_prop),
    multivariateGaussian_matrix_covariance μ S hS A A t t]

/-- Uncorrelated linear Gaussian images are independent, including singular
covariances and zero-dimensional target spaces. -/
theorem multivariateGaussian_matrix_independent {ι κ ν : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ν]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (A : Matrix κ ι ℝ) (B : Matrix ν ι ℝ) (hAB : A * S * B.transpose = 0) :
    IndepFun (gaussianMatrixMap A) (gaussianMatrixMap B) (multivariateGaussian μ S) := by
  have hG : HasGaussianLaw (fun x => (gaussianMatrixMap A x, gaussianMatrixMap B x))
      (multivariateGaussian μ S) :=
    IsGaussian.hasGaussianLaw_id.map ((gaussianMatrixMap A).prod (gaussianMatrixMap B))
  apply hG.indepFun_of_covariance_inner
  intro t u
  rw [multivariateGaussian_matrix_covariance μ S hS, hAB]
  simp

end FormalDP
end
