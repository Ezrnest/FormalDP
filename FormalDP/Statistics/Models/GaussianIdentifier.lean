import FormalDP.Statistics.Models.GaussianLinearLocation
import FormalDP.Probability.GaussianCDF

/-!
# Bounded coordinate identification of Gaussian centers

The Gaussian application following `thm:compact-regular-main`
uses the original coordinate indicators
`b_j(x) = 1{x_j ≤ 0}`. Their actual expectations are
`Φ(-θ_j / sqrt(Σ_jj))`, where `Σ = B Bᵀ` is any fixed positive definite
covariance. The moment map is C∞, injective, has an injective derivative,
and has a Lipschitz inverse on every compact set. All conditions are proved
from the original Gaussian law, including dimension zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff

namespace FormalDP
open scoped RealInnerProductSpace
variable {p : ℕ}

def gaussianCoordinateIdentifier (x : E p) : E p :=
  ∑ j : Fin p, {y : E p | y j ≤ 0}.indicator
    (fun _ => EuclideanSpace.basisFun (Fin p) ℝ j) x

theorem gaussianCoordinateIdentifier_measurable : Measurable (gaussianCoordinateIdentifier (p := p)) := by
  classical
  unfold gaussianCoordinateIdentifier
  apply Finset.measurable_sum
  intro j hj
  exact measurable_const.indicator (measurableSet_le (by fun_prop) measurable_const)

theorem gaussianCoordinateIdentifier_apply (x : E p) (j : Fin p) :
    gaussianCoordinateIdentifier x j = if x j ≤ 0 then 1 else 0 := by
  classical
  rw [← EuclideanSpace.basisFun_inner, gaussianCoordinateIdentifier, inner_sum,
    Finset.sum_eq_single j]
  · by_cases hx : x j ≤ 0 <;>
      simp [hx, EuclideanSpace.basisFun_apply]
  · intro i hi hij
    by_cases hx : x i ≤ 0 <;>
      simp [hx, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left, Ne.symm hij]
  · simp

theorem gaussianCoordinateIdentifier_norm_le (x : E p) :
    ‖gaussianCoordinateIdentifier x‖ ≤ (p : ℝ) := by
  classical
  apply (norm_sum_le _ _).trans
  calc
    ∑ j : Fin p, ‖{y : E p | y j ≤ 0}.indicator
        (fun _ => EuclideanSpace.basisFun (Fin p) ℝ j) x‖ ≤ ∑ j : Fin p, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
      split_ifs <;> simp
    _ = p := by simp

def gaussianCoordinateVariance (B : E p ≃L[ℝ] E p) (j : Fin p) : ℝ≥0 :=
  (‖B.toContinuousLinearMap.adjoint (EuclideanSpace.basisFun (Fin p) ℝ j)‖^2).toNNReal

theorem gaussianCoordinateVariance_pos (B : E p ≃L[ℝ] E p) (j : Fin p) :
    0 < gaussianCoordinateVariance B j := by
  apply Real.toNNReal_pos.mpr
  have hh := (gaussianLinearLocationCovariance_posDef B).2
    (EuclideanSpace.basisFun (Fin p) ℝ j) ((EuclideanSpace.basisFun (Fin p) ℝ).toBasis.ne_zero j)
  rwa [gaussianLinearLocationCovariance_quadratic] at hh

def gaussianCoordinateMoment (B : E p ≃L[ℝ] E p) (θ : E p) : E p :=
  ∑ j : Fin p, cdf (gaussianReal 0 (gaussianCoordinateVariance B j)) (-θ j) •
    EuclideanSpace.basisFun (Fin p) ℝ j

theorem gaussianCoordinateMoment_apply (B : E p ≃L[ℝ] E p) (θ : E p) (j : Fin p) :
    gaussianCoordinateMoment B θ j = cdf (gaussianReal 0 (gaussianCoordinateVariance B j)) (-θ j) := by
  classical
  simp [gaussianCoordinateMoment, EuclideanSpace.basisFun_apply, Pi.single_apply]

theorem gaussianCoordinateIdentifier_integral (B : E p ≃L[ℝ] E p) (θ : E p) :
    (∫ x, gaussianCoordinateIdentifier x ∂gaussianLinearLocationLaw B θ) =
      gaussianCoordinateMoment B θ := by
  classical
  unfold gaussianCoordinateIdentifier gaussianCoordinateMoment
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_indicator_const _ (measurableSet_le (by fun_prop) measurable_const)]
    congr 1
    have hl := gaussianLinearLocation_projection_law B θ (EuclideanSpace.basisFun (Fin p) ℝ j)
    simp only [EuclideanSpace.basisFun_inner] at hl
    have hm : (gaussianLinearLocationLaw B θ).real {y : E p | y j ≤ 0} =
        (gaussianReal (θ j) (gaussianCoordinateVariance B j)).real (Iic 0) := by
      unfold gaussianCoordinateVariance
      rw [← hl, map_measureReal_apply (by fun_prop) measurableSet_Iic]
      rfl
    rw [hm, ← cdf_eq_real, gaussianReal_cdf_translate]
    simp
  · intro j hj
    exact (integrable_const _).indicator (measurableSet_le (by fun_prop) measurable_const)

theorem gaussianCoordinateMoment_contDiff (B : E p ≃L[ℝ] E p) :
    ContDiff ℝ ∞ (gaussianCoordinateMoment B) := by
  classical
  unfold gaussianCoordinateMoment
  apply ContDiff.sum
  intro j hj
  have hc : ContDiff ℝ ∞ (fun θ : E p => cdf (gaussianReal 0 (gaussianCoordinateVariance B j)) (-θ j)) :=
    (gaussianReal_cdf_contDiff 0 (ne_of_gt (gaussianCoordinateVariance_pos B j))).comp (by fun_prop)
  exact hc.smul contDiff_const

/-- The original coordinate indicators identify the center with a Lipschitz inverse
on every compact parameter set. No inverse certificate is supplied by the caller. -/
theorem gaussianCoordinateMoment_inverse_lipschitz (B : E p ≃L[ℝ] E p)
    {K : Set (E p)} (hK : IsCompact K) :
    ∃ L : ℝ≥0, ∀ θ ∈ K, ∀ t ∈ K,
      dist θ t ≤ L * dist (gaussianCoordinateMoment B θ) (gaussianCoordinateMoment B t) := by
  classical
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let r := max R 0
  have hr : 0 ≤ r := le_max_right _ _
  have hcoord (θ : E p) (hθ : θ ∈ K) (j : Fin p) : -θ j ∈ Icc (-r) r := by
    have hh : |θ j| ≤ r := (PiLp.norm_apply_le θ j).trans ((hR θ hθ).trans (le_max_left _ _))
    exact ⟨by linarith [(abs_le.mp hh).2], by linarith [(abs_le.mp hh).1]⟩
  choose L hL using fun j : Fin p => gaussianReal_cdf_inverse_lipschitz_Icc 0
    (ne_of_gt (gaussianCoordinateVariance_pos B j)) (show -r ≤ r by linarith)
  refine ⟨∑ j, L j, ?_⟩
  intro θ hθ t ht
  have hcomp (j : Fin p) : |θ j-t j| ≤ (L j : ℝ) *
      dist (gaussianCoordinateMoment B θ) (gaussianCoordinateMoment B t) := by
    have hh := hL j (-θ j) (hcoord θ hθ j) (-t j) (hcoord t ht j)
    rw [dist_neg_neg] at hh
    have hd : dist (cdf (gaussianReal 0 (gaussianCoordinateVariance B j)) (-θ j))
        (cdf (gaussianReal 0 (gaussianCoordinateVariance B j)) (-t j)) ≤
        dist (gaussianCoordinateMoment B θ) (gaussianCoordinateMoment B t) := by
      rw [← gaussianCoordinateMoment_apply B θ j, ← gaussianCoordinateMoment_apply B t j,
        dist_eq_norm, dist_eq_norm]
      exact PiLp.norm_apply_le (gaussianCoordinateMoment B θ-gaussianCoordinateMoment B t) j
    exact hh.trans (mul_le_mul_of_nonneg_left hd (L j).coe_nonneg)
  have he : (∑ j : Fin p, (θ j-t j) • EuclideanSpace.basisFun (Fin p) ℝ j) = θ-t := by
    exact (EuclideanSpace.basisFun (Fin p) ℝ).sum_repr (θ-t)
  calc
    dist θ t = ‖∑ j : Fin p, (θ j-t j) • EuclideanSpace.basisFun (Fin p) ℝ j‖ := by
      rw [he, dist_eq_norm]
    _ ≤ ∑ j : Fin p, ‖(θ j-t j) • EuclideanSpace.basisFun (Fin p) ℝ j‖ := norm_sum_le _ _
    _ = ∑ j : Fin p, |θ j-t j| := by simp [norm_smul]
    _ ≤ ∑ j : Fin p, (L j : ℝ) * dist (gaussianCoordinateMoment B θ) (gaussianCoordinateMoment B t) :=
      Finset.sum_le_sum fun j _ => hcomp j
    _ = _ := by rw [← Finset.sum_mul]; simp

/-- Each marginal variance is the corresponding diagonal of the full covariance. -/
theorem gaussianCoordinateVariance_eq_covariance (B : E p ≃L[ℝ] E p) (j : Fin p) :
    (gaussianCoordinateVariance B j : ℝ) =
      (gaussianLinearLocationCovariance B (EuclideanSpace.basisFun (Fin p) ℝ j)) j := by
  rw [← EuclideanSpace.basisFun_inner, gaussianLinearLocationCovariance_quadratic]
  simp [gaussianCoordinateVariance]

/-- The manuscript's exact standard-normal coordinate moment formula. -/
theorem gaussianCoordinateMoment_standard_normal (B : E p ≃L[ℝ] E p) (θ : E p) (j : Fin p) :
    gaussianCoordinateMoment B θ j = cdf (gaussianReal 0 1)
      (-θ j / Real.sqrt (gaussianCoordinateVariance B j)) := by
  have hs : 0 < Real.sqrt (gaussianCoordinateVariance B j : ℝ) := by
    exact Real.sqrt_pos.mpr (gaussianCoordinateVariance_pos B j)
  have hsq : ((Real.sqrt (gaussianCoordinateVariance B j : ℝ))^2).toNNReal =
      gaussianCoordinateVariance B j := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg _), Real.toNNReal_coe]
  have hh := gaussianReal_cdf_standardize (θ j) hs 0
  rw [hsq, gaussianReal_cdf_translate] at hh
  simpa only [gaussianCoordinateMoment_apply, zero_sub] using hh

/-- The bounded statistic is integrable under every finite observation law. -/
theorem gaussianCoordinateIdentifier_integrable (μ : Measure (E p)) [IsFiniteMeasure μ] :
    Integrable gaussianCoordinateIdentifier μ :=
  Integrable.of_bound gaussianCoordinateIdentifier_measurable.aestronglyMeasurable p
    (Filter.Eventually.of_forall gaussianCoordinateIdentifier_norm_le)

theorem gaussianCoordinateMoment_injective (B : E p ≃L[ℝ] E p) :
    Function.Injective (gaussianCoordinateMoment B) := by
  intro θ t he
  obtain ⟨L, hL⟩ := gaussianCoordinateMoment_inverse_lipschitz B ((isCompact_singleton : IsCompact ({t} : Set (E p))).insert θ)
  have hh := hL θ (by simp) t (by simp)
  rw [he, dist_self, mul_zero] at hh
  exact dist_le_zero.mp hh

/-- On a compact parameter set the smooth moment map is a topological embedding. -/
theorem gaussianCoordinateMoment_compact_embedding (B : E p ≃L[ℝ] E p)
    {K : Set (E p)} (hK : IsCompact K) :
    Topology.IsEmbedding (fun θ : K => gaussianCoordinateMoment B θ.val) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ((gaussianCoordinateMoment_contDiff B).continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun θ t he => Subtype.ext (gaussianCoordinateMoment_injective B he)) |>.isEmbedding

/-- The moment map has the everywhere nonzero diagonal Jacobian from the Gaussian CDF. -/
theorem gaussianCoordinateMoment_fderiv_apply (B : E p ≃L[ℝ] E p) (θ h : E p) (j : Fin p) :
    (fderiv ℝ (gaussianCoordinateMoment B) θ h) j =
      -gaussianPDFReal 0 (gaussianCoordinateVariance B j) (-θ j) * h j := by
  let e := EuclideanSpace.basisFun (Fin p) ℝ j
  have hM := ((gaussianCoordinateMoment_contDiff B).differentiable (by simp) θ).hasFDerivAt
  have hm := (innerSL ℝ e).hasFDerivAt.comp θ hM
  have he : ((innerSL ℝ e) ∘ gaussianCoordinateMoment B) =
      (cdf (gaussianReal 0 (gaussianCoordinateVariance B j)) ∘ fun t : E p => -t j) := by
    funext t
    simp only [Function.comp_apply, e, innerSL_apply_apply, EuclideanSpace.basisFun_inner,
      gaussianCoordinateMoment_apply]
  rw [he] at hm
  have hd : HasFDerivAt (fun t : E p => -t j) (-(innerSL ℝ e)) θ := by
    convert! ((innerSL ℝ e).hasFDerivAt (x := θ)).neg using 1
    funext t
    simp only [Pi.neg_apply, innerSL_apply_apply, e, EuclideanSpace.basisFun_inner]
  have hc := (gaussianReal_cdf_hasDerivAt 0
    (ne_of_gt (gaussianCoordinateVariance_pos B j)) (-θ j)).comp_hasFDerivAt θ hd
  have hh := congrArg (fun D : E p →L[ℝ] ℝ => D h) (hm.unique hc)
  simpa only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply, innerSL_apply_apply,
    e, EuclideanSpace.basisFun_inner, smul_eq_mul, mul_neg, neg_mul] using hh

/-- In particular the smooth identifier is an immersion, with no rank assumption supplied. -/
theorem gaussianCoordinateMoment_fderiv_injective (B : E p ≃L[ℝ] E p) (θ : E p) :
    Function.Injective (fderiv ℝ (gaussianCoordinateMoment B) θ) := by
  intro h k he
  ext j
  have hh := congrArg (fun v : E p => v j) he
  rw [gaussianCoordinateMoment_fderiv_apply, gaussianCoordinateMoment_fderiv_apply] at hh
  exact mul_left_cancel₀ (neg_ne_zero.mpr (ne_of_gt
    (gaussianPDFReal_pos 0 _ (-θ j) (ne_of_gt (gaussianCoordinateVariance_pos B j))))) hh
/-- Smoothness of the actual expectation under the original Gaussian observation law. -/
theorem gaussianCoordinateIdentifier_mean_contDiff (B : E p ≃L[ℝ] E p) :
    ContDiff ℝ ∞ (fun θ => ∫ x, gaussianCoordinateIdentifier x ∂gaussianLinearLocationLaw B θ) := by
  simpa only [gaussianCoordinateIdentifier_integral] using gaussianCoordinateMoment_contDiff B

/-- The compact inverse bound expressed directly in terms of actual observation expectations. -/
theorem gaussianCoordinateIdentifier_compact_identifies (B : E p ≃L[ℝ] E p)
    {K : Set (E p)} (hK : IsCompact K) :
    ∃ L : ℝ≥0, ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, gaussianCoordinateIdentifier x ∂gaussianLinearLocationLaw B θ)
        (∫ x, gaussianCoordinateIdentifier x ∂gaussianLinearLocationLaw B t) := by
  simpa only [gaussianCoordinateIdentifier_integral] using gaussianCoordinateMoment_inverse_lipschitz B hK
end FormalDP
