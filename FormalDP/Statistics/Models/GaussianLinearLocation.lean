import FormalDP.Probability.GaussianProjections
import FormalDP.Statistics.Models.GaussianLocation
import FormalDP.LinearAlgebra.Factorization

/-!
# Gaussian location with arbitrary positive definite covariance

This supplies the actual model behind the Gaussian contrasts in
`eq:gaussian-linear-functional-constant`.
A fixed invertible factor transports both the observations and parameters;
the resulting density model retains the exact affine Gaussian law, DQM,
L1-C1 regularity, score, covariance, and inverse Fisher information.
Every positive definite covariance has such a factor, including dimension zero.
The exact centered sign query and its full-direction score calibration are
also proved here; its minimum DP sensitivity and efficiency belong to the
application layer.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Topology
namespace FormalDP
variable {p : ℕ}

/-- Actual Gaussian location law with invertible noise factor `B`. -/
def gaussianLinearLocationLaw (B : E p ≃L[ℝ] E p) (θ : E p) : Measure (E p) :=
  (stdGaussian (E p)).map (fun z => θ + B z)

instance gaussianLinearLocationLaw_isProbability (B : E p ≃L[ℝ] E p) (θ : E p) :
    IsProbabilityMeasure (gaussianLinearLocationLaw B θ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Translation of the observations translates the actual Gaussian center. -/
theorem gaussianLinearLocationLaw_map_add (B : E p ≃L[ℝ] E p) (θ c : E p) :
    (gaussianLinearLocationLaw B θ).map (fun x => x+c) = gaussianLinearLocationLaw B (θ+c) := by
  unfold gaussianLinearLocationLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  abel

/-- The fixed reference measure is the pushforward of Lebesgue measure. -/
def gaussianLinearLocationReference (B : E p ≃L[ℝ] E p) : Measure (E p) :=
  (gaussianLocationReference p).map B

instance gaussianLinearLocationReference_sigmaFinite (B : E p ≃L[ℝ] E p) :
    SigmaFinite (gaussianLinearLocationReference B) :=
  B.toHomeomorph.toMeasurableEquiv.sigmaFinite_map

theorem gaussianLinearLocationReference_preserving (B : E p ≃L[ℝ] E p) :
    MeasurePreserving B.symm (gaussianLinearLocationReference B) (gaussianLocationReference p) := by
  exact MeasurePreserving.symm B.toHomeomorph.toMeasurableEquiv ⟨B.continuous.measurable, rfl⟩

/-- Full DQM uses the same fixed whitening for parameters and observations. -/
def gaussianLinearLocationDQM (B : E p ≃L[ℝ] E p) :
    DQMDensityModel (gaussianLinearLocationReference B) (Set.univ : Set (E p)) :=
  ((gaussianLocationDQM p 1 (by norm_num)).submodel B.symm (fun _ _ => Set.mem_univ _)
    (fun _ => B.symm.toContinuousLinearMap) (fun θ => B.symm.toContinuousLinearMap.hasFDerivAt)
    isOpen_univ).reindex B.symm.toHomeomorph.toMeasurableEquiv
      (gaussianLinearLocationReference_preserving B)

/-- The formal model is exactly the affine Gaussian observation law. -/
theorem gaussianLinearLocationDQM_law (B : E p ≃L[ℝ] E p) (θ : Set.univ (α := E p)) :
    (gaussianLinearLocationReference B).withDensity
      (fun x => ((gaussianLinearLocationDQM B).density θ.val x : ℝ≥0∞)) =
      gaussianLinearLocationLaw B θ.val := by
  apply B.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_injective
  unfold gaussianLinearLocationDQM
  erw [DQMDensityModel.reindex_law]
  change (gaussianLocationReference p).withDensity
    (fun x => (gaussianLocationDensity (B.symm θ.val) 1 x : ℝ≥0∞)) = _
  rw [gaussianLocationDensity_law _ (by norm_num)]
  unfold gaussianLinearLocationLaw gaussianLocationLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [map_add]

/-- The score is `B⁻ᵀ B⁻¹ (x-θ)`, on the full sample space. -/
theorem gaussianLinearLocationDQM_score (B : E p ≃L[ℝ] E p)
    (θ : Set.univ (α := E p)) (x : E p) :
    ((gaussianLinearLocationDQM B).score θ).toFun x =
      B.symm.toContinuousLinearMap.adjoint (B.symm (x - θ.val)) := by
  simp [gaussianLinearLocationDQM, DQMDensityModel.reindex, DQMDensityModel.submodel,
    gaussianLocationDQM, gaussianLocationDensityScore, gaussianLocationScore, map_sub]

/-- Whitening recovers the actual standard Gaussian law. -/
theorem gaussianLinearLocation_standardized_law (B : E p ≃L[ℝ] E p) (θ : E p) :
    HasLaw (fun x => B.symm (x - θ)) (stdGaussian (E p)) (gaussianLinearLocationLaw B θ) := by
  refine ⟨by fun_prop, ?_⟩
  unfold gaussianLinearLocationLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert (Measure.map_id (μ := stdGaussian (E p))) using 1
  congr 1
  funext z
  simp

/-- Fisher information is the inverse covariance quadratic form. -/
theorem gaussianLinearLocationDQM_fisher (B : E p ≃L[ℝ] E p)
    (θ : Set.univ (α := E p)) :
    fisherInformation ((gaussianLinearLocationDQM B).score θ) =
      B.symm.toContinuousLinearMap.adjoint.comp B.symm.toContinuousLinearMap := by
  unfold gaussianLinearLocationDQM
  erw [DQMDensityModel.reindex_fisher, DQMDensityModel.submodel_fisher,
    gaussianLocationDQM_fisher]
  simp

theorem gaussianLinearLocationDQM_fisher_posDef (B : E p ≃L[ℝ] E p)
    (θ : Set.univ (α := E p)) :
    PositiveDefinite (fisherInformation ((gaussianLinearLocationDQM B).score θ)) := by
  rw [gaussianLinearLocationDQM_fisher]
  refine ⟨by simp [ContinuousLinearMap.adjoint_comp], ?_⟩
  intro h hh
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun he => hh (B.symm.injective (by simpa using he))))

/-- The actual square-root density remains C1 after whitening. -/
theorem gaussianLinearLocationDQM_sqrtDensity_contDiff (B : E p ≃L[ℝ] E p) :
    ContDiff ℝ 1 (gaussianLinearLocationDQM B).sqrtDensityMap := by
  change ContDiff ℝ 1 (fun θ => DQMDensityModel.reindexL2
    B.symm.toHomeomorph.toMeasurableEquiv (gaussianLinearLocationReference_preserving B)
      (gaussianLocationSqrtMap 1 (by norm_num) (B.symm θ)))
  exact (DQMDensityModel.reindexL2 _ _).contDiff.comp
    ((gaussianLocationSqrtMap_contDiff (by norm_num : (0 : ℝ) < 1)).comp B.symm.contDiff)

set_option maxHeartbeats 800000 in
/-- The density map has the same L1-C1 regularity required by model applications. -/
theorem gaussianLinearLocationDQM_densityL1_contDiff (B : E p ≃L[ℝ] E p) :
    ContDiff ℝ 1 (gaussianLinearLocationDQM B).densityL1Map := by
  change ContDiff ℝ 1 (fun θ => l2MultiplyL1
    ((gaussianLinearLocationDQM B).sqrtDensityMap θ)
    ((gaussianLinearLocationDQM B).sqrtDensityMap θ))
  exact l2MultiplyL1.isBoundedBilinearMap.contDiff.comp
    ((gaussianLinearLocationDQM_sqrtDensity_contDiff B).prodMk
      (gaussianLinearLocationDQM_sqrtDensity_contDiff B))

theorem gaussianLinearLocationLaw_mean (B : E p ≃L[ℝ] E p) (θ : E p) :
    (∫ x, x ∂gaussianLinearLocationLaw B θ) = θ := by
  unfold gaussianLinearLocationLaw
  rw [integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable (fun x : E p => x) _)]
  have hi : Integrable (fun x : E p => B x) (stdGaussian (E p)) :=
    (IsGaussian.memLp_two_id.continuousLinearMap_comp B.toContinuousLinearMap).integrable (by norm_num)
  have hb : (∫ x : E p, B x ∂stdGaussian (E p)) = B (∫ x : E p, x ∂stdGaussian (E p)) :=
    B.toContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id
  rw [integral_add (integrable_const θ) hi, integral_const, hb, integral_id_stdGaussian]
  simp

theorem gaussianLinearLocationLaw_injective (B : E p ≃L[ℝ] E p) :
    Function.Injective (gaussianLinearLocationLaw B) := by
  intro θ η he
  have hh := congrArg (fun μ : Measure (E p) => ∫ x, x ∂μ) he
  simpa only [gaussianLinearLocationLaw_mean] using hh

/-- The actual covariance is `B Bᵀ`. -/
def gaussianLinearLocationCovariance (B : E p ≃L[ℝ] E p) : E p →L[ℝ] E p :=
  B.toContinuousLinearMap.comp B.toContinuousLinearMap.adjoint

theorem gaussianLinearLocationCovariance_quadratic (B : E p ≃L[ℝ] E p) (a : E p) :
    ⟪a, gaussianLinearLocationCovariance B a⟫ = ‖B.toContinuousLinearMap.adjoint a‖ ^ 2 := by
  change ⟪a, B.toContinuousLinearMap (B.toContinuousLinearMap.adjoint a)⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Linear projections have their actual Gaussian law and full covariance. -/
theorem gaussianLinearLocation_projection_law (B : E p ≃L[ℝ] E p) (θ a : E p) :
    (gaussianLinearLocationLaw B θ).map (fun x => ⟪a, x⟫) =
      gaussianReal ⟪a, θ⟫ (‖B.toContinuousLinearMap.adjoint a‖ ^ 2).toNNReal := by
  have he (z : E p) : ⟪a, B z⟫ = ⟪B.toContinuousLinearMap.adjoint a, z⟫ := by
    exact (B.toContinuousLinearMap.adjoint_inner_left z a).symm
  have hproj : (stdGaussian (E p)).map (fun z => ⟪B.toContinuousLinearMap.adjoint a, z⟫) =
      gaussianReal 0 (‖B.toContinuousLinearMap.adjoint a‖ ^ 2).toNNReal := by
    change (stdGaussian (E p)).map (innerSL ℝ (B.toContinuousLinearMap.adjoint a)) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp
  unfold gaussianLinearLocationLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have heq : (fun z : E p => ⟪a, θ + B z⟫) =
      (fun t : ℝ => ⟪a, θ⟫ + t) ∘ (fun z => ⟪B.toContinuousLinearMap.adjoint a, z⟫) := by
    funext z
    simp [he, inner_add_right]
  change (stdGaussian (E p)).map (fun z : E p => ⟪a, θ + B z⟫) = _
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), hproj, gaussianReal_map_const_add]
  simp

theorem gaussianLinearLocation_variance (B : E p ≃L[ℝ] E p) (θ a : E p) :
    variance (fun x => ⟪a, x⟫) (gaussianLinearLocationLaw B θ) =
      ⟪a, gaussianLinearLocationCovariance B a⟫ := by
  rw [gaussianLinearLocationCovariance_quadratic]
  have h := gaussianLinearLocation_projection_law B θ a
  have hv := congrArg (fun μ : Measure ℝ => variance id μ) h
  rw [variance_map (by fun_prop) (by fun_prop)] at hv
  simpa using hv

/-- Every positive definite covariance admits one of these actual models. -/
theorem exists_gaussianLinearLocation_covarianceFactor {C : E p →L[ℝ] E p}
    (hC : PositiveDefinite C) :
    ∃ B : E p ≃L[ℝ] E p, gaussianLinearLocationCovariance B = C := by
  obtain ⟨A, hA⟩ := positiveDefinite_exists_linearEquiv_norm_sq hC
  have hleft : A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (E p) := by ext x; simp
  have hright : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (E p) := by ext x; simp
  let B : E p ≃L[ℝ] E p := ContinuousLinearEquiv.equivOfInverse'
    A.toContinuousLinearMap.adjoint A.symm.toContinuousLinearMap.adjoint
    (by rw [← ContinuousLinearMap.adjoint_comp, hright]; simp)
    (by rw [← ContinuousLinearMap.adjoint_comp, hleft]; simp)
  refine ⟨B, ?_⟩
  refine selfAdjoint_eq_of_quadratic_eq (by
    simp only [gaussianLinearLocationCovariance, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]) hC.1 ?_
  intro x
  rw [gaussianLinearLocationCovariance_quadratic]
  change ‖A.toContinuousLinearMap.adjoint.adjoint x‖ ^ 2 = _
  rw [ContinuousLinearMap.adjoint_adjoint]
  exact hA x

/-- Every invertible factor gives strictly positive covariance, including the
vacuous zero-dimensional case. -/
theorem gaussianLinearLocationCovariance_posDef (B : E p ≃L[ℝ] E p) :
    PositiveDefinite (gaussianLinearLocationCovariance B) := by
  refine ⟨by simp [gaussianLinearLocationCovariance, ContinuousLinearMap.adjoint_comp], ?_⟩
  intro a ha
  rw [gaussianLinearLocationCovariance_quadratic]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  have hh := B.toContinuousLinearMap.adjoint_inner_left (B.symm a) a
  have hnorm : ‖a‖ ^ 2 = 0 := by
    simpa [hz, real_inner_self_eq_norm_sq] using hh.symm
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- The actual Fisher operator is the two-sided inverse of the covariance. -/
theorem gaussianLinearLocationDQM_fisher_inverse (B : E p ≃L[ℝ] E p)
    (θ : Set.univ (α := E p)) :
    (fisherInformation ((gaussianLinearLocationDQM B).score θ)).comp
        (gaussianLinearLocationCovariance B) = ContinuousLinearMap.id ℝ (E p) ∧
      (gaussianLinearLocationCovariance B).comp
        (fisherInformation ((gaussianLinearLocationDQM B).score θ)) =
          ContinuousLinearMap.id ℝ (E p) := by
  have hleft : B.toContinuousLinearMap.comp B.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (E p) := by ext x; simp
  have hright : B.symm.toContinuousLinearMap.comp B.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (E p) := by ext x; simp
  have hl : B.symm.toContinuousLinearMap.adjoint.comp B.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ (E p) := by
    rw [← ContinuousLinearMap.adjoint_comp, hleft]
    simp
  have hr : B.toContinuousLinearMap.adjoint.comp B.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ (E p) := by
    rw [← ContinuousLinearMap.adjoint_comp, hright]
    simp
  rw [gaussianLinearLocationDQM_fisher]
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change B.symm.toContinuousLinearMap.adjoint
      (B.symm (B (B.toContinuousLinearMap.adjoint x))) = x
    rw [B.symm_apply_apply]
    exact congrArg (fun L : E p →L[ℝ] E p => L x) hl
  · apply ContinuousLinearMap.ext
    intro x
    change B (B.toContinuousLinearMap.adjoint
      (B.symm.toContinuousLinearMap.adjoint (B.symm x))) = x
    have hx := congrArg (fun L : E p →L[ℝ] E p => L (B.symm x)) hr
    change B.toContinuousLinearMap.adjoint
      (B.symm.toContinuousLinearMap.adjoint (B.symm x)) = B.symm x at hx
    rw [hx, B.apply_symm_apply]

/-- Information is constant, hence continuous, in the actual location parameter. -/
theorem gaussianLinearLocationDQM_fisher_continuous (B : E p ≃L[ℝ] E p) :
    Continuous (fun θ : Set.univ (α := E p) =>
      fisherInformation ((gaussianLinearLocationDQM B).score θ)) := by
  simp_rw [gaussianLinearLocationDQM_fisher]
  exact continuous_const

/-- The scale of the calibrated sign statistic in target units. -/
def gaussianLinearContrastScale (B : E p ≃L[ℝ] E p) (a : E p) : ℝ :=
  ‖B.toContinuousLinearMap.adjoint a‖ / (∫ x : ℝ, |x| ∂gaussianReal 0 1)

/-- The source's full-space sign query, with sign(0)=0. -/
def gaussianLinearContrastStatistic (B : E p ≃L[ℝ] E p) (θ a : E p) (x : E p) : ℝ :=
  gaussianLinearContrastScale B a * Real.sign ⟪a, x - θ⟫

theorem gaussianLinearContrastScale_nonneg (B : E p ≃L[ℝ] E p) (a : E p) :
    0 ≤ gaussianLinearContrastScale B a :=
  div_nonneg (norm_nonneg _) standardNormal_abs_mean_pos.le

/-- The exact coefficient in the manuscript, for arbitrary covariance. -/
theorem gaussianLinearContrastScale_eq_sqrt (B : E p ≃L[ℝ] E p) (a : E p) :
    gaussianLinearContrastScale B a =
      Real.sqrt (Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫ / 2) := by
  have hpos := standardNormal_abs_mean_pos
  have hs := standardNormal_abs_mean_sq
  have hn := gaussianLinearContrastScale_nonneg B a
  rw [gaussianLinearLocationCovariance_quadratic]
  have hr : 0 ≤ Real.pi * ‖B.toContinuousLinearMap.adjoint a‖ ^ 2 / 2 := by positivity
  apply (sq_eq_sq₀ hn (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hr]
  unfold gaussianLinearContrastScale
  rw [div_pow, hs]
  field_simp

theorem gaussianLinearContrastStatistic_measurable (B : E p ≃L[ℝ] E p) (θ a : E p) :
    Measurable (gaussianLinearContrastStatistic B θ a) :=
  measurable_const.mul (measurable_realSign.comp (by fun_prop))

theorem gaussianLinearContrastStatistic_abs_le (B : E p ≃L[ℝ] E p) (θ a x : E p) :
    |gaussianLinearContrastStatistic B θ a x| ≤ gaussianLinearContrastScale B a := by
  unfold gaussianLinearContrastStatistic
  rw [abs_mul, abs_of_nonneg (gaussianLinearContrastScale_nonneg B a)]
  exact mul_le_of_le_one_right (gaussianLinearContrastScale_nonneg B a) (realSign_abs_le_one _)

/-- The source sign statistic is centered under the actual observation law. -/
theorem gaussianLinearContrastStatistic_mean (B : E p ≃L[ℝ] E p) (θ a : E p) :
    (∫ x, gaussianLinearContrastStatistic B θ a x ∂gaussianLinearLocationLaw B θ) = 0 := by
  unfold gaussianLinearLocationLaw
  rw [integral_map (by fun_prop) (gaussianLinearContrastStatistic_measurable B θ a).aestronglyMeasurable]
  have he (z : E p) : gaussianLinearContrastStatistic B θ a (θ + B z) =
      gaussianLinearContrastScale B a * Real.sign ⟪B.toContinuousLinearMap.adjoint a, z⟫ := by
    unfold gaussianLinearContrastStatistic
    rw [add_sub_cancel_left]
    congr 2
    exact (B.toContinuousLinearMap.adjoint_inner_left z a).symm
  simp_rw [he]
  rw [integral_const_mul, standardGaussian_sign_mean, mul_zero]

/-- Calibration holds for every parameter direction, in the original model. -/
theorem gaussianLinearContrastStatistic_score_pairing (B : E p ≃L[ℝ] E p)
    (θ : Set.univ (α := E p)) (a h : E p) :
    (∫ x, ⟪((gaussianLinearLocationDQM B).score θ).toFun x, h⟫ *
      gaussianLinearContrastStatistic B θ.val a x ∂gaussianLinearLocationLaw B θ.val) = ⟪a, h⟫ := by
  by_cases ha : a = 0
  · simp [ha, gaussianLinearContrastStatistic, gaussianLinearContrastScale]
  have hn : ‖B.toContinuousLinearMap.adjoint a‖ ≠ 0 := by
    have hp := (gaussianLinearLocationCovariance_posDef B).2 a ha
    rw [gaussianLinearLocationCovariance_quadratic] at hp
    intro hz
    simp [hz] at hp
  have hm : Measurable (fun x => ⟪((gaussianLinearLocationDQM B).score θ).toFun x, h⟫ *
      gaussianLinearContrastStatistic B θ.val a x) := by
    simp_rw [gaussianLinearLocationDQM_score]
    exact (by fun_prop : Measurable (fun x : E p =>
      ⟪B.symm.toContinuousLinearMap.adjoint (B.symm (x - θ.val)), h⟫)).mul
      (gaussianLinearContrastStatistic_measurable B θ.val a)
  unfold gaussianLinearLocationLaw
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  have he (z : E p) : ⟪((gaussianLinearLocationDQM B).score θ).toFun (θ.val + B z), h⟫ *
      gaussianLinearContrastStatistic B θ.val a (θ.val + B z) =
      gaussianLinearContrastScale B a *
        (⟪B.symm h, z⟫ * Real.sign ⟪B.toContinuousLinearMap.adjoint a, z⟫) := by
    rw [gaussianLinearLocationDQM_score]
    unfold gaussianLinearContrastStatistic
    rw [add_sub_cancel_left, B.symm_apply_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hc : ⟪a, B z⟫ = ⟪B.toContinuousLinearMap.adjoint a, z⟫ :=
      (B.toContinuousLinearMap.adjoint_inner_left z a).symm
    rw [hc]
    change ⟪z, B.symm h⟫ * (gaussianLinearContrastScale B a *
      Real.sign ⟪B.toContinuousLinearMap.adjoint a, z⟫) = _
    rw [real_inner_comm z (B.symm h)]
    ring
  simp_rw [he]
  rw [integral_const_mul, standardGaussian_sign_pairing_normalized]
  have hc : ⟪B.toContinuousLinearMap.adjoint a, B.symm h⟫ = ⟪a, h⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
  rw [hc]
  unfold gaussianLinearContrastScale
  field_simp [standardNormal_abs_mean_pos.ne']

/-- The half-L1 score norm is obtained from this exact absolute moment. -/
theorem gaussianLinearLocationDQM_score_abs_mean (B : E p ≃L[ℝ] E p)
    (θ : Set.univ (α := E p)) (h : E p) :
    (∫ x, |⟪((gaussianLinearLocationDQM B).score θ).toFun x, h⟫|
      ∂gaussianLinearLocationLaw B θ.val) =
        ‖B.symm h‖ * (∫ t : ℝ, |t| ∂gaussianReal 0 1) := by
  simp_rw [gaussianLinearLocationDQM_score]
  unfold gaussianLinearLocationLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he (z : E p) : |⟪B.symm.toContinuousLinearMap.adjoint
      (B.symm (θ.val + B z - θ.val)), h⟫| = |⟪B.symm h, z⟫| := by
    rw [add_sub_cancel_left, B.symm_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    congr 1
    exact real_inner_comm _ _
  simp_rw [he]
  exact standardGaussian_inner_abs_mean (B.symm h)

/-- The actual query attains both global range endpoints. -/
theorem gaussianLinearContrastStatistic_oscillation (B : E p ≃L[ℝ] E p) (θ a : E p) :
    scalarOscillation (gaussianLinearContrastStatistic B θ a) =
      2 * gaussianLinearContrastScale B a := by
  by_cases ha : a = 0
  · subst a
    have he : gaussianLinearContrastStatistic B θ 0 = fun _ => 0 := by
      funext x
      simp [gaussianLinearContrastStatistic, gaussianLinearContrastScale]
    rw [he]
    simp [gaussianLinearContrastScale, scalarOscillation]
  let k := gaussianLinearContrastScale B a
  have hk : 0 ≤ k := gaussianLinearContrastScale_nonneg B a
  let f := gaussianLinearContrastStatistic B θ a
  have hf (x : E p) : |f x| ≤ k := gaussianLinearContrastStatistic_abs_le B θ a x
  have hup : BddAbove (Set.range f) := ⟨k, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hf x)).2⟩
  have hlo : BddBelow (Set.range f) := ⟨-k, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hf x)).1⟩
  have hplus : f (θ + a) = k := by
    dsimp [f, gaussianLinearContrastStatistic]
    rw [add_sub_cancel_left, Real.sign_of_pos (real_inner_self_pos.mpr ha), mul_one]
  have hminus : f (θ - a) = -k := by
    have he : θ - a - θ = -a := by abel
    dsimp [f, gaussianLinearContrastStatistic]
    rw [he, inner_neg_right, Real.sign_of_neg (neg_neg_of_pos (real_inner_self_pos.mpr ha))]
    ring
  apply le_antisymm
  · apply scalarOscillation_le_of_diameterLE
    intro x y
    exact (abs_sub (f x) (f y)).trans (by linarith [hf x, hf y])
  · have hh := diameterLE_scalarOscillation f hup hlo (θ + a) (θ - a)
    change |f (θ + a) - f (θ - a)| ≤ scalarOscillation f at hh
    rw [hplus, hminus, sub_neg_eq_add, abs_of_nonneg (add_nonneg hk hk)] at hh
    simpa only [two_mul] using hh

end FormalDP
