import FormalDP.Statistics.Scores.Spherical
import FormalDP.Analysis.Lp
import FormalDP.Analysis.LocalInverse
import FormalDP.Statistics.DQM.Basic
import FormalDP.Probability.Gaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Isotropic Gaussian location scores

The observation law is the actual affine image of a standard Gaussian, also
identified with the independent-coordinate Gaussian used elsewhere in the library.
The actual dominated density and reference-space L2 derivative are established
here. Exact Gaussian overlaps give a uniform quadratic Frechet remainder and
a complete DQM model. Uniform difference quotients give operator-norm continuity
of its derivative and C1 regularity of the actual L1 density map.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal Topology
namespace FormalDP
variable {p : ℕ}

/-- Standard Gaussian location score at the origin. -/
def standardGaussianScore (p : ℕ) : Score (stdGaussian (E p)) p where
  toFun := id
  memLp := IsGaussian.memLp_two_id
  centered := integral_id_stdGaussian

theorem standardGaussianScore_isSpherical : (standardGaussianScore p).IsSpherical := by
  intro G
  refine ⟨measurable_id.aemeasurable, G.continuous.measurable.aemeasurable, ?_⟩
  simpa only [standardGaussianScore, id_eq, Measure.map_id] using (stdGaussian_map G).symm

theorem standardGaussianScore_fisher :
    fisherInformation (standardGaussianScore p) = ContinuousLinearMap.id ℝ (E p) := by
  apply ContinuousLinearMap.ext
  intro h
  apply ext_inner_left ℝ
  intro v
  change ⟪v, ∫ z : E p, ⟪z, h⟫ • z ∂stdGaussian (E p)⟫ = ⟪v, h⟫
  have hi : Integrable (fun z : E p => ⟪z,h⟫ • z) (stdGaussian (E p)) :=
    score_integrand_integrable (standardGaussianScore p) (standardGaussianScore p).memLp h
  rw [← integral_inner hi]
  have hc := covarianceBilin_apply (μ := stdGaussian (E p)) IsGaussian.memLp_two_id h v
  rw [covarianceBilin_stdGaussian] at hc
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at hc
  change ⟪h,v⟫ = ∫ z : E p, ⟪h,z⟫ * ⟪v,z⟫ ∂stdGaussian (E p) at hc
  simpa only [inner_smul_right, real_inner_comm] using hc.symm

theorem standardGaussian_norm_secondMoment :
    (∫ z : E p, ‖z‖^2 ∂stdGaussian (E p)) = p := by
  have hh := score_integral_norm_sq_of_isotropic (standardGaussianScore p)
    (ContinuousLinearMap.id ℝ (E p)) (κ := 1) (by simpa using standardGaussianScore_fisher (p := p))
  simpa [standardGaussianScore, hilbertSchmidtNorm_sq] using hh

/-- The N(θ,σ²I) observation law, defined even at σ=0. -/
def gaussianLocationLaw (θ : E p) (σ : ℝ) : Measure (E p) :=
  (stdGaussian (E p)).map (fun z => θ + σ • z)

instance gaussianLocationLaw_isProbability (θ : E p) (σ : ℝ) :
    IsProbabilityMeasure (gaussianLocationLaw θ σ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem gaussianLocationLaw_eq_coordinateGaussian (θ : E p) (σ : ℝ) :
    gaussianLocationLaw θ σ = coordinateGaussian θ (NNReal.mk (σ^2) (sq_nonneg σ)) := by
  have he : stdGaussian (E p) = coordinateGaussian (0 : E p) 1 := by
    have hh := (map_pi_eq_stdGaussian (ι := Fin p)).symm
    exact hh
  unfold gaussianLocationLaw
  rw [he]
  change (coordinateGaussian (0 : E p) 1).map
    ((fun x : E p => θ+x) ∘ (fun z : E p => σ • z)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), coordinateGaussian_map_smul]
  simp only [smul_zero, mul_one]
  simpa [add_comm] using coordinateGaussian_map_add (0 : E p) θ (NNReal.mk (σ^2) (sq_nonneg σ))

/-- Standardization is an exact equality in law, at every center. -/
theorem gaussianLocation_standardized_law (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun x => σ⁻¹ • (x-θ)) (stdGaussian (E p)) (gaussianLocationLaw θ σ) := by
  refine ⟨by fun_prop, ?_⟩
  unfold gaussianLocationLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert (Measure.map_id (μ := stdGaussian (E p))) using 1
  congr 1
  funext z
  simp [smul_smul, hσ.ne']

/-- The actual location score (x−θ)/σ², represented using standardization. -/
def gaussianLocationScore (θ : E p) (σ : ℝ) (hσ : 0 < σ) :
    Score (gaussianLocationLaw θ σ) p where
  toFun x := σ⁻¹ • (σ⁻¹ • (x-θ))
  memLp := by
    have hh := (gaussianLocation_standardized_law θ hσ).identDistrib HasLaw.id
    exact (hh.memLp_iff.mpr IsGaussian.memLp_two_id).const_smul σ⁻¹
  centered := by
    rw [integral_smul]
    have hh := ((gaussianLocation_standardized_law θ hσ).identDistrib HasLaw.id).integral_eq
    rw [hh]
    simp only [id_eq, integral_id_stdGaussian, smul_zero]

theorem gaussianLocationScore_standardized (θ : E p) {σ : ℝ} (hσ : 0 < σ) (z : E p) :
    (gaussianLocationScore θ σ hσ).toFun (θ + σ • z) = σ⁻¹ • z := by
  simp [gaussianLocationScore, smul_smul, hσ.ne']

/-- Score radius integrals reduce to the standard Gaussian radius. -/
theorem gaussianLocationScore_radius_integral (θ : E p) {σ : ℝ} (hσ : 0 < σ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f ‖(gaussianLocationScore θ σ hσ).toFun x‖ ∂gaussianLocationLaw θ σ) =
      ∫ z : E p, f (σ⁻¹ * ‖z‖) ∂stdGaussian (E p) := by
  unfold gaussianLocationLaw
  have hm : Measurable (fun x => f ‖(gaussianLocationScore θ σ hσ).toFun x‖) :=
    hf.comp (by unfold gaussianLocationScore; fun_prop)
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [gaussianLocationScore_standardized θ hσ]
  simp [norm_smul, abs_of_pos hσ]

theorem gaussianLocationScore_isSpherical (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianLocationScore θ σ hσ).IsSpherical := by
  have hh := ((gaussianLocation_standardized_law θ hσ).identDistrib HasLaw.id).comp
    (measurable_const.fun_smul measurable_id : Measurable (fun z : E p => σ⁻¹ • z))
  intro G
  have hi := (standardGaussianScore_isSpherical (p := p) G).comp
    (measurable_const.fun_smul measurable_id : Measurable (fun z : E p => σ⁻¹ • z))
  have hi' : IdentDistrib (fun z : E p => σ⁻¹ • z) (fun z => G (σ⁻¹ • z))
      (stdGaussian (E p)) (stdGaussian (E p)) := by
    simpa [Function.comp_def, standardGaussianScore] using hi
  exact hh.trans (hi'.trans (hh.comp G.continuous.measurable).symm)

theorem gaussianLocationScore_secondMoment (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, ‖(gaussianLocationScore θ σ hσ).toFun x‖^2 ∂gaussianLocationLaw θ σ) =
      σ⁻¹^2 * p := by
  rw [gaussianLocationScore_radius_integral θ hσ (fun r => r^2) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, standardGaussian_norm_secondMoment]

theorem gaussianLocationScore_secondMoment_pos (θ : E p) {σ : ℝ} (hσ : 0 < σ)
    (hp : 0 < p) :
    0 < ∫ x, ‖(gaussianLocationScore θ σ hσ).toFun x‖^2 ∂gaussianLocationLaw θ σ := by
  rw [gaussianLocationScore_secondMoment θ hσ]
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  positivity

theorem gaussianLocationScore_fisher (θ : E p) {σ : ℝ} (hσ : 0 < σ) (hp : 0 < p) :
    fisherInformation (gaussianLocationScore θ σ hσ) =
      σ⁻¹^2 • ContinuousLinearMap.id ℝ (E p) := by
  rw [(gaussianLocationScore_isSpherical θ hσ).fisher_eq_scalar hp,
    gaussianLocationScore_secondMoment θ hσ, mul_div_cancel_right₀ _ (by positivity : (p : ℝ) ≠ 0)]

/-- The all-input radial clipping formula in standardized observation units. -/
theorem gaussianLocation_clippedVector (θ : E p) {σ b : ℝ} (hσ : 0 < σ) (x : E p) :
    clippedScoreVector (σ⁻¹*b) ((gaussianLocationScore θ σ hσ).toFun x) =
      clippedScoreVector b (σ⁻¹ • (x-θ)) := by
  let z := σ⁻¹ • (x-θ)
  change clippedScoreVector (σ⁻¹*b) (σ⁻¹ • z) = clippedScoreVector b z
  rw [clippedScoreVector, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ),
    ← mul_max_of_nonneg b ‖z‖ (inv_nonneg.mpr hσ.le), smul_smul, clippedScoreVector]
  congr 1
  field_simp

/-- Spatial sign is independent of the positive scale of the score. -/
theorem gaussianLocation_directionVector (θ : E p) {σ : ℝ} (hσ : 0 < σ) (x : E p) :
    unitDirection ((gaussianLocationScore θ σ hσ).toFun x) =
      unitDirection (σ⁻¹ • (x-θ)) := by
  let z := σ⁻¹ • (x-θ)
  change unitDirection (σ⁻¹ • z) = unitDirection z
  rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ),
    smul_smul, unitDirection]
  congr 1
  simp [mul_inv_rev, hσ.ne']

/-- The measurable attaining statistic has the manuscript's standardized formula. -/
theorem gaussianLocation_clippedStatistic_ae_eq (θ : E p) {σ b : ℝ}
    (hσ : 0 < σ) (hb : 0 < b) :
    (clippedScoreStatistic (gaussianLocationScore θ σ hσ) (σ⁻¹*b)
      (mul_pos (inv_pos.mpr hσ) hb)).toFun =ᵐ[gaussianLocationLaw θ σ]
      fun x => clippedScoreVector b (σ⁻¹ • (x-θ)) := by
  filter_upwards [clippedScoreStatistic_ae_eq (gaussianLocationScore θ σ hσ)
    (mul_pos (inv_pos.mpr hσ) hb)] with x hx
  exact hx.trans (gaussianLocation_clippedVector θ hσ x)

theorem gaussianLocation_directionStatistic_ae_eq (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    (directionStatistic (gaussianLocationScore θ σ hσ)).toFun =ᵐ[gaussianLocationLaw θ σ]
      fun x => (1/2 : ℝ) • unitDirection (σ⁻¹ • (x-θ)) := by
  filter_upwards [directionStatistic_ae_eq (gaussianLocationScore θ σ hσ)] with x hx
  rw [hx, gaussianLocation_directionVector θ hσ]

/-- Lebesgue reference transported through the project's coordinate equivalence. -/
def gaussianLocationReference (p : ℕ) : Measure (E p) :=
  (Measure.pi (fun _ : Fin p => (volume : Measure ℝ))).map (euclideanCoordinateEquiv p)

instance gaussianLocationReference_sigmaFinite (p : ℕ) :
    SigmaFinite (gaussianLocationReference p) :=
  (euclideanCoordinateEquiv p).measurableEmbedding.sigmaFinite_map

/-- Product density with respect to the coordinate Lebesgue reference. -/
def gaussianLocationPDF (θ : E p) (σ : ℝ) (x : E p) : ℝ :=
  ∏ i : Fin p, gaussianPDFReal (θ i) (NNReal.mk (σ^2) (sq_nonneg σ)) (x i)

theorem gaussianLocationPDF_nonneg (θ : E p) (σ : ℝ) (x : E p) :
    0 ≤ gaussianLocationPDF θ σ x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem gaussianLocationPDF_pos (θ : E p) {σ : ℝ} (hσ : 0 < σ) (x : E p) :
    0 < gaussianLocationPDF θ σ x := by
  apply Finset.prod_pos
  intro i _
  apply gaussianPDFReal_pos
  apply ne_of_gt
  change 0 < σ^2
  exact sq_pos_of_pos hσ

theorem gaussianLocationPDF_measurable (θ : E p) (σ : ℝ) :
    Measurable (gaussianLocationPDF θ σ) := by
  unfold gaussianLocationPDF
  fun_prop

/-- The product PDF is the density of the actual observation law. -/
theorem gaussianLocationLaw_eq_withDensity (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    gaussianLocationLaw θ σ = (gaussianLocationReference p).withDensity
      (fun x => ENNReal.ofReal (gaussianLocationPDF θ σ x)) := by
  classical
  let v := NNReal.mk (σ^2) (sq_nonneg σ)
  have hv : v ≠ 0 := by
    apply ne_of_gt
    change 0 < σ^2
    exact sq_pos_of_pos hσ
  have hp : Measure.pi (fun i : Fin p => gaussianReal (θ i) v) =
      (Measure.pi (fun _ : Fin p => (volume : Measure ℝ))).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal (θ i) v (x i))) := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
    have hi : Integrable (fun x : Fin p → ℝ => ∏ i, gaussianPDFReal (θ i) v (x i))
        (Measure.pi (fun i => (volume : Measure ℝ).restrict (s i))) :=
      Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal (θ i) v).restrict)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _),
      integral_fintype_prod_eq_prod]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
    apply Finset.prod_congr rfl
    intro i _
    rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ (hs i)]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal (θ i) v).restrict
      (Filter.Eventually.of_forall fun x => gaussianPDFReal_nonneg _ _ _)
  rw [gaussianLocationLaw_eq_coordinateGaussian θ σ]
  change (Measure.pi (fun i : Fin p => gaussianReal (θ i) v)).map (euclideanCoordinateEquiv p) = _
  rw [hp]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (euclideanCoordinateEquiv p).measurable hs,
    withDensity_apply _ ((euclideanCoordinateEquiv p).measurable hs), withDensity_apply _ hs]
  unfold gaussianLocationReference
  rw [setLIntegral_map hs (gaussianLocationPDF_measurable θ σ).ennreal_ofReal
    (euclideanCoordinateEquiv p).measurable]
  rfl

/-- Radial exponential form of the same normalized density. -/
theorem gaussianLocationPDF_eq_radial (θ : E p) (σ : ℝ) (x : E p) :
    gaussianLocationPDF θ σ x = (Real.sqrt (2*Real.pi*σ^2))⁻¹^p *
      Real.exp (-‖x-θ‖^2/(2*σ^2)) := by
  classical
  unfold gaussianLocationPDF gaussianPDFReal
  simp only [NNReal.coe_mk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib,
    EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Every parameter section of the actual density is smooth. This is a
pointwise statement, not a claim of differentiability in L1 or L2. -/
theorem gaussianLocationPDF_contDiff (σ : ℝ) (x : E p) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun θ => gaussianLocationPDF θ σ x) := by
  simp_rw [gaussianLocationPDF_eq_radial]
  have hq : ContDiff ℝ r (fun θ : E p => ‖x-θ‖^2) :=
    (contDiff_const.sub contDiff_id).norm_sq ℝ
  exact contDiff_const.mul ((hq.neg.div_const _).exp)

/-- The parameter derivative of the density is exactly density times score. -/
theorem gaussianLocationPDF_hasFDerivAt (θ : E p) {σ : ℝ} (hσ : 0 < σ) (x : E p) :
    HasFDerivAt (fun t => gaussianLocationPDF t σ x)
      (gaussianLocationPDF θ σ x • innerSL ℝ ((gaussianLocationScore θ σ hσ).toFun x)) θ := by
  have hq := ((hasFDerivAt_const x θ).sub (hasFDerivAt_id θ)).norm_sq
  have he := ((hq.neg.mul_const ((2*σ^2)⁻¹)).exp).const_mul
    ((Real.sqrt (2*Real.pi*σ^2))⁻¹^p)
  convert! he using 1
  · funext t
    simpa [div_eq_mul_inv] using gaussianLocationPDF_eq_radial t σ x
  · apply ContinuousLinearMap.ext
    intro h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      sub_apply, zero_apply, ContinuousLinearMap.id_apply,
      neg_apply, smul_eq_mul, innerSL_apply_apply]
    rw [gaussianLocationPDF_eq_radial]
    simp only [gaussianLocationScore, inner_smul_left, Pi.sub_apply, Pi.neg_apply,
      id_eq, zero_sub, inner_neg_right, starRingEnd_apply, star_trivial]
    simp only [div_eq_mul_inv]
    field_simp
    ring

/-- Nonnegative-valued version for the dominated-model interfaces. -/
def gaussianLocationDensity (θ : E p) (σ : ℝ) (x : E p) : ℝ≥0 :=
  ⟨gaussianLocationPDF θ σ x, gaussianLocationPDF_nonneg θ σ x⟩

theorem gaussianLocationDensity_measurable (θ : E p) (σ : ℝ) :
    Measurable (gaussianLocationDensity θ σ) :=
  measurable_coe_nnreal_real_iff.mp (gaussianLocationPDF_measurable θ σ)

theorem gaussianLocationDensity_law (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianLocationReference p).withDensity (fun x => (gaussianLocationDensity θ σ x : ENNReal)) =
      gaussianLocationLaw θ σ := by
  rw [gaussianLocationLaw_eq_withDensity θ hσ]
  congr 1
  funext x
  exact (ENNReal.ofReal_coe_nnreal (p := gaussianLocationDensity θ σ x)).symm

/-- The pointwise square-root tangent has the DQM one-half score factor. -/
theorem gaussianLocationSqrtPDF_hasFDerivAt (θ : E p) {σ : ℝ} (hσ : 0 < σ) (x : E p) :
    HasFDerivAt (fun t => Real.sqrt (gaussianLocationPDF t σ x))
      (((1/2 : ℝ)*Real.sqrt (gaussianLocationPDF θ σ x)) •
        innerSL ℝ ((gaussianLocationScore θ σ hσ).toFun x)) θ := by
  have hpos := gaussianLocationPDF_pos θ hσ x
  have hh := (gaussianLocationPDF_hasFDerivAt θ hσ x).sqrt hpos.ne'
  rw [smul_smul] at hh
  have he : (1/2 : ℝ)*Real.sqrt (gaussianLocationPDF θ σ x) =
      (1/(2*Real.sqrt (gaussianLocationPDF θ σ x)))*gaussianLocationPDF θ σ x := by
    have hs := Real.sq_sqrt hpos.le
    have hp := Real.sqrt_pos.mpr hpos
    field_simp
    nlinarith
  rw [← he] at hh
  exact hh

/-- Square-root reweighting transfers actual-law L2 functions to the reference. -/
theorem gaussianLocation_sqrt_mul_memLp (θ : E p) {σ : ℝ} (hσ : 0 < σ)
    {f : E p → ℝ} (hf : Measurable f) (hLp : MemLp f 2 (gaussianLocationLaw θ σ)) :
    MemLp (fun x => Real.sqrt (gaussianLocationPDF θ σ x) * f x) 2
      (gaussianLocationReference p) := by
  apply (memLp_two_iff_integrable_sq
    (((gaussianLocationPDF_measurable θ σ).sqrt).fun_mul hf).aestronglyMeasurable).mpr
  have hi : Integrable (fun x => f x ^ 2) ((gaussianLocationReference p).withDensity
      (fun x => (gaussianLocationDensity θ σ x : ENNReal))) := by
    rw [gaussianLocationDensity_law θ hσ]
    exact hLp.integrable_sq
  have hh : Integrable (fun x => (gaussianLocationDensity θ σ x : ℝ) * f x ^ 2)
      (gaussianLocationReference p) :=
    (integrable_withDensity_iff_integrable_smul (gaussianLocationDensity_measurable θ σ)).mp hi
  convert hh using 1
  funext x
  simp only [mul_pow, Real.sq_sqrt (gaussianLocationPDF_nonneg θ σ x)]
  rfl

/-- The actual square-root density belongs to L2 of the fixed reference. -/
theorem gaussianLocationSqrtPDF_memLp (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    MemLp (fun x => Real.sqrt (gaussianLocationPDF θ σ x)) 2 (gaussianLocationReference p) := by
  simpa only [mul_one] using gaussianLocation_sqrt_mul_memLp θ hσ
    measurable_const (memLp_const (1 : ℝ))

/-- Every pointwise score tangent is an actual reference-space L2 function. -/
theorem gaussianLocationSqrtTangent_memLp (θ : E p) {σ : ℝ} (hσ : 0 < σ) (h : E p) :
    MemLp (fun x => (1/2 : ℝ)*Real.sqrt (gaussianLocationPDF θ σ x)*
      ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫) 2 (gaussianLocationReference p) := by
  have hm : Measurable (fun x => ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫) := by
    unfold gaussianLocationScore
    fun_prop
  have hh := gaussianLocation_sqrt_mul_memLp θ hσ hm
    ((gaussianLocationScore θ σ hσ).memLp.inner_const h)
  simpa only [mul_assoc] using hh.const_mul (1/2 : ℝ)

/-- The normalized square-root density has squared L2 mass one. -/
theorem gaussianLocationSqrtPDF_integral_sq (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, Real.sqrt (gaussianLocationPDF θ σ x)^2 ∂gaussianLocationReference p) = 1 := by
  have he := integral_withDensity_eq_integral_smul₀ (μ := gaussianLocationReference p)
    (gaussianLocationDensity_measurable θ σ).aemeasurable (fun _ : E p => (1 : ℝ))
  rw [gaussianLocationDensity_law θ hσ] at he
  simp only [integral_const, probReal_univ, smul_eq_mul,
    NNReal.smul_def, mul_one] at he
  simp_rw [Real.sq_sqrt (gaussianLocationPDF_nonneg θ σ _)]
  exact he.symm

/-- Square-root density in radial exponential form. -/
theorem gaussianLocationSqrtPDF_eq_radial (θ : E p) (σ : ℝ) (x : E p) :
    Real.sqrt (gaussianLocationPDF θ σ x) =
      Real.sqrt ((Real.sqrt (2*Real.pi*σ^2))⁻¹^p) * Real.exp (-‖x-θ‖^2/(4*σ^2)) := by
  rw [gaussianLocationPDF_eq_radial, Real.sqrt_mul (by positivity)]
  congr 1
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  calc
    _ = Real.exp (-‖x-θ‖^2/(4*σ^2) + -‖x-θ‖^2/(4*σ^2)) := by congr 1; ring
    _ = _ := by rw [Real.exp_add]; ring

/-- Completing the square for two arbitrary location centers. -/
theorem gaussianLocation_midpoint_energy (θ η x : E p) :
    ‖x-θ‖^2 + ‖x-η‖^2 =
      2*‖x-(1/2 : ℝ) • (θ+η)‖^2 + ‖θ-η‖^2/2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    starRingEnd_apply, star_trivial]
  rw [real_inner_comm η θ]
  ring

/-- The square-root overlap is a Gaussian density at the midpoint, times
an exact displacement factor. The identity includes equal centers. -/
theorem gaussianLocationSqrtPDF_mul (θ η : E p) (σ : ℝ) (x : E p) :
    Real.sqrt (gaussianLocationPDF θ σ x)*Real.sqrt (gaussianLocationPDF η σ x) =
      Real.exp (-‖θ-η‖^2/(8*σ^2)) * gaussianLocationPDF ((1/2 : ℝ) • (θ+η)) σ x := by
  rw [gaussianLocationSqrtPDF_eq_radial, gaussianLocationSqrtPDF_eq_radial,
    gaussianLocationPDF_eq_radial]
  let C := (Real.sqrt (2*Real.pi*σ^2))⁻¹^p
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have he : -‖x-θ‖^2/(4*σ^2) + -‖x-η‖^2/(4*σ^2) =
      -‖θ-η‖^2/(8*σ^2) + -‖x-(1/2 : ℝ) • (θ+η)‖^2/(2*σ^2) := by
    have hh := gaussianLocation_midpoint_energy θ η x
    calc
      _ = -(‖x-θ‖^2+‖x-η‖^2)/(4*σ^2) := by ring
      _ = _ := by rw [hh]; ring
  calc
    _ = (Real.sqrt C)^2 * (Real.exp (-‖x-θ‖^2/(4*σ^2))*
        Real.exp (-‖x-η‖^2/(4*σ^2))) := by dsimp [C]; ring
    _ = _ := by rw [Real.sq_sqrt hc, ← Real.exp_add, he, Real.exp_add]; ring

/-- The density integrates to one against the fixed reference measure. -/
theorem gaussianLocationPDF_integral (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, gaussianLocationPDF θ σ x ∂gaussianLocationReference p) = 1 := by
  have hh := gaussianLocationSqrtPDF_integral_sq θ hσ
  simpa only [Real.sq_sqrt (gaussianLocationPDF_nonneg θ σ _)] using hh

/-- Exact Hellinger affinity of the actual Gaussian observation laws. -/
theorem gaussianLocationSqrtPDF_overlap (θ η : E p) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, Real.sqrt (gaussianLocationPDF θ σ x)*Real.sqrt (gaussianLocationPDF η σ x)
      ∂gaussianLocationReference p) = Real.exp (-‖θ-η‖^2/(8*σ^2)) := by
  simp_rw [gaussianLocationSqrtPDF_mul]
  rw [integral_const_mul, gaussianLocationPDF_integral _ hσ, mul_one]

/-- Exact squared L2 distance, not merely pointwise continuity. -/
theorem gaussianLocationSqrtPDF_distance_sq (θ η : E p) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, (Real.sqrt (gaussianLocationPDF θ σ x)-Real.sqrt (gaussianLocationPDF η σ x))^2
      ∂gaussianLocationReference p) = 2*(1-Real.exp (-‖θ-η‖^2/(8*σ^2))) := by
  have hθ := gaussianLocationSqrtPDF_memLp θ hσ
  have hη := gaussianLocationSqrtPDF_memLp η hσ
  have hp : Integrable (fun x => 2*(Real.sqrt (gaussianLocationPDF θ σ x)*
      Real.sqrt (gaussianLocationPDF η σ x))) (gaussianLocationReference p) :=
    (hθ.integrable_mul hη).const_mul 2
  have hs : Integrable (fun x => Real.sqrt (gaussianLocationPDF θ σ x)^2-
      2*(Real.sqrt (gaussianLocationPDF θ σ x)*Real.sqrt (gaussianLocationPDF η σ x)))
      (gaussianLocationReference p) := hθ.integrable_sq.sub hp
  simp_rw [sub_sq, mul_assoc]
  rw [integral_add hs hη.integrable_sq, integral_sub hθ.integrable_sq hp]
  rw [integral_const_mul, gaussianLocationSqrtPDF_integral_sq θ hσ,
    gaussianLocationSqrtPDF_integral_sq η hσ, gaussianLocationSqrtPDF_overlap θ η hσ]
  ring

/-- The actual square-root density map into a single fixed L2 space. -/
def gaussianLocationSqrtMap (σ : ℝ) (hσ : 0 < σ) (θ : E p) :
    Lp ℝ 2 (gaussianLocationReference p) :=
  (gaussianLocationSqrtPDF_memLp θ hσ).toLp (fun x => Real.sqrt (gaussianLocationPDF θ σ x))

theorem gaussianLocationSqrtMap_coe (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    gaussianLocationSqrtMap σ hσ θ =ᵐ[gaussianLocationReference p]
      fun x => Real.sqrt (gaussianLocationPDF θ σ x) :=
  (gaussianLocationSqrtPDF_memLp θ hσ).coeFn_toLp

theorem gaussianLocationSqrtMap_norm_sub_sq (θ η : E p) {σ : ℝ} (hσ : 0 < σ) :
    ‖gaussianLocationSqrtMap σ hσ θ-gaussianLocationSqrtMap σ hσ η‖^2 =
      2*(1-Real.exp (-‖θ-η‖^2/(8*σ^2))) := by
  rw [real_l2_norm_sq, ← gaussianLocationSqrtPDF_distance_sq θ η hσ]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (gaussianLocationSqrtMap σ hσ θ) (gaussianLocationSqrtMap σ hσ η),
    gaussianLocationSqrtMap_coe θ hσ, gaussianLocationSqrtMap_coe η hσ] with x hx hθ hη
  simp only [Pi.sub_apply] at hx
  rw [hx, hθ, hη]

/-- Global L2 Lipschitz control at the exact Gaussian scale. -/
theorem gaussianLocationSqrtMap_norm_sub_le (θ η : E p) {σ : ℝ} (hσ : 0 < σ) :
    ‖gaussianLocationSqrtMap σ hσ θ-gaussianLocationSqrtMap σ hσ η‖ ≤ ‖θ-η‖/(2*σ) := by
  have he := Real.add_one_le_exp (-‖θ-η‖^2/(8*σ^2))
  have hs := gaussianLocationSqrtMap_norm_sub_sq θ η hσ
  have hb : ‖gaussianLocationSqrtMap σ hσ θ-gaussianLocationSqrtMap σ hσ η‖^2 ≤
      (‖θ-η‖/(2*σ))^2 := by
    calc
      _ ≤ 2*(‖θ-η‖^2/(8*σ^2)) := by rw [hs]; simp only [neg_div] at he ⊢; linarith
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb

/-- Continuity is in the reference L2 norm, over the whole parameter space. -/
theorem gaussianLocationSqrtMap_lipschitz {σ : ℝ} (hσ : 0 < σ) :
    LipschitzWith (NNReal.mk ((2*σ)⁻¹) (by positivity))
      (gaussianLocationSqrtMap (p := p) σ hσ) := by
  apply LipschitzWith.of_dist_le_mul
  intro θ η
  simpa only [dist_eq_norm, NNReal.coe_mk, div_eq_mul_inv, mul_comm] using
    gaussianLocationSqrtMap_norm_sub_le θ η hσ

theorem gaussianLocationSqrtMap_continuous {σ : ℝ} (hσ : 0 < σ) :
    Continuous (gaussianLocationSqrtMap (p := p) σ hσ) :=
  (gaussianLocationSqrtMap_lipschitz hσ).continuous

/-- Score pairing under a shifted center; no change of sample space is used. -/
theorem gaussianLocationScore_shift_inner (θ η : E p) {σ : ℝ} (hσ : 0 < σ) (x h : E p) :
    ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫ =
      ⟪(gaussianLocationScore η σ hσ).toFun x,h⟫ + σ⁻¹^2*⟪η-θ,h⟫ := by
  simp only [gaussianLocationScore, inner_smul_left, inner_sub_left,
    starRingEnd_apply, star_trivial]
  ring

/-- Exact first score moment under any other Gaussian center, expressed on
one fixed dominating reference measure. -/
theorem gaussianLocationPDF_score_integral (θ η : E p) {σ : ℝ} (hσ : 0 < σ) (h : E p) :
    (∫ x, gaussianLocationPDF η σ x * ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫
      ∂gaussianLocationReference p) = σ⁻¹^2*⟪η-θ,h⟫ := by
  have he := integral_withDensity_eq_integral_smul₀ (μ := gaussianLocationReference p)
    (gaussianLocationDensity_measurable η σ).aemeasurable
    (fun x => ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫)
  rw [gaussianLocationDensity_law η hσ] at he
  change (∫ x, ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫ ∂gaussianLocationLaw η σ) =
    ∫ x, gaussianLocationPDF η σ x * ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫
      ∂gaussianLocationReference p at he
  rw [← he]
  simp_rw [gaussianLocationScore_shift_inner θ η hσ]
  have hi : Integrable (fun x => ⟪(gaussianLocationScore η σ hσ).toFun x, h⟫) (gaussianLocationLaw η σ) :=
    ((gaussianLocationScore η σ hσ).memLp.inner_const h).integrable (by norm_num)
  rw [integral_add hi
    (integrable_const _), score_mean_inner]
  simp

/-- The Fisher identity also includes zero dimension. -/
theorem gaussianLocationScore_fisher_all (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    fisherInformation (gaussianLocationScore θ σ hσ) =
      σ⁻¹^2 • ContinuousLinearMap.id ℝ (E p) := by
  by_cases hp : 0 < p
  · exact gaussianLocationScore_fisher θ hσ hp
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst p
    exact Subsingleton.elim _ _

/-- Pointwise square-root tangent in direction h. -/
def gaussianLocationSqrtTangent (θ : E p) (σ : ℝ) (hσ : 0 < σ) (h x : E p) : ℝ :=
  (1/2 : ℝ)*Real.sqrt (gaussianLocationPDF θ σ x)*⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫

/-- Exact cross moment between a shifted square-root density and a tangent
at the base center. -/
theorem gaussianLocationSqrtTangent_cross (θ η : E p) {σ : ℝ} (hσ : 0 < σ) (h : E p) :
    (∫ x, Real.sqrt (gaussianLocationPDF η σ x)*gaussianLocationSqrtTangent θ σ hσ h x
      ∂gaussianLocationReference p) =
      Real.exp (-‖θ-η‖^2/(8*σ^2))*⟪η-θ,h⟫/(4*σ^2) := by
  have he (x : E p) : Real.sqrt (gaussianLocationPDF η σ x)*gaussianLocationSqrtTangent θ σ hσ h x =
      ((1/2 : ℝ)*Real.exp (-‖θ-η‖^2/(8*σ^2))) *
        (gaussianLocationPDF ((1/2 : ℝ) • (θ+η)) σ x * ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫) := by
    calc
      _ = (1/2 : ℝ)*(Real.sqrt (gaussianLocationPDF θ σ x)*Real.sqrt (gaussianLocationPDF η σ x))*
          ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫ := by unfold gaussianLocationSqrtTangent; ring
      _ = _ := by rw [gaussianLocationSqrtPDF_mul]; ring
  simp_rw [he]
  rw [integral_const_mul, gaussianLocationPDF_score_integral θ _ hσ h]
  simp only [inner_sub_left, inner_smul_left, inner_add_left, starRingEnd_apply, star_trivial]
  ring

/-- Squared tangent norm equals one quarter of the actual Fisher quadratic form. -/
theorem gaussianLocationSqrtTangent_integral_sq (θ : E p) {σ : ℝ} (hσ : 0 < σ) (h : E p) :
    (∫ x, (gaussianLocationSqrtTangent θ σ hσ h x)^2 ∂gaussianLocationReference p) =
      ‖h‖^2/(4*σ^2) := by
  have he := integral_withDensity_eq_integral_smul₀ (μ := gaussianLocationReference p)
    (gaussianLocationDensity_measurable θ σ).aemeasurable
    (fun x => ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫^2)
  rw [gaussianLocationDensity_law θ hσ] at he
  change (∫ x, ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫^2 ∂gaussianLocationLaw θ σ) =
    ∫ x, gaussianLocationPDF θ σ x * ⟪(gaussianLocationScore θ σ hσ).toFun x,h⟫^2
      ∂gaussianLocationReference p at he
  simp only [gaussianLocationSqrtTangent, mul_pow, Real.sq_sqrt (gaussianLocationPDF_nonneg θ σ _)]
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← he, ← fisherInformation_quadratic,
    gaussianLocationScore_fisher_all θ hσ]
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- The pointwise tangents form an actual bounded linear map into L2. -/
def gaussianLocationSqrtDerivative (θ : E p) (σ : ℝ) (hσ : 0 < σ) :
    E p →L[ℝ] Lp ℝ 2 (gaussianLocationReference p) :=
  LinearMap.toContinuousLinearMap {
    toFun h := (gaussianLocationSqrtTangent_memLp θ hσ h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(gaussianLocationSqrtTangent_memLp θ hσ (h+k)).coeFn_toLp,
        (gaussianLocationSqrtTangent_memLp θ hσ h).coeFn_toLp,
        (gaussianLocationSqrtTangent_memLp θ hσ k).coeFn_toLp,
        Lp.coeFn_add ((gaussianLocationSqrtTangent_memLp θ hσ h).toLp _)
          ((gaussianLocationSqrtTangent_memLp θ hσ k).toLp _)] with x hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk]
      simp only [inner_add_right, mul_add]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(gaussianLocationSqrtTangent_memLp θ hσ (c • h)).coeFn_toLp,
        (gaussianLocationSqrtTangent_memLp θ hσ h).coeFn_toLp,
        Lp.coeFn_smul c ((gaussianLocationSqrtTangent_memLp θ hσ h).toLp _)] with x hch hh hsmul
      simp only [Pi.smul_apply] at hsmul
      simp only [RingHom.id_apply]
      rw [hsmul, hch, hh]
      simp only [inner_smul_right, smul_eq_mul]
      ring }

theorem gaussianLocationSqrtDerivative_coe (θ : E p) {σ : ℝ} (hσ : 0 < σ) (h : E p) :
    gaussianLocationSqrtDerivative θ σ hσ h =ᵐ[gaussianLocationReference p]
      gaussianLocationSqrtTangent θ σ hσ h :=
  (gaussianLocationSqrtTangent_memLp θ hσ h).coeFn_toLp

theorem gaussianLocationSqrtDerivative_norm_sq (θ : E p) {σ : ℝ} (hσ : 0 < σ) (h : E p) :
    ‖gaussianLocationSqrtDerivative θ σ hσ h‖^2 = ‖h‖^2/(4*σ^2) := by
  rw [real_l2_norm_sq, ← gaussianLocationSqrtTangent_integral_sq θ hσ h]
  exact integral_congr_ae ((gaussianLocationSqrtDerivative_coe θ hσ h).fun_comp (fun r => r^2))

theorem gaussianLocationSqrtMap_inner_derivative (θ η : E p) {σ : ℝ} (hσ : 0 < σ) (h : E p) :
    ⟪gaussianLocationSqrtMap σ hσ η, gaussianLocationSqrtDerivative θ σ hσ h⟫ =
      Real.exp (-‖θ-η‖^2/(8*σ^2))*⟪η-θ,h⟫/(4*σ^2) := by
  rw [L2.inner_def, ← gaussianLocationSqrtTangent_cross θ η hσ h]
  apply integral_congr_ae
  filter_upwards [gaussianLocationSqrtMap_coe η hσ, gaussianLocationSqrtDerivative_coe θ hσ h]
    with x hx hy
  rw [hx, hy]
  exact real_inner_comm _ _

/-- Exact norm of the full Frechet remainder, for an arbitrary vector increment. -/
theorem gaussianLocationSqrtMap_remainder_sq (θ h : E p) {σ : ℝ} (hσ : 0 < σ) :
    ‖gaussianLocationSqrtMap σ hσ (θ+h)-gaussianLocationSqrtMap σ hσ θ-
      gaussianLocationSqrtDerivative θ σ hσ h‖^2 =
      2*(1-Real.exp (-‖h‖^2/(8*σ^2))) -
        Real.exp (-‖h‖^2/(8*σ^2))*‖h‖^2/(2*σ^2) + ‖h‖^2/(4*σ^2) := by
  rw [norm_sub_sq_real, gaussianLocationSqrtMap_norm_sub_sq, inner_sub_left,
    gaussianLocationSqrtMap_inner_derivative, gaussianLocationSqrtMap_inner_derivative,
    gaussianLocationSqrtDerivative_norm_sq]
  simp only [add_sub_cancel_left, sub_self, inner_zero_left, mul_zero, zero_div, sub_zero,
    show θ-(θ+h) = -h by abel, norm_neg, real_inner_self_eq_norm_sq]
  ring

/-- A global quadratic remainder bound implies the required uniform-direction
little-o statement. No direction-by-direction differentiation is substituted. -/
theorem gaussianLocationSqrtMap_remainder_le (θ h : E p) {σ : ℝ} (hσ : 0 < σ) :
    ‖gaussianLocationSqrtMap σ hσ (θ+h)-gaussianLocationSqrtMap σ hσ θ-
      gaussianLocationSqrtDerivative θ σ hσ h‖ ≤ ‖h‖^2/(4*σ^2) := by
  let q := ‖h‖^2/(8*σ^2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have he : 1-q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+2*q)
  have hs := gaussianLocationSqrtMap_remainder_sq θ h hσ
  have hn : ‖gaussianLocationSqrtMap σ hσ (θ+h)-gaussianLocationSqrtMap σ hσ θ-
      gaussianLocationSqrtDerivative θ σ hσ h‖^2 ≤ (2*q)^2 := by
    have hh : ‖h‖^2/(4*σ^2) = 2*q := by dsimp [q]; ring
    have hh' : Real.exp (-‖h‖^2/(8*σ^2))*‖h‖^2/(2*σ^2) = 4*q*Real.exp (-q) := by
      dsimp [q]
      simp only [neg_div]
      ring
    rw [hh, hh'] at hs
    simp only [neg_div] at hs
    change _ = 2*(1-Real.exp (-q))-4*q*Real.exp (-q)+2*q at hs
    nlinarith
  have hle := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*q)).mp hn
  calc
    _ ≤ 2*q := hle
    _ = _ := by dsimp [q]; ring

/-- Frechet differentiability of the actual square-root density map in L2.
The quadratic norm bound controls all vector directions simultaneously. -/
theorem gaussianLocationSqrtMap_hasFDerivAt (θ : E p) {σ : ℝ} (hσ : 0 < σ) :
    HasFDerivAt (gaussianLocationSqrtMap σ hσ) (gaussianLocationSqrtDerivative θ σ hσ) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have he : ∀ᶠ h : E p in 𝓝 0, ‖h‖ < c*(4*σ^2) := by
    exact (continuous_norm.tendsto (0 : E p)).eventually
      (gt_mem_nhds (by rw [norm_zero]; positivity))
  filter_upwards [he] with h hh
  apply (gaussianLocationSqrtMap_remainder_le θ h hσ).trans
  apply (div_le_iff₀ (by positivity : 0 < 4*σ^2)).mpr
  have hm := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  nlinarith

/-- The already identified actual score transported to the density-law interface. -/
def gaussianLocationDensityScore (θ : E p) (σ : ℝ) (hσ : 0 < σ) :
    Score ((gaussianLocationReference p).withDensity
      (fun x => (gaussianLocationDensity θ σ x : ENNReal))) p where
  toFun := (gaussianLocationScore θ σ hσ).toFun
  memLp := by rw [gaussianLocationDensity_law θ hσ]; exact (gaussianLocationScore θ σ hσ).memLp
  centered := by rw [gaussianLocationDensity_law θ hσ]; exact (gaussianLocationScore θ σ hσ).centered

/-- Full dominated Gaussian location DQM on the whole parameter space,
including zero dimension; positive known scale is the only scale restriction. -/
def gaussianLocationDQM (p : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    DQMDensityModel (gaussianLocationReference p) (Set.univ : Set (E p)) where
  open_domain := isOpen_univ
  density θ := gaussianLocationDensity θ σ
  measurable_density θ := (gaussianLocationDensity_measurable θ.val σ).aemeasurable
  probability θ := by rw [gaussianLocationDensity_law θ.val hσ]; infer_instance
  score θ := gaussianLocationDensityScore θ.val σ hσ
  sqrtDensityMap := gaussianLocationSqrtMap σ hσ
  sqrtDensityMap_eq θ := gaussianLocationSqrtMap_coe θ.val hσ
  derivative θ := gaussianLocationSqrtDerivative θ.val σ hσ
  dqm θ := gaussianLocationSqrtMap_hasFDerivAt θ.val hσ
  derivative_eq := by
    intro θ h
    filter_upwards [gaussianLocationSqrtDerivative_coe θ.val hσ h] with x hx
    rw [hx]
    change (1/2 : ℝ)*Real.sqrt (gaussianLocationPDF θ.val σ x)*
      ⟪(gaussianLocationScore θ.val σ hσ).toFun x,h⟫ =
      (1/2 : ℝ)*⟪(gaussianLocationScore θ.val σ hσ).toFun x,h⟫*
        Real.sqrt (gaussianLocationPDF θ.val σ x)
    ring

/-- The model package retains exactly the original Gaussian observation law. -/
theorem gaussianLocationDQM_law (θ : Set.univ (α := E p)) {σ : ℝ} (hσ : 0 < σ) :
    (gaussianLocationReference p).withDensity (fun x => ((gaussianLocationDQM p σ hσ).density θ.val x : ENNReal)) =
      gaussianLocationLaw θ.val σ := gaussianLocationDensity_law θ.val hσ

theorem gaussianLocationDQM_score (θ : Set.univ (α := E p)) {σ : ℝ} (hσ : 0 < σ) :
    ((gaussianLocationDQM p σ hσ).score θ).toFun = (gaussianLocationScore θ.val σ hσ).toFun := rfl

/-- The actual L2 derivative varies continuously in operator norm. -/
theorem gaussianLocationSqrtDerivative_continuous {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun θ : E p => gaussianLocationSqrtDerivative θ σ hσ) := by
  apply continuous_derivative_of_quadratic_remainder (gaussianLocationSqrtMap σ hσ)
    (fun θ => gaussianLocationSqrtDerivative θ σ hσ) (gaussianLocationSqrtMap_continuous hσ)
    (C := (4*σ^2)⁻¹)
  intro θ h
  simpa only [div_eq_mul_inv, mul_comm] using gaussianLocationSqrtMap_remainder_le θ h hσ

/-- Continuous Frechet differentiability of the square-root density family. -/
theorem gaussianLocationSqrtMap_contDiff {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 1 (gaussianLocationSqrtMap (p := p) σ hσ) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_, gaussianLocationSqrtDerivative_continuous hσ,
    fun θ => gaussianLocationSqrtMap_hasFDerivAt θ hσ⟩

/-- The actual density map is C1 in L1, not only pointwise in observations. -/
theorem gaussianLocationDQM_densityL1_contDiff {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 1 (gaussianLocationDQM p σ hσ).densityL1Map := by
  change ContDiff ℝ 1 (fun θ : E p => l2MultiplyL1
    (gaussianLocationSqrtMap σ hσ θ) (gaussianLocationSqrtMap σ hσ θ))
  exact l2MultiplyL1.isBoundedBilinearMap.contDiff.comp
    ((gaussianLocationSqrtMap_contDiff hσ).prodMk (gaussianLocationSqrtMap_contDiff hσ))

/-- C1 density-score interface inherited from the same DQM model and law. -/
def gaussianLocationC1Model (p : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    C1DensityScoreModel (gaussianLocationReference p) (Set.univ : Set (E p)) :=
  (gaussianLocationDQM p σ hσ).toC1DensityScoreModel
    (gaussianLocationDQM_densityL1_contDiff hσ).contDiffOn

/-- The model's Fisher operator is constant on the full parameter space. -/
theorem gaussianLocationDQM_fisher (θ : Set.univ (α := E p)) {σ : ℝ} (hσ : 0 < σ) :
    fisherInformation ((gaussianLocationDQM p σ hσ).score θ) =
      σ⁻¹^2 • ContinuousLinearMap.id ℝ (E p) := by
  apply ContinuousLinearMap.ext
  intro h
  change (∫ x, ⟪(gaussianLocationScore θ.val σ hσ).toFun x,h⟫ •
      (gaussianLocationScore θ.val σ hσ).toFun x ∂(gaussianLocationReference p).withDensity
        (fun x => (gaussianLocationDensity θ.val σ x : ENNReal))) = _
  rw [gaussianLocationDensity_law θ.val hσ]
  change fisherInformation (gaussianLocationScore θ.val σ hσ) h = _
  rw [gaussianLocationScore_fisher_all θ.val hσ]

theorem gaussianLocationDQM_fisher_posDef (θ : Set.univ (α := E p)) {σ : ℝ} (hσ : 0 < σ) :
    (operatorMatrix p (fisherInformation ((gaussianLocationDQM p σ hσ).score θ))).PosDef := by
  rw [gaussianLocationDQM_fisher θ hσ, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) =
      (1 : Matrix (Fin p) (Fin p) ℝ) := LinearMap.toMatrix_id _
  rw [hid]
  exact Matrix.PosDef.one.smul (by positivity)

theorem gaussianLocationDQM_fisher_continuous {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun θ : Set.univ (α := E p) =>
      operatorMatrix p (fisherInformation ((gaussianLocationDQM p σ hσ).score θ))) := by
  simp_rw [gaussianLocationDQM_fisher]
  exact continuous_const

/-- The actual observation mean recovers the location parameter, including
zero dimension and degenerate scale. -/
theorem gaussianLocationLaw_mean (θ : E p) (σ : ℝ) :
    (∫ x, x ∂gaussianLocationLaw θ σ) = θ := by
  unfold gaussianLocationLaw
  rw [integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable (fun x : E p => x) _)]
  have hi : Integrable (fun x : E p => σ • x) (stdGaussian (E p)) :=
    (IsGaussian.memLp_two_id.const_smul σ).integrable (by norm_num)
  rw [integral_add (integrable_const θ) hi,
    integral_const, integral_smul, integral_id_stdGaussian]
  simp

/-- Identifiability is derived from the actual law rather than assumed. -/
theorem gaussianLocationLaw_injective (σ : ℝ) : Function.Injective (fun θ : E p => gaussianLocationLaw θ σ) := by
  intro θ η he
  have hh := congrArg (fun μ : Measure (E p) => ∫ x, x ∂μ) he
  simpa only [gaussianLocationLaw_mean] using hh


/-- Standard Gaussian measure gives positive mass to every nonempty open set. -/
theorem standardGaussian_isOpenPosMeasure (p : ℕ) :
    (stdGaussian (E p)).IsOpenPosMeasure := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  have he : stdGaussian (E p) = coordinateGaussian (0 : E p) 1 := by
    have hh := (map_pi_eq_stdGaussian (ι := Fin p)).symm
    exact hh
  rw [he]
  change ((Measure.pi (fun _ : Fin p => gaussianReal 0 1)).map (euclideanCoordinateEquiv p)).IsOpenPosMeasure
  exact (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).isOpenPosMeasure_map
    (euclideanCoordinateEquiv p).surjective

/-- The standard Gaussian radius has positive expected excess above every
finite threshold in positive dimension. -/
theorem standardGaussian_radialExcess_pos (hp : 0 < p) (t : ℝ) :
    0 < radialExcess (stdGaussian (E p)) (fun z => ‖z‖) t := by
  letI : NeZero p := ⟨hp.ne'⟩
  letI := standardGaussian_isOpenPosMeasure p
  obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ (E p) t
  apply integral_pos_of_integrable_nonneg_nonzero (x := z)
    (show Continuous (fun z : E p => max (‖z‖ - t) 0) by fun_prop)
    (radialExcess_integrable ((standardGaussianScore p).memLp.norm.integrable (by norm_num)) t)
    (fun _ => le_max_right _ _)
  exact ne_of_gt (lt_max_of_lt_left (sub_pos.mpr hz))


/-- The one-dimensional standard Gaussian radius is the absolute standard normal. -/
theorem standardGaussian_one_radius_integral (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z : E 1, f ‖z‖ ∂stdGaussian (E 1)) = ∫ x : ℝ, f |x| ∂gaussianReal 0 1 := by
  have he : stdGaussian (E 1) = coordinateGaussian (0 : E 1) 1 := by
    have hh := (map_pi_eq_stdGaussian (ι := Fin 1)).symm
    exact hh
  have hm : (stdGaussian (E 1)).map (fun z => z 0) = gaussianReal 0 1 := by
    rw [he, coordinateGaussian, Measure.map_map (by fun_prop) (euclideanCoordinateEquiv 1).measurable]
    exact (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq
  have hn (z : E 1) : ‖z‖ = |z 0| := by
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  simp_rw [hn]
  rw [← hm]
  have hfm : Measurable (fun x : ℝ => f |x|) := hf.comp continuous_abs.measurable
  exact (integral_map (by fun_prop) hfm.aestronglyMeasurable).symm


/-- The coordinate reference measure is an additive Haar measure. -/
theorem gaussianLocationReference_isAddHaarMeasure (p : ℕ) :
    (gaussianLocationReference p).IsAddHaarMeasure := by
  change ((Measure.pi (fun _ : Fin p => (volume : Measure ℝ))).map
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm).IsAddHaarMeasure
  infer_instance

/-- Standard Gaussian expectations written with the actual normalized radial density. -/
theorem standardGaussian_integral_density (f : E p → ℝ) :
    (∫ z, f z ∂stdGaussian (E p)) =
      (Real.sqrt (2*Real.pi))⁻¹^p * ∫ z : E p, Real.exp (-‖z‖^2/2)*f z ∂gaussianLocationReference p := by
  have hh := integral_withDensity_eq_integral_smul₀ (μ := gaussianLocationReference p)
    (gaussianLocationDensity_measurable (0 : E p) 1).aemeasurable f
  rw [gaussianLocationDensity_law (0 : E p) (by norm_num)] at hh
  simp only [gaussianLocationDensity, NNReal.smul_def, smul_eq_mul] at hh
  simp only [gaussianLocationLaw, one_smul, zero_add] at hh
  rw [show (fun z : E p => z) = id from rfl, Measure.map_id] at hh
  change (∫ z, f z ∂stdGaussian (E p)) =
    ∫ z, gaussianLocationPDF (0 : E p) 1 z*f z ∂gaussianLocationReference p at hh
  rw [hh]
  simp_rw [gaussianLocationPDF_eq_radial]
  simp only [sub_zero, one_pow, mul_one]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by ring

/-- Radial Gaussian moments before cancellation of the common volume factor. -/
theorem standardGaussian_norm_moment_radial (hp : 0 < p) (k : ℕ) :
    (∫ z : E p, ‖z‖^k ∂stdGaussian (E p)) =
      ((Real.sqrt (2*Real.pi))⁻¹^p * (p : ℝ) *
        (gaussianLocationReference p).real (Metric.ball 0 1) / 2) *
      (2 : ℝ)^(((p : ℝ)+(k : ℝ))/2) * Real.Gamma (((p : ℝ)+(k : ℝ))/2) := by
  letI : NeZero p := ⟨hp.ne'⟩
  letI := gaussianLocationReference_isAddHaarMeasure p
  rw [standardGaussian_integral_density]
  have hi := integral_fun_norm_addHaar (gaussianLocationReference p)
    (fun r : ℝ => Real.exp (-r^2/2)*r^k)
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at hi
  rw [hi]
  have hgamma := integral_rpow_mul_exp_neg_mul_rpow (p := 2)
    (q := ((p-1+k : ℕ) : ℝ)) (b := 1/2) (by norm_num) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num)
  have hpow : ((p-1+k : ℕ) : ℝ)+1 = (p : ℝ)+(k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    ring
  rw [hpow] at hgamma
  have he : (∫ r in Set.Ioi (0 : ℝ), r^(p-1)*(Real.exp (-r^2/2)*r^k)) =
      (2 : ℝ)^(((p : ℝ)+(k : ℝ))/2)*(1/2)*Real.Gamma (((p : ℝ)+(k : ℝ))/2) := by
    convert hgamma using 1
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r => by
        dsimp only
        rw [Real.rpow_natCast, Real.rpow_two, pow_add]
        ring_nf
    · rw [show -((p : ℝ)+(k : ℝ))/2 = -(((p : ℝ)+(k : ℝ))/2) by ring,
        Real.rpow_neg_eq_inv_rpow]
      norm_num
  rw [he]
  ring


/-- Every nonnegative integer moment of the actual χ_p radius, in Gamma form. -/
theorem standardGaussian_norm_moment (hp : 0 < p) (k : ℕ) :
    (∫ z : E p, ‖z‖^k ∂stdGaussian (E p)) =
      (2 : ℝ)^((k : ℝ)/2)*Real.Gamma (((p : ℝ)+(k : ℝ))/2)/Real.Gamma ((p : ℝ)/2) := by
  let A := (Real.sqrt (2*Real.pi))⁻¹^p * (p : ℝ) *
    (gaussianLocationReference p).real (Metric.ball 0 1) / 2
  have hzero : A*(2 : ℝ)^((p : ℝ)/2)*Real.Gamma ((p : ℝ)/2) = 1 := by
    simpa [A] using (standardGaussian_norm_moment_radial hp 0).symm
  have hk : (∫ z : E p, ‖z‖^k ∂stdGaussian (E p)) =
      A*(2 : ℝ)^(((p : ℝ)+(k : ℝ))/2)*Real.Gamma (((p : ℝ)+(k : ℝ))/2) :=
    standardGaussian_norm_moment_radial hp k
  have hg : Real.Gamma ((p : ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have he : (2 : ℝ)^(((p : ℝ)+(k : ℝ))/2) =
      (2 : ℝ)^((p : ℝ)/2)*(2 : ℝ)^((k : ℝ)/2) := by
    rw [add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [hk, he]
  calc
    _ = (A*(2 : ℝ)^((p : ℝ)/2)*Real.Gamma ((p : ℝ)/2))*
        ((2 : ℝ)^((k : ℝ)/2)*Real.Gamma (((p : ℝ)+(k : ℝ))/2)/Real.Gamma ((p : ℝ)/2)) := by
      field_simp
    _ = _ := by rw [hzero, one_mul]

/-- The first χ_p moment used by the exact privacy constant. -/
theorem standardGaussian_norm_mean (hp : 0 < p) :
    (∫ z : E p, ‖z‖ ∂stdGaussian (E p)) =
      Real.sqrt 2*Real.Gamma (((p : ℝ)+1)/2)/Real.Gamma ((p : ℝ)/2) := by
  simpa only [pow_one, Nat.cast_one, ← Real.sqrt_eq_rpow] using
    standardGaussian_norm_moment hp 1


/-- The score in the actual dominated model retains spherical symmetry. -/
theorem gaussianLocationDQM_score_isSpherical (θ : Set.univ (α := E p)) {σ : ℝ} (hσ : 0 < σ) :
    ((gaussianLocationDQM p σ hσ).score θ).IsSpherical := by
  intro G
  change ProbabilityTheory.IdentDistrib (gaussianLocationScore θ.val σ hσ).toFun
    (fun x => G ((gaussianLocationScore θ.val σ hσ).toFun x))
    ((gaussianLocationReference p).withDensity (fun x => (gaussianLocationDensity θ.val σ x : ENNReal)))
    ((gaussianLocationReference p).withDensity (fun x => (gaussianLocationDensity θ.val σ x : ENNReal)))
  rw [gaussianLocationDensity_law θ.val hσ]
  exact gaussianLocationScore_isSpherical θ.val hσ G

/-- Exact second moment for the same dominated-model score. -/
theorem gaussianLocationDQM_score_secondMoment (θ : Set.univ (α := E p)) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, ‖((gaussianLocationDQM p σ hσ).score θ).toFun x‖^2
      ∂(gaussianLocationReference p).withDensity
        (fun x => ((gaussianLocationDQM p σ hσ).density θ.val x : ENNReal))) = σ⁻¹^2*(p : ℝ) := by
  change (∫ x, ‖(gaussianLocationScore θ.val σ hσ).toFun x‖^2
    ∂(gaussianLocationReference p).withDensity (fun x => (gaussianLocationDensity θ.val σ x : ENNReal))) = _
  rw [gaussianLocationDensity_law θ.val hσ]
  exact gaussianLocationScore_secondMoment θ.val hσ

end FormalDP
