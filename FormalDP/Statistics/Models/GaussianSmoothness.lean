import FormalDP.Statistics.Models.GaussianLinearLocation
import FormalDP.Analysis.L2Differentiation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Second-order regularity of Gaussian location models

The actual square-root density map is C² in its fixed-reference L² space,
for isotropic Gaussian locations and every fixed invertible covariance factor.
Continuous bilinear multiplication gives the corresponding density L¹-C².
This verifies the smoothness required by the Gaussian-contrast application
following `thm:compact-regular-main`.

A wider Gaussian root dominates each first tangent's derivative uniformly
on a unit ball of centers. The finite-dimensional dominated L² criterion
then gives a genuine Fréchet derivative and its continuity. No pointwise
smoothness assertion is substituted for smoothness in L². Dimension zero
and every positive scale are retained.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

def gaussianRootLinear (σ : ℝ) (θ h x : E p) : ℝ :=
  Real.sqrt (gaussianLocationPDF θ σ x) * ⟪x-θ,h⟫
def gaussianRootLinearDerivative (σ : ℝ) (θ h x : E p) : E p →L[ℝ] ℝ :=
  Real.sqrt (gaussianLocationPDF θ σ x) •
    (((2*σ^2)⁻¹ * ⟪x-θ,h⟫) • innerSL ℝ (x-θ) - innerSL ℝ h)

theorem gaussianRootLinear_hasFDerivAt {σ : ℝ} (hσ : 0 < σ) (θ h x : E p) :
    HasFDerivAt (fun t => gaussianRootLinear σ t h x)
      (gaussianRootLinearDerivative σ θ h x) θ := by
  have hi : HasFDerivAt (fun t : E p => ⟪x-t,h⟫) (-innerSL ℝ h) θ := by
    have he := (innerSL ℝ h).hasFDerivAt.comp θ ((hasFDerivAt_const x θ).sub (hasFDerivAt_id θ))
    convert! he using 1
    · funext t; exact real_inner_comm _ _
    · ext v; simp
  have he := (gaussianLocationSqrtPDF_hasFDerivAt θ hσ x).mul hi
  convert! he using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [gaussianRootLinearDerivative, smul_apply, sub_apply, innerSL_apply_apply,
    add_apply, neg_apply, smul_eq_mul]
  simp only [gaussianLocationScore, inner_smul_left, starRingEnd_apply, star_trivial]
  ring

theorem gaussianRootLinearDerivative_norm_le {σ : ℝ} (hσ : 0 < σ) (θ h x : E p) :
    ‖gaussianRootLinearDerivative σ θ h x‖ ≤
      Real.sqrt (gaussianLocationPDF θ σ x) * ‖h‖ * (1+(2*σ^2)⁻¹*‖x-θ‖^2) := by
  rw [gaussianRootLinearDerivative, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans
  rw [norm_smul, innerSL_apply_norm, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2*σ^2)⁻¹)]
  have hi := abs_real_inner_le_norm (x-θ) h
  calc
    _ ≤ Real.sqrt (gaussianLocationPDF θ σ x) *
        ((2*σ^2)⁻¹*(‖x-θ‖*‖h‖)*‖x-θ‖+‖h‖) := by
      gcongr
    _ = _ := by ring

/-- A polynomial Gaussian derivative is dominated by a wider Gaussian root,
uniformly for centers in a unit ball. -/
theorem gaussianRootLinearDerivative_local_bound {σ : ℝ} (hσ : 0 < σ)
    (θ u h x : E p) (hu : ‖u-θ‖ ≤ 1) :
    ‖gaussianRootLinearDerivative σ u h x‖ ≤
      (4 * ‖h‖ * Real.exp ((8*σ^2)⁻¹) *
        (Real.sqrt ((Real.sqrt (2*Real.pi*σ^2))⁻¹^p) /
          Real.sqrt ((Real.sqrt (2*Real.pi*(2*σ)^2))⁻¹^p))) *
      Real.sqrt (gaussianLocationPDF θ (2*σ) x) := by
  let z := ‖x-u‖^2/(8*σ^2)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hp := Real.add_one_le_exp z
  have hpoly : 1+(2*σ^2)⁻¹*‖x-u‖^2 ≤ 4*Real.exp z := by
    have he : (2*σ^2)⁻¹*‖x-u‖^2 = 4*z := by dsimp [z]; ring
    rw [he]; linarith
  have hn : ‖x-θ‖ ≤ ‖x-u‖+1 := by
    have he : x-θ = (x-u)+(u-θ) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_right hu _)
  have hn2 : ‖x-θ‖^2 ≤ 2*‖x-u‖^2+2 := by
    nlinarith [sq_nonneg (‖x-u‖-1),
      mul_self_le_mul_self (norm_nonneg (x-θ)) hn]
  have hex : -z ≤ (8*σ^2)⁻¹-‖x-θ‖^2/(16*σ^2) := by
    dsimp [z]
    field_simp
    nlinarith
  have hwide := Real.exp_le_exp.mpr hex
  have hc : 0 < Real.sqrt ((Real.sqrt (2*Real.pi*(2*σ)^2))⁻¹^p) := by positivity
  calc
    _ ≤ Real.sqrt (gaussianLocationPDF u σ x)*‖h‖*(1+(2*σ^2)⁻¹*‖x-u‖^2) :=
      gaussianRootLinearDerivative_norm_le hσ u h x
    _ ≤ Real.sqrt (gaussianLocationPDF u σ x)*‖h‖*(4*Real.exp z) := by gcongr
    _ = 4*‖h‖*Real.sqrt ((Real.sqrt (2*Real.pi*σ^2))⁻¹^p)*Real.exp (-z) := by
      rw [gaussianLocationSqrtPDF_eq_radial u σ]
      have he : -‖x-u‖^2/(4*σ^2) = -z-z := by dsimp [z]; ring
      rw [he, Real.exp_sub, Real.exp_neg]
      field_simp
    _ ≤ 4*‖h‖*Real.sqrt ((Real.sqrt (2*Real.pi*σ^2))⁻¹^p)*
        Real.exp ((8*σ^2)⁻¹-‖x-θ‖^2/(16*σ^2)) := by gcongr
    _ = _ := by
      rw [gaussianLocationSqrtPDF_eq_radial θ (2*σ), Real.exp_sub]
      have he : -‖x-θ‖^2/(4*(2*σ)^2) = - (‖x-θ‖^2/(16*σ^2)) := by ring
      rw [he, Real.exp_neg]
      field_simp

/-- One fixed-center L² envelope for the entire neighboring derivative family. -/
def gaussianRootLinearEnvelope (σ : ℝ) (θ h x : E p) : ℝ :=
  (4 * ‖h‖ * Real.exp ((8*σ^2)⁻¹) *
    (Real.sqrt ((Real.sqrt (2*Real.pi*σ^2))⁻¹^p) /
      Real.sqrt ((Real.sqrt (2*Real.pi*(2*σ)^2))⁻¹^p))) *
  Real.sqrt (gaussianLocationPDF θ (2*σ) x)

theorem gaussianRootLinearEnvelope_memLp {σ : ℝ} (hσ : 0 < σ) (θ h : E p) :
    MemLp (gaussianRootLinearEnvelope σ θ h) 2 (gaussianLocationReference p) :=
  (gaussianLocationSqrtPDF_memLp θ (by positivity : 0 < 2*σ)).const_mul _

theorem gaussianRootLinear_memLp {σ : ℝ} (hσ : 0 < σ) (θ h : E p) :
    MemLp (gaussianRootLinear σ θ h) 2 (gaussianLocationReference p) := by
  have hm := (gaussianLocationSqrtTangent_memLp θ hσ h).const_mul (2*σ^2)
  convert! hm using 1
  funext x
  simp only [gaussianRootLinear, gaussianLocationScore, inner_smul_left,
    starRingEnd_apply, star_trivial]
  field_simp

def gaussianRootLinearFamily (σ : ℝ) (hσ : 0 < σ) (h : E p) :
    DominatedL2Family (gaussianLocationReference p) p where
  value θ := gaussianRootLinear σ θ h
  tangent θ x := gaussianRootLinearDerivative σ θ h x
  value_memLp θ := gaussianRootLinear_memLp hσ θ h
  tangent_memLp θ v := by
    apply ((gaussianRootLinearEnvelope_memLp hσ θ h).const_mul ‖v‖).mono'
    · simp only [gaussianRootLinearDerivative, smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul]
      apply Measurable.aestronglyMeasurable
      have hp := (gaussianLocationPDF_measurable θ σ).sqrt
      fun_prop
    · filter_upwards [] with x
      have hb := gaussianRootLinearDerivative_local_bound hσ θ θ h x (by simp)
      have hh := ((gaussianRootLinearDerivative σ θ h x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
      simpa only [gaussianRootLinearEnvelope, mul_comm] using hh
  hasFDeriv := Filter.Eventually.of_forall fun x θ => gaussianRootLinear_hasFDerivAt hσ θ h x
  tangent_continuous := by
    filter_upwards [] with x
    have hp := (gaussianLocationPDF_contDiff σ x 1).continuous.sqrt
    unfold gaussianRootLinearDerivative
    fun_prop
  local_bound θ := ⟨1, by norm_num, gaussianRootLinearEnvelope σ θ h,
    gaussianRootLinearEnvelope_memLp hσ θ h,
    Filter.Eventually.of_forall fun x u hu => gaussianRootLinearDerivative_local_bound hσ θ u h x hu⟩

/-- The actual L² tangent, not only its pointwise representative, is C¹ in its center. -/
theorem gaussianLocationSqrtDerivative_apply_contDiff_one {σ : ℝ} (hσ : 0 < σ) (h : E p) :
    ContDiff ℝ 1 (fun θ => gaussianLocationSqrtDerivative θ σ hσ h) := by
  let F := gaussianRootLinearFamily σ hσ h
  have he : (fun θ => gaussianLocationSqrtDerivative θ σ hσ h) =
      (fun θ => (2*σ^2)⁻¹ • F.toLp θ) := by
    funext θ
    apply Lp.ext
    filter_upwards [gaussianLocationSqrtDerivative_coe θ hσ h,
      Lp.coeFn_smul (2*σ^2)⁻¹ (F.toLp θ), F.toLp_coe θ] with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [h1, h2, h3]
    simp only [F, gaussianRootLinearFamily, gaussianRootLinear, gaussianLocationSqrtTangent,
      gaussianLocationScore, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  rw [he]
  exact F.contDiff.const_smul _

/-- Twice continuously Fréchet differentiable in the actual reference L² space. -/
theorem gaussianLocationSqrtMap_contDiff_two {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 2 (gaussianLocationSqrtMap (p := p) σ hσ) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_fderiv_apply]
  refine ⟨fun θ => (gaussianLocationSqrtMap_hasFDerivAt θ hσ).differentiableAt, by norm_num, ?_⟩
  intro h
  simp_rw [(gaussianLocationSqrtMap_hasFDerivAt _ hσ).fderiv]
  exact gaussianLocationSqrtDerivative_apply_contDiff_one hσ h

/-- The normalized Gaussian density is C² in L¹ on its original reference measure. -/
theorem gaussianLocationDQM_densityL1_contDiff_two {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 2 (gaussianLocationDQM p σ hσ).densityL1Map := by
  change ContDiff ℝ 2 (fun θ : E p => l2MultiplyL1
    (gaussianLocationSqrtMap σ hσ θ) (gaussianLocationSqrtMap σ hσ θ))
  exact l2MultiplyL1.isBoundedBilinearMap.contDiff.comp
    ((gaussianLocationSqrtMap_contDiff_two hσ).prodMk (gaussianLocationSqrtMap_contDiff_two hσ))

/-- Fixed invertible whitening preserves the actual root's C² regularity. -/
theorem gaussianLinearLocationDQM_sqrtDensity_contDiff_two (B : E p ≃L[ℝ] E p) :
    ContDiff ℝ 2 (gaussianLinearLocationDQM B).sqrtDensityMap := by
  change ContDiff ℝ 2 (fun θ => DQMDensityModel.reindexL2
    B.symm.toHomeomorph.toMeasurableEquiv (gaussianLinearLocationReference_preserving B)
      (gaussianLocationSqrtMap 1 (by norm_num) (B.symm θ)))
  exact (DQMDensityModel.reindexL2 _ _).contDiff.comp
    ((gaussianLocationSqrtMap_contDiff_two (by norm_num : (0 : ℝ) < 1)).comp B.symm.contDiff)

set_option maxHeartbeats 800000 in
/-- Every known positive definite covariance has an actual L¹-C² density map. -/
theorem gaussianLinearLocationDQM_densityL1_contDiff_two (B : E p ≃L[ℝ] E p) :
    ContDiff ℝ 2 (gaussianLinearLocationDQM B).densityL1Map := by
  change ContDiff ℝ 2 (fun θ => l2MultiplyL1
    ((gaussianLinearLocationDQM B).sqrtDensityMap θ)
    ((gaussianLinearLocationDQM B).sqrtDensityMap θ))
  exact l2MultiplyL1.isBoundedBilinearMap.contDiff.comp
    ((gaussianLinearLocationDQM_sqrtDensity_contDiff_two B).prodMk
      (gaussianLinearLocationDQM_sqrtDensity_contDiff_two B))
end FormalDP
