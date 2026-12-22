import FormalDP.Probability.UniformInterval
import FormalDP.Statistics.Models.GaussianLocation
import FormalDP.Statistics.DQM.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Prior score identities for the two-level sign experiment. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace FormalDP

/-- The quadratic weight vanishes at both endpoints of the uniform half
interval, so its derivative transfers to any continuously differentiable
moment. -/
theorem uniformHalfLaw_weighted_derivative_eq {m m' : ℝ → ℝ}
    (hm : ∀ t, HasDerivAt m (m' t) t) (hm' : Continuous m') :
    (∫ t, (1 / 4 - t ^ 2) * m' t ∂uniformHalfLaw) =
      2 * ∫ t, t * m t ∂uniformHalfLaw := by
  let w := fun t : ℝ => 1 / 4 - t ^ 2
  let w' := fun t : ℝ => -2 * t
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hw' : Continuous w' := by dsimp [w']; fun_prop
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun t => (hm t).continuousAt
  have hdw (t : ℝ) : HasDerivAt w (w' t) t := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    simpa only [w, w', neg_mul] using h.const_sub (1 / 4 : ℝ)
  change (∫ t, w t * m' t ∂uniformHalfLaw) = _
  unfold uniformHalfLaw
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (μ := volume) (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    ← intervalIntegral.integral_of_le (μ := volume) (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-(1 / 2 : ℝ))) (b := (1 / 2 : ℝ)) hw.continuousOn hmc.continuousOn
    (fun t _ => hdw t) (fun t _ => hm t)
    (hw'.intervalIntegrable _ _) (hm'.intervalIntegrable _ _)
  have hw₁ : w (-(1 / 2 : ℝ)) = 0 := by norm_num [w]
  have hw₂ : w (1 / 2 : ℝ) = 0 := by norm_num [w]
  rw [hw₁, hw₂, zero_mul, zero_mul, sub_self] at hip
  have he : (fun t => w' t * m t) = fun t => (-2 : ℝ) * (t * m t) := by
    funext t
    unfold w'
    ring
  rw [hip, he, intervalIntegral.integral_const_mul]
  ring

/-- Conditional use of the same integration by parts, with the other
coordinates integrated against any fixed σ-finite probability experiment. -/
theorem uniformHalfLaw_weighted_derivative_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    {m m' : Ω → ℝ → ℝ} (hm : ∀ x t, HasDerivAt (m x) (m' x t) t)
    (hm' : ∀ x, Continuous (m' x))
    (hleft : Integrable (fun z : Ω × ℝ => (1 / 4 - z.2 ^ 2) * m' z.1 z.2)
      (μ.prod uniformHalfLaw))
    (hright : Integrable (fun z : Ω × ℝ => z.2 * m z.1 z.2)
      (μ.prod uniformHalfLaw)) :
    (∫ z : Ω × ℝ, (1 / 4 - z.2 ^ 2) * m' z.1 z.2 ∂μ.prod uniformHalfLaw) =
      2 * ∫ z : Ω × ℝ, z.2 * m z.1 z.2 ∂μ.prod uniformHalfLaw := by
  rw [integral_prod _ hleft, integral_prod _ hright, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => uniformHalfLaw_weighted_derivative_eq (hm x) (hm' x))

/-- Directional differentiation of Gaussian smoothing of an arbitrary
bounded measurable readout. The same standard-normal draw appears in
both the expectation and its Gaussian score pairing. -/
theorem gaussianShiftExpectation_hasDerivAt {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ h : E p) (t : ℝ) (f : E p → ℝ) (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) :
    HasDerivAt (fun s : ℝ => ∫ z : E p, f (θ + s • h + σ • z) ∂stdGaussian (E p))
      (∫ z : E p, f (θ + t • h + σ • z) * (σ⁻¹ * ⟪z,h⟫) ∂stdGaussian (E p)) t := by
  let M := gaussianLocationDQM p σ hσ
  let q : Set.univ (α := E p) := ⟨θ + t • h, mem_univ _⟩
  have hfμ : AEStronglyMeasurable f (gaussianLocationReference p) := hf.aestronglyMeasurable
  have hCμ : ∀ᵐ z ∂gaussianLocationReference p, ‖f z‖ ≤ C :=
    Filter.Eventually.of_forall hC
  have hd := M.boundedExpectation_hasFDerivAt f hfμ C hCμ q
  have hline : HasDerivAt (fun s : ℝ => θ + s • h) h t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const h).const_add θ
  have hdiff := hd.comp_hasDerivAt t hline
  rw [M.boundedTest_derivative_eq f hfμ C hCμ q h] at hdiff
  have htest (s : ℝ) :
      (∫ x, f x ∂(gaussianLocationReference p).withDensity
        (fun x => M.density (θ + s • h) x)) =
        ∫ z : E p, f (θ + s • h + σ • z) ∂stdGaussian (E p) := by
    rw [show (gaussianLocationReference p).withDensity (fun x => M.density (θ + s • h) x) =
      gaussianLocationLaw (θ + s • h) σ from
        gaussianLocationDQM_law ⟨θ + s • h, mem_univ _⟩ hσ,
      gaussianLocationLaw, integral_map (by fun_prop) hf.aestronglyMeasurable]
  have hscore :
      (∫ x, f x * ⟪(M.score q).toFun x,h⟫
        ∂(gaussianLocationReference p).withDensity (fun x => M.density q.val x)) =
      ∫ z : E p, f (θ + t • h + σ • z) * (σ⁻¹ * ⟪z,h⟫) ∂stdGaussian (E p) := by
    rw [show (M.score q).toFun = (gaussianLocationScore q.val σ hσ).toFun from
        gaussianLocationDQM_score q hσ,
      show (gaussianLocationReference p).withDensity (fun x => M.density q.val x) =
        (stdGaussian (E p)).map (fun z => q.val + σ • z) from gaussianLocationDQM_law q hσ]
    have hmeas : Measurable (gaussianLocationScore q.val σ hσ).toFun := by
      unfold gaussianLocationScore
      fun_prop
    have hprod : Measurable
      (fun x => f x * ⟪(gaussianLocationScore q.val σ hσ).toFun x,h⟫) :=
      hf.mul (hmeas.inner measurable_const)
    rw [integral_map (by fun_prop) hprod.aestronglyMeasurable]
    simp_rw [gaussianLocationScore_standardized q.val hσ, real_inner_smul_left]
    rfl
  rw [hscore] at hdiff
  change HasDerivAt (fun s : ℝ => ∫ x, f x ∂(gaussianLocationReference p).withDensity
    (fun x => M.density (θ + s • h) x)) _ t at hdiff
  rwa [funext htest] at hdiff

/-- Gaussian smoothing of a bounded measurable readout has a continuous
first derivative as the common location varies in a fixed direction. -/
theorem gaussianShiftExpectation_contDiff {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ h : E p) (f : E p → ℝ) (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) :
    ContDiff ℝ 1 (fun s : ℝ => ∫ z : E p, f (θ + s • h + σ • z) ∂stdGaussian (E p)) := by
  let M := gaussianLocationDQM p σ hσ
  have hfμ : AEStronglyMeasurable f (gaussianLocationReference p) := hf.aestronglyMeasurable
  have hCμ : ∀ᵐ z ∂gaussianLocationReference p, ‖f z‖ ≤ C :=
    Filter.Eventually.of_forall hC
  let R := boundedTestL1 f hfμ C hCμ
  have hreg : ContDiff ℝ 1 (fun s : ℝ => R (M.densityL1Map (θ + s • h))) :=
    (R.contDiff.comp (gaussianLocationDQM_densityL1_contDiff (p := p) hσ)).comp (by fun_prop)
  have htest (s : ℝ) : R (M.densityL1Map (θ + s • h)) =
      ∫ z : E p, f (θ + s • h + σ • z) ∂stdGaussian (E p) := by
    let q : Set.univ (α := E p) := ⟨θ + s • h, mem_univ _⟩
    change R (M.densityL1Map q.val) = _
    rw [M.boundedTest_density_eq f hfμ C hCμ,
      show (gaussianLocationReference p).withDensity (fun x => M.density q.val x) =
        gaussianLocationLaw q.val σ from gaussianLocationDQM_law q hσ, gaussianLocationLaw,
      integral_map (by fun_prop) hf.aestronglyMeasurable]
  rwa [funext htest] at hreg

/-- Integration by parts for a shared parameter under a uniform prior when
the readout depends on that parameter through Gaussian location shifts. -/
theorem uniformHalfLaw_gaussianShift_score_identity {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ h : E p) (f : E p → ℝ) (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ t : ℝ, (1 / 4 - t ^ 2) *
      (∫ z : E p, f (θ + t • h + σ • z) * (σ⁻¹ * ⟪z,h⟫) ∂stdGaussian (E p))
      ∂uniformHalfLaw) =
      2 * ∫ t : ℝ, t *
        (∫ z : E p, f (θ + t • h + σ • z) ∂stdGaussian (E p)) ∂uniformHalfLaw := by
  let g := fun t : ℝ => ∫ z : E p, f (θ + t • h + σ • z) ∂stdGaussian (E p)
  let g' := fun t : ℝ => ∫ z : E p,
    f (θ + t • h + σ • z) * (σ⁻¹ * ⟪z,h⟫) ∂stdGaussian (E p)
  have hg (t : ℝ) : HasDerivAt g (g' t) t :=
    gaussianShiftExpectation_hasDerivAt hσ θ h t f hf hC
  have hreg : ContDiff ℝ 1 g := gaussianShiftExpectation_contDiff hσ θ h f hf hC
  have hm : Continuous (deriv g) := hreg.continuous_deriv (by norm_num)
  have he : deriv g = g' := funext (fun t => (hg t).deriv)
  rw [he] at hm
  exact uniformHalfLaw_weighted_derivative_eq hg hm

/-- Simultaneously shifting all latent type parameters in one coordinate
gives the sum of the corresponding Gaussian type scores. -/
theorem gaussianSharedShiftExpectation_hasDerivAt {p : ℕ} (θ : E p)
    (t : ℝ) (f : E p → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    let u : E p := WithLp.toLp 2 (fun _ => (1 : ℝ))
    HasDerivAt (fun s : ℝ => ∫ z : E p, f (θ + s • u + z) ∂stdGaussian (E p))
      (∫ z : E p, f (θ + t • u + z) * (∑ j : Fin p, z j) ∂stdGaussian (E p)) t := by
  dsimp only
  let u : E p := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have he (z : E p) : ⟪z,u⟫ = ∑ j : Fin p, z j := by
    rw [PiLp.inner_apply]
    simp [u, RCLike.inner_apply]
  have h := gaussianShiftExpectation_hasDerivAt (σ := 1) zero_lt_one θ u t f hf hC
  simp_rw [one_smul, inv_one, one_mul, he] at h
  exact h

/-- The scalar common-shift derivative integrated against one coordinate
of the uniform prior, with all other columns held fixed. -/
theorem uniformHalfLaw_gaussianSharedShift_score_identity {p : ℕ} (θ : E p)
    (f : E p → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    let u : E p := WithLp.toLp 2 (fun _ => (1 : ℝ))
    (∫ t : ℝ, (1 / 4 - t ^ 2) *
      (∫ z : E p, f (θ + t • u + z) * (∑ j : Fin p, z j) ∂stdGaussian (E p))
      ∂uniformHalfLaw) =
      2 * ∫ t : ℝ, t * (∫ z : E p, f (θ + t • u + z) ∂stdGaussian (E p)) ∂uniformHalfLaw := by
  dsimp only
  let u : E p := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have he (z : E p) : ⟪z,u⟫ = ∑ j : Fin p, z j := by
    rw [PiLp.inner_apply]
    simp [u, RCLike.inner_apply]
  have h := uniformHalfLaw_gaussianShift_score_identity (σ := 1) zero_lt_one θ u f hf hC
  simp_rw [one_smul, inv_one, one_mul, he] at h
  exact h

/-- Centering the readout by a parameter-dependent scalar leaves the
shared Gaussian score unchanged. The right-hand side retains the
uncentered readout, as required for the correlation lower bound. -/
theorem uniformHalfLaw_gaussianSharedShift_centered_score_identity {p : ℕ} (θ : E p)
    (f : E p → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (b : ℝ → ℝ) :
    let u : E p := WithLp.toLp 2 (fun _ => (1 : ℝ))
    (∫ t : ℝ, (1 / 4 - t ^ 2) *
      (∫ z : E p, (f (θ + t • u + z) - b t) * (∑ j : Fin p, z j)
        ∂stdGaussian (E p)) ∂uniformHalfLaw) =
      2 * ∫ t : ℝ, t * (∫ z : E p, f (θ + t • u + z) ∂stdGaussian (E p)) ∂uniformHalfLaw := by
  dsimp only
  let u : E p := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let γ := stdGaussian (E p)
  let S : E p → ℝ := fun z => ∑ j : Fin p, z j
  have hS_eq : S = innerSL ℝ u := by
    funext z
    change S z = ⟪u,z⟫
    rw [real_inner_comm, PiLp.inner_apply]
    simp [S, u, RCLike.inner_apply]
  have hSi : Integrable S γ := by
    rw [hS_eq]
    exact ((IsGaussian.memLp_two_id (μ := γ)).continuousLinearMap_comp (innerSL ℝ u)).integrable
      (by norm_num)
  have hSzero : (∫ z, S z ∂γ) = 0 := by
    rw [hS_eq]
    exact integral_strongDual_stdGaussian _
  have hc (t : ℝ) :
      (∫ z, (f (θ + t • u + z) - b t) * S z ∂γ) = ∫ z, f (θ + t • u + z) * S z ∂γ := by
    simp_rw [sub_mul]
    rw [integral_sub, integral_const_mul, hSzero, mul_zero, sub_zero]
    · have hmeas : Measurable (fun z => f (θ + t • u + z)) := hf.comp (by fun_prop)
      simpa only [mul_comm] using hSi.bdd_mul (c := C) hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z => hC _))
    · exact hSi.const_mul _
  change (∫ t : ℝ, (1 / 4 - t ^ 2) *
      (∫ z : E p, (f (θ + t • u + z) - b t) * S z ∂γ) ∂uniformHalfLaw) = _
  simp_rw [hc]
  exact uniformHalfLaw_gaussianSharedShift_score_identity θ f hf hC

/-- Apply the centered one-coordinate identity conditionally, holding
arbitrary outer data fixed while the Gaussian column is integrated out. -/
theorem uniformHalfLaw_gaussianSharedShift_centered_score_identity_conditional
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (θ : Ω → E p) (f : Ω → E p → ℝ)
    (hf : ∀ ω, Measurable (f ω)) {C : ℝ} (hC : ∀ ω z, ‖f ω z‖ ≤ C)
    (b : Ω → ℝ → ℝ) :
    let u : E p := WithLp.toLp 2 (fun _ => (1 : ℝ))
    (∫ ω, ∫ t : ℝ, (1 / 4 - t ^ 2) *
      (∫ z : E p, (f ω (θ ω + t • u + z) - b ω t) * (∑ j : Fin p, z j)
        ∂stdGaussian (E p)) ∂uniformHalfLaw ∂μ) =
      2 * ∫ ω, ∫ t : ℝ, t *
        (∫ z : E p, f ω (θ ω + t • u + z) ∂stdGaussian (E p)) ∂uniformHalfLaw ∂μ := by
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω =>
    uniformHalfLaw_gaussianSharedShift_centered_score_identity (θ ω) (f ω) (hf ω)
      (hC ω) (b ω))

end FormalDP
