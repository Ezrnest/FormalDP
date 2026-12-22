import FormalDP.Probability.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Positivity of the Gaussian-smoothed hyperbolic tangent on a bounded prior interval. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace FormalDP

/-- The location mean of the hyperbolic tangent under standard normal noise. -/
def standardNormalTanhMean (u : ℝ) : ℝ :=
  ∫ z : ℝ, Real.tanh (u+z) ∂gaussianReal 0 1

private theorem tanh_hasDerivAt_inv_cosh_sq (x : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh x)^2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq] at h
  rw [show Real.tanh = (fun u => Real.sinh u / Real.cosh u) from
    funext Real.tanh_eq_sinh_div_cosh]
  exact h

private theorem tanh_differentiable : Differentiable ℝ Real.tanh :=
  fun x => (tanh_hasDerivAt_inv_cosh_sq x).differentiableAt

private theorem tanh_monotone : Monotone Real.tanh := by
  apply monotone_of_deriv_nonneg tanh_differentiable
  intro x
  rw [(tanh_hasDerivAt_inv_cosh_sq x).deriv]
  positivity

private theorem integrable_standardNormal_tanh_shift (u : ℝ) :
    Integrable (fun z : ℝ => Real.tanh (u+z)) (gaussianReal 0 1) :=
  (integrable_const (1:ℝ)).mono'
    (tanh_differentiable.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun z => (Real.abs_tanh_lt_one (u+z)).le)

/-- The same centered symmetric Gaussian makes the smoothed coefficient odd. -/
theorem standardNormalTanhMean_neg (u : ℝ) :
    standardNormalTanhMean (-u) = -standardNormalTanhMean u := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  unfold standardNormalTanhMean
  calc
    _ = ∫ z : ℝ, Real.tanh (-u+z) ∂((gaussianReal 0 1).map (fun z : ℝ => -z)) := by rw [hmap]
    _ = ∫ z : ℝ, Real.tanh (-u + -z) ∂gaussianReal 0 1 :=
      integral_map measurable_neg.aemeasurable
        (tanh_differentiable.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    _ = _ := by simp_rw [← neg_add, Real.tanh_neg, integral_neg]

private theorem standardNormal_centralMass_pos :
    0 < (gaussianReal 0 1).real (Icc (-1:ℝ) 1) := by
  let S := Icc (-1:ℝ) 1
  have hV : volume S ≠ 0 := by norm_num [S, Real.volume_Icc]
  have hN : gaussianReal 0 1 S ≠ 0 := fun h =>
    hV (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0) h)
  exact ENNReal.toReal_pos hN (measure_ne_top _ _)

private theorem tanh_secant_on_Icc {x y : ℝ}
    (hx : x ∈ Icc (-2:ℝ) 2) (hy : y ∈ Icc (-2:ℝ) 2) (hxy : x ≤ y) :
    (1/(Real.cosh 2)^2)*(y-x) ≤ Real.tanh y - Real.tanh x := by
  apply (convex_Icc (-2:ℝ) 2).mul_sub_le_image_sub_of_le_deriv
    tanh_differentiable.continuous.continuousOn tanh_differentiable.differentiableOn _ x hx y hy hxy
  intro z hz
  change z ∈ interior (Icc (-2:ℝ) 2) at hz
  have hz' := interior_subset hz
  have habs : |z| ≤ (2:ℝ) := abs_le.mpr hz'
  have hc : Real.cosh z ≤ Real.cosh 2 := Real.cosh_le_cosh.mpr (by simpa using habs)
  rw [(tanh_hasDerivAt_inv_cosh_sq z).deriv]
  exact one_div_le_one_div_of_le (sq_pos_of_pos (Real.cosh_pos z))
    ((sq_le_sq₀ (Real.cosh_pos z).le (Real.cosh_pos 2).le).mpr hc)

/-- A universal lower bound for the coordinate correlation used in the Gaussian
type prior of the high-dimensional score proof. -/
theorem exists_standardNormalTanhMean_mul_lower :
    ∃ c > (0:ℝ), ∀ u : ℝ, |u| ≤ 1/2 → c*u^2 ≤ u*standardNormalTanhMean u := by
  let ν := gaussianReal 0 1
  let S := Icc (-1:ℝ) 1
  let m := ν.real S
  let k := 1/(Real.cosh 2)^2
  let c := m*k
  have hk : 0 < k := by unfold k; positivity
  have hm : 0 < m := standardNormal_centralMass_pos
  have hc : 0 < c := mul_pos hm hk
  have h0 : standardNormalTanhMean 0 = 0 := by
    have h := standardNormalTanhMean_neg 0
    rw [neg_zero] at h
    linarith
  have hplus (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) : c*u ≤ standardNormalTanhMean u := by
    let g (z : ℝ) := Real.tanh (u+z) - Real.tanh z
    have hg : Integrable g ν :=
      (integrable_standardNormal_tanh_shift u).sub (by simpa using integrable_standardNormal_tanh_shift 0)
    have hg0 (z : ℝ) : 0 ≤ g z :=
      sub_nonneg.mpr (tanh_monotone (by linarith only [hu]))
    have hlow (z : ℝ) (hz : z ∈ S) : k*u ≤ g z := by
      have hz' : z ∈ Icc (-2:ℝ) 2 := ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
      have huz : u+z ∈ Icc (-2:ℝ) 2 :=
        ⟨by linarith only [hu,hz.1], by linarith only [hu',hz.2]⟩
      have hs := tanh_secant_on_Icc hz' huz (by linarith only [hu])
      exact (show k*u = k*(u+z-z) by ring).trans_le hs
    calc
      _ = ∫ z in S, k*u ∂ν := by rw [setIntegral_const, smul_eq_mul]; exact mul_assoc _ _ _
      _ ≤ ∫ z in S, g z ∂ν :=
        setIntegral_mono_on integrableOn_const hg.integrableOn measurableSet_Icc hlow
      _ ≤ ∫ z, g z ∂ν :=
        integral_mono_measure Measure.restrict_le_self (ae_of_all _ hg0) hg
      _ = _ := by
        rw [integral_sub (integrable_standardNormal_tanh_shift u)
          (by simpa using integrable_standardNormal_tanh_shift 0)]
        have he : (∫ z : ℝ, Real.tanh z ∂ν) = 0 := by simpa [standardNormalTanhMean, ν] using h0
        rw [he, sub_zero]
        rfl
  refine ⟨c,hc,?_⟩
  intro u hu
  rcases le_total 0 u with h | h
  · have ha := hplus u h ((le_abs_self u).trans hu)
    nlinarith only [mul_le_mul_of_nonneg_left ha h]
  · have hpos := neg_nonneg.mpr h
    have ha := hplus (-u) hpos ((neg_le_abs u).trans hu)
    have hb := mul_le_mul_of_nonneg_left ha hpos
    rw [standardNormalTanhMean_neg] at hb
    nlinarith only [hb]


/-- The smoothed coefficient is continuous, uniformly dominated by one
in its defining Gaussian integral. -/
theorem continuous_standardNormalTanhMean : Continuous standardNormalTanhMean := by
  unfold standardNormalTanhMean
  refine continuous_of_dominated (bound := fun _ => (1:ℝ))
    (fun u => (integrable_standardNormal_tanh_shift u).aestronglyMeasurable)
    (fun u => ae_of_all _ (fun z => (Real.abs_tanh_lt_one (u+z)).le))
    (integrable_const _) ?_
  exact ae_of_all _ (fun z => tanh_differentiable.continuous.comp (continuous_id.add continuous_const))

/-- Under the uniform prior on the interval of length one, the coordinate
correlation is positive. The second moment is exactly one twelfth. -/
theorem standardNormalTanhMean_prior_correlation_pos :
    0 < ∫ u in Icc (-(1/2):ℝ) (1/2), u * standardNormalTanhMean u := by
  let S := Icc (-(1/2):ℝ) (1/2)
  obtain ⟨c, hc, hlo⟩ := exists_standardNormalTanhMean_mul_lower
  have hsq : (∫ u in S, u^2) = (1/12:ℝ) := by
    unfold S
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2),
      integral_pow]
    norm_num
  have hL : IntegrableOn (fun u : ℝ => c*u^2) S :=
    (show Continuous (fun u : ℝ => c*u^2) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have hR : IntegrableOn (fun u : ℝ => u * standardNormalTanhMean u) S :=
    (continuous_id.mul continuous_standardNormalTanhMean).continuousOn.integrableOn_compact isCompact_Icc
  have h := setIntegral_mono_on hL hR measurableSet_Icc (fun u hu => hlo u (abs_le.mpr hu))
  rw [integral_const_mul, hsq] at h
  exact (by positivity : 0 < c*(1/12:ℝ)).trans_le h

end FormalDP
