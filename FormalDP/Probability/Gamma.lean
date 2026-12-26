import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
# Gamma moments and centered absolute moments

All statements concern Mathlib's actual Gamma measure, parametrized by
shape and rate. The centered absolute moment is the integration-by-parts
calculation used in `subsec:1d-models` and `tab:exact-constants`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP

theorem gammaPDFReal_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, gammaPDFReal a r x) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (gammaPDFReal_nonneg ha hr)) (by fun_prop)]
  change (∫⁻ x, gammaPDF a r x).toReal = 1
  rw [lintegral_gammaPDF_eq_one ha hr]
  simp

theorem gammaPDFReal_integrable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) :=
  integrable_of_integral_eq_one (gammaPDFReal_integral ha hr)

/-- Integration against the actual Gamma law in the Lebesgue reference. -/
theorem gamma_integral_density {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure a r) = ∫ x, gammaPDFReal a r x * f x := by
  change (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (gammaPDFReal a r x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal a r).ennreal_ofReal) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]

theorem gamma_integrable_density_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (f : ℝ → ℝ) :
    Integrable f (gammaMeasure a r) ↔ Integrable (fun x => gammaPDFReal a r x * f x) := by
  change Integrable f (volume.withDensity (fun x => ENNReal.ofReal (gammaPDFReal a r x))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul'
    ((measurable_gammaPDFReal a r).ennreal_ofReal) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]

/-- Size bias increases the shape by one, with the rate unchanged. -/
theorem gammaPDFReal_mul_ae {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (fun x => gammaPDFReal a r x * x) =ᵐ[volume]
      fun x => (a/r) * gammaPDFReal (a+1) r x := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  by_cases hp : 0 < x
  · simp only [gammaPDFReal, ite_eq_left hp.le, Real.Gamma_add_one ha.ne',
      Real.rpow_add hr, Real.rpow_one, add_sub_cancel_right]
    rw [Real.rpow_sub_one hx]
    field_simp
  · have hn : ¬0 ≤ x := not_le.mpr (lt_of_le_of_ne (le_of_not_gt hp) hx)
    simp [gammaPDFReal, hn]

/-- The size-bias identity for arbitrary integrable tests. -/
theorem gamma_integrable_mul_of_shift {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : Integrable f (gammaMeasure (a+1) r)) :
    Integrable (fun x => x * f x) (gammaMeasure a r) := by
  rw [gamma_integrable_density_iff ha hr]
  have hi := (gamma_integrable_density_iff (by linarith : 0 < a+1) hr f).mp hf
  apply (hi.const_mul (a/r)).congr
  filter_upwards [gammaPDFReal_mul_ae ha hr] with x hx
  nlinarith only [congrArg (fun z : ℝ => z * f x) hx]

theorem gamma_integral_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, x * f x ∂gammaMeasure a r) = (a/r) * ∫ x, f x ∂gammaMeasure (a+1) r := by
  rw [gamma_integral_density ha hr, gamma_integral_density (by linarith : 0 < a+1) hr,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [gammaPDFReal_mul_ae ha hr] with x hx
  nlinarith only [congrArg (fun z : ℝ => z * f x) hx]

theorem gamma_integrable_id {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (gammaMeasure a r) := by
  letI := isProbabilityMeasure_gammaMeasure (by linarith : 0 < a+1) hr
  simpa only [mul_one] using gamma_integrable_mul_of_shift ha hr (integrable_const (1 : ℝ))

theorem gamma_integral_id {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, x ∂gammaMeasure a r) = a/r := by
  letI := isProbabilityMeasure_gammaMeasure (by linarith : 0 < a+1) hr
  simpa using gamma_integral_mul ha hr (fun _ => (1 : ℝ))

theorem gamma_integrable_sq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x^2) (gammaMeasure a r) := by
  simpa only [pow_two] using gamma_integrable_mul_of_shift ha hr
    (gamma_integrable_id (by linarith : 0 < a+1) hr)

theorem gamma_integral_sq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, x^2 ∂gammaMeasure a r) = a*(a+1)/r^2 := by
  simp_rw [pow_two, gamma_integral_mul ha hr (fun x => x),
    gamma_integral_id (by linarith : 0 < a+1) hr]
  ring

theorem gamma_memLp_two {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MemLp (fun x : ℝ => x) 2 (gammaMeasure a r) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr (gamma_integrable_sq ha hr)

theorem gamma_integral_centered_sq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, (x-a/r)^2 ∂gammaMeasure a r) = a/r^2 := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  have he (x : ℝ) : (x-a/r)^2 = x^2 - 2*(a/r)*x + (a/r)^2 := by ring
  simp_rw [he]
  have hi : Integrable (fun x : ℝ => x^2 - 2*(a/r)*x) (gammaMeasure a r) :=
    (gamma_integrable_sq ha hr).sub ((gamma_integrable_id ha hr).const_mul (2*(a/r)))
  rw [integral_add hi (integrable_const ((a/r)^2)),
    integral_sub (gamma_integrable_sq ha hr) ((gamma_integrable_id ha hr).const_mul (2*(a/r))),
    integral_const_mul, gamma_integral_sq ha hr, gamma_integral_id ha hr]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- The exact antiderivative for the centered Gamma upper tail. -/
theorem gamma_centeredTail_hasDerivAt {a r x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(r^a/(r*Real.Gamma a)) *
      (t^a * Real.exp (-(r*t)))) (gammaPDFReal a r x * (x-a/r)) x := by
  have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')
  have he := (((hasDerivAt_id x).const_mul r).neg).exp
  have hd := (hp.mul he).const_mul (-(r^a/(r*Real.Gamma a)))
  have hxpow : x^a = x^(a-1)*x := by rw [Real.rpow_sub_one hx.ne']; field_simp
  convert! hd using 1
  simp only [gammaPDFReal, ite_eq_left hx.le, id_eq, Pi.neg_apply]
  rw [hxpow]
  field_simp
  ring

/-- Positive centered first moment under the actual Gamma law. -/
theorem gamma_integral_centered_posPart {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, max (x-a/r) 0 ∂gammaMeasure a r) =
      a^a * Real.exp (-a)/(r*Real.Gamma a) := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  have hc : Integrable (fun x : ℝ => x-a/r) (gammaMeasure a r) :=
    (gamma_integrable_id ha hr).sub (integrable_const _)
  have hd := (gamma_integrable_density_iff ha hr _).mp hc
  have ht : Tendsto (fun t : ℝ => -(r^a/(r*Real.Gamma a)) *
      (t^a * Real.exp (-(r*t)))) atTop (𝓝 0) := by
    simpa only [neg_mul, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a r hr).const_mul
        (-(r^a/(r*Real.Gamma a)))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (hx : x ∈ Ici (a/r)) => gamma_centeredTail_hasDerivAt ha hr
      ((div_pos ha hr).trans_le hx)) hd.integrableOn ht
  rw [gamma_integral_density ha hr]
  have hsplit : (∫ x, gammaPDFReal a r x * max (x-a/r) 0) =
      ∫ x in Ioi (a/r), gammaPDFReal a r x * (x-a/r) := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : a/r < x
      · simp [hx, max_eq_left (sub_nonneg.mpr hx.le)]
      · simp [hx, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
  rw [hsplit, hFTC, zero_sub, neg_mul, neg_neg,
    Real.div_rpow ha.le hr.le]
  have har : r*(a/r) = a := by field_simp
  rw [har]
  field_simp [(Real.rpow_pos_of_pos hr a).ne']

/-- The manuscript's Gamma absolute-moment identity, in rate coordinates. -/
theorem gamma_integral_centered_abs {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, |x-a/r| ∂gammaMeasure a r) =
      2*a^a * Real.exp (-a)/(r*Real.Gamma a) := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  have hc : Integrable (fun x : ℝ => x-a/r) (gammaMeasure a r) :=
    (gamma_integrable_id ha hr).sub (integrable_const _)
  have hp : Integrable (fun x : ℝ => max (x-a/r) 0) (gammaMeasure a r) :=
    hc.norm.mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have he (x : ℝ) : |x| = 2*max x 0-x := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, max_eq_left hx]; ring
    · rw [abs_of_neg (lt_of_not_ge hx), max_eq_right (le_of_not_ge hx)]; ring
  simp_rw [he]
  rw [integral_sub (hp.const_mul 2) hc, integral_const_mul,
    gamma_integral_centered_posPart ha hr,
    integral_sub (gamma_integrable_id ha hr) (integrable_const _), gamma_integral_id ha hr]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- The rate-one formula appearing literally in the manuscript. -/
theorem gamma_integral_abs_sub_shape {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, |x-a| ∂gammaMeasure a 1) =
      2*a^a * Real.exp (-a)/Real.Gamma a := by
  simpa using gamma_integral_centered_abs ha (by norm_num : (0 : ℝ) < 1)

end FormalDP
