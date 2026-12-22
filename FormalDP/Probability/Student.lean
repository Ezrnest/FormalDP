import FormalDP.Probability.Spherical
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Student location laws and weighted radial moments

The actual normalized p-dimensional Student density is constructed for every
p > 0, degree ν > 0 and scale σ > 0. A beta change of variables proves its
Gamma normalizer and the weighted radial moments used by the location score.
The moment range is -p < q < ν + 2k; k = 0 gives ordinary radial moments.
Translation and orthogonal invariance are properties of this same law.
This module proves sufficiency of the stated moment range, not its converse.
Score, Fisher information, DQM and efficiency belong to higher layers.
Manuscript: `tab:exact-constants`, `subsubsec:spherical-location-models`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

private theorem integral_beta_weight {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ x : ℝ in Ioo 0 1, x^(u-1)*(1-x)^(v-1)) =
      Real.Gamma u*Real.Gamma v/Real.Gamma (u+v) := by
  change _ = beta u v
  rw [beta_eq_betaIntegralReal u v hu hv, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  change _ = RCLike.re (∫ x : ℝ in Ioo 0 1, (x : ℂ)^((u : ℂ)-1)*(1-(x : ℂ))^((v : ℂ)-1))
  rw [← integral_re]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have he : (x : ℂ)^((u : ℂ)-1)*(1-(x : ℂ))^((v : ℂ)-1) =
        ((x^(u-1)*(1-x)^(v-1) : ℝ) : ℂ) := by
      norm_cast
      rw [← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
      norm_cast
    dsimp only
    change _ = Complex.re _
    rw [he, Complex.ofReal_re]
  · have hi := Complex.betaIntegral_convergent (u := (u : ℂ)) (v := (v : ℂ))
      (by simpa using hu) (by simpa using hv)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi
    exact hi.mono_set Ioo_subset_Ioc_self

private theorem odds_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => t/(1-t)) ((1-x)^(-2 : ℝ)) x := by
  have hn : 1-x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
  convert! (hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hn using 1
  rw [Real.rpow_neg (sub_nonneg.mpr hx.2.le), Real.rpow_two]
  simp

private theorem odds_image : (fun t : ℝ => t/(1-t)) '' Ioo 0 1 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro hy
    have hy' : 0 < y := hy
    have hn : 0 < 1+y := by linarith
    refine ⟨y/(1+y), ⟨div_pos hy' hn, (div_lt_one hn).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring

private theorem odds_injOn : Set.InjOn (fun t : ℝ => t/(1-t)) (Ioo 0 1) := by
  intro x hx y hy he
  have hxn : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hyn : 1-y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hh := (div_eq_div_iff hxn hyn).mp he
  nlinarith

/-- The positive-axis beta integral in a form suited to radial Student laws. -/
theorem integral_rpow_one_add_rpow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ r : ℝ in Ioi 0, r^(u-1)*(1+r)^(-(u+v))) =
      Real.Gamma u*Real.Gamma v/Real.Gamma (u+v) := by
  rw [← odds_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (odds_deriv hx).hasDerivWithinAt) odds_injOn]
  calc
    _ = ∫ x : ℝ in Ioo 0 1, x^(u-1)*(1-x)^(v-1) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have h1 : 0 < 1-x := sub_pos.mpr hx.2
      have he : 1+x/(1-x) = (1-x)⁻¹ := by field_simp; ring
      dsimp only
      rw [smul_eq_mul, abs_of_pos (Real.rpow_pos_of_pos h1 (-2)), he,
        Real.div_rpow hx.1.le h1.le, Real.inv_rpow h1.le,
        ← Real.rpow_neg h1.le, div_eq_mul_inv, ← Real.rpow_neg h1.le]
      rw [mul_left_comm, mul_assoc, ← Real.rpow_add h1, ← Real.rpow_add h1]
      congr 2
      ring
    _ = _ := integral_beta_weight hu hv

/-- Squared-radius beta integral, with the exact origin and tail conditions. -/
theorem integral_rpow_one_add_sq_rpow {q a : ℝ} (hq : -1 < q) (ha : (q+1)/2 < a) :
    (∫ r : ℝ in Ioi 0, r^q*(1+r^2)^(-a)) =
      (1/2 : ℝ)*Real.Gamma ((q+1)/2)*Real.Gamma (a-(q+1)/2)/Real.Gamma a := by
  calc
    _ = ∫ r : ℝ in Ioi 0, ((1/2 : ℝ)*r^((1/2 : ℝ)-1))*
        ((r^(1/2 : ℝ))^q*(1+(r^(1/2 : ℝ))^2)^(-a)) := by
      convert! (integral_comp_rpow_Ioi_of_pos
        (g := fun r : ℝ => r^q*(1+r^2)^(-a)) (by norm_num : (0 : ℝ) < 1/2)).symm using 1
    _ = (1/2 : ℝ) * ∫ r : ℝ in Ioi 0, r^((q+1)/2-1)*(1+r)^(-a) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have he : (r^(1/2 : ℝ))^2 = r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        norm_num
      dsimp only
      rw [he, ← Real.rpow_mul hr.le]
      rw [mul_assoc, ← mul_assoc (r^((1/2 : ℝ)-1)), ← Real.rpow_add hr]
      congr 2
      ring
    _ = _ := by
      have he := integral_rpow_one_add_rpow (by linarith : 0 < (q+1)/2) (sub_pos.mpr ha)
      rw [show (q+1)/2+(a-(q+1)/2) = a by ring] at he
      rw [he]
      ring

/-- Arbitrary positive scale in the radial beta integral. -/
theorem integral_rpow_one_add_div_sq_rpow {q a c : ℝ}
    (hc : 0 < c) (hq : -1 < q) (ha : (q+1)/2 < a) :
    (∫ r : ℝ in Ioi 0, r^q*(1+(r/c)^2)^(-a)) =
      c^(q+1)/2*Real.Gamma ((q+1)/2)*Real.Gamma (a-(q+1)/2)/Real.Gamma a := by
  have hh := integral_comp_mul_left_Ioi (fun r : ℝ => r^q*(1+(r/c)^2)^(-a)) 0 hc
  have he : (∫ r : ℝ in Ioi 0, (c*r)^q*(1+((c*r)/c)^2)^(-a)) =
      c^q * ∫ r : ℝ in Ioi 0, r^q*(1+r^2)^(-a) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [Real.mul_rpow hc.le hr.le, mul_div_cancel_left₀ r hc.ne']
    ring
  change (∫ r : ℝ in Ioi 0, (c*r)^q*(1+((c*r)/c)^2)^(-a)) = _ at hh
  rw [he, integral_rpow_one_add_sq_rpow hq ha] at hh
  simp only [mul_zero, smul_eq_mul] at hh
  have hh' := congrArg (fun z : ℝ => c*z) hh
  simp only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hh'
  rw [← hh', Real.rpow_add_one hc.ne']
  ring

variable {p : ℕ}

/-- Radial Student weight with a separate radius scale and decay exponent. -/
def studentRadialWeight (c a : ℝ) (x : E p) : ℝ :=
  (1+(‖x‖/c)^2)^(-a)

/-- The unnormalized radial integral; its two conditions control zero and infinity. -/
theorem studentRadialWeight_radialIntegral (hp : 0 < p) {c a q : ℝ}
    (hc : 0 < c) (hq : 0 < (p : ℝ)+q) (ha : ((p : ℝ)+q)/2 < a) :
    (∫ x : E p, ‖x‖^q*studentRadialWeight c a x) =
      (p : ℝ)*volume.real (Metric.ball (0 : E p) 1)*
        (c^((p : ℝ)+q)/2 * Real.Gamma (((p : ℝ)+q)/2)*
          Real.Gamma (a-((p : ℝ)+q)/2)/Real.Gamma a) := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  unfold studentRadialWeight
  rw [integral_fun_norm_addHaar (volume : Measure (E p))
    (fun r : ℝ => r^q*(1+(r/c)^2)^(-a))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  have hn : ((p-1 : ℕ) : ℝ)+1 = p := by exact_mod_cast Nat.sub_add_cancel hp
  have hex : ((p-1 : ℕ) : ℝ)+q+1 = (p : ℝ)+q := by linarith
  have he : (∫ r : ℝ in Ioi 0, r^(p-1)*(r^q*(1+(r/c)^2)^(-a))) =
      c^((p : ℝ)+q)/2*Real.Gamma (((p : ℝ)+q)/2)*
        Real.Gamma (a-((p : ℝ)+q)/2)/Real.Gamma a := by
    have hf : (fun r : ℝ => r^(p-1)*(r^q*(1+(r/c)^2)^(-a))) =ᵐ[volume.restrict (Ioi 0)]
        (fun r => r^(((p-1 : ℕ) : ℝ)+q)*(1+(r/c)^2)^(-a)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hr]
    rw [integral_congr_ae hf]
    simpa only [hex] using integral_rpow_one_add_div_sq_rpow hc
      (by linarith : -1 < ((p-1 : ℕ) : ℝ)+q) (by rwa [hex])
  rw [he]
  ring

theorem studentRadialWeight_radialIntegral_pos (hp : 0 < p) {c a q : ℝ}
    (hc : 0 < c) (hq : 0 < (p : ℝ)+q) (ha : ((p : ℝ)+q)/2 < a) :
    0 < ∫ x : E p, ‖x‖^q*studentRadialWeight c a x := by
  rw [studentRadialWeight_radialIntegral hp hc hq ha]
  have hv : 0 < volume.real (Metric.ball (0 : E p) 1) :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 (by norm_num))) measure_ball_lt_top.ne
  have hg1 := Real.Gamma_pos_of_pos (by linarith : 0 < ((p : ℝ)+q)/2)
  have hg2 := Real.Gamma_pos_of_pos (sub_pos.mpr ha)
  have hg3 := Real.Gamma_pos_of_pos (by linarith : 0 < a)
  positivity

theorem studentRadialWeight_radialIntegrable (hp : 0 < p) {c a q : ℝ}
    (hc : 0 < c) (hq : 0 < (p : ℝ)+q) (ha : ((p : ℝ)+q)/2 < a) :
    Integrable (fun x : E p => ‖x‖^q*studentRadialWeight c a x) := by
  by_contra h
  exact (studentRadialWeight_radialIntegral_pos hp hc hq ha).ne' (integral_undef h)

/-- Original ν-degree, σ-scale Student weight in p dimensions. -/
def studentWeight (p : ℕ) (ν σ : ℝ) (x : E p) : ℝ :=
  studentRadialWeight (σ*Real.sqrt ν) ((ν+(p : ℝ))/2) x

theorem studentWeight_integral (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    (∫ x : E p, studentWeight p ν σ x) =
      (p : ℝ)*volume.real (Metric.ball (0 : E p) 1)*
        ((σ*Real.sqrt ν)^(p : ℝ)/2*Real.Gamma ((p : ℝ)/2)*
          Real.Gamma (ν/2)/Real.Gamma ((ν+(p : ℝ))/2)) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hh := studentRadialWeight_radialIntegral (q := 0) hp
    (mul_pos hσ (Real.sqrt_pos.mpr hν)) (by simpa using hp')
    (show ((p : ℝ)+0)/2 < (ν+(p : ℝ))/2 by linarith)
  simpa only [Real.rpow_zero, one_mul, add_zero,
    show (ν+(p : ℝ))/2-(p : ℝ)/2 = ν/2 by ring, studentWeight] using hh

theorem studentWeight_integral_pos (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    0 < ∫ x : E p, studentWeight p ν σ x := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  simpa only [Real.rpow_zero, one_mul, studentWeight] using
    studentRadialWeight_radialIntegral_pos (q := 0) hp
      (mul_pos hσ (Real.sqrt_pos.mpr hν)) (by simpa using hp')
      (show ((p : ℝ)+0)/2 < (ν+(p : ℝ))/2 by linarith)

theorem studentWeight_integrable (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    Integrable (studentWeight p ν σ) := by
  by_contra h
  exact (studentWeight_integral_pos hp hν hσ).ne' (integral_undef h)

/-- The original real probability density, with the normalization proved below. -/
def studentPDF (p : ℕ) (ν σ : ℝ) (x : E p) : ℝ :=
  studentWeight p ν σ x / ∫ y : E p, studentWeight p ν σ y

theorem studentWeight_pos (p : ℕ) (ν σ : ℝ) (x : E p) : 0 < studentWeight p ν σ x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem studentPDF_pos (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (x : E p) :
    0 < studentPDF p ν σ x := div_pos (studentWeight_pos p ν σ x) (studentWeight_integral_pos hp hν hσ)

theorem studentPDF_continuous (p : ℕ) (ν σ : ℝ) : Continuous (studentPDF p ν σ) := by
  unfold studentPDF studentWeight studentRadialWeight
  apply Continuous.div_const
  apply Continuous.rpow_const
  · fun_prop
  · intro x
    left
    positivity

@[fun_prop] theorem studentPDF_measurable (p : ℕ) (ν σ : ℝ) : Measurable (studentPDF p ν σ) :=
  (studentPDF_continuous p ν σ).measurable

theorem studentPDF_integrable (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    Integrable (studentPDF p ν σ) := (studentWeight_integrable hp hν hσ).div_const _

theorem studentPDF_integral (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    (∫ x : E p, studentPDF p ν σ x) = 1 := by
  unfold studentPDF
  rw [integral_div, div_self (studentWeight_integral_pos hp hν hσ).ne']

/-- The actual centered Student probability law. -/
def studentLaw (p : ℕ) (ν σ : ℝ) : Measure (E p) :=
  volume.withDensity (fun x => ENNReal.ofReal (studentPDF p ν σ x))

theorem studentLaw_probability (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) :
    IsProbabilityMeasure (studentLaw p ν σ) := by
  constructor
  rw [studentLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (studentPDF_integrable hp hν hσ)
    (Eventually.of_forall fun x => (studentPDF_pos hp hν hσ x).le), studentPDF_integral hp hν hσ]
  simp

theorem studentLaw_noAtoms (hp : 0 < p) (ν σ : ℝ) : NoAtoms (studentLaw p ν σ) := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  unfold studentLaw
  infer_instance


theorem studentLaw_map_isometry (ν σ : ℝ) (G : E p ≃ₗᵢ[ℝ] E p) :
    (studentLaw p ν σ).map G = studentLaw p ν σ := by
  ext s hs
  rw [Measure.map_apply G.continuous.measurable hs, studentLaw,
    withDensity_apply _ (G.continuous.measurable hs), withDensity_apply _ hs]
  have h := G.measurePreserving.setLIntegral_comp_preimage hs (studentPDF_measurable p ν σ).ennreal_ofReal
  simpa only [studentPDF, studentWeight, studentRadialWeight, G.norm_map] using h

theorem studentLaw_integral_density (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (f : E p → ℝ) :
    (∫ x, f x ∂studentLaw p ν σ) = ∫ x, studentPDF p ν σ x*f x := by
  rw [studentLaw, integral_withDensity_eq_integral_toReal_smul
    (studentPDF_measurable p ν σ).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (studentPDF_pos hp hν hσ _).le, smul_eq_mul]

theorem studentLaw_integrable_density_iff (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (f : E p → ℝ) :
    Integrable f (studentLaw p ν σ) ↔ Integrable (fun x => studentPDF p ν σ x*f x) := by
  rw [studentLaw, integrable_withDensity_iff_integrable_smul'
    (studentPDF_measurable p ν σ).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (studentPDF_pos hp hν hσ _).le, smul_eq_mul]

/-- Tilting by a radial power and a Student factor changes only the decay exponent. -/
theorem studentPDF_mul_radialWeight (ν σ q k : ℝ) (x : E p) :
    studentPDF p ν σ x * (‖x‖^q*(1+(‖x‖/(σ*Real.sqrt ν))^2)^(-k)) =
      (‖x‖^q*studentRadialWeight (σ*Real.sqrt ν) ((ν+(p : ℝ))/2+k) x) /
        (∫ y : E p, studentWeight p ν σ y) := by
  unfold studentPDF studentWeight studentRadialWeight
  rw [div_mul_eq_mul_div]
  congr 1
  rw [mul_left_comm, ← Real.rpow_add (by positivity : 0 < 1+(‖x‖/(σ*Real.sqrt ν))^2)]
  congr 2
  ring

/-- Exact weighted radial moments, including the weights needed for score moments. -/
theorem studentLaw_weightedRadialMoment (hp : 0 < p) {ν σ q k : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 < (p : ℝ)+q) (hk : q < ν+2*k) :
    (∫ x : E p, ‖x‖^q*(1+(‖x‖/(σ*Real.sqrt ν))^2)^(-k) ∂studentLaw p ν σ) =
      (σ*Real.sqrt ν)^q*Real.Gamma (((p : ℝ)+q)/2)*Real.Gamma ((ν+2*k-q)/2)*
        Real.Gamma ((ν+(p : ℝ))/2) /
        (Real.Gamma ((ν+(p : ℝ))/2+k)*Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2)) := by
  rw [studentLaw_integral_density hp hν hσ]
  simp_rw [studentPDF_mul_radialWeight]
  rw [integral_div, studentRadialWeight_radialIntegral hp (by positivity) hq (by linarith),
    studentWeight_integral hp hν hσ]
  rw [show (ν+(p : ℝ))/2+k-((p : ℝ)+q)/2 = (ν+2*k-q)/2 by ring,
    Real.rpow_add (by positivity : 0 < σ*Real.sqrt ν)]
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hv : 0 < volume.real (Metric.ball (0 : E p) 1) :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 (by norm_num))) measure_ball_lt_top.ne
  have hc : 0 < (σ*Real.sqrt ν)^(p : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hg := Real.Gamma_pos_of_pos (show 0 < (ν+(p : ℝ))/2 by linarith)
  field_simp

/-- Integrability in the same weighted range. -/
theorem studentLaw_weightedRadialIntegrable (hp : 0 < p) {ν σ q k : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 < (p : ℝ)+q) (hk : q < ν+2*k) :
    Integrable (fun x : E p => ‖x‖^q*(1+(‖x‖/(σ*Real.sqrt ν))^2)^(-k)) (studentLaw p ν σ) := by
  rw [studentLaw_integrable_density_iff hp hν hσ]
  simp_rw [studentPDF_mul_radialWeight]
  exact (studentRadialWeight_radialIntegrable hp (by positivity) hq (by linarith)).div_const _

/-- Ordinary radial moments in the original σ√ν scale. -/
theorem studentLaw_radialMoment (hp : 0 < p) {ν σ q : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 < (p : ℝ)+q) (htail : q < ν) :
    (∫ x : E p, ‖x‖^q ∂studentLaw p ν σ) =
      (σ*Real.sqrt ν)^q*Real.Gamma (((p : ℝ)+q)/2)*Real.Gamma ((ν-q)/2) /
        (Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2)) := by
  have he := studentLaw_weightedRadialMoment (k := 0) hp hν hσ hq (by simpa using htail)
  simp only [neg_zero, Real.rpow_zero, mul_one, mul_zero, add_zero] at he
  rw [he]
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hg := Real.Gamma_pos_of_pos (show 0 < (ν+(p : ℝ))/2 by linarith)
  field_simp

theorem studentLaw_radialIntegrable (hp : 0 < p) {ν σ q : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 < (p : ℝ)+q) (htail : q < ν) :
    Integrable (fun x : E p => ‖x‖^q) (studentLaw p ν σ) := by
  simpa only [neg_zero, Real.rpow_zero, mul_one] using
    studentLaw_weightedRadialIntegrable (k := 0) hp hν hσ hq (by simpa using htail)

/-- The actual location family obtained by translating the centered law. -/
def studentLocationLaw (ν σ : ℝ) (θ : E p) : Measure (E p) :=
  (studentLaw p ν σ).map (fun x => θ + x)

theorem studentLocationLaw_probability (hp : 0 < p)
    {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    IsProbabilityMeasure (studentLocationLaw ν σ θ) := by
  letI := studentLaw_probability hp hν hσ
  exact Measure.isProbabilityMeasure_map (measurable_const.add measurable_id).aemeasurable

theorem studentLocationLaw_density (ν σ : ℝ) (θ : E p) :
    studentLocationLaw ν σ θ =
      volume.withDensity (fun x => ENNReal.ofReal (studentPDF p ν σ (x-θ))) := by
  ext s hs
  have hm : Measurable (fun x : E p => θ + x) := measurable_const.add measurable_id
  rw [studentLocationLaw, Measure.map_apply hm hs,
    studentLaw, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have hf : Measurable (fun x : E p => ENNReal.ofReal (studentPDF p ν σ (x-θ))) :=
    ((studentPDF_measurable p ν σ).comp (measurable_id.sub measurable_const)).ennreal_ofReal
  have h := (measurePreserving_add_left (volume : Measure (E p)) θ).setLIntegral_comp_preimage hs hf
  simpa only [add_sub_cancel_left] using h

theorem studentLocationLaw_centered_hasLaw (ν σ : ℝ) (θ : E p) :
    ProbabilityTheory.HasLaw (fun x => x-θ) (studentLaw p ν σ)
      (studentLocationLaw ν σ θ) := by
  refine ⟨(measurable_id.sub measurable_const).aemeasurable, ?_⟩
  rw [studentLocationLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, add_sub_cancel_left]
  exact Measure.map_id

theorem studentLocationLaw_noAtoms (hp : 0 < p) (ν σ : ℝ) (θ : E p) :
    NoAtoms (studentLocationLaw ν σ θ) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [studentLocationLaw_density]
  infer_instance



/-- The normalizing integral in the standard Gamma form. -/
theorem studentWeight_integral_gamma (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    (∫ x : E p, studentWeight p ν σ x) =
      (σ*Real.sqrt ν)^(p : ℝ)*(Real.sqrt Real.pi)^p *
        Real.Gamma (ν/2)/Real.Gamma ((ν+(p : ℝ))/2) := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have hp' : 0 < (p : ℝ)/2 := by positivity
  have hv : volume.real (Metric.ball (0 : E p) 1) =
      (Real.sqrt Real.pi)^p / Real.Gamma ((p : ℝ)/2+1) := by
    rw [Measure.real, InnerProductSpace.volume_ball (0 : E p) 1]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, finrank_euclideanSpace, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [studentWeight_integral hp hν hσ, hv, Real.Gamma_add_one hp'.ne']
  have hg := Real.Gamma_pos_of_pos hp'
  have hpn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

/-- The density equals the usual multivariate Student density, with original scale. -/
theorem studentPDF_eq_gamma (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (x : E p) :
    studentPDF p ν σ x =
      Real.Gamma ((ν+(p : ℝ))/2) /
        ((σ*Real.sqrt ν)^(p : ℝ)*(Real.sqrt Real.pi)^p * Real.Gamma (ν/2)) *
        (1+‖x‖^2/(ν*σ^2))^(-((ν+(p : ℝ))/2)) := by
  have hs : (‖x‖/(σ*Real.sqrt ν))^2 = ‖x‖^2/(ν*σ^2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hν.le, mul_comm (σ^2)]
  rw [studentPDF, studentWeight_integral_gamma hp hν hσ]
  simp only [studentWeight, studentRadialWeight, hs]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Weighted radial integrability is preserved by translation of the real law. -/
theorem studentLocationLaw_weightedRadialIntegrable (hp : 0 < p) {ν σ q k : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 < (p : ℝ)+q) (hk : q < ν+2*k) (θ : E p) :
    Integrable (fun x : E p => ‖x-θ‖^q*(1+(‖x-θ‖/(σ*Real.sqrt ν))^2)^(-k))
      (studentLocationLaw ν σ θ) := by
  have hU := studentLocationLaw_centered_hasLaw ν σ θ
  have hm : Measurable (fun x : E p => ‖x‖^q*(1+(‖x‖/(σ*Real.sqrt ν))^2)^(-k)) :=
    (measurable_norm.pow_const q).mul
      ((measurable_const.add ((measurable_norm.div_const _).pow_const 2)).pow_const (-k))
  have he := integrable_map_measure (g := fun x : E p => ‖x‖^q*(1+(‖x‖/(σ*Real.sqrt ν))^2)^(-k))
    hm.aestronglyMeasurable hU.aemeasurable
  rw [hU.map_eq] at he
  exact he.mp (studentLaw_weightedRadialIntegrable hp hν hσ hq hk)

/-- Exact weighted moments for every location in the original model. -/
theorem studentLocationLaw_weightedRadialMoment (hp : 0 < p) {ν σ q k : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 < (p : ℝ)+q) (hk : q < ν+2*k) (θ : E p) :
    (∫ x : E p, ‖x-θ‖^q*(1+(‖x-θ‖/(σ*Real.sqrt ν))^2)^(-k) ∂studentLocationLaw ν σ θ) =
      (σ*Real.sqrt ν)^q*Real.Gamma (((p : ℝ)+q)/2)*Real.Gamma ((ν+2*k-q)/2)*
        Real.Gamma ((ν+(p : ℝ))/2) /
        (Real.Gamma ((ν+(p : ℝ))/2+k)*Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2)) := by
  have hm : Measurable (fun x : E p => ‖x‖^q*(1+(‖x‖/(σ*Real.sqrt ν))^2)^(-k)) :=
    (measurable_norm.pow_const q).mul
      ((measurable_const.add ((measurable_norm.div_const _).pow_const 2)).pow_const (-k))
  have he := (studentLocationLaw_centered_hasLaw ν σ θ).integral_comp
    (f := fun x : E p => ‖x‖^q*(1+(‖x‖/(σ*Real.sqrt ν))^2)^(-k)) hm.aestronglyMeasurable
  simpa only [Function.comp_def, studentLaw_weightedRadialMoment hp hν hσ hq hk] using he

theorem studentLocationLaw_radialIntegrable (hp : 0 < p) {ν σ q : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 < (p : ℝ)+q) (htail : q < ν) (θ : E p) :
    Integrable (fun x : E p => ‖x-θ‖^q) (studentLocationLaw ν σ θ) := by
  simpa only [neg_zero, Real.rpow_zero, mul_one] using
    studentLocationLaw_weightedRadialIntegrable (k := 0) hp hν hσ hq (by simpa using htail) θ

theorem studentLocationLaw_radialMoment (hp : 0 < p) {ν σ q : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hq : 0 < (p : ℝ)+q) (htail : q < ν) (θ : E p) :
    (∫ x : E p, ‖x-θ‖^q ∂studentLocationLaw ν σ θ) =
      (σ*Real.sqrt ν)^q*Real.Gamma (((p : ℝ)+q)/2)*Real.Gamma ((ν-q)/2) /
        (Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2)) := by
  have he := (studentLocationLaw_centered_hasLaw ν σ θ).integral_comp
    (f := fun x : E p => ‖x‖^q) (measurable_norm.pow_const q).aestronglyMeasurable
  simpa only [Function.comp_def, studentLaw_radialMoment hp hν hσ hq htail] using he

/-- Degree one is the original multivariate Cauchy density with scale σ. -/
theorem studentPDF_one_degree (hp : 0 < p) {σ : ℝ} (hσ : 0 < σ) (x : E p) :
    studentPDF p 1 σ x =
      Real.Gamma (((p : ℝ)+1)/2) / ((Real.sqrt Real.pi)^(p+1)*σ^p) *
        (1+‖x‖^2/σ^2)^(-(((p : ℝ)+1)/2)) := by
  rw [studentPDF_eq_gamma hp (by norm_num : (0 : ℝ) < 1) hσ]
  simp only [Real.sqrt_one, mul_one, one_mul, Real.rpow_natCast, Real.Gamma_one_half_eq,
    pow_succ, add_comm (1 : ℝ) (p : ℝ)]
  ring
end FormalDP
