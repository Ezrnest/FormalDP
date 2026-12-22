import FormalDP.Probability.Spherical
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
/-!
# Radial Laplace probability laws

The actual Euclidean density proportional to `exp (-‖x‖ / b)`, its normalization,
rotation invariance and location translates. Probability and absence of atoms
are asserted in positive dimension, and probability requires positive scale.
The parametric score and DQM regularity belong to the statistics layer.
-/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace FormalDP
variable {p : ℕ}
/-- Unnormalized radial Laplace density at the origin. -/
def radialLaplaceWeight (b : ℝ) (x : E p) : ℝ := Real.exp (-‖x‖ / b)
theorem radialLaplaceWeight_integral (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    (∫ x : E p, radialLaplaceWeight b x) =
      (p : ℝ) * volume.real (Metric.ball (0 : E p) 1) *
        (b ^ p * Real.Gamma p) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  unfold radialLaplaceWeight
  rw [integral_fun_norm_addHaar (volume : Measure (E p)) (fun r : ℝ => Real.exp (-r/b))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  have he : (∫ y in Set.Ioi (0 : ℝ), y ^ (p-1) * Real.exp (-y/b)) =
      (b⁻¹) ^ (-(p : ℝ)) * Real.Gamma p := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := ((p-1 : ℕ) : ℝ))
      (b := b⁻¹) (by norm_num) (lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg _)) (inv_pos.mpr hb)
    have hn : ((p-1 : ℕ) : ℝ)+1 = p := by exact_mod_cast Nat.sub_add_cancel hp
    simpa [Real.rpow_natCast, hn, div_eq_mul_inv, mul_comm] using h
  have hsimp : (b⁻¹)^(-(p:ℝ)) = b^p := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_inv]
  rw [he, hsimp]
  ring
theorem radialLaplaceWeight_integral_pos (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    0 < ∫ x : E p, radialLaplaceWeight b x := by
  rw [radialLaplaceWeight_integral hp hb]
  have hv : 0 < volume.real (Metric.ball (0 : E p) 1) := by
    exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 (by norm_num)))
      (measure_ball_lt_top.ne)
  have hg : 0 < Real.Gamma (p : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hp)
  positivity

theorem radialLaplaceWeight_integrable (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    Integrable (radialLaplaceWeight (p := p) b) := by
  by_contra h
  exact (radialLaplaceWeight_integral_pos hp hb).ne' (integral_undef h)

/-- Normalized density of the centered radial Laplace law. -/
def radialLaplacePDF (p : ℕ) (b : ℝ) (x : E p) : ℝ :=
  radialLaplaceWeight b x / (∫ y : E p, radialLaplaceWeight b y)

theorem radialLaplacePDF_integrable (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    Integrable (radialLaplacePDF p b) :=
  (radialLaplaceWeight_integrable hp hb).div_const _

theorem radialLaplacePDF_integral (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    (∫ x, radialLaplacePDF p b x) = 1 := by
  unfold radialLaplacePDF
  rw [integral_div, div_self (radialLaplaceWeight_integral_pos hp hb).ne']

theorem radialLaplacePDF_pos (hp : 0 < p) {b : ℝ} (hb : 0 < b) (x : E p) :
    0 < radialLaplacePDF p b x :=
  div_pos (Real.exp_pos _) (radialLaplaceWeight_integral_pos hp hb)

/-- Centered radial Laplace measure, a probability for `p > 0` and `b > 0`. -/
def radialLaplaceLaw (p : ℕ) (b : ℝ) : Measure (E p) :=
  volume.withDensity (fun x => ENNReal.ofReal (radialLaplacePDF p b x))

theorem radialLaplaceLaw_probability (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (radialLaplaceLaw p b) := by
  constructor
  rw [radialLaplaceLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (radialLaplacePDF_integrable hp hb)
      (Eventually.of_forall (fun x => (radialLaplacePDF_pos hp hb x).le)),
    radialLaplacePDF_integral hp hb]
  norm_num

theorem radialLaplaceLaw_noAtoms (hp : 0 < p) (b : ℝ) :
    NoAtoms (radialLaplaceLaw p b) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  unfold radialLaplaceLaw
  infer_instance

theorem radialLaplacePDF_continuous (p : ℕ) (b : ℝ) :
    Continuous (radialLaplacePDF p b) := by
  unfold radialLaplacePDF radialLaplaceWeight
  fun_prop

theorem radialLaplaceLaw_map_isometry (b : ℝ) (G : E p ≃ₗᵢ[ℝ] E p) :
    (radialLaplaceLaw p b).map G = radialLaplaceLaw p b := by
  ext s hs
  rw [Measure.map_apply G.continuous.measurable hs, radialLaplaceLaw,
    withDensity_apply _ (G.continuous.measurable hs), withDensity_apply _ hs]
  have h := G.measurePreserving.setLIntegral_comp_preimage hs
    (radialLaplacePDF_continuous p b).measurable.ennreal_ofReal
  simpa only [radialLaplacePDF, radialLaplaceWeight, G.norm_map] using h

/-- Translate the centered radial Laplace distribution to `θ`. -/
def radialLaplaceLocationLaw (b : ℝ) (θ : E p) : Measure (E p) :=
  (radialLaplaceLaw p b).map (fun x => θ + x)

theorem radialLaplaceLocationLaw_probability (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    IsProbabilityMeasure (radialLaplaceLocationLaw b θ) := by
  letI := radialLaplaceLaw_probability hp hb
  exact Measure.isProbabilityMeasure_map (measurable_const.add measurable_id).aemeasurable

theorem radialLaplaceLocationLaw_density (b : ℝ) (θ : E p) :
    radialLaplaceLocationLaw b θ =
      volume.withDensity (fun x => ENNReal.ofReal (radialLaplacePDF p b (x-θ))) := by
  ext s hs
  have hm : Measurable (fun x : E p => θ + x) := measurable_const.add measurable_id
  rw [radialLaplaceLocationLaw, Measure.map_apply hm hs,
    radialLaplaceLaw, withDensity_apply _ (hm hs),
    withDensity_apply _ hs]
  have hf : Measurable (fun x : E p => ENNReal.ofReal (radialLaplacePDF p b (x-θ))) :=
    ((radialLaplacePDF_continuous p b).measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal
  have h := (measurePreserving_add_left (volume : Measure (E p)) θ).setLIntegral_comp_preimage hs hf
  simpa only [add_sub_cancel_left] using h

theorem radialLaplaceLocationLaw_noAtoms (hp : 0 < p) (b : ℝ) (θ : E p) :
    NoAtoms (radialLaplaceLocationLaw b θ) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [radialLaplaceLocationLaw_density]
  infer_instance

theorem radialLaplaceLocationLaw_unitDirection_norm (hp : 0 < p) (b : ℝ) (θ : E p) :
    ∀ᵐ x ∂radialLaplaceLocationLaw b θ, ‖unitDirection (x-θ)‖ = 1 := by
  letI := radialLaplaceLocationLaw_noAtoms hp b θ
  have hn : ∀ᵐ x ∂radialLaplaceLocationLaw b θ, x ≠ θ := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with x hx
  exact unitDirection_norm_of_ne_zero (sub_ne_zero.mpr hx)

/-- Subtracting the location recovers the actual centered law. -/
theorem radialLaplaceLocationLaw_centered_hasLaw (b : ℝ) (θ : E p) :
    ProbabilityTheory.HasLaw (fun x => x-θ) (radialLaplaceLaw p b) (radialLaplaceLocationLaw b θ) := by
  refine ⟨(measurable_id.sub measurable_const).aemeasurable, ?_⟩
  rw [radialLaplaceLocationLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, add_sub_cancel_left]
  exact Measure.map_id

private theorem radialLaplaceWeight_second_integral (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    (∫ x : E p, ‖x‖ ^ 2 * radialLaplaceWeight b x) =
      (p : ℝ) * volume.real (Metric.ball (0 : E p) 1) *
        (b ^ (p + 2) * Real.Gamma ((p : ℝ) + 2)) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  unfold radialLaplaceWeight
  rw [integral_fun_norm_addHaar (volume : Measure (E p)) (fun r : ℝ => r ^ 2 * Real.exp (-r / b))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    ← pow_add]
  have he : (∫ y in Set.Ioi (0 : ℝ), y ^ (p - 1 + 2) * Real.exp (-y / b)) =
      (b⁻¹) ^ (-((p : ℝ) + 2)) * Real.Gamma ((p : ℝ) + 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := ((p - 1 + 2 : ℕ) : ℝ))
      (b := b⁻¹) (by norm_num) (lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg _)) (inv_pos.mpr hb)
    have hn : ((p - 1 + 2 : ℕ) : ℝ) + 1 = (p : ℝ) + 2 := by
      exact_mod_cast (show p - 1 + 2 + 1 = p + 2 by omega)
    simp only [div_one, Real.rpow_one] at h
    rw [hn] at h
    simpa only [Real.rpow_natCast, mul_one, div_eq_mul_inv, neg_mul, mul_comm b⁻¹] using h
  have hsimp : (b⁻¹)^(-((p : ℝ) + 2)) = b ^ (p + 2) := by
    rw [← show ((p + 2 : ℕ) : ℝ) = (p : ℝ) + 2 by norm_cast,
      Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_inv]
  rw [he, hsimp]
  ring

/-- Exact squared Euclidean noise moment of the normalized radial Laplace law. -/
theorem radialLaplaceLaw_lintegral_norm_sq (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    (∫⁻ x : E p, ENNReal.ofReal (‖x‖ ^ 2) ∂radialLaplaceLaw p b) =
      ENNReal.ofReal (b ^ 2 * p * ((p : ℝ) + 1)) := by
  let r := (p : ℝ)
  let c := volume.real (Metric.ball (0 : E p) 1)
  have hr : 0 < r := Nat.cast_pos.mpr hp
  have hc : 0 < c := ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume 0 (by norm_num))) measure_ball_lt_top.ne
  have hw : Integrable (fun x : E p => ‖x‖ ^ 2 * radialLaplaceWeight b x) := by
    by_contra h
    have h' := integral_undef h
    rw [radialLaplaceWeight_second_integral hp hb] at h'
    have hg : 0 < Real.Gamma ((p : ℝ) + 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpos : 0 < (p : ℝ) * c * (b ^ (p + 2) * Real.Gamma ((p : ℝ) + 2)) := by positivity
    exact hpos.ne' h'
  rw [radialLaplaceLaw, lintegral_withDensity_eq_lintegral_mul _
    (radialLaplacePDF_continuous p b).measurable.ennreal_ofReal (by fun_prop)]
  have hpoint (x : E p) : ENNReal.ofReal (radialLaplacePDF p b x) * ENNReal.ofReal (‖x‖ ^ 2) =
      ENNReal.ofReal ((‖x‖ ^ 2 * radialLaplaceWeight b x) /
        ∫ y : E p, radialLaplaceWeight b y) := by
    rw [← ENNReal.ofReal_mul (radialLaplacePDF_pos hp hb x).le, radialLaplacePDF]
    congr 1
    ring
  simp_rw [Pi.mul_apply, hpoint]
  have hn (x : E p) : 0 ≤ (‖x‖ ^ 2 * radialLaplaceWeight b x) /
      ∫ y : E p, radialLaplaceWeight b y := by
    unfold radialLaplaceWeight
    exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (radialLaplaceWeight_integral_pos hp hb).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hw.div_const _) (Filter.Eventually.of_forall hn),
    integral_div, radialLaplaceWeight_second_integral hp hb, radialLaplaceWeight_integral hp hb]
  congr 1
  change r * c * (b ^ (p + 2) * Real.Gamma (r + 2)) /
    (r * c * (b ^ p * Real.Gamma r)) = b ^ 2 * r * (r + 1)
  have hg : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  rw [show r + 2 = (r + 1) + 1 by ring, Real.Gamma_add_one (by positivity : r + 1 ≠ 0),
    Real.Gamma_add_one hr.ne', pow_add]
  field_simp

end FormalDP
