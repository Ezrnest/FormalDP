import FormalDP.Probability.Spherical
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
/-!
# Radial generalized Gaussian laws and moments

The actual density is proportional to `exp (-(‖x‖/b)^α)`. Normalization and
all radial moments are proved in every positive dimension, scale and shape.
The origin integrability threshold is an equivalence, including negative moments.
Translation and rotation preserve the actual probability laws. Score and DQM
regularity belong to the statistics layer and are not assumed here.
Manuscript: `tab:exact-constants`, `subsubsec:spherical-location-models`.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- The original radial generalized Gaussian weight, in scale units `b`. -/
def generalizedGaussianWeight (b α : ℝ) (x : E p) : ℝ :=
  Real.exp (- (‖x‖ / b) ^ α)

/-- Exact radial integral, including negative moments above the origin threshold. -/
theorem generalizedGaussianWeight_radialIntegral (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) (hq : 0 < (p : ℝ) + q) :
    (∫ x : E p, ‖x‖ ^ q * generalizedGaussianWeight b α x) =
      (p : ℝ) * volume.real (Metric.ball (0 : E p) 1) *
        (b ^ ((p : ℝ) + q) / α * Real.Gamma (((p : ℝ) + q) / α)) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  unfold generalizedGaussianWeight
  rw [integral_fun_norm_addHaar (volume : Measure (E p))
    (fun r : ℝ => r ^ q * Real.exp (-(r/b)^α))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  have hn : ((p-1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast Nat.sub_add_cancel hp
  have hex : ((p-1 : ℕ) : ℝ) + q + 1 = (p : ℝ) + q := by linarith
  have he : (∫ r : ℝ in Ioi 0, r^(p-1) * (r^q * Real.exp (-(r/b)^α))) =
      (b ^ (-α)) ^ (-((p : ℝ) + q) / α) * (1 / α) *
        Real.Gamma (((p : ℝ) + q) / α) := by
    have hf : (fun r : ℝ => r^(p-1) * (r^q * Real.exp (-(r/b)^α))) =ᵐ[volume.restrict (Ioi 0)]
        (fun r => r^(((p-1 : ℕ) : ℝ) + q) * Real.exp (-(b^(-α)) * r^α)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add hr,
        Real.div_rpow hr.le hb.le, Real.rpow_neg hb.le]
      congr 2
      ring
    rw [integral_congr_ae hf]
    simpa only [hex] using integral_rpow_mul_exp_neg_mul_rpow hα
      (show -1 < ((p-1 : ℕ) : ℝ) + q by linarith) (Real.rpow_pos_of_pos hb (-α))
  have hs : (b ^ (-α)) ^ (-((p : ℝ) + q) / α) = b ^ ((p : ℝ) + q) := by
    rw [← Real.rpow_mul hb.le]
    congr 1
    field_simp
  rw [he, hs]
  ring

private theorem generalizedGaussian_volume_ball_pos (p : ℕ) :
    0 < volume.real (Metric.ball (0 : E p) 1) :=
  ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 (by norm_num)))
    measure_ball_lt_top.ne

theorem generalizedGaussianWeight_radialIntegral_pos (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) (hq : 0 < (p : ℝ) + q) :
    0 < ∫ x : E p, ‖x‖ ^ q * generalizedGaussianWeight b α x := by
  rw [generalizedGaussianWeight_radialIntegral hp hb hα hq]
  have hv := generalizedGaussian_volume_ball_pos p
  have hg := Real.Gamma_pos_of_pos (div_pos hq hα)
  positivity

theorem generalizedGaussianWeight_radialIntegrable (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) (hq : 0 < (p : ℝ) + q) :
    Integrable (fun x : E p => ‖x‖ ^ q * generalizedGaussianWeight b α x) := by
  by_contra h
  exact (generalizedGaussianWeight_radialIntegral_pos hp hb hα hq).ne' (integral_undef h)

/-- The origin threshold is necessary as well as sufficient. -/
theorem generalizedGaussianWeight_radialIntegrable_iff (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) :
    Integrable (fun x : E p => ‖x‖ ^ q * generalizedGaussianWeight b α x) ↔
      0 < (p : ℝ) + q := by
  refine ⟨?_, generalizedGaussianWeight_radialIntegrable hp hb hα⟩
  intro h
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hr := (integrable_fun_norm_addHaar (volume : Measure (E p))
    (f := fun r : ℝ => r^q * Real.exp (-(r/b)^α))).mp h
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hr
  have hcont : Continuous (fun r : ℝ => Real.exp ((r/b)^α)) :=
    Real.continuous_exp.comp ((Real.continuous_rpow_const hα.le).comp (continuous_id.div_const b))
  have hm := (hr.mono_set Ioo_subset_Ioi_self).mul_continuousOn_of_subset
    hcont.continuousOn measurableSet_Ioo (isCompact_Icc (a := (0 : ℝ)) (b := 1)) Ioo_subset_Icc_self
  have hi : IntegrableOn (fun r : ℝ => r^(((p-1 : ℕ) : ℝ) + q)) (Ioo 0 1) := by
    apply hm.congr_fun _ measurableSet_Ioo
    intro r hr
    dsimp only
    rw [Real.rpow_add hr.1, Real.rpow_natCast]
    simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hh := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hi
  have hn : ((p-1 : ℕ) : ℝ) + 1 = p := by exact_mod_cast Nat.sub_add_cancel hp
  linarith

theorem generalizedGaussianWeight_integral (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    (∫ x : E p, generalizedGaussianWeight b α x) =
      (p : ℝ) * volume.real (Metric.ball (0 : E p) 1) *
        (b ^ p / α * Real.Gamma ((p : ℝ) / α)) := by
  simpa using generalizedGaussianWeight_radialIntegral hp hb hα
    (show 0 < (p : ℝ) + 0 by positivity)

theorem generalizedGaussianWeight_integral_pos (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    0 < ∫ x : E p, generalizedGaussianWeight b α x := by
  simpa using generalizedGaussianWeight_radialIntegral_pos hp hb hα
    (show 0 < (p : ℝ) + 0 by positivity)

theorem generalizedGaussianWeight_integrable (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    Integrable (generalizedGaussianWeight (p := p) b α) := by
  simpa using generalizedGaussianWeight_radialIntegrable hp hb hα
    (show 0 < (p : ℝ) + 0 by positivity)

/-- The actual normalized radial generalized Gaussian density. -/
def generalizedGaussianPDF (p : ℕ) (b α : ℝ) (x : E p) : ℝ :=
  generalizedGaussianWeight b α x / (∫ y : E p, generalizedGaussianWeight b α y)

@[fun_prop] theorem generalizedGaussianPDF_measurable (p : ℕ) (b α : ℝ) :
    Measurable (generalizedGaussianPDF p b α) := by
  unfold generalizedGaussianPDF generalizedGaussianWeight
  fun_prop

theorem generalizedGaussianPDF_continuous (p : ℕ) (b : ℝ) {α : ℝ} (hα : 0 < α) :
    Continuous (generalizedGaussianPDF p b α) := by
  unfold generalizedGaussianPDF generalizedGaussianWeight
  exact (Real.continuous_exp.comp
    ((Real.continuous_rpow_const hα.le).comp (continuous_norm.div_const b)).neg).div_const _

theorem generalizedGaussianPDF_integrable (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    Integrable (generalizedGaussianPDF p b α) :=
  (generalizedGaussianWeight_integrable hp hb hα).div_const _

theorem generalizedGaussianPDF_pos (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) (x : E p) :
    0 < generalizedGaussianPDF p b α x :=
  div_pos (Real.exp_pos _) (generalizedGaussianWeight_integral_pos hp hb hα)

theorem generalizedGaussianPDF_integral (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    (∫ x, generalizedGaussianPDF p b α x) = 1 := by
  unfold generalizedGaussianPDF
  rw [integral_div, div_self (generalizedGaussianWeight_integral_pos hp hb hα).ne']

/-- Centered probability law, with normalization proved for every positive shape. -/
def generalizedGaussianLaw (p : ℕ) (b α : ℝ) : Measure (E p) :=
  volume.withDensity (fun x => ENNReal.ofReal (generalizedGaussianPDF p b α x))

theorem generalizedGaussianLaw_probability (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    IsProbabilityMeasure (generalizedGaussianLaw p b α) := by
  constructor
  rw [generalizedGaussianLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (generalizedGaussianPDF_integrable hp hb hα)
      (Eventually.of_forall (fun x => (generalizedGaussianPDF_pos hp hb hα x).le)),
    generalizedGaussianPDF_integral hp hb hα]
  norm_num

theorem generalizedGaussianLaw_noAtoms (hp : 0 < p) (b α : ℝ) :
    NoAtoms (generalizedGaussianLaw p b α) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  unfold generalizedGaussianLaw
  infer_instance

theorem generalizedGaussianLaw_map_isometry (b α : ℝ) (G : E p ≃ₗᵢ[ℝ] E p) :
    (generalizedGaussianLaw p b α).map G = generalizedGaussianLaw p b α := by
  ext s hs
  rw [Measure.map_apply G.continuous.measurable hs, generalizedGaussianLaw,
    withDensity_apply _ (G.continuous.measurable hs), withDensity_apply _ hs]
  have h := G.measurePreserving.setLIntegral_comp_preimage hs
    (generalizedGaussianPDF_measurable p b α).ennreal_ofReal
  simpa only [generalizedGaussianPDF, generalizedGaussianWeight, G.norm_map] using h

/-- Integration under the actual normalized law. -/
theorem generalizedGaussianLaw_integral_density (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) (f : E p → ℝ) :
    (∫ x, f x ∂generalizedGaussianLaw p b α) =
      ∫ x, generalizedGaussianPDF p b α x * f x := by
  rw [generalizedGaussianLaw, integral_withDensity_eq_integral_toReal_smul
    ((generalizedGaussianPDF_measurable p b α).ennreal_ofReal)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (generalizedGaussianPDF_pos hp hb hα _).le, smul_eq_mul]

theorem generalizedGaussianLaw_integrable_density_iff (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) (f : E p → ℝ) :
    Integrable f (generalizedGaussianLaw p b α) ↔
      Integrable (fun x => generalizedGaussianPDF p b α x * f x) := by
  rw [generalizedGaussianLaw, integrable_withDensity_iff_integrable_smul'
    ((generalizedGaussianPDF_measurable p b α).ennreal_ofReal)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (generalizedGaussianPDF_pos hp hb hα _).le, smul_eq_mul]

/-- All radial moments above the sharp origin threshold, in the original scale. -/
theorem generalizedGaussianLaw_radialMoment (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) (hq : 0 < (p : ℝ) + q) :
    (∫ x : E p, ‖x‖ ^ q ∂generalizedGaussianLaw p b α) =
      b ^ q * Real.Gamma (((p : ℝ) + q) / α) / Real.Gamma ((p : ℝ) / α) := by
  rw [generalizedGaussianLaw_integral_density hp hb hα]
  simp_rw [generalizedGaussianPDF, div_mul_eq_mul_div,
    mul_comm (generalizedGaussianWeight b α _)]
  rw [integral_div, generalizedGaussianWeight_radialIntegral hp hb hα hq,
    generalizedGaussianWeight_integral hp hb hα, Real.rpow_add hb, Real.rpow_natCast]
  have hv := generalizedGaussian_volume_ball_pos p
  have hg := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr hp) hα)
  field_simp

/-- These moments are genuinely integrable, not values of a defaulted integral. -/
theorem generalizedGaussianLaw_radialIntegrable (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) (hq : 0 < (p : ℝ) + q) :
    Integrable (fun x : E p => ‖x‖ ^ q) (generalizedGaussianLaw p b α) := by
  unfold generalizedGaussianLaw
  rw [integrable_withDensity_iff_integrable_smul'
    ((generalizedGaussianPDF_measurable p b α).ennreal_ofReal)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (generalizedGaussianPDF_pos hp hb hα _).le, smul_eq_mul]
  simpa only [generalizedGaussianPDF, div_mul_eq_mul_div, mul_comm (generalizedGaussianWeight b α _)]
    using (generalizedGaussianWeight_radialIntegrable hp hb hα hq).div_const
      (∫ y : E p, generalizedGaussianWeight b α y)

theorem generalizedGaussianLaw_radialIntegrable_iff (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) :
    Integrable (fun x : E p => ‖x‖ ^ q) (generalizedGaussianLaw p b α) ↔
      0 < (p : ℝ) + q := by
  rw [generalizedGaussianLaw_integrable_density_iff hp hb hα]
  simp_rw [generalizedGaussianPDF, div_mul_eq_mul_div,
    mul_comm (generalizedGaussianWeight b α _)]
  simp_rw [div_eq_mul_inv]
  rw [integrable_mul_const_iff (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (generalizedGaussianWeight_integral_pos hp hb hα).ne')),
    generalizedGaussianWeight_radialIntegrable_iff hp hb hα]

/-- The actual location family obtained by translating the centered law. -/
def generalizedGaussianLocationLaw (b α : ℝ) (θ : E p) : Measure (E p) :=
  (generalizedGaussianLaw p b α).map (fun x => θ + x)

theorem generalizedGaussianLocationLaw_probability (hp : 0 < p)
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) (θ : E p) :
    IsProbabilityMeasure (generalizedGaussianLocationLaw b α θ) := by
  letI := generalizedGaussianLaw_probability hp hb hα
  exact Measure.isProbabilityMeasure_map (measurable_const.add measurable_id).aemeasurable

theorem generalizedGaussianLocationLaw_density (b α : ℝ) (θ : E p) :
    generalizedGaussianLocationLaw b α θ =
      volume.withDensity (fun x => ENNReal.ofReal (generalizedGaussianPDF p b α (x-θ))) := by
  ext s hs
  have hm : Measurable (fun x : E p => θ + x) := measurable_const.add measurable_id
  rw [generalizedGaussianLocationLaw, Measure.map_apply hm hs,
    generalizedGaussianLaw, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have hf : Measurable (fun x : E p => ENNReal.ofReal (generalizedGaussianPDF p b α (x-θ))) :=
    ((generalizedGaussianPDF_measurable p b α).comp (measurable_id.sub measurable_const)).ennreal_ofReal
  have h := (measurePreserving_add_left (volume : Measure (E p)) θ).setLIntegral_comp_preimage hs hf
  simpa only [add_sub_cancel_left] using h

theorem generalizedGaussianLocationLaw_centered_hasLaw (b α : ℝ) (θ : E p) :
    ProbabilityTheory.HasLaw (fun x => x-θ) (generalizedGaussianLaw p b α)
      (generalizedGaussianLocationLaw b α θ) := by
  refine ⟨(measurable_id.sub measurable_const).aemeasurable, ?_⟩
  rw [generalizedGaussianLocationLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, add_sub_cancel_left]
  exact Measure.map_id

theorem generalizedGaussianLocationLaw_noAtoms (hp : 0 < p) (b α : ℝ) (θ : E p) :
    NoAtoms (generalizedGaussianLocationLaw b α θ) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [generalizedGaussianLocationLaw_density]
  infer_instance

/-- Original location coordinates preserve the same sharp moment range. -/
theorem generalizedGaussianLocationLaw_radialIntegrable_iff (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) (θ : E p) :
    Integrable (fun x : E p => ‖x-θ‖ ^ q) (generalizedGaussianLocationLaw b α θ) ↔
      0 < (p : ℝ) + q := by
  rw [← generalizedGaussianLaw_radialIntegrable_iff hp hb hα]
  have hU := generalizedGaussianLocationLaw_centered_hasLaw b α θ
  rw [← hU.map_eq]
  exact (integrable_map_measure (g := fun x : E p => ‖x‖ ^ q)
    (measurable_norm.pow_const q).aestronglyMeasurable hU.aemeasurable).symm

theorem generalizedGaussianLocationLaw_radialMoment (hp : 0 < p)
    {b α q : ℝ} (hb : 0 < b) (hα : 0 < α) (hq : 0 < (p : ℝ) + q) (θ : E p) :
    (∫ x : E p, ‖x-θ‖ ^ q ∂generalizedGaussianLocationLaw b α θ) =
      b ^ q * Real.Gamma (((p : ℝ) + q) / α) / Real.Gamma ((p : ℝ) / α) := by
  have h := (generalizedGaussianLocationLaw_centered_hasLaw b α θ).integral_comp
    (f := fun x : E p => ‖x‖ ^ q) (measurable_norm.pow_const q).aestronglyMeasurable
  simpa only [Function.comp_def, generalizedGaussianLaw_radialMoment hp hb hα hq] using h

end FormalDP
