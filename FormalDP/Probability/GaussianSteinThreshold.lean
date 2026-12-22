import FormalDP.Probability.GaussianSimulation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stein solution for a Gaussian threshold

The centered hinge has a differentiable, bounded Stein solution obtained by
integrating the actual standard normal density above the evaluation point.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal RealInnerProductSpace
namespace FormalDP

local notation "γ" => gaussianReal 0 1
local notation "φ" => gaussianPDFReal 0 1

private def hinge (T x : ℝ) : ℝ := max 0 (x - T)

private theorem continuous_hinge (T : ℝ) : Continuous (hinge T) := by unfold hinge; fun_prop

private theorem hinge_monotone (T : ℝ) : Monotone (hinge T) :=
  fun _ _ h => max_le_max_left 0 (sub_le_sub_right h _)

private theorem integrable_standardNormal_id : Integrable (fun x : ℝ => x) γ :=
  (memLp_id_gaussianReal 1).integrable (by norm_num)

private theorem integrable_hinge (T : ℝ) : Integrable (hinge T) γ := by
  refine ((integrable_standardNormal_id.sub (integrable_const T)).norm).mono'
    (continuous_hinge T).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  change ‖max 0 (x - T)‖ ≤ ‖x - T‖
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
  exact max_le (abs_nonneg _) (le_abs_self _)

/-- The standard normal positive-part mean is at most one for a nonnegative threshold. -/
theorem standardNormal_hinge_mean_le_one {T : ℝ} (hT : 0 ≤ T) :
    (∫ x, max 0 (x - T) ∂γ) ≤ 1 := by
  calc
    _ ≤ ∫ x, hinge 0 x ∂γ := integral_mono (integrable_hinge T) (integrable_hinge 0)
      (fun x => max_le_max_left 0 (by simpa [hinge] using sub_le_self x hT))
    _ = ∫ x in Ioi 0, x ∂γ := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : 0 < x
        · simp [hinge, hx, max_eq_right hx.le]
        · simp [hinge, hx, max_eq_left (le_of_not_gt hx)]
    _ = φ 0 := standardNormal_tail_firstMoment 0
    _ ≤ 1 := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_div, neg_zero, Real.exp_zero, mul_one]
      apply inv_le_one_of_one_le₀
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [Real.pi_gt_three]

private def upperCenteredIntegral (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x in Ioi z, (f x - ∫ y, f y ∂γ) ∂γ

private theorem upperCenteredIntegral_nonneg {f : ℝ → ℝ} (hf : Monotone f)
    (hi : Integrable f γ) (z : ℝ) : 0 ≤ upperCenteredIntegral f z := by
  let m := ∫ y, f y ∂γ
  have hint : Integrable (fun x => f x - m) γ := hi.sub (integrable_const _)
  change 0 ≤ ∫ x in Ioi z, (f x - m) ∂γ
  by_cases hz : m ≤ f z
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := γ) (measurableSet_Ioi : MeasurableSet (Ioi z))] with x hx
    exact sub_nonneg.mpr (hz.trans (hf hx.le))
  · have hlow : (∫ x in Iic z, (f x - m) ∂γ) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (μ := γ) (measurableSet_Iic : MeasurableSet (Iic z))] with x hx
      exact sub_nonpos.mpr ((hf hx).trans (le_of_lt (lt_of_not_ge hz)))
    have hzsum :
        (∫ x in Iic z, (f x - m) ∂γ) + (∫ x in Ioi z, (f x - m) ∂γ) = 0 := by
      rw [← setIntegral_union (s := Iic z) (t := Ioi z) (Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi hint.integrableOn hint.integrableOn, Iic_union_Ioi, Measure.restrict_univ,
        integral_sub hi (integrable_const _)]
      simp [m]
    linarith

/-- The Gaussian Stein solution for the positive-part test `x ↦ max 0 (x − T)`. -/
def standardNormalHingeStein (T z : ℝ) : ℝ :=
  upperCenteredIntegral (hinge T) z / φ z

private theorem standardNormalHingeStein_mul_pdf (T z : ℝ) :
    standardNormalHingeStein T z * φ z = upperCenteredIntegral (hinge T) z := by
  exact div_mul_cancel₀ _ (gaussianPDFReal_pos 0 1 z one_ne_zero).ne'

/-- The numerator defining the Stein solution is between zero and the
standard normal density. -/
theorem standardNormalHingeStein_bounds (T z : ℝ) :
    0 ≤ standardNormalHingeStein T z ∧ standardNormalHingeStein T z ≤ 1 := by
  have hpos := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hn := upperCenteredIntegral_nonneg (hinge_monotone T) (integrable_hinge T) z
  refine ⟨div_nonneg hn hpos.le, (div_le_one₀ hpos).2 ?_⟩
  have hcomp : (fun x => x - hinge T x) = fun x => min x T := by
    funext x
    dsimp [hinge]
    rcases le_total x T with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]; ring
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  have hmono : Monotone (fun x => x - hinge T x) := by
    rw [hcomp]
    exact fun _ _ h => min_le_min_right T h
  have hci : Integrable (fun x => x - hinge T x) γ :=
    integrable_standardNormal_id.sub (integrable_hinge T)
  have hu := upperCenteredIntegral_nonneg hmono hci z
  have hcomb : upperCenteredIntegral (hinge T) z +
      upperCenteredIntegral (fun x => x - hinge T x) z = φ z := by
    unfold upperCenteredIntegral
    have hf : Integrable (fun x => hinge T x - ∫ y, hinge T y ∂γ) γ :=
      (integrable_hinge T).sub (integrable_const _)
    have hg : Integrable (fun x => x - hinge T x - ∫ y, (y - hinge T y) ∂γ) γ :=
      hci.sub (integrable_const _)
    rw [← integral_add hf.integrableOn hg.integrableOn,
      ← standardNormal_tail_firstMoment z]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      rw [integral_sub integrable_standardNormal_id (integrable_hinge T), integral_id_gaussianReal]
      ring
  linarith

private theorem standardNormal_density_integrable {f : ℝ → ℝ} (hi : Integrable f γ) :
    Integrable (fun x => φ x * f x) volume := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)] at hi
  have he := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (Eventually.of_forall fun x => gaussianPDF_lt_top)).1 hi
  simpa only [gaussianPDF, ENNReal.toReal_ofReal, gaussianPDFReal_nonneg, smul_eq_mul] using he

private theorem hasDerivAt_upperCenteredIntegral {f : ℝ → ℝ} (hf : Continuous f)
    (hi : Integrable f γ) (z : ℝ) :
    HasDerivAt (upperCenteredIntegral f) (-(f z - ∫ y, f y ∂γ) * φ z) z := by
  let m := ∫ y, f y ∂γ
  let g := fun x => φ x * (f x - m)
  have hg : Continuous g := continuous_standardNormalPDF.mul (hf.sub continuous_const)
  have hgi : Integrable g volume :=
    standardNormal_density_integrable (hi.sub (integrable_const m))
  have split (x : ℝ) :
      (∫ t in Ioi x, g t) = (∫ t, g t) - ∫ t in Iic x, g t := by
    have hh : (∫ t in Iic x, g t) + (∫ t in Ioi x, g t) = ∫ t, g t := by
      rw [← setIntegral_union (s := Iic x) (t := Ioi x) (Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi hgi.integrableOn hgi.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    linarith
  have hfun : upperCenteredIntegral f = fun x =>
      ((∫ t, g t) - ∫ t in Iic (0 : ℝ), g t) - ∫ t in (0 : ℝ)..x, g t := by
    funext x
    unfold upperCenteredIntegral
    rw [standardNormal_setIntegral _ measurableSet_Ioi]
    change (∫ t in Ioi x, g t) = _
    rw [split, ← intervalIntegral.integral_Iic_sub_Iic hgi.integrableOn hgi.integrableOn]
    ring
  rw [hfun]
  have h := (intervalIntegral.integral_hasStrictDerivAt_right (a := (0 : ℝ)) (b := z)
    (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter
    hg.continuousAt).hasDerivAt.const_sub ((∫ t, g t) - ∫ t in Iic (0 : ℝ), g t)
  have he : -g z = -(f z - ∫ y, f y ∂γ) * φ z := by unfold g m; ring
  exact he ▸ h

/-- Pointwise Stein differential equation for the actual threshold solution. -/
theorem standardNormalHingeStein_hasDerivAt (T z : ℝ) :
    HasDerivAt (standardNormalHingeStein T)
      (z * standardNormalHingeStein T z - (max 0 (z - T) - ∫ x, max 0 (x - T) ∂γ)) z := by
  have hpos := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hd := (hasDerivAt_upperCenteredIntegral (continuous_hinge T) (integrable_hinge T) z).div
     (standardNormalPDF_hasDerivAt z) hpos.ne'
  have he : (-(hinge T z - ∫ y, hinge T y ∂γ) * φ z * φ z -
      upperCenteredIntegral (hinge T) z * (-z * φ z)) / φ z ^ 2 =
      z * standardNormalHingeStein T z - (max 0 (z - T) - ∫ x, max 0 (x - T) ∂γ) := by
    simp only [standardNormalHingeStein, hinge]
    field_simp
    ring
  exact he ▸ hd

/-- Density-integral representation of the Gaussian threshold solution. -/
theorem standardNormalHingeStein_eq_integral_density (T z : ℝ) :
    standardNormalHingeStein T z =
      (∫ x in Ioi z, φ x * (max 0 (x - T) - ∫ y, max 0 (y - T) ∂γ)) / φ z := by
  unfold standardNormalHingeStein upperCenteredIntegral hinge
  rw [standardNormal_setIntegral _ measurableSet_Ioi]

/-- The threshold solution is continuous in its Gaussian argument. -/
theorem continuous_standardNormalHingeStein (T : ℝ) :
    Continuous (standardNormalHingeStein T) :=
  continuous_iff_continuousAt.mpr fun x => (standardNormalHingeStein_hasDerivAt T x).continuousAt

private theorem integrable_mul_standardNormalHingeStein (T : ℝ) {f : ℝ → ℝ}
    (hi : Integrable f γ) : Integrable (fun x => standardNormalHingeStein T x * f x) γ := by
  refine hi.bdd_mul (c := 1) (continuous_standardNormalHingeStein T).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (standardNormalHingeStein_bounds T x).1]
    exact (standardNormalHingeStein_bounds T x).2

private theorem standardNormalHingeStein_integrationByParts (T : ℝ) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hgi : Integrable g γ) (hg'i : Integrable g' γ)
    (hcg : Integrable (fun x => (hinge T x - ∫ y, hinge T y ∂γ) * g x) γ) :
    (∫ x, (hinge T x - ∫ y, hinge T y ∂γ) * g x ∂γ) =
      ∫ x, standardNormalHingeStein T x * g' x ∂γ := by
  let c := fun x => hinge T x - ∫ y, hinge T y ∂γ
  let U := fun x => standardNormalHingeStein T x * φ x
  have hU (x : ℝ) : HasDerivAt U (-(c x) * φ x) x := by
    have he : U = upperCenteredIntegral (hinge T) :=
      funext (standardNormalHingeStein_mul_pdf T)
    rw [he]
    exact hasDerivAt_upperCenteredIntegral (continuous_hinge T) (integrable_hinge T) x
  have h1 : Integrable (U * g') volume := by
    have hh := standardNormal_density_integrable (integrable_mul_standardNormalHingeStein T hg'i)
    change Integrable (fun x => U x * g' x) volume
    simpa only [U, mul_comm, mul_left_comm, mul_assoc] using hh
  have h2 : Integrable ((fun x => -(c x) * φ x) * g) volume := by
    have hh := (standardNormal_density_integrable hcg).neg
    change Integrable (fun x => -(c x) * φ x * g x) volume
    change Integrable (fun x => -(φ x * (c x * g x))) volume at hh
    exact hh.congr (Eventually.of_forall fun x => by ring)
  have h3 : Integrable (U * g) volume := by
    have hh := standardNormal_density_integrable (integrable_mul_standardNormalHingeStein T hgi)
    change Integrable (fun x => U x * g x) volume
    simpa only [U, mul_comm, mul_left_comm, mul_assoc] using hh
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hU x) (fun x _ => hg x) h1 h2 h3
  change (∫ x, c x * g x ∂γ) = ∫ x, standardNormalHingeStein T x * g' x ∂γ
  rw [integral_gaussianReal_eq_integral_smul (f := fun x => c x * g x)
      (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (f := fun x => standardNormalHingeStein T x * g' x)
      (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have he (x : ℝ) : -(c x) * φ x * g x = -(φ x * (c x * g x)) := by ring
  simp_rw [he, integral_neg, neg_neg] at hparts
  simpa only [U, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hparts.symm

/-- Gaussian integration by parts with the bounded Stein weight. In the
threshold-transfer argument the test function is the conditional likelihood. -/
theorem standardNormalHingeStein_integral_mul (T : ℝ) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    {C D : ℝ} (hC : ∀ x, |g x| ≤ C) (hD : ∀ x, |g' x| ≤ D) :
    (∫ x, (max 0 (x - T) - ∫ y, max 0 (y - T) ∂γ) * g x ∂γ) =
      ∫ x, standardNormalHingeStein T x * g' x ∂γ := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hgi : Integrable g γ :=
    (integrable_const C).mono' hgc.aestronglyMeasurable (Eventually.of_forall fun x => hC x)
  have hg'i : Integrable g' γ :=
    (integrable_const D).mono' hg'.aestronglyMeasurable (Eventually.of_forall fun x => hD x)
  have hcg : Integrable (fun x => (hinge T x - ∫ y, hinge T y ∂γ) * g x) γ := by
    have hh := ((integrable_hinge T).sub (integrable_const (∫ y, hinge T y ∂γ))).bdd_mul
      hgc.aestronglyMeasurable (c := C) (Eventually.of_forall fun x => hC x)
    simpa only [Pi.sub_apply, mul_comm] using hh
  exact standardNormalHingeStein_integrationByParts T hg hgi hg'i hcg

private theorem integrable_standardNormal_quadratic (T : ℝ) :
    Integrable (fun x : ℝ => x * (x - T)) γ := by
  have hsq : Integrable (fun x : ℝ => x * x) γ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have h' : Integrable (fun x : ℝ => x ^ 2) γ := by
      simpa only [id_eq, Real.norm_eq_abs, sq_abs] using h
    simpa only [pow_two] using h'
  have hlin := integrable_standardNormal_id.const_mul T
  refine (hsq.sub hlin).congr (Eventually.of_forall fun x => ?_)
  change x * x - T * x = x * (x - T)
  ring

private theorem standardNormal_hinge_firstMoment (T : ℝ) :
    (∫ x, x * hinge T x ∂γ) = (gaussianReal 0 1).real (Ioi T) := by
  let H := fun x => (x - T) * φ x
  let H' := fun x => φ x - φ x * (x * (x - T))
  have hH (x : ℝ) : HasDerivAt H (H' x) x := by
    have hd := ((hasDerivAt_id x).sub_const T).mul (standardNormalPDF_hasDerivAt x)
    have he : 1 * φ x + (id x - T) * (-x * φ x) = H' x := by unfold H'; simp; ring
    exact he ▸ hd
  have hHi : Integrable H volume := by
    have hi := standardNormal_density_integrable (integrable_standardNormal_id.sub (integrable_const T))
    simpa only [H, Pi.sub_apply, mul_comm] using hi
  have hQi := standardNormal_density_integrable (integrable_standardNormal_quadratic T)
  have hH'i : Integrable H' volume := (integrable_gaussianPDFReal 0 1).sub hQi
  have hlim : Tendsto H atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := T) (fun x _ => hH x)
      hH'i.integrableOn hHi.integrableOn
  have hz := integral_Ioi_of_hasDerivAt_of_tendsto' (a := T) (fun x _ => hH x)
    hH'i.integrableOn hlim
  simp only [H, sub_self, zero_mul] at hz
  change (∫ x in Ioi T, (φ x - φ x * (x * (x - T)))) = 0 at hz
  rw [integral_sub (integrable_gaussianPDFReal 0 1).integrableOn hQi.integrableOn] at hz
  have he (x : ℝ) : x * hinge T x = (Ioi T).indicator (fun x => x * (x - T)) x := by
    by_cases hx : x ∈ Ioi T
    · rw [indicator_of_mem hx]
      dsimp [hinge]
      rw [max_eq_right (sub_nonneg.2 ((mem_Ioi.mp hx).le))]
    · rw [indicator_of_notMem hx]
      dsimp [hinge]
      rw [max_eq_left (sub_nonpos.2 (le_of_not_gt (fun h => hx (mem_Ioi.mpr h)))), mul_zero]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, standardNormal_setIntegral _ measurableSet_Ioi]
  have hc : (gaussianReal 0 1).real (Ioi T) = ∫ x in Ioi T, φ x := by
    calc
      _ = ∫ x in Ioi T, (1 : ℝ) ∂γ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
      _ = _ := by rw [standardNormal_setIntegral _ measurableSet_Ioi]; simp
  rw [hc]
  linarith

/-- The Gaussian expectation of the Stein weight equals the upper-tail
probability at the threshold. -/
theorem standardNormalHingeStein_integral (T : ℝ) :
    (∫ x, standardNormalHingeStein T x ∂γ) = (gaussianReal 0 1).real (Ioi T) := by
  let m := ∫ x, hinge T x ∂γ
  have h1 : Integrable (fun x => x * hinge T x) γ := by
    refine (integrable_standardNormal_quadratic T).norm.mono'
      (continuous_id.mul (continuous_hinge T)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    change ‖x * max 0 (x - T)‖ ≤ ‖x * (x - T)‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_left _ _), Real.norm_eq_abs (x - T)]
    exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) (le_abs_self _)) (norm_nonneg _)
  have h2 := integrable_standardNormal_id.const_mul m
  have hc : Integrable (fun x => (hinge T x - m) * x) γ := by
    refine (h1.sub h2).congr (Eventually.of_forall fun x => ?_)
    change x * hinge T x - m * x = (hinge T x - m) * x
    ring
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x) ((fun _ : ℝ => 1) x) x := hasDerivAt_id x
  have hp := standardNormalHingeStein_integrationByParts T hd
    integrable_standardNormal_id (integrable_const 1) hc
  change (∫ x, (hinge T x - m) * x ∂γ) = (∫ x, standardNormalHingeStein T x * 1 ∂γ) at hp
  simp only [mul_one] at hp
  rw [← hp]
  have he (x : ℝ) : (hinge T x - m) * x = x * hinge T x - m * x := by ring
  simp_rw [he]
  rw [integral_sub h1 h2]
  have hm : (∫ x : ℝ, m * x ∂γ) = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  rw [hm, sub_zero]
  exact standardNormal_hinge_firstMoment T

section Directional

variable {p : ℕ}

private theorem gaussianDirectionalReadout_projection (u : E p) (hu : ‖u‖ = 1)
    (x : ℝ) (y : E p) : ⟪u, gaussianDirectionalReadout u (x, y)⟫ = x := by
  simp [gaussianDirectionalReadout, inner_add_right, inner_sub_right, real_inner_smul_right, hu]

/-- The Gaussian threshold weight has its exact scalar expectation in every
unit direction, for the actual standard Euclidean Gaussian law. -/
theorem stdGaussian_hingeStein_integral (T : ℝ) (u : E p) (hu : ‖u‖ = 1) :
    (∫ y : E p, standardNormalHingeStein T ⟪u, y⟫ ∂stdGaussian (E p)) =
      (gaussianReal 0 1).real (Ioi T) := by
  have hr : Measurable (gaussianDirectionalReadout u) := by
    unfold gaussianDirectionalReadout
    fun_prop
  have hg : Continuous (fun y : E p => standardNormalHingeStein T ⟪u, y⟫) :=
    (continuous_standardNormalHingeStein T).comp (by fun_prop)
  rw [← gaussianDirectionalReadout_standard u hu, integral_map hr.aemeasurable hg.aestronglyMeasurable]
  have he : (fun q : ℝ × E p => standardNormalHingeStein T ⟪u, gaussianDirectionalReadout u q⟫) =
      (fun q : ℝ × E p => standardNormalHingeStein T q.1) := by
    ext ⟨x, y⟩
    rw [gaussianDirectionalReadout_projection u hu]
  rw [he]
  calc
    _ = ∫ x, standardNormalHingeStein T x ∂γ := by
      have hm := (measurePreserving_fst (μ := gaussianReal 0 1) (ν := stdGaussian (E p))).map_eq
      calc
        _ = ∫ x, standardNormalHingeStein T x
            ∂Measure.map Prod.fst ((gaussianReal 0 1).prod (stdGaussian (E p))) :=
          (integral_map measurable_fst.aemeasurable
            (continuous_standardNormalHingeStein T).aestronglyMeasurable).symm
        _ = _ := by rw [hm]
    _ = _ := standardNormalHingeStein_integral T

/-- Directional Stein integration by parts under the actual Gaussian prior.
The derivative is taken along a fixed unit vector while all orthogonal
coordinates are held fixed. -/
theorem stdGaussian_hingeStein_directional (T : ℝ) (u : E p) (hu : ‖u‖ = 1)
    {g dg : E p → ℝ} (hgc : Continuous g) (hdgc : Continuous dg)
    (hderiv : ∀ (y : E p) (t : ℝ),
      HasDerivAt (fun s : ℝ => g (s • u + y)) (dg (t • u + y)) t)
    {C D : ℝ} (hC : ∀ y, |g y| ≤ C) (hD : ∀ y, |dg y| ≤ D) :
    (∫ y : E p, (max 0 (⟪u, y⟫ - T) - ∫ x, max 0 (x - T) ∂γ) * g y
      ∂stdGaussian (E p)) =
      ∫ y : E p, standardNormalHingeStein T ⟪u, y⟫ * dg y ∂stdGaussian (E p) := by
  let m := ∫ x, hinge T x ∂γ
  let r := gaussianDirectionalReadout u
  let ν := stdGaussian (E p)
  let c := fun x => hinge T x - m
  let F := fun z : E p => c ⟪u, z⟫ * g z
  let G := fun z : E p => standardNormalHingeStein T ⟪u, z⟫ * dg z
  have hF : Continuous F :=
    (((continuous_hinge T).sub continuous_const).comp (by fun_prop)).mul hgc
  have hG : Continuous G :=
    ((continuous_standardNormalHingeStein T).comp (by fun_prop)).mul hdgc
  have hr : Continuous r := by unfold r gaussianDirectionalReadout; fun_prop
  change (∫ z, F z ∂ν) = ∫ z, G z ∂ν
  have hm : ((gaussianReal 0 1).prod ν).map r = ν := gaussianDirectionalReadout_standard u hu
  rw [← hm]
  rw [integral_map hr.measurable.aemeasurable hF.aestronglyMeasurable,
    integral_map hr.measurable.aemeasurable hG.aestronglyMeasurable]
  have he (x : ℝ) (y : E p) : ⟪u, r (x,y)⟫ = x :=
    gaussianDirectionalReadout_projection u hu x y
  have hc : Integrable c γ := (integrable_hinge T).sub (integrable_const _)
  have hcfst : Integrable (fun q : ℝ × E p => c q.1) ((gaussianReal 0 1).prod ν) :=
    measurePreserving_fst.integrable_comp_of_integrable hc
  have hFi : Integrable (fun q => F (r q)) ((gaussianReal 0 1).prod ν) := by
    have h := hcfst.bdd_mul ((hgc.comp hr).aestronglyMeasurable) (c := C)
      (Eventually.of_forall fun q => hC (r q))
    apply h.congr
    exact Eventually.of_forall fun ⟨x,y⟩ => by simp [F, he, mul_comm]
  have hGi : Integrable (fun q => G (r q)) ((gaussianReal 0 1).prod ν) := by
    refine (integrable_const D).mono' ((hG.comp hr).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun q => by
      unfold G
      rw [norm_mul, Real.norm_of_nonneg (standardNormalHingeStein_bounds T _).1, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (standardNormalHingeStein_bounds T _).2 (abs_nonneg _)).trans
        (by simpa using hD (r q))
  rw [integral_prod_symm _ hFi, integral_prod_symm _ hGi]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  let y₀ := y - ⟪u, y⟫ • u
  have h := standardNormalHingeStein_integral_mul T (hderiv y₀)
    (hdgc.comp (by fun_prop)) (fun x => hC (x • u + y₀)) (fun x => hD (x • u + y₀))
  have hs (x : ℝ) : ⟪u, x • u + (y - ⟪u, y⟫ • u)⟫ = x := he x y
  simpa only [F, G, c, hinge, m, r, gaussianDirectionalReadout, y₀, hs] using h

end Directional

end FormalDP
