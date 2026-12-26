import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Laplace probability laws
The standard two-sided exponential density and its location-scale pushforwards.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP

/-- Standard Laplace density with respect to real Lebesgue measure. -/
def standardLaplacePDF (x : ℝ) : ℝ := Real.exp (-|x|)/2

theorem standardLaplacePDF_integral : (∫ x, standardLaplacePDF x) = 1 := by
  unfold standardLaplacePDF
  rw [integral_div, integral_comp_abs (f := fun x => Real.exp (-x))]
  have hi := integral_exp_mul_Ioi (a := -1) (by norm_num) 0
  simp only [neg_one_mul] at hi
  rw [hi]
  norm_num

theorem standardLaplacePDF_integrable : Integrable standardLaplacePDF :=
  Integrable.of_integral_ne_zero (by rw [standardLaplacePDF_integral]; norm_num)

/-- The actual standard Laplace law. -/
def standardLaplaceLaw : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (standardLaplacePDF x))

instance standardLaplaceLaw_probability : IsProbabilityMeasure standardLaplaceLaw where
  measure_univ := by
    rw [standardLaplaceLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal standardLaplacePDF_integrable
        (Eventually.of_forall (fun x => by unfold standardLaplacePDF; positivity)),
      standardLaplacePDF_integral]
    norm_num

private theorem standardLaplacePDF_nonneg (x : ℝ) : 0 ≤ standardLaplacePDF x := by
  unfold standardLaplacePDF
  positivity

private theorem standardLaplace_raw_posIntegral (q : ℕ) :
    (∫ x : ℝ in Set.Ioi 0, x ^ q * Real.exp (-x)) = (Nat.factorial q : ℝ) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (q := (q : ℝ)) (by norm_num)
    (by exact_mod_cast (show (-1 : ℤ) < q by omega))
  convert h using 1 <;> norm_num [Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

private theorem standardLaplace_raw_full_even (q : ℕ) :
    (∫ x : ℝ, |x| ^ q * Real.exp (-|x|)) = 2 * (Nat.factorial q : ℝ) := by
  calc
    (∫ x : ℝ, |x| ^ q * Real.exp (-|x|)) =
        ∫ x : ℝ, (fun t : ℝ => t ^ q * Real.exp (-t)) |x| := by
          apply integral_congr_ae
          filter_upwards [] with x
          rfl
    _ = 2 * ∫ x : ℝ in Set.Ioi 0, x ^ q * Real.exp (-x) :=
      integral_comp_abs (f := fun x : ℝ => x ^ q * Real.exp (-x))
    _ = 2 * (Nat.factorial q : ℝ) := by rw [standardLaplace_raw_posIntegral q]

private theorem standardLaplace_raw_full_even_integrable (q : ℕ) :
    Integrable (fun x : ℝ => |x| ^ q * Real.exp (-|x|)) := by
  apply Integrable.of_integral_ne_zero
  rw [standardLaplace_raw_full_even q]
  positivity

private theorem standardLaplace_raw_first_integrable :
    Integrable (fun x : ℝ => x * Real.exp (-|x|)) := by
  refine (standardLaplace_raw_full_even_integrable 1).mono' (by fun_prop) ?_
  filter_upwards [] with x
  simp only [Real.norm_eq_abs, pow_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact le_rfl

private theorem standardLaplace_raw_first_integral :
    (∫ x : ℝ, x * Real.exp (-|x|)) = 0 := by
  have hi := standardLaplace_raw_first_integrable
  let f : ℝ → ℝ := fun x => x * Real.exp (-|x|)
  have hhalf : (∫ x : ℝ in Set.Iic 0, f x) = -∫ x : ℝ in Set.Ioi 0, f x := by
    have hc := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero] at hc
    rw [← hc, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [f]
    rw [abs_neg]
    ring
  have hsplit : (∫ x : ℝ, f x) =
      (∫ x : ℝ in Set.Iic 0, f x) + ∫ x : ℝ in Set.Ioi 0, f x := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hi.integrableOn hi.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
  rw [hsplit, hhalf]
  ring

private theorem standardLaplace_raw_second_integrable :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-|x|)) := by
  have h := standardLaplace_raw_full_even_integrable 2
  refine h.congr ?_
  filter_upwards [] with x
  rw [sq_abs]

private theorem standardLaplace_raw_second_integral :
    (∫ x : ℝ, x ^ 2 * Real.exp (-|x|)) = 4 := by
  have he := standardLaplace_raw_full_even 2
  have he' : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  rw [he'] at he
  norm_num at he ⊢
  convert he using 1

theorem standardLaplacePDF_id_integrable :
    Integrable (fun x : ℝ => x * standardLaplacePDF x) := by
  have h := standardLaplace_raw_first_integrable
  refine (h.div_const 2).congr ?_
  filter_upwards [] with x
  simp only [standardLaplacePDF]
  ring

theorem standardLaplacePDF_id_integral :
    (∫ x : ℝ, x * standardLaplacePDF x) = 0 := by
  have h := standardLaplace_raw_first_integral
  calc
    (∫ x : ℝ, x * standardLaplacePDF x) = ∫ x : ℝ, (x * Real.exp (-|x|)) / 2 := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [standardLaplacePDF]
      ring
    _ = (∫ x : ℝ, x * Real.exp (-|x|)) / 2 := by rw [integral_div]
    _ = 0 := by rw [h]; norm_num

theorem standardLaplacePDF_sq_integrable :
    Integrable (fun x : ℝ => x ^ 2 * standardLaplacePDF x) := by
  have h := standardLaplace_raw_second_integrable
  refine (h.div_const 2).congr ?_
  filter_upwards [] with x
  simp only [standardLaplacePDF]
  ring

theorem standardLaplacePDF_sq_integral :
    (∫ x : ℝ, x ^ 2 * standardLaplacePDF x) = 2 := by
  have h := standardLaplace_raw_second_integral
  calc
    (∫ x : ℝ, x ^ 2 * standardLaplacePDF x) =
        ∫ x : ℝ, (x ^ 2 * Real.exp (-|x|)) / 2 := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [standardLaplacePDF]
      ring
    _ = (∫ x : ℝ, x ^ 2 * Real.exp (-|x|)) / 2 := by rw [integral_div]
    _ = 2 := by rw [h]; norm_num

private theorem standardLaplace_raw_fourth_integrable :
    Integrable (fun x : ℝ => x ^ 4 * Real.exp (-|x|)) := by
  have h := standardLaplace_raw_full_even_integrable 4
  simpa only [show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]] using h

private theorem standardLaplace_raw_fourth_integral :
    (∫ x : ℝ, x ^ 4 * Real.exp (-|x|)) = 48 := by
  have h := standardLaplace_raw_full_even 4
  simp only [show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]] at h
  norm_num at h ⊢
  exact h

theorem standardLaplacePDF_fourth_integrable :
    Integrable (fun x : ℝ => x ^ 4 * standardLaplacePDF x) := by
  have h := standardLaplace_raw_fourth_integrable
  refine (h.div_const 2).congr ?_
  filter_upwards [] with x
  simp only [standardLaplacePDF]
  ring

theorem standardLaplacePDF_fourth_integral :
    (∫ x : ℝ, x ^ 4 * standardLaplacePDF x) = 24 := by
  have h := standardLaplace_raw_fourth_integral
  calc
    (∫ x : ℝ, x ^ 4 * standardLaplacePDF x) =
        ∫ x : ℝ, (x ^ 4 * Real.exp (-|x|)) / 2 := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [standardLaplacePDF]
      ring
    _ = (∫ x : ℝ, x ^ 4 * Real.exp (-|x|)) / 2 := by rw [integral_div]
    _ = 24 := by rw [h]; norm_num

theorem standardLaplaceLaw_integrable_id :
    Integrable (fun x : ℝ => x) standardLaplaceLaw := by
  rw [standardLaplaceLaw]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (standardLaplacePDF x)) := by
    apply Measurable.ennreal_ofReal
    unfold standardLaplacePDF
    fun_prop
  apply (integrable_withDensity_iff hm (by
      filter_upwards [] with x
      exact ENNReal.ofReal_lt_top)).mpr
  have hfun : (fun x : ℝ => x * (ENNReal.ofReal (standardLaplacePDF x)).toReal) =
      (fun x => x * standardLaplacePDF x) := by
    funext x
    simp only [ENNReal.toReal_ofReal (standardLaplacePDF_nonneg x)]
  rw [hfun]
  exact standardLaplacePDF_id_integrable

theorem standardLaplaceLaw_integral_id :
    (∫ x : ℝ, x ∂standardLaplaceLaw) = 0 := by
  rw [standardLaplaceLaw]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (standardLaplacePDF x)) := by
    apply Measurable.ennreal_ofReal
    unfold standardLaplacePDF
    fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul₀ (μ := (volume : Measure ℝ))
    hm.aemeasurable (by
      filter_upwards [] with x
      exact ENNReal.ofReal_lt_top) (fun x : ℝ => x)
  rw [h]
  have hfun : (fun x : ℝ => (ENNReal.ofReal (standardLaplacePDF x)).toReal • x) =
      (fun x => x * standardLaplacePDF x) := by
    funext x
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (standardLaplacePDF_nonneg x)]
    ring
  rw [hfun, standardLaplacePDF_id_integral]

theorem standardLaplaceLaw_integrable_sq :
    Integrable (fun x : ℝ => x ^ 2) standardLaplaceLaw := by
  rw [standardLaplaceLaw]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (standardLaplacePDF x)) := by
    apply Measurable.ennreal_ofReal
    unfold standardLaplacePDF
    fun_prop
  apply (integrable_withDensity_iff hm (by
      filter_upwards [] with x
      exact ENNReal.ofReal_lt_top)).mpr
  have hfun : (fun x : ℝ => x ^ 2 * (ENNReal.ofReal (standardLaplacePDF x)).toReal) =
      (fun x => x ^ 2 * standardLaplacePDF x) := by
    funext x
    simp only [ENNReal.toReal_ofReal (standardLaplacePDF_nonneg x)]
  rw [hfun]
  exact standardLaplacePDF_sq_integrable

theorem standardLaplaceLaw_integral_sq :
    (∫ x : ℝ, x ^ 2 ∂standardLaplaceLaw) = 2 := by
  rw [standardLaplaceLaw]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (standardLaplacePDF x)) := by
    apply Measurable.ennreal_ofReal
    unfold standardLaplacePDF
    fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul₀ (μ := (volume : Measure ℝ))
    hm.aemeasurable (by
      filter_upwards [] with x
      exact ENNReal.ofReal_lt_top) (fun x : ℝ => x ^ 2)
  rw [h]
  have hfun : (fun x : ℝ => (ENNReal.ofReal (standardLaplacePDF x)).toReal • x ^ 2) =
      (fun x => x ^ 2 * standardLaplacePDF x) := by
    funext x
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (standardLaplacePDF_nonneg x)]
    ring
  rw [hfun, standardLaplacePDF_sq_integral]

theorem standardLaplaceLaw_integrable_fourth :
    Integrable (fun x : ℝ => x ^ 4) standardLaplaceLaw := by
  rw [standardLaplaceLaw]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (standardLaplacePDF x)) := by
    apply Measurable.ennreal_ofReal
    unfold standardLaplacePDF
    fun_prop
  apply (integrable_withDensity_iff hm (by
      filter_upwards [] with x
      exact ENNReal.ofReal_lt_top)).mpr
  have hfun : (fun x : ℝ => x ^ 4 * (ENNReal.ofReal (standardLaplacePDF x)).toReal) =
      (fun x => x ^ 4 * standardLaplacePDF x) := by
    funext x
    simp only [ENNReal.toReal_ofReal (standardLaplacePDF_nonneg x)]
  rw [hfun]
  exact standardLaplacePDF_fourth_integrable

theorem standardLaplaceLaw_integral_fourth :
    (∫ x : ℝ, x ^ 4 ∂standardLaplaceLaw) = 24 := by
  rw [standardLaplaceLaw]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (standardLaplacePDF x)) := by
    apply Measurable.ennreal_ofReal
    unfold standardLaplacePDF
    fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul₀ (μ := (volume : Measure ℝ))
    hm.aemeasurable (by
      filter_upwards [] with x
      exact ENNReal.ofReal_lt_top) (fun x : ℝ => x ^ 4)
  rw [h]
  have hfun : (fun x : ℝ => (ENNReal.ofReal (standardLaplacePDF x)).toReal • x ^ 4) =
      (fun x => x ^ 4 * standardLaplacePDF x) := by
    funext x
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (standardLaplacePDF_nonneg x)]
    ring
  rw [hfun, standardLaplacePDF_fourth_integral]

theorem standardLaplaceLaw_Ioi_zero : standardLaplaceLaw (Set.Ioi 0) = ENNReal.ofReal (1/2 : ℝ) := by
  rw [standardLaplaceLaw, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal standardLaplacePDF_integrable.restrict
      (Eventually.of_forall (fun x => by unfold standardLaplacePDF; positivity))]
  congr 1
  have he : (∫ x in Set.Ioi (0 : ℝ), standardLaplacePDF x) =
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x)/2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [standardLaplacePDF, abs_of_pos (show 0 < x from hx)]
  rw [he, integral_div]
  have hi := integral_exp_mul_Ioi (a := -1) (by norm_num) 0
  simp only [neg_one_mul] at hi
  rw [hi]
  norm_num

instance standardLaplaceLaw_noAtoms : NullSingletonClass standardLaplaceLaw := by
  unfold standardLaplaceLaw
  infer_instance

theorem standardLaplaceLaw_Ici_zero : standardLaplaceLaw (Set.Ici 0) = ENNReal.ofReal (1/2 : ℝ) := by
  rw [← measure_congr (Ioi_ae_eq_Ici (μ := standardLaplaceLaw) (a := (0 : ℝ)))]
  exact standardLaplaceLaw_Ioi_zero

/-- The actual Laplace survival probability at any threshold. -/
theorem standardLaplaceLaw_Ici (t : ℝ) :
    standardLaplaceLaw (Set.Ici t) = ENNReal.ofReal
      (if 0 ≤ t then Real.exp (-t) / 2 else 1 - Real.exp t / 2) := by
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ← measure_congr (Ioi_ae_eq_Ici (μ := standardLaplaceLaw) (a := t)),
      standardLaplaceLaw, withDensity_apply _ measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal standardLaplacePDF_integrable.restrict
        (Eventually.of_forall (fun x => by unfold standardLaplacePDF; positivity))]
    congr 1
    have he : (∫ x in Set.Ioi t, standardLaplacePDF x) =
        ∫ x in Set.Ioi t, Real.exp (-x) / 2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [standardLaplacePDF, abs_of_nonneg (ht.trans hx.le)]
    rw [he, integral_div]
    have hi := integral_exp_mul_Ioi (a := -1) (by norm_num) t
    simpa using congrArg (fun z : ℝ => z / 2) hi
  · have hl : standardLaplaceLaw (Set.Iio t) = ENNReal.ofReal (Real.exp t / 2) := by
      rw [standardLaplaceLaw, withDensity_apply _ measurableSet_Iio,
        ← ofReal_integral_eq_lintegral_ofReal standardLaplacePDF_integrable.restrict
          (Eventually.of_forall (fun x => by unfold standardLaplacePDF; positivity))]
      congr 1
      have he : (∫ x in Set.Iio t, standardLaplacePDF x) =
          ∫ x in Set.Iio t, Real.exp x / 2 := by
        apply setIntegral_congr_fun measurableSet_Iio
        intro x hx
        simp only [standardLaplacePDF, abs_of_neg (hx.trans (lt_of_not_ge ht)), neg_neg]
      rw [he, integral_div, ← integral_Iic_eq_integral_Iio]
      have hi := integral_exp_mul_Iic (a := 1) (by norm_num) t
      simpa using congrArg (fun z : ℝ => z / 2) hi
    rw [ite_eq_right ht, ← Set.compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _),
      measure_univ, hl, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by positivity : 0 ≤ Real.exp t / 2)]


/-- Actual Laplace location-scale law, the affine image of the standard density. -/
def laplaceLocationLaw (θ b : ℝ) : Measure ℝ :=
  standardLaplaceLaw.map (fun z => θ+b*z)

instance laplaceLocationLaw_probability (θ b : ℝ) : IsProbabilityMeasure (laplaceLocationLaw θ b) := by
  unfold laplaceLocationLaw
  infer_instance

/-- Survival of a positive-scale Laplace law, with the original location units. -/
theorem laplaceLocationLaw_Ici (θ t : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationLaw θ b (Set.Ici t) = ENNReal.ofReal
      (if θ ≤ t then Real.exp (-(t - θ) / b) / 2
        else 1 - Real.exp ((t - θ) / b) / 2) := by
  rw [laplaceLocationLaw, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have he : (fun z => θ + b * z) ⁻¹' Set.Ici t = Set.Ici ((t - θ) / b) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, div_le_iff₀ hb]
    constructor <;> intro h <;> nlinarith
  rw [he, standardLaplaceLaw_Ici]
  have hc : 0 ≤ (t - θ) / b ↔ θ ≤ t := by
    rw [le_div_iff₀ hb]
    constructor <;> intro h <;> linarith
  simp only [hc, neg_div]

theorem laplaceLocationLaw_centered_integral (θ b : ℝ) :
    (∫ x : ℝ, (x - θ) ∂laplaceLocationLaw θ b) = 0 := by
  rw [laplaceLocationLaw]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he : (∫ x : ℝ, (θ + b * x - θ) ∂standardLaplaceLaw) =
      ∫ x : ℝ, b * x ∂standardLaplaceLaw := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [he, integral_const_mul, standardLaplaceLaw_integral_id, mul_zero]

theorem laplaceLocationLaw_centered_secondMoment (θ b : ℝ) :
    (∫ x : ℝ, (x - θ) ^ 2 ∂laplaceLocationLaw θ b) = 2 * b ^ 2 := by
  rw [laplaceLocationLaw]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he : (∫ x : ℝ, (θ + b * x - θ) ^ 2 ∂standardLaplaceLaw) =
      ∫ x : ℝ, b ^ 2 * x ^ 2 ∂standardLaplaceLaw := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [he, integral_const_mul, standardLaplaceLaw_integral_sq]
  ring

theorem laplaceLocationLaw_centered_fourthMoment (θ b : ℝ) :
    (∫ x : ℝ, (x - θ) ^ 4 ∂laplaceLocationLaw θ b) = 24 * b ^ 4 := by
  rw [laplaceLocationLaw]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he : (∫ x : ℝ, (θ + b * x - θ) ^ 4 ∂standardLaplaceLaw) =
      ∫ x : ℝ, b ^ 4 * x ^ 4 ∂standardLaplaceLaw := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [he, integral_const_mul, standardLaplaceLaw_integral_fourth]
  ring

theorem laplaceLocationLaw_upperHalf (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationLaw θ b (Set.Ici θ) = ENNReal.ofReal (1/2 : ℝ) := by
  rw [laplaceLocationLaw, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have he : (fun z => θ+b*z) ⁻¹' Set.Ici θ = Set.Ici 0 := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, le_add_iff_nonneg_right]
    exact (mul_nonneg_iff_of_pos_left hb)
  rw [he, standardLaplaceLaw_Ici_zero]

theorem laplaceLocationLaw_lowerHalf (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationLaw θ b (Set.Iio θ) = ENNReal.ofReal (1/2 : ℝ) := by
  rw [← Set.compl_Ici, measure_compl measurableSet_Ici (measure_ne_top _ _),
    laplaceLocationLaw_upperHalf θ hb, measure_univ]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : 0 ≤ (1/2 : ℝ))]
  norm_num

/-- The real density of the location-scale family for a positive scale. -/
def laplaceLocationPDF (θ b x : ℝ) : ℝ := standardLaplacePDF ((x-θ)/b)/b

theorem laplaceLocationPDF_nonneg (θ x : ℝ) {b : ℝ} (hb : 0 < b) :
    0 ≤ laplaceLocationPDF θ b x := by
  unfold laplaceLocationPDF standardLaplacePDF
  positivity

theorem laplaceLocationPDF_integrable (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (laplaceLocationPDF θ b) := by
  exact ((standardLaplacePDF_integrable.comp_div hb.ne').comp_sub_right θ).div_const b

/-- The explicit density is the same actual law as the affine construction. -/
theorem laplaceLocationPDF_law (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    volume.withDensity (fun x => ENNReal.ofReal (laplaceLocationPDF θ b x)) =
      laplaceLocationLaw θ b := by
  let e : ℝ ≃ᵐ ℝ :=
    { toEquiv :=
        { toFun := fun x => (x-θ)/b
          invFun := fun z => θ+b*z
          left_inv := by intro x; field_simp; ring
          right_inv := by intro x; field_simp; ring }
      measurable_toFun := by change Measurable (fun x : ℝ => (x-θ)/b); fun_prop
      measurable_invFun := by change Measurable (fun x : ℝ => θ+b*x); fun_prop }
  have he' (x : ℝ) : HasDerivAt e (b⁻¹) x := by
    change HasDerivAt (fun x : ℝ => (x-θ)/b) (b⁻¹) x
    have hh := ((hasDerivAt_id x).sub_const θ).div_const b
    simp only [one_div] at hh
    convert! hh using 1
  change volume.withDensity (fun x => ENNReal.ofReal (laplaceLocationPDF θ b x)) =
    (volume.withDensity (fun x => ENNReal.ofReal (standardLaplacePDF x))).map e.symm
  ext A hA
  rw [e.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul' hA he'
    (Eventually.of_forall (fun x => by unfold standardLaplacePDF; positivity)) standardLaplacePDF_integrable,
    withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
      (laplaceLocationPDF_integrable θ hb).restrict
      (Eventually.of_forall (fun x => laplaceLocationPDF_nonneg θ x hb))]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change standardLaplacePDF ((x-θ)/b)/b = |b⁻¹| *standardLaplacePDF ((x-θ)/b)
    rw [abs_of_pos (inv_pos.mpr hb)]
    ring

theorem laplaceLocationPDF_eq_exp (θ x : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationPDF θ b x = Real.exp (-|x-θ|/b)/(2*b) := by
  simp only [laplaceLocationPDF, standardLaplacePDF, abs_div, abs_of_pos hb, neg_div]
  ring

theorem laplaceLocationPDF_pos (θ x : ℝ) {b : ℝ} (hb : 0 < b) :
    0 < laplaceLocationPDF θ b x := by
  rw [laplaceLocationPDF_eq_exp θ x hb]
  positivity

/-- Positive-scale location laws have no atoms, including at the density cusp. -/
theorem laplaceLocationLaw_singleton (θ x : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationLaw θ b {x} = 0 := by
  rw [← laplaceLocationPDF_law θ hb]
  exact measure_singleton x

/-- Distinct locations give distinct laws at every fixed positive scale. -/
theorem laplaceLocationLaw_injective {b : ℝ} (hb : 0 < b) :
    Function.Injective (fun θ => laplaceLocationLaw θ b) := by
  intro θ t he
  change laplaceLocationLaw θ b = laplaceLocationLaw t b at he
  have hc (a : ℝ) : Continuous (laplaceLocationPDF a b) := by
    unfold laplaceLocationPDF standardLaplacePDF
    fun_prop
  rw [← laplaceLocationPDF_law θ hb, ← laplaceLocationPDF_law t hb] at he
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (hc θ).measurable.ennreal_ofReal.aemeasurable
    (hc t).measurable.ennreal_ofReal.aemeasurable).mp he
  have hr : laplaceLocationPDF θ b =ᵐ[volume] laplaceLocationPDF t b := by
    filter_upwards [hae] with x hx
    have hh := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (laplaceLocationPDF_nonneg θ x hb),
      ENNReal.toReal_ofReal (laplaceLocationPDF_nonneg t x hb)] using hh
  have hx := congrFun (Measure.eq_of_ae_eq hr (hc θ) (hc t)) θ
  rw [laplaceLocationPDF_eq_exp θ θ hb, laplaceLocationPDF_eq_exp t θ hb] at hx
  have hx' := (div_left_inj' (by positivity : (2*b : ℝ) ≠ 0)).mp hx
  have hd := Real.exp_injective hx'
  simp only [sub_self, abs_zero, neg_zero, zero_div] at hd
  have hz : |θ-t| = 0 := by
    have hh := (div_eq_zero_iff).mp hd.symm
    rcases hh with hh | hh
    · exact neg_eq_zero.mp hh
    · exact (hb.ne' hh).elim
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- Integrability of the fourth centered moment at every real scale. -/
theorem laplaceLocationLaw_integrable_centered_fourth (θ b : ℝ) :
    Integrable (fun x : ℝ => (x - θ) ^ 4) (laplaceLocationLaw θ b) := by
  rw [laplaceLocationLaw]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  have h := standardLaplaceLaw_integrable_fourth.const_mul (b ^ 4)
  convert h using 1
  funext x
  dsimp
  ring

/-- Extended nonnegative fourth moment, suitable for monotone moment bounds. -/
theorem standardLaplaceLaw_lintegral_fourth :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂standardLaplaceLaw) = ENNReal.ofReal (24 : ℝ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal standardLaplaceLaw_integrable_fourth
    (Filter.Eventually.of_forall (fun x => by positivity)), standardLaplaceLaw_integral_fourth]


/-- The centered fourth moment as a nonnegative extended integral. -/
theorem laplaceLocationLaw_lintegral_centered_fourth (θ b : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((x - θ) ^ 4) ∂laplaceLocationLaw θ b) =
      ENNReal.ofReal (24 * b ^ 4) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (laplaceLocationLaw_integrable_centered_fourth θ b)
    (Filter.Eventually.of_forall (fun x => by positivity)),
    laplaceLocationLaw_centered_fourthMoment]

end FormalDP
