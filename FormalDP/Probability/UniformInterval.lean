import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A bounded uniform noise law

This file records the normalized uniform law on `[-1/2, 1/2]`.  The law is
represented directly as restricted Lebesgue measure, so its support and its
moments can be used without introducing a density-with-respect-to-volume
layer.  The interval has length one, hence no extra normalization constant is
needed.
-/
noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Interval

namespace FormalDP

/-- The uniform probability law on `[-1/2, 1/2]`. -/
def uniformHalfLaw : Measure ℝ :=
  volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ))

instance uniformHalfLaw_probability : IsProbabilityMeasure uniformHalfLaw where
  measure_univ := by
    rw [uniformHalfLaw, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- The law is supported on its defining interval. -/
theorem uniformHalfLaw_ae_mem_Icc :
    ∀ᵐ x ∂uniformHalfLaw, x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
  rw [uniformHalfLaw]
  exact ae_restrict_mem measurableSet_Icc

theorem uniformHalfLaw_integrable_id :
    Integrable (fun x : ℝ => x) uniformHalfLaw := by
  rw [uniformHalfLaw]
  exact (continuous_id.integrableOn_Icc).integrable

theorem uniformHalfLaw_integrable_sq :
    Integrable (fun x : ℝ => x ^ 2) uniformHalfLaw := by
  rw [uniformHalfLaw]
  exact (continuous_pow 2).integrableOn_Icc.integrable

/-- The uniform law is centered. -/
theorem uniformHalfLaw_integral_id :
    (∫ x : ℝ, x ∂uniformHalfLaw) = 0 := by
  change (∫ x : ℝ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), x ∂volume) = 0
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le
    (by norm_num : (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ)), integral_id]
  norm_num

/-- The second moment of the unit-length centered uniform law is `1/12`. -/
theorem uniformHalfLaw_integral_sq :
    (∫ x : ℝ, x ^ 2 ∂uniformHalfLaw) = 1 / 12 := by
  change (∫ x : ℝ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), x ^ 2 ∂volume) = 1 / 12
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le
    (by norm_num : (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ)), integral_pow]
  norm_num

/-- The centered first moment, in the form used by location families. -/
theorem uniformHalfLaw_centered_integral :
    (∫ x : ℝ, (x - 0) ∂uniformHalfLaw) = 0 := by
  simpa using uniformHalfLaw_integral_id

/-- The centered second moment, in the form used by quadratic risk bounds. -/
theorem uniformHalfLaw_centered_secondMoment :
    (∫ x : ℝ, (x - 0) ^ 2 ∂uniformHalfLaw) = 1 / 12 := by
  simpa using uniformHalfLaw_integral_sq

/-- Location-scale pushforward of the centered uniform law.  The scale is
allowed to be zero, in which case the law is a point mass; this makes the
endpoint algebra total and leaves positivity requirements to callers that
need an actual interval. -/
def uniformLocationLaw (θ b : ℝ) : Measure ℝ :=
  uniformHalfLaw.map (fun z => θ + b * z)

/-- The uniform density on the symmetric interval `[-L,L]`. -/
def uniformRadiusPDF (L x : ℝ) : ℝ :=
  (Set.Icc (-L) L).indicator (fun _ => (1 / (2 * L))) x

theorem uniformRadiusPDF_measurable (L : ℝ) :
    Measurable (uniformRadiusPDF L) := by
  unfold uniformRadiusPDF
  exact measurable_const.indicator measurableSet_Icc

theorem uniformRadiusPDF_nonneg (L x : ℝ) (hL : 0 < L) :
    0 ≤ uniformRadiusPDF L x := by
  unfold uniformRadiusPDF
  by_cases hx : x ∈ Set.Icc (-L) L
  · simp only [Set.indicator_of_mem hx]
    positivity
  · simp only [Set.indicator_of_notMem hx]
    positivity

theorem uniformRadiusPDF_integrable (L : ℝ) (hL : 0 < L) :
    Integrable (uniformRadiusPDF L) := by
  unfold uniformRadiusPDF
  exact (continuous_const.div_const (2 * L)).integrableOn_Icc.integrable_indicator
    measurableSet_Icc

theorem uniformRadiusPDF_integral (L : ℝ) (hL : 0 < L) :
    (∫ x : ℝ, uniformRadiusPDF L x) = 1 := by
  unfold uniformRadiusPDF
  rw [integral_indicator measurableSet_Icc]
  change (∫ x : ℝ in Set.Icc (-L) L, (1 / (2 * L))) = 1
  rw [integral_const]
  change ENNReal.toReal ((volume.restrict (Set.Icc (-L) L)) Set.univ) •
      (1 / (2 * L)) = 1
  rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal]
  · norm_num [smul_eq_mul]
    field_simp
    norm_num
  · linarith

theorem uniformRadiusPDF_law (L : ℝ) (hL : 0 < L) :
    volume.withDensity (fun x => ENNReal.ofReal (uniformRadiusPDF L x)) =
      uniformLocationLaw 0 (2 * L) := by
  let g : ℝ → ℝ :=
    (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ℝ))
  have hg_nonneg : 0 ≤ᵐ[volume] g :=
    Filter.Eventually.of_forall (fun x => by
      unfold g
      by_cases hx : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · simp only [Set.indicator_of_mem hx]
        norm_num
      · simp only [Set.indicator_of_notMem hx]
        positivity)
  have hg_int : Integrable g := by
    unfold g
    exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg_law :
      volume.withDensity (fun x => ENNReal.ofReal (g x)) = uniformHalfLaw := by
    have heq : (fun x => ENNReal.ofReal (g x)) =
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
          (fun _ => (1 : ENNReal)) := by
      funext x
      by_cases hx : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · simp only [g, Set.indicator_of_mem hx]
        norm_num
      · simp only [g, Set.indicator_of_notMem hx]
        norm_num
    calc
      volume.withDensity (fun x => ENNReal.ofReal (g x)) =
          volume.withDensity
            ((Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
              (fun _ => (1 : ENNReal))) := by rw [heq]
      _ = volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
        rw [show (fun x : ℝ => (1 : ENNReal)) = (1 : ℝ → ENNReal) by
          funext x; rfl]
        exact withDensity_indicator_one (μ := (volume : Measure ℝ)) measurableSet_Icc
      _ = uniformHalfLaw := rfl
  let e : ℝ ≃ᵐ ℝ :=
    { toEquiv :=
        { toFun := fun x => x / (2 * L)
          invFun := fun z => (2 * L) * z
          left_inv := by intro x; field_simp
          right_inv := by intro x; field_simp }
      measurable_toFun := by change Measurable (fun x : ℝ => x / (2 * L)); fun_prop
      measurable_invFun := by change Measurable (fun x : ℝ => (2 * L) * x); fun_prop }
  have he' (x : ℝ) : HasDerivAt e ((2 * L)⁻¹) x := by
    change HasDerivAt (fun x : ℝ => x / (2 * L)) ((2 * L)⁻¹) x
    simpa [one_div] using (hasDerivAt_id x).div_const (2 * L)
  rw [uniformLocationLaw]
  change volume.withDensity (fun x => ENNReal.ofReal (uniformRadiusPDF L x)) =
    uniformHalfLaw.map (fun z => 0 + (2 * L) * z)
  rw [← hg_law, show (fun z : ℝ => 0 + (2 * L) * z) = e.symm by
    funext z
    change 0 + (2 * L) * z = (2 * L) * z
    ring]
  ext A hA
  rw [e.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul' hA he'
    hg_nonneg hg_int,
    withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal
      (uniformRadiusPDF_integrable L hL).restrict
      (Filter.Eventually.of_forall (fun x => uniformRadiusPDF_nonneg L x hL))]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change uniformRadiusPDF L x =
      |(2 * L)⁻¹| * g (x / (2 * L))
    rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < (2 * L)))]
    unfold uniformRadiusPDF g
    by_cases hx : x ∈ Set.Icc (-L) L
    · have hxc : x / (2 * L) ∈
          Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        constructor
        · apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).2
          simpa [mul_comm] using hx.1
        · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L)).2
          simpa [mul_comm] using hx.2
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hxc]
      field_simp
    · have hxc : x / (2 * L) ∉
          Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        intro h
        rcases h with ⟨hlo, hhi⟩
        apply hx
        constructor
        · simpa [mul_comm] using
            (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hlo
        · simpa [mul_comm] using
            (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp hhi
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxc, mul_zero]

instance uniformLocationLaw_probability (θ b : ℝ) :
    IsProbabilityMeasure (uniformLocationLaw θ b) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem uniformLocationLaw_centered_integral (θ b : ℝ) :
    (∫ x : ℝ, (x - θ) ∂uniformLocationLaw θ b) = 0 := by
  rw [uniformLocationLaw, integral_map (by fun_prop) (by fun_prop)]
  have he : (∫ z : ℝ, (θ + b * z - θ) ∂uniformHalfLaw) =
      ∫ z : ℝ, b * z ∂uniformHalfLaw := by
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  rw [he, integral_const_mul, uniformHalfLaw_integral_id, mul_zero]

theorem uniformLocationLaw_centered_secondMoment (θ b : ℝ) :
    (∫ x : ℝ, (x - θ) ^ 2 ∂uniformLocationLaw θ b) = b ^ 2 / 12 := by
  rw [uniformLocationLaw, integral_map (by fun_prop) (by fun_prop)]
  have he : (∫ z : ℝ, (θ + b * z - θ) ^ 2 ∂uniformHalfLaw) =
      ∫ z : ℝ, b ^ 2 * z ^ 2 ∂uniformHalfLaw := by
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  rw [he, integral_const_mul, uniformHalfLaw_integral_sq]
  ring

/-- The compactly supported noise has a finite fourth moment. -/
theorem uniformHalfLaw_integrable_fourth :
    Integrable (fun x : ℝ => x ^ 4) uniformHalfLaw := by
  rw [uniformHalfLaw]
  exact (continuous_pow 4).integrableOn_Icc.integrable

/-- Exact fourth moment of the unit-length centered uniform law. -/
theorem uniformHalfLaw_integral_fourth :
    (∫ x : ℝ, x ^ 4 ∂uniformHalfLaw) = 1 / 80 := by
  change (∫ x : ℝ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), x ^ 4 ∂volume) = 1 / 80
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le
    (by norm_num : (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ)), integral_pow]
  norm_num

/-- Fourth centered moment, including the degenerate zero scale. -/
theorem uniformLocationLaw_centered_fourthMoment (θ b : ℝ) :
    (∫ x : ℝ, (x - θ) ^ 4 ∂uniformLocationLaw θ b) = b ^ 4 / 80 := by
  rw [uniformLocationLaw, integral_map (by fun_prop) (by fun_prop)]
  have he : (∫ z : ℝ, (θ + b * z - θ) ^ 4 ∂uniformHalfLaw) =
      ∫ z : ℝ, b ^ 4 * z ^ 4 ∂uniformHalfLaw := by
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  rw [he, integral_const_mul, uniformHalfLaw_integral_fourth]
  ring

/-- Integrability of the fourth centered moment at every real scale. -/
theorem uniformLocationLaw_integrable_centered_fourth (θ b : ℝ) :
    Integrable (fun x : ℝ => (x - θ) ^ 4) (uniformLocationLaw θ b) := by
  rw [uniformLocationLaw]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  have h := uniformHalfLaw_integrable_fourth.const_mul (b ^ 4)
  convert h using 1
  funext x
  dsimp
  ring

/-- Extended nonnegative fourth moment, suitable for monotone moment bounds. -/
theorem uniformHalfLaw_lintegral_fourth :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂uniformHalfLaw) = ENNReal.ofReal (1 / 80 : ℝ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal uniformHalfLaw_integrable_fourth
    (Filter.Eventually.of_forall (fun x => by positivity)), uniformHalfLaw_integral_fourth]


/-- The centered fourth moment as a nonnegative extended integral. -/
theorem uniformLocationLaw_lintegral_centered_fourth (θ b : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((x - θ) ^ 4) ∂uniformLocationLaw θ b) =
      ENNReal.ofReal (b ^ 4 / 80) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (uniformLocationLaw_integrable_centered_fourth θ b)
    (Filter.Eventually.of_forall (fun x => by positivity)),
    uniformLocationLaw_centered_fourthMoment]

end FormalDP
