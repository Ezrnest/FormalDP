import FormalDP.Analysis.UnimodalFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import FormalDP.Statistics.DensityModels.TangentL1
import FormalDP.Analysis.Lp

/-!
# Absolutely continuous unimodal location densities

The normalized density assumptions imply the actual translated score moments,
including density zeros and nonsmooth modes. For any central L¹ model of
these densities, uniqueness of the L¹ derivative identifies the score tangent
norm with mode height times the absolute location direction. Central L¹
regularity is an explicit inherited model assumption, not asserted from the
shape assumptions alone.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP

/-- A normalized nonnegative location density with the manuscript's shape
and local absolute continuity assumptions; density zeros are allowed. -/
structure UnimodalLocationDensity where
  density : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ density x
  integral_one : (∫ x, density x) = 1
  locallyAC : ∀ a b, AbsolutelyContinuousOnInterval density a b
  monotone_left : MonotoneOn density (Iic 0)
  antitone_right : AntitoneOn density (Ici 0)
  tail_left : Tendsto density atBot (𝓝 0)
  tail_right : Tendsto density atTop (𝓝 0)


namespace UnimodalLocationDensity
variable (D : UnimodalLocationDensity)

theorem continuous : Continuous D.density := locallyAbsolutelyContinuous_continuous D.locallyAC

theorem integrable : Integrable D.density := integrable_of_integral_eq_one D.integral_one

theorem integrable_deriv : Integrable (deriv D.density) :=
  unimodal_integrable_deriv D.locallyAC D.monotone_left D.antitone_right D.tail_left D.tail_right

theorem mode_pos : 0 < D.density 0 := by
  have hb (x : ℝ) : D.density x ≤ D.density 0 := by
    by_cases hx : x ≤ 0
    · exact D.monotone_left hx (by simp) hx
    · exact D.antitone_right (by simp) (le_of_not_ge hx) (le_of_not_ge hx)
  by_contra hz
  have hzero : D.density = fun _ => 0 := by
    funext x
    exact le_antisymm ((hb x).trans (le_of_not_gt hz)) (D.nonneg x)
  have hi := D.integral_one
  simp [hzero] at hi

theorem density_measurable (θ : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal (D.density (x - θ))) :=
  (D.continuous.measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal

/-- The actual translated observation law. -/
def law (θ : ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (D.density (x - θ)))

instance law_probability (θ : ℝ) : IsProbabilityMeasure (D.law θ) where
  measure_univ := by
    rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (D.integrable.comp_sub_right θ)
        (Eventually.of_forall (fun x => D.nonneg (x - θ))),
      integral_sub_right_eq_self, D.integral_one]
    norm_num

/-- The totalized location score equals zero on density zeros. -/
def score (θ x : ℝ) : ℝ := -deriv D.density (x - θ) / D.density (x - θ)

theorem score_measurable (θ : ℝ) : Measurable (D.score θ) := by
  unfold score
  exact ((measurable_deriv D.density).comp (by fun_prop)).neg.div
    (D.continuous.measurable.comp (by fun_prop))

/-- The weighted score identity is valid even outside the support. -/
theorem density_mul_score (θ x : ℝ) : D.density (x - θ) * D.score θ x =
    -deriv D.density (x - θ) := by
  by_cases hz : D.density (x - θ) = 0
  · rw [nonnegative_deriv_eq_zero_of_zero D.nonneg hz]
    simp [hz]
  · unfold score
    field_simp

theorem density_mul_abs_score (θ x : ℝ) : D.density (x - θ) * |D.score θ x| =
    |deriv D.density (x - θ)| := by
  have h := congrArg abs (D.density_mul_score θ x)
  simpa only [abs_mul, abs_neg, abs_of_nonneg (D.nonneg (x - θ))] using h

/-- Integrability of the actual location score is derived from the density assumptions. -/
theorem score_integrable (θ : ℝ) : Integrable (D.score θ) (D.law θ) := by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul' (D.density_measurable θ)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (D.nonneg _), smul_eq_mul, D.density_mul_score]
  exact D.integrable_deriv.neg.comp_sub_right θ

/-- The score is centered under the actual translated density law. -/
theorem score_mean (θ : ℝ) : (∫ x, D.score θ x ∂D.law θ) = 0 := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (D.density_measurable θ)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (D.nonneg _), smul_eq_mul, D.density_mul_score]
  rw [integral_sub_right_eq_self (fun x => -deriv D.density x), integral_neg,
    unimodal_integral_deriv_zero D.locallyAC D.monotone_left D.antitone_right D.tail_left D.tail_right,
    neg_zero]

/-- `q₀(1)=f(0)`: the absolute score moment of the actual location law. -/
theorem score_abs_mean (θ : ℝ) : (∫ x, |D.score θ x| ∂D.law θ) = 2 * D.density 0 := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (D.density_measurable θ)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (D.nonneg _), smul_eq_mul, D.density_mul_abs_score]
  rw [integral_sub_right_eq_self (fun x => |deriv D.density x|)]
  exact unimodal_integral_abs_deriv D.locallyAC D.monotone_left D.antitone_right D.tail_left D.tail_right


/-- The actual density derivative with respect to location, wherever the
base density is differentiable. -/
theorem density_hasDerivAt_location (θ x : ℝ)
    (hx : DifferentiableAt ℝ D.density (x - θ)) :
    HasDerivAt (fun t => D.density (x - t))
      (D.density (x - θ) * D.score θ x) θ := by
  rw [D.density_mul_score]
  simpa only [Function.comp_def, mul_neg_one] using
    hx.hasDerivAt.comp θ ((hasDerivAt_id θ).const_sub x)

/-- The score is the actual log-density derivative at every positive-density
differentiability point. -/
theorem logDensity_hasDerivAt_location (θ x : ℝ)
    (hx : DifferentiableAt ℝ D.density (x - θ)) (hp : D.density (x - θ) ≠ 0) :
    HasDerivAt (fun t => Real.log (D.density (x - t))) (D.score θ x) θ := by
  convert (D.density_hasDerivAt_location θ x hx).log hp using 1
  field_simp

/-- The exceptional derivative set remains null after translating observations. -/
theorem ae_differentiableAt_shift (θ : ℝ) :
    ∀ᵐ x, DifferentiableAt ℝ D.density (x - θ) := by
  exact (measurePreserving_sub_right (volume : Measure ℝ) θ).quasiMeasurePreserving.ae
    (locallyAbsolutelyContinuous_ae_differentiableAt D.locallyAC)

/-- The score is a log-density derivative almost surely under the actual law,
without imposing strictly positive density on the entire sample space. -/
theorem ae_logDensity_hasDerivAt_location (θ : ℝ) :
    ∀ᵐ x ∂D.law θ, HasDerivAt (fun t => Real.log (D.density (x - t))) (D.score θ x) θ := by
  rw [law, ae_withDensity_iff (D.density_measurable θ)]
  filter_upwards [D.ae_differentiableAt_shift θ] with x hx hp
  apply D.logDensity_hasDerivAt_location θ x hx
  intro hz
  simp [hz] at hp


/-- Any central L¹ representation of these actual translated densities has
this location derivative. Central regularity is inherited from the ambient
model; the score identity is proved, not supplied. -/
theorem central_derivative_eq {U : Set (E 1)}
    (M : CentralL1DensityModel (volume : Measure ℝ) U)
    (hmodel : ∀ θ : U, (fun x => (M.density θ.val x : ℝ)) =ᵐ[volume]
      fun x => D.density (x - θ.val 0)) (h : E 1) :
    M.derivative h =ᵐ[volume] fun x => -deriv D.density (x - M.center 0) * h 0 := by
  let F : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun t =>
    M.densityMap (localParameterLine ⟨M.center, M.center_mem⟩ h t).val
  let f : ℝ → ℝ → ℝ := fun t x =>
    D.density (x - (localParameterLine ⟨M.center, M.center_mem⟩ h t).val 0)
  have hline : HasDerivAt (fun t : ℝ => M.center + t • h) h 0 := by
    convert! (hasDerivAt_const (0 : ℝ) M.center).add
      ((hasDerivAt_id (0 : ℝ)).smul_const h) using 1
    simp
  have hF : HasDerivAt F (M.derivative h) 0 := by
    have hc := (by simpa using M.densityMap_hasFDerivAt :
      HasFDerivAt M.densityMap M.derivative (M.center + (0 : ℝ) • h)).comp_hasDerivAt 0 hline
    apply hc.congr_of_eventuallyEq
    filter_upwards [M.parameterLine_eventually_eq h] with t ht
    exact congrArg M.densityMap ht
  apply l1_derivative_eq_pointwise F (M.derivative h) f _ hF
  · intro t
    exact (M.densityMap_eq _).trans (hmodel _)
  · filter_upwards [D.ae_differentiableAt_shift (M.center 0)] with x hx
    have hp : HasDerivAt (fun t : ℝ => M.center 0 + t * h 0) (h 0) 0 := by
      convert! (hasDerivAt_const (0 : ℝ) (M.center 0)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (h 0)) using 1
      simp
    have hout : HasDerivAt (fun z : ℝ => D.density (x - z))
        (-deriv D.density (x - M.center 0)) (M.center 0 + (0 : ℝ) * h 0) := by
      simpa only [zero_mul, add_zero, D.density_mul_score] using
        D.density_hasDerivAt_location (M.center 0) x hx
    have hd := hout.comp_of_eq 0 hp rfl
    apply hd.congr_of_eventuallyEq
    filter_upwards [M.parameterLine_eventually_eq h] with t ht
    simp [f, ht, PiLp.add_apply, PiLp.smul_apply]

/-- The norm of the actual central L¹ density derivative, in location units. -/
theorem central_derivative_norm {U : Set (E 1)}
    (M : CentralL1DensityModel (volume : Measure ℝ) U)
    (hmodel : ∀ θ : U, (fun x => (M.density θ.val x : ℝ)) =ᵐ[volume]
      fun x => D.density (x - θ.val 0)) (h : E 1) :
    ‖M.derivative h‖ = 2 * D.density 0 * |h 0| := by
  rw [L1.norm_eq_integral_norm]
  have he := (D.central_derivative_eq M hmodel h).fun_comp norm
  simp only [Function.comp_def] at he
  rw [integral_congr_ae he]
  simp only [norm_mul, norm_neg, Real.norm_eq_abs]
  rw [integral_mul_const, integral_sub_right_eq_self (fun x => |deriv D.density x|),
    unimodal_integral_abs_deriv D.locallyAC D.monotone_left D.antitone_right D.tail_left D.tail_right]

/-- The central model has exactly the translated observation laws. -/
theorem central_modelLaw_eq {U : Set (E 1)}
    (M : CentralL1DensityModel (volume : Measure ℝ) U)
    (hmodel : ∀ θ : U, (fun x => (M.density θ.val x : ℝ)) =ᵐ[volume]
      fun x => D.density (x - θ.val 0)) (θ : U) :
    M.modelLaw θ = D.law (θ.val 0) := by
  apply withDensity_congr_ae
  filter_upwards [hmodel θ] with x hx
  simpa only [ENNReal.ofReal_coe_nnreal] using congrArg ENNReal.ofReal hx

/-- The original half-L¹ tangent norm for every location direction. -/
theorem central_score_norm {U : Set (E 1)}
    (M : CentralL1DensityModel (volume : Measure ℝ) U)
    (hmodel : ∀ θ : U, (fun x => (M.density θ.val x : ℝ)) =ᵐ[volume]
      fun x => D.density (x - θ.val 0)) (h : E 1) :
    ‖M.scoreHalfTangentCoordinate h‖ = D.density 0 * |h 0| := by
  rw [M.scoreHalfTangentCoordinate_norm]
  have hn := M.norm_derivative h
  simp only [Real.norm_eq_abs] at hn
  rw [← hn, D.central_derivative_norm M hmodel h]
  ring

end UnimodalLocationDensity
end FormalDP
