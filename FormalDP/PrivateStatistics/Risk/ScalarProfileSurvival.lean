import FormalDP.PrivateStatistics.Risk.ScalarProfileLowerBound
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Survival-to-moment interfaces for scalar profile risks

The layer-cake step is independent of the particular formula for a profile
survival certificate.  This module exposes that step as a reusable theorem:
any lower bound for the absolute survival function yields the corresponding
extended second-moment lower bound.  A scalar additive-profile wrapper then
instantiates the theorem with the survival certificate used in the paper.

The statements allow extended integrals and do not assume a finite second
moment.  They also stop before any averaging, tightness, or minimax argument.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace FormalDP

/-! ### Abstract absolute-survival layer cake -/

/-- Exact layer cake for the squared moment, including infinite moments. -/
theorem scalarSecondMoment_eq_absSurvival_integral (μ : Measure ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), μ {a : ℝ | t < |a|} * ENNReal.ofReal (2 * t) := by
  have hcake := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul
    (f := fun z : ℝ => |z|) (g := fun t : ℝ => 2 * t) μ
    (Eventually.of_forall (fun z => abs_nonneg z))
    (continuous_abs.measurable.aemeasurable)
    (fun t _ht => (continuous_id.intervalIntegrable 0 t).const_mul 2)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by norm_num) ht.le)
  have hleft :
      (∫⁻ z : ℝ, ENNReal.ofReal
          (∫ u in (0 : ℝ)..|z|, 2 * u) ∂μ) =
        ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
    apply lintegral_congr
    intro z
    congr 1
    rw [intervalIntegral.integral_const_mul, integral_id]
    have hz : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith [abs_nonneg z]
  rw [hleft] at hcake
  exact hcake

/-- Scaling a real law scales its extended second moment, including zero
scale and infinite moments. -/
theorem scalarSecondMoment_map_mul (μ : Measure ℝ) (c : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ.map (fun z : ℝ => c*z)) =
      ENNReal.ofReal (c^2) * ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  exact lintegral_const_mul _ (by fun_prop)

/-- An arbitrary absolute-survival lower bound gives a lower bound for the
extended squared moment.  The function `b` need not be measurable: the
extended integral on the right is still well-defined, and the theorem is
therefore suitable for survival certificates obtained by truncation. -/
theorem scalarSecondMoment_lower_bound_of_absSurvival
    (μ : Measure ℝ) (b : ℝ → ℝ≥0∞)
    (hTail : ∀ t ∈ Ioi (0 : ℝ),
      b t ≤ μ {a : ℝ | t < |a|}) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) ≥
      ∫⁻ t in Ioi (0 : ℝ), b t * ENNReal.ofReal (2 * t) := by
  rw [scalarSecondMoment_eq_absSurvival_integral]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  exact mul_le_mul_left (hTail t ht) _

/-- Equality in a finite sharp second-moment bound forces equality in every
positive tail when the certificate and actual tails are continuous. -/
theorem scalarSecondMoment_absSurvival_eq_of_sharp
    (μ : Measure ℝ) (b : ℝ → ℝ≥0∞)
    (hb : ContinuousOn b (Ioi (0 : ℝ)))
    (hμ : ContinuousOn (fun t : ℝ => μ {a : ℝ | t < |a|}) (Ioi (0 : ℝ)))
    (hTail : ∀ t ∈ Ioi (0 : ℝ), b t ≤ μ {a : ℝ | t < |a|})
    (hfinite : (∫⁻ t in Ioi (0 : ℝ), b t * ENNReal.ofReal (2 * t)) ≠ ∞)
    (hsharp : (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), b t * ENNReal.ofReal (2 * t)) :
    ∀ t ∈ Ioi (0 : ℝ), μ {a : ℝ | t < |a|} = b t := by
  have hweight : Measurable (fun t : ℝ => ENNReal.ofReal (2 * t)) := by fun_prop
  have hle : (fun t => b t * ENNReal.ofReal (2 * t)) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => μ {a : ℝ | t < |a|} * ENNReal.ofReal (2 * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_mul_left (hTail t ht) _
  have he := ae_eq_of_ae_le_of_lintegral_le hle hfinite
    ((hμ.aemeasurable measurableSet_Ioi).mul hweight.aemeasurable)
    ((scalarSecondMoment_eq_absSurvival_integral μ).symm.trans hsharp).le
  have ht : b =ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => μ {a : ℝ | t < |a|}) := by
    filter_upwards [he, ae_restrict_mem measurableSet_Ioi] with t he ht
    have ht0 : 0 < t := ht
    exact (ENNReal.mul_left_inj (by positivity : ENNReal.ofReal (2 * t) ≠ 0)
      ENNReal.ofReal_ne_top).mp he
  exact fun t ht' => (Measure.eqOn_open_of_ae_eq ht isOpen_Ioi hb hμ ht').symm

/-! ### The profile certificate as an absolute-survival input -/

/-- The additive scalar profile certificate can be fed directly to the
abstract layer-cake interface.  This keeps the profile-specific event
argument separate from the measure-theoretic moment argument. -/
theorem additiveProfile_secondMoment_lower_bound_of_absSurvival
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hhalf : (μ (Ioi (0 : ℝ))).toReal = (1 / 2 : ℝ)) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) ≥
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
          Real.exp (κ * t))) * ENNReal.ofReal (2 * t) := by
  apply scalarSecondMoment_lower_bound_of_absSurvival μ
  intro t ht
  have hsurv := additiveProfile_survival_lower_bound μ K hK hκ hκ1 hhalf ht.le
  have hμtop : μ (Ioi t) ≠ ∞ := measure_ne_top μ _
  have hsurv' :
      ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t))) ≤ μ (Ioi t) := by
    rw [← ENNReal.ofReal_toReal hμtop]
    exact ENNReal.ofReal_le_ofReal hsurv
  apply hsurv'.trans
  apply measure_mono
  intro a ha
  change t < a at ha
  exact lt_abs.mpr (Or.inl ha)

end FormalDP
