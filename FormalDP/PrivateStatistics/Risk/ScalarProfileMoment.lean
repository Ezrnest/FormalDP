import FormalDP.PrivateStatistics.Risk.ScalarProfileSurvival

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace FormalDP

/-! The survival certificate can be integrated without assuming that the
second moment is finite. The right-hand side is an extended nonnegative
integral, so the statement also records when the profile certificate forces an
infinite second moment. -/

theorem additiveProfile_secondMoment_lower_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hhalf : (μ (Ioi (0 : ℝ))).toReal = (1 / 2 : ℝ)) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) ≥
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
            Real.exp (κ * t))) := by
  simpa only [mul_comm] using
    additiveProfile_secondMoment_lower_bound_of_absSurvival μ K hK hκ hκ1 hhalf

end FormalDP
