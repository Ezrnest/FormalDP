import FormalDP.Privacy.Profile

/-!
# Approximate DP / scaled profile inputs

The privacy-regime construction feeds a profile kernel with a calibrated
multiple of a data-dependent histogram.  This file isolates the metric
calculation behind that step: a nonnegative scalar multiplies the input
sensitivity, and the two profile terms are then checked at the resulting
calibrated radius.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
  [MeasurableSpace Z] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableConstSMul ℝ E]
variable {n : ℕ}

/-- A nonnegative scaling of a profile query preserves approximate DP whenever
the profile factor and defect are bounded at the scaled sensitivity.  The
statement is the exact privacy interface used for calibrated histogram inputs
`r • Hₙ`; the query itself is still required to be defined on every dataset.
-/
theorem isApproxDP_of_nonneg_scaled_profileKernel
    (K : ProfileKernel κ E Z) (q : Dataset X n → E) (hq : Measurable q)
    (r γ ε δ : ℝ) (hr : 0 ≤ r)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ γ)
    (hfactor : profileFactor κ (r * γ) ≤ approxDPFactor ε)
    (hdefect : profileDefect κ (r * γ) ≤ approxDPDefect δ) :
    IsApproxDP
      (K.mechanism (fun S : Dataset X n => r • q S) (hq.const_smul r)) ε δ := by
  apply isApproxDP_of_profileKernel K
    (fun S : Dataset X n => r • q S) (hq.const_smul r)
  · intro S T hST
    have hdist : dist (r • q S) (r • q T) ≤ r * γ := by
      calc
        dist (r • q S) (r • q T) = ‖r‖ * dist (q S) (q T) :=
          dist_smul₀ r (q S) (q T)
        _ = r * dist (q S) (q T) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hr]
        _ ≤ r * γ := mul_le_mul_of_nonneg_left (hSens S T hST) hr
    exact (profileFactor_mono_of_le hκ hdist).trans hfactor
  · intro S T hST
    have hdist : dist (r • q S) (r • q T) ≤ r * γ := by
      calc
        dist (r • q S) (r • q T) = ‖r‖ * dist (q S) (q T) :=
          dist_smul₀ r (q S) (q T)
        _ = r * dist (q S) (q T) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hr]
        _ ≤ r * γ := mul_le_mul_of_nonneg_left (hSens S T hST) hr
    exact (profileDefect_mono_of_le hκ hκ1 dist_nonneg hdist).trans hdefect

end FormalDP
end
