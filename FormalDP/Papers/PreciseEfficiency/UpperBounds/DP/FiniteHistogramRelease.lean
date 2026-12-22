import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration
import FormalDP.Privacy.ProfileScaling

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / FiniteHistogramRelease

The finite-histogram privacy step is independent of the sampling law and of
the eventual risk approximation.  This module packages that step for an
arbitrary measurable histogram query.  The query is defined on the full
dataset space, so the resulting mechanism remains private at every input.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {X E Z Y : Type*} [MeasurableSpace X] [MeasurableSpace E]
  [MeasurableSpace Z] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableConstSMul ℝ E]
variable {n : ℕ}

/-- Finite-histogram privacy from a single-record sensitivity bound.  The
calibration condition is stated as `r * γ ≤ ηκ(ε,δ)` rather than by dividing
by either scale, so zero-budget and zero-sensitivity endpoints remain valid.
-/
theorem isApproxDP_finiteHistogramRelease
    (K : ProfileKernel κ E Z) (H : Dataset X n → E) (hH : Measurable H)
    (r γ ε δ : ℝ) (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T → dist (H S) (H T) ≤ γ)
    (hcal : r * γ ≤ dpCalibratedEta κ ε δ) :
    IsApproxDP
      (K.mechanism (fun S : Dataset X n => r • H S) (hH.const_smul r)) ε δ := by
  apply isApproxDP_of_nonneg_scaled_profileKernel K H hH r γ ε δ hr hκ hκ1
    hSens
  · exact (profileFactor_mono_of_le hκ hcal).trans
      (profileFactor_calibrated_le hκ hκ1 hε hδ)
  · exact (profileDefect_mono_of_le hκ hκ1 (mul_nonneg hr hγ) hcal).trans
      (profileDefect_calibrated_le hκ hκ1 hε hδ)

/-- Any deterministic measurable readout of a finite-histogram release keeps
the same privacy budget. -/
theorem isApproxDP_finiteHistogramRelease_postprocess
    (K : ProfileKernel κ E Z) (H : Dataset X n → E) (hH : Measurable H)
    (r γ ε δ : ℝ) (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T → dist (H S) (H T) ≤ γ)
    (hcal : r * γ ≤ dpCalibratedEta κ ε δ)
    (f : Z → Y) (hf : Measurable f) :
    IsApproxDP
      ((K.mechanism (fun S : Dataset X n => r • H S) (hH.const_smul r)).postprocess f hf)
      ε δ :=
  IsApproxDP.postprocess _
    (isApproxDP_finiteHistogramRelease K H hH r γ ε δ hr hγ hκ hκ1 hε hδ hSens hcal)
    f hf

end FormalDP
end
