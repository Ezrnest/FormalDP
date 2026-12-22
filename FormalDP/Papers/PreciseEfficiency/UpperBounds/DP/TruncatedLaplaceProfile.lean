import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration
import FormalDP.Privacy.ProfileTruncatedLaplace

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / TruncatedLaplaceProfile

The truncated-Laplace profile wrapper is combined with the finite-budget
calibration interface here.  The profile defect condition and the query
sensitivity remain explicit: this theorem supplies the privacy bridge, not a
claim that every budget automatically satisfies the profile calibration.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- A calibrated truncated-Laplace profile kernel gives an actual event-wise
approximate-DP release when its query obeys the calibrated profile sensitivity.
The stronger numerical profile calibration is retained as a hypothesis so
that no unproved relation between the DP budget and the support radius is
hidden in the wrapper. -/
theorem isApproxDP_truncatedLaplaceProfileRelease_of_calibration
    (q : Dataset X n → ℝ) (hq : Measurable q)
    {κ L ε δ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1))
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ) :
    IsApproxDP
      ((truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal).mechanism q hq)
      ε δ := by
  apply isApproxDP_of_profileKernel_of_calibration
    (truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal)
    q hq hκ.le hκlt.le hε hδ hSens

/-- The profile wrapper does not change the underlying release kernel.  This
identity lets existing risk calculations for `truncatedLaplaceRelease` be
reused after the profile privacy certificate has been established. -/
theorem truncatedLaplaceProfileRelease_eq_truncatedLaplaceRelease
    (q : Dataset X n → ℝ) (hq : Measurable q)
    {κ L : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1)) :
    (truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal).mechanism q hq =
      truncatedLaplaceRelease q hq κ L hκ hL := by
  rfl

end FormalDP
end
