import FormalDP.Privacy.ProfileTruncatedLaplace
import FormalDP.Probability.ProfileNoise
import FormalDP.Probability.TruncatedLaplaceLimits
import FormalDP.PrivateStatistics.Risk.ScalarProfileConstant

/-!
# Scalar profile kernels and truncated-Laplace moments

This module records the exact risk interface for a translated truncated
Laplace profile kernel.  It deliberately separates the profile feasibility
radius from the scalar moment radius: callers can use the identity with any
positive finite support radius and substitute the profile-radius convention
only when its explicit calibration is available.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

theorem truncatedLaplaceKernel_centered_secondMoment
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) (x : ℝ) :
    (∫ z : ℝ, (z - x) ^ 2 ∂truncatedLaplaceKernel κ L x) =
      ∫ u : ℝ, u ^ 2 ∂truncatedLaplaceLaw κ L := by
  rw [truncatedLaplaceKernel_apply κ L x hκ hL]
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with u
  ring

theorem truncatedLaplaceProfileKernel_centered_secondMoment
    {κ L : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1)) (x : ℝ) :
    (∫ z : ℝ,
        (z - x) ^ 2 ∂(truncatedLaplaceProfileKernel_of_calibration
          hκ hκlt hL hcal).kernel x) =
      ∫ u : ℝ, u ^ 2 ∂truncatedLaplaceLaw κ L := by
  rw [show (truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal).kernel x =
      truncatedLaplaceKernel κ L x by rfl]
  exact truncatedLaplaceKernel_centered_secondMoment hκ hL x

theorem truncatedLaplaceProfileRadius_centered_secondMoment
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (x : ℝ) :
    (∫ z : ℝ,
        (z - x) ^ 2 ∂(truncatedLaplaceProfileKernel_of_profileRadius
          hκ hκlt).kernel x) =
      truncatedLaplaceMomentProfile
        (κ * truncatedLaplaceProfileRadius κ) / κ ^ 2 := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hL : 0 < truncatedLaplaceProfileRadius κ :=
    truncatedLaplaceProfileRadius_pos hκ hκlt
  rw [truncatedLaplaceProfileKernel_of_profileRadius_kernel hκ hκlt,
    truncatedLaplaceKernel_centered_secondMoment hκ hL x,
    truncatedLaplaceLaw_integral_sq κ (truncatedLaplaceProfileRadius κ) hκ hL]
  unfold truncatedLaplaceMomentProfile
  have hκLpos : 0 < κ * truncatedLaplaceProfileRadius κ :=
    mul_pos hκ hL
  have hden : 1 - Real.exp (-κ * truncatedLaplaceProfileRadius κ) ≠ 0 := by
    have hexp : Real.exp (-κ * truncatedLaplaceProfileRadius κ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp [hκ0, hden]

/- The smaller interior support radius used by the scalar profile constant
   has the same exact moment identification.  Its privacy certificate is
   supplied by the two-step profile construction, while this theorem only
   records the risk-side equality. -/
theorem truncatedLaplaceInteriorProfileKernel_centered_secondMoment
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (x : ℝ) :
    (∫ z : ℝ,
        (z - x) ^ 2 ∂(truncatedLaplaceProfileKernel_of_interior_radius
          hκ hκlt).kernel x) =
      scalarProfileMoment κ := by
  let L : ℝ :=
    Real.log (1 + κ / (2 * (1 - κ))) / κ
  have hL : 0 < L := by
    dsimp [L]
    have hden : 0 < 2 * (1 - κ) := by linarith
    have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
    have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
      Real.log_pos (by linarith)
    exact div_pos hlog hκ
  rw [show (truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt).kernel x =
      truncatedLaplaceKernel κ L x by rfl,
    truncatedLaplaceKernel_centered_secondMoment hκ hL x]
  simpa [L, scalarProfileInteriorThreshold] using
    (scalarProfileMoment_eq_truncatedLaplaceLaw_integral_sq hκ hκlt).symm

/- The same scalar moment is available directly on the finite-dimensional
   additive-noise representation. -/
theorem truncatedLaplaceProfileNoise_secondMoment_eq_momentProfile
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    (truncatedLaplaceProfileNoise κ L hκ hL).secondMoment =
      truncatedLaplaceMomentProfile (κ * L) / κ ^ 2 := by
  rw [truncatedLaplaceProfileNoise_secondMoment,
    truncatedLaplaceLaw_integral_sq κ L hκ hL]
  unfold truncatedLaplaceMomentProfile
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hκLpos : 0 < κ * L := mul_pos hκ hL
  have hden : 1 - Real.exp (-κ * L) ≠ 0 := by
    have hexp : Real.exp (-κ * L) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp [hκ0, hden]

end FormalDP
