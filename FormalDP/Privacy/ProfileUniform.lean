import FormalDP.Privacy.Profile
import FormalDP.Privacy.ApproximateDPUniform

/-!
# Privacy / ProfileUniform

The centred unit-length uniform location law gives the zero-share endpoint of
the scalar profile.  This file records the profile-kernel interface separately
from the dataset query and risk wrappers.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

/-- The unit uniform location kernel as a `κ = 0` profile kernel. -/
def uniformZeroProfileKernel : ProfileKernel 0 ℝ ℝ where
  kernel := uniformKernel 1
  markov := uniformKernel_isMarkov 1
  profile := by
    intro x y A hA
    have h := uniformLocationLaw_event_le x y 1 one_pos hA
    rw [uniformKernel_apply, uniformKernel_apply]
    simpa [profileFactor_zero, profileDefect_zero dist_nonneg, Real.dist_eq] using h

@[simp] theorem uniformZeroProfileKernel_apply (x : ℝ) :
    uniformZeroProfileKernel.kernel x = uniformLocationLaw x 1 := by
  simp [uniformZeroProfileKernel, uniformKernel_apply]

/- The profile inequality at `κ = 0` is the additive uniform-shift
   comparison.  The factor is exactly one, while the defect is the input
   displacement. -/
theorem uniformZeroProfileKernel_event_le (x y : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    uniformZeroProfileKernel.kernel x A ≤
      uniformZeroProfileKernel.kernel y A + ENNReal.ofReal (dist x y) := by
  have h := uniformZeroProfileKernel.profile x y A hA
  simpa [profileFactor_zero, profileDefect_zero dist_nonneg] using h

@[simp] theorem uniformZeroProfileKernel_mechanism_apply
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) (S : Dataset X n) :
    (uniformZeroProfileKernel.mechanism q hq).kernel S =
      uniformLocationLaw (q S) 1 := by
  rw [ProfileKernel.mechanism_apply, uniformZeroProfileKernel_apply]

/- The profile wrapper and the existing unit-scale uniform release have the
   same mechanism.  This keeps risk statements written for `uniformRelease`
   reusable after applying the profile-to-DP bridge. -/
theorem uniformZeroProfileKernel_mechanism_eq_uniformRelease
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) :
    uniformZeroProfileKernel.mechanism q hq = uniformRelease q hq 1 := by
  rfl

/- The zero-share profile gives an explicit `(ε, δ)`-DP release whenever the
   scalar query sensitivity is bounded by `δ`.  The nonnegative ε endpoint is
   kept in the interface even though the resulting factor is one. -/
theorem isApproxDP_uniformZeroProfileKernel_mechanism_of_scalarSensitivity
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε δ γ : ℝ}
    (hε : 0 ≤ ε) (hsens : ScalarSensitivity q γ) (hγδ : γ ≤ δ) :
    IsApproxDP (uniformZeroProfileKernel.mechanism q hq) ε δ := by
  exact isApproxDP_of_scalarSensitivity_kappa_zero
    uniformZeroProfileKernel q hq hε hsens hγδ

theorem isApproxDP_uniformRelease_unit_of_scalarSensitivity
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε δ γ : ℝ}
    (hε : 0 ≤ ε) (hsens : ScalarSensitivity q γ) (hγδ : γ ≤ δ) :
    IsApproxDP (uniformRelease q hq 1) ε δ := by
  rw [← uniformZeroProfileKernel_mechanism_eq_uniformRelease q hq]
  exact isApproxDP_uniformZeroProfileKernel_mechanism_of_scalarSensitivity
    q hq hε hsens hγδ

theorem uniformZeroProfileKernel_centered_secondMoment (x : ℝ) :
    (∫ z : ℝ, (z - x) ^ 2 ∂uniformZeroProfileKernel.kernel x) = 1 / 12 := by
  rw [uniformZeroProfileKernel_apply]
  simpa using uniformLocationLaw_centered_secondMoment x 1

end FormalDP
