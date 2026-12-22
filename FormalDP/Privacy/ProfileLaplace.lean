import FormalDP.Privacy.Profile
import FormalDP.Privacy.ApproximateDPLaplace

/-!
# Privacy / ProfileLaplace

The unit-scale Laplace location kernel realizes the pure-DP endpoint
`κ = 1` of the scalar profile.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The unit-scale Laplace location kernel as a `κ = 1` profile kernel. -/
def laplaceOneProfileKernel : ProfileKernel 1 ℝ ℝ where
  kernel := laplaceKernel 1
  markov := laplaceKernel_isMarkov 1
  profile := by
    intro x y A hA
    have h := laplaceLocationLaw_event_le x y 1 one_pos hA
    rw [laplaceKernel_apply, laplaceKernel_apply]
    simpa [profileFactor, profileDefect, dpProfileDelta_one, Real.dist_eq] using h

@[simp] theorem laplaceOneProfileKernel_apply (x : ℝ) :
    laplaceOneProfileKernel.kernel x = laplaceLocationLaw x 1 := by
  simp [laplaceOneProfileKernel, laplaceKernel_apply]

/- The profile inequality at `κ = 1` is exactly the pure-DP event
comparison.  Keeping this as a separate interface avoids making callers
unfold the profile definitions when they only need an event bound. -/
theorem laplaceOneProfileKernel_event_le (x y : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    laplaceOneProfileKernel.kernel x A ≤
      approxDPFactor (dist x y) * laplaceOneProfileKernel.kernel y A := by
  have h := laplaceOneProfileKernel.profile x y A hA
  simpa [profileFactor, approxDPFactor] using h

@[simp] theorem laplaceOneProfileKernel_mechanism_apply
    (q : Dataset X n → ℝ) (hq : Measurable q) (S : Dataset X n) :
    (laplaceOneProfileKernel.mechanism q hq).kernel S =
      laplaceLocationLaw (q S) 1 := by
  rw [ProfileKernel.mechanism_apply, laplaceOneProfileKernel_apply]

/- The concrete release and the profile wrapper have the same kernel.  This
identity lets risk calculations written for `laplaceRelease` be reused after
the profile-to-DP bridge. -/
theorem laplaceOneProfileKernel_mechanism_eq_laplaceRelease
    (q : Dataset X n → ℝ) (hq : Measurable q) :
    laplaceOneProfileKernel.mechanism q hq = laplaceRelease q hq 1 := by
  rfl

/- A pure-DP release obtained from the unit-scale profile.  The explicit
nonnegative privacy-budget hypothesis records the endpoint convention even
though `hγε` and the nonnegative scalar sensitivity already imply it. -/
theorem isApproxDP_laplaceOneProfileKernel_mechanism_of_scalarSensitivity
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε γ : ℝ}
    (_hε : 0 ≤ ε) (hsens : ScalarSensitivity q γ) (hγε : γ ≤ ε) :
    IsApproxDP (laplaceOneProfileKernel.mechanism q hq) ε 0 := by
  exact isApproxDP_of_scalarSensitivity_kappa_one
    laplaceOneProfileKernel q hq hsens hγε

theorem laplaceOneProfileKernel_centered_secondMoment (x : ℝ) :
    (∫ z : ℝ, (z - x) ^ 2 ∂laplaceOneProfileKernel.kernel x) = 2 := by
  rw [laplaceOneProfileKernel_apply]
  simpa using laplaceLocationLaw_centered_secondMoment x 1

end FormalDP
