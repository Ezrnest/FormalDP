import FormalDP.Probability.ProfileNoise
import FormalDP.Privacy.Profile

/-!
# Privacy / ProfileNoise

This file connects the finite-dimensional centered-noise probability
interface to the event-wise profile interface.  The profile inequality is an
explicit hypothesis: the probabilistic noise law alone does not imply privacy.
The resulting adapter keeps the actual additive kernel visible, so risk
identities stated for a concrete noise mechanism can be reused after the
privacy certificate is established.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n d : ℕ}

namespace FiniteDimensionalCenteredNoise

/-- A finite-dimensional centered noise law whose additive kernel satisfies a
`κ`-profile inequality.  The event inequality is deliberately supplied by the
caller; centering and second moments do not by themselves certify privacy. -/
def toProfileKernel (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y)) :
    ProfileKernel κ (E d) (E d) where
  kernel := N.noiseKernel
  markov := N.noiseKernel_isMarkov
  profile := hprofile

@[simp] theorem toProfileKernel_kernel
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y)) :
    (N.toProfileKernel κ hprofile).kernel = N.noiseKernel := rfl

/-- The additive finite-dimensional noise mechanism obtained by applying a
measurable query to a dataset. -/
def mechanism (N : FiniteDimensionalCenteredNoise d)
    (q : Dataset X n → E d) (hq : Measurable q) : Mechanism X (E d) n where
  kernel := N.noiseKernel.comap q hq
  markov := inferInstance

@[simp] theorem mechanism_apply (N : FiniteDimensionalCenteredNoise d)
    (q : Dataset X n → E d) (hq : Measurable q) (S : Dataset X n) :
    (N.mechanism q hq).kernel S = N.noiseKernel (q S) := by
  rw [mechanism, Kernel.comap_apply]

/-- Scaling the query and the noise together is deterministic postprocessing
of the original additive release, including the zero scale. -/
theorem scaledNoise_mechanism_eq_postprocess
    (N : FiniteDimensionalCenteredNoise d) (c : ℝ)
    (q : Dataset X n → E d) (hq : Measurable q) :
    (N.scaledNoise c).mechanism (fun S => c • q S) (hq.const_smul c) =
      (N.mechanism q hq).postprocess (fun z => c • z) (measurable_id.const_smul c) := by
  have hext (M L : Mechanism X (E d) n) (h : M.kernel = L.kernel) : M = L := by
    cases M
    cases L
    cases h
    rfl
  apply hext
  apply Kernel.ext
  intro S
  rw [mechanism_apply, Mechanism.postprocess_apply, mechanism_apply,
    noiseKernel_apply, noiseKernel_apply, translatedLaw, translatedLaw,
    scaledNoise_law, scaledLaw]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [smul_add]

/-- The profile wrapper and the concrete additive-noise mechanism have the
same kernel and therefore the same mechanism. -/
theorem toProfileKernel_mechanism_eq_mechanism
    (N : FiniteDimensionalCenteredNoise d) (κ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (q : Dataset X n → E d) (hq : Measurable q) :
    (N.toProfileKernel κ hprofile).mechanism q hq = N.mechanism q hq := by
  rfl

/-- A finite-dimensional profile-noise certificate gives an event-wise DP
mechanism once the query's profile factors and defects are bounded. -/
theorem isApproxDP_mechanism_of_profile
    (N : FiniteDimensionalCenteredNoise d) (κ ε δ : ℝ)
    (hprofile : ∀ x y : E d, ∀ A : Set (E d), MeasurableSet A →
      N.noiseKernel x A ≤
        profileFactor κ (dist x y) * N.noiseKernel y A +
          profileDefect κ (dist x y))
    (q : Dataset X n → E d) (hq : Measurable q)
    (hfactor : ∀ S T : Dataset X n, Adjacent S T →
      profileFactor κ (dist (q S) (q T)) ≤ approxDPFactor ε)
    (hdefect : ∀ S T : Dataset X n, Adjacent S T →
      profileDefect κ (dist (q S) (q T)) ≤ approxDPDefect δ) :
    IsApproxDP (N.mechanism q hq) ε δ := by
  rw [← N.toProfileKernel_mechanism_eq_mechanism κ hprofile q hq]
  exact isApproxDP_of_profileKernel
    (N.toProfileKernel κ hprofile) q hq hfactor hdefect

end FiniteDimensionalCenteredNoise

end FormalDP
