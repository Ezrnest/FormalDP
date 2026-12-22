import FormalDP.PrivateStatistics.ProfileRisk
import FormalDP.Statistics.Decision.Risk

/-!
# PrivateStatistics / Risk / ProfilePair

The profile TV modulus gives a direct two-point quadratic risk lower bound.
This is the finite profile counterpart of the testing reduction: it keeps the
profile kernel and its output laws explicit, and makes no claim about a
limiting tangent-space experiment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace FormalDP

variable {p : ℕ} {κ : ℝ}

/-! The testing inequality is written locally so this risk module does not
depend on the paper-specific approximate-DP lower-bound assembly. -/

private theorem testingLowerBound_of_probabilityTV_le_profile
    {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (d : ℝ≥0∞) (A : Set Z) (hA : MeasurableSet A)
    (hTV : probabilityTV P Q ≤ d) :
    1 - d ≤ Q A + P Aᶜ := by
  apply tsub_le_iff_right.mpr
  have hPA : P A ≤ Q A + d :=
    (probabilityTV_event_oneSided_le P Q A hA).trans
      (add_le_add_right hTV (Q A))
  calc
    1 = P A + P Aᶜ := by
      have hU : P Set.univ = 1 := measure_univ
      rw [← hU, measure_add_measure_compl hA]
    _ ≤ (Q A + d) + P Aᶜ := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hPA (P Aᶜ)
    _ = Q A + P Aᶜ + d := by ac_rfl

/-!
For a profile kernel whose input and output spaces are the same Euclidean
space, the profile modulus controls the testing constant in the usual
quadratic pair argument.
-/

theorem ProfileKernel.quadraticRisk_pair_lower
    (K : ProfileKernel κ (E p) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x y : E p) (W : E p →L[ℝ] E p)
    (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (⟪x - y, W (x - y)⟫ / 4) *
        (1 - ENNReal.ofReal (dpProfileOmega κ (dist x y))) ≤
      (∫⁻ z, quadraticLoss W x z ∂K.kernel x) +
        ∫⁻ z, quadraticLoss W y z ∂K.kernel y := by
  let d : ℝ≥0∞ := ENNReal.ofReal (dpProfileOmega κ (dist x y))
  have hTV : probabilityTV (K.kernel x) (K.kernel y) ≤ d := by
    simpa [d] using K.probabilityTV_le_profileOmega hκ hκ1 x y
  have htest : ∀ A : Set (E p), MeasurableSet A →
      1 - d ≤ (K.kernel y) A + (K.kernel x) Aᶜ := by
    intro A hA
    exact testingLowerBound_of_probabilityTV_le_profile
      (K.kernel x) (K.kernel y) d A hA hTV
  exact quadraticRisk_pair_lower_of_testing
    (K.kernel x) (K.kernel y) W hW x y (1 - d) htest

end FormalDP
