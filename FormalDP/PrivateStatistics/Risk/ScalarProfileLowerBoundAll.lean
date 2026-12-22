import FormalDP.PrivateStatistics.Risk.ScalarProfileInteriorLowerBound

/-!
# Unified scalar profile lower bound

This is the common entry point for the endpoint and interior survival
certificates.  The symmetry and atomlessness assumptions are kept at the
measure level, where they are converted to the half-mass hypothesis used by
the layer-cake arguments.  This file proves a lower bound only; it does not
assert profile-kernel minimax attainment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

theorem additiveProfile_secondMoment_lower_bound_of_symmetric
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hsym : ∀ A : Set ℝ, MeasurableSet A →
      μ A = μ ((fun z : ℝ => -z) ⁻¹' A))
    (hzero : μ ({0} : Set ℝ) = 0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (scalarProfileMoment κ / (2 : ℝ)) ≤
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := by
  have hhalf := Measure.symmetric_openHalf_toReal_eq_half μ hsym hzero
  by_cases hκ0 : κ = 0
  · subst κ
    exact additiveProfile_secondMoment_lower_bound_kappa_zero μ K hK hhalf
  by_cases hκone : κ = 1
  · subst κ
    exact additiveProfile_secondMoment_lower_bound_kappa_one μ K hK hhalf
  have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  have hκlt : κ < 1 := lt_of_le_of_ne hκ1 hκone
  exact additiveProfile_secondMoment_lower_bound_of_interior μ K hK hhalf
    hκpos hκlt

end FormalDP
