import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Privacy.GDP.Renyi

/-!
# Minimax risk under Gaussian differential privacy

The same full estimator-kernel class and extended quadratic risks are used;
only the global privacy constraint changes.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X Θ Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n p : ℕ}

/-- Optimize actual worst-case risk over all GDP estimator kernels. -/
def gdpMinimaxRisk (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (b : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) : ℝ≥0∞ :=
  ⨅ K : {K : EstimatorKernel X n p // IsGDP K b}, worstCaseQuadraticRisk P target K.val W T

theorem gdpMinimaxRisk_le (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) {b : ℝ} (hK : IsGDP K b)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    gdpMinimaxRisk P target n b W T ≤ worstCaseQuadraticRisk P target K W T :=
  iInf_le_of_le ⟨K, hK⟩ le_rfl

/-- GDP-to-zCDP inclusion yields a lower bound, with no integrability restriction. -/
theorem privateMinimaxRisk_le_gdpMinimaxRisk (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (b : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) :
    privateMinimaxRisk P target n (b ^ 2 / 2) W T ≤ gdpMinimaxRisk P target n b W T := by
  apply le_iInf
  intro K
  exact privateMinimaxRisk_le P target K.val (K.property.isZCDP K.val) W T

/-- Arbitrary measurable outputs and readouts are included by postprocessing. -/
theorem gdpMinimaxRisk_le_mechanism (P : Θ → Measure X) (target : Θ → E p)
    (M : Mechanism X Z n) {b : ℝ} (hM : IsGDP M b) (a : Z → E p) (ha : Measurable a)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    gdpMinimaxRisk P target n b W T ≤ mechanismWorstCaseRisk P target M a W T := by
  rw [← worstCaseQuadraticRisk_postprocess P target M a ha W T]
  exact gdpMinimaxRisk_le P target _ (hM.postprocess M a ha) W T

end FormalDP
end
