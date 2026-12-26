import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Privacy.GDP.Renyi
import FormalDP.Privacy.GDP.Gaussian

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
  constrainedMinimaxRisk P target n (fun K => IsGDP K b) W T

theorem gdpMinimaxRisk_le (P : Θ → Measure X) (target : Θ → E p)
    (K : EstimatorKernel X n p) {b : ℝ} (hK : IsGDP K b)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    gdpMinimaxRisk P target n b W T ≤ worstCaseQuadraticRisk P target K W T :=
  constrainedMinimaxRisk_le P target n (fun K => IsGDP K b) K hK W T

/-- GDP-to-zCDP inclusion yields a lower bound, with no integrability restriction. -/
theorem privateMinimaxRisk_le_gdpMinimaxRisk (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (b : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) :
    privateMinimaxRisk P target n (b ^ 2 / 2) W T ≤ gdpMinimaxRisk P target n b W T :=
  constrainedMinimaxRisk_antitone_feasible P target n
    (fun K hK => IsGDP.isZCDP K hK) W T

/-- Arbitrary measurable outputs and readouts are included by postprocessing. -/
theorem gdpMinimaxRisk_le_mechanism (P : Θ → Measure X) (target : Θ → E p)
    (M : Mechanism X Z n) {b : ℝ} (hM : IsGDP M b) (a : Z → E p) (ha : Measurable a)
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    gdpMinimaxRisk P target n b W T ≤ mechanismWorstCaseRisk P target M a W T :=
  constrainedMinimaxRisk_le_mechanism P target (fun K => IsGDP K b) M a ha
    (hM.postprocess M a ha) W T

/-- Monotonicity on the nonnegative GDP budget range. -/
theorem gdpMinimaxRisk_antitone_budget (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) {b b' : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b')
    (W : E p →L[ℝ] E p) (T : Set Θ) :
    gdpMinimaxRisk P target n b' W T ≤ gdpMinimaxRisk P target n b W T :=
  constrainedMinimaxRisk_antitone_feasible P target n
    (fun K hK => isGDP_mono K hK hb hbb) W T

/-- Optimizing over measurable readouts does not change the GDP value. -/
theorem gdpMinimaxRisk_eq_readout_inf (P : Θ → Measure X) (target : Θ → E p)
    (n : ℕ) (b : ℝ) (W : E p →L[ℝ] E p) (T : Set Θ) :
    gdpMinimaxRisk P target n b W T =
      ⨅ M : {M : EstimatorKernel X n p // IsGDP M b},
        ⨅ a : {a : E p → E p // Measurable a}, mechanismWorstCaseRisk P target M.val a.val W T :=
  constrainedMinimaxRisk_eq_readout_inf P target n (fun K => IsGDP K b)
    (fun K a hK ha => hK.postprocess K a ha) W T

/-- A submodel can be embedded into a GDP experiment at the same budget. -/
theorem gdpMinimaxRisk_embedding_le {Y Ξ : Type*} [MeasurableSpace Y] {d : ℕ}
    (P : Θ → Measure X) (Q : Ξ → Measure Y) [∀ ξ, IsProbabilityMeasure (Q ξ)]
    (target : Θ → E p) (localTarget : Ξ → E d)
    (e : Ξ → Θ) (f : Y → X) (hf : Measurable f)
    (hlaw : ∀ ξ, (Q ξ).map f = P (e ξ))
    (F : E p → E d) (hF : Measurable F)
    (W : E d →L[ℝ] E d) (V : E p →L[ℝ] E p)
    (S : Set Ξ) (T : Set Θ) (hset : ∀ ξ ∈ S, e ξ ∈ T)
    (c : ℝ≥0∞) (hloss : ∀ ξ ∈ S, ∀ z,
      c * quadraticLoss W (localTarget ξ) (F z) ≤ quadraticLoss V (target (e ξ)) z)
    (n : ℕ) (b : ℝ) :
    c * gdpMinimaxRisk Q localTarget n b W S ≤ gdpMinimaxRisk P target n b V T :=
  constrainedMinimaxRisk_embedding_le P Q target localTarget e f hf hlaw F hF W V S T hset
    c hloss n (fun K => IsGDP K b) (fun K => IsGDP K b)
    (fun K hK => (K.mapRecords_isGDP f hf hK).postprocess _ F hF)

end FormalDP
end
