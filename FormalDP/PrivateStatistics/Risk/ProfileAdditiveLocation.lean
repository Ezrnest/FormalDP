import FormalDP.PrivateStatistics.Risk.ProfileTranslationAverage
import FormalDP.Probability.AdditiveWeakConvergence

/-! Location risk and output translations of actual additive profile kernels. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
namespace ProfileKernel
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {κ : ℝ}

/-- Every location of an additive channel has the same independent-sum loss. -/
theorem locationRisk_additive (K : ProfileKernel κ E E)
    (P Q : ProbabilityMeasure E)
    (hK : ∀ x, K.kernel x = (Q : Measure E).map (fun z => x + z))
    (t : E) (loss : E → ℝ≥0∞) (hloss : Measurable loss) :
    locationRisk K (P : Measure E) t loss =
      ∫⁻ z, loss z ∂(additiveOutputProbabilityMeasure P Q : Measure E) := by
  unfold locationRisk
  simp_rw [hK]
  have he (x : E) :
      (∫⁻ z, loss (z - t) ∂(Q : Measure E).map (fun z => t + x + z)) =
        ∫⁻ z, loss z ∂additiveNoiseKernel Q x := by
    rw [additiveNoiseKernel_apply,
      lintegral_map (show Measurable (fun z : E => loss (z - t)) from hloss.comp (by fun_prop)) (by fun_prop),
      lintegral_map hloss (by fun_prop)]
    apply lintegral_congr
    intro z
    congr 1
    abel
  simp_rw [he]
  rw [← Measure.lintegral_bind (additiveNoiseKernel Q).aemeasurable hloss.aemeasurable]
  change (∫⁻ z, loss z ∂(additiveNoiseBindProbabilityMeasure P Q : Measure E)) = _
  rw [additiveNoiseBindProbabilityMeasure_eq_output]

/-- Subtracting a fixed vector from the output translates the noise law and
retains the original input privacy metric and profile. -/
theorem postprocess_sub_additive_kernel (K : ProfileKernel κ E E)
    (Q : ProbabilityMeasure E)
    (hK : ∀ x, K.kernel x = (Q : Measure E).map (fun z => x + z))
    (m x : E) :
    (K.postprocess (fun z => z - m) (by fun_prop)).kernel x =
      ((Q : Measure E).map (fun z => z - m)).map (fun z => x + z) := by
  rw [postprocess_kernel, hK,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  dsimp only [Function.comp_apply]
  abel

/-- Pointwise domination of losses transfers to the actual location risk. -/
theorem locationRisk_le_mul_of_loss_le (K : ProfileKernel κ E E)
    (P : Measure E) (t : E) (f g : E → ℝ≥0∞)
    (hg : Measurable g) (c : ℝ≥0∞) (hfg : ∀ z, f z ≤ c * g z) :
    K.locationRisk P t f ≤ c * K.locationRisk P t g := by
  unfold locationRisk
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, c * g (z - t) ∂K.kernel (t + x) ∂P := by
      apply lintegral_mono
      intro x
      exact lintegral_mono (fun z => hfg (z - t))
    _ = c * ∫⁻ x, ∫⁻ z, g (z - t) ∂K.kernel (t + x) ∂P := by
      have hm : Measurable (fun z : E => g (z - t)) := hg.comp (by fun_prop)
      have hi (x : E) := lintegral_const_mul c hm (μ := K.kernel (t + x))
      simp_rw [hi]
      apply lintegral_const_mul
      exact hm.lintegral_kernel.comp (measurable_const.add measurable_id)

end ProfileKernel

/-- Full location minimax risk, allowing infinite risks and all profile kernels. -/
def profileLocationMinimaxRisk {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (κ : ℝ) (P : ProbabilityMeasure E) (loss : E → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ K : ProfileKernel κ E E, ⨆ t : E, K.locationRisk (P : Measure E) t loss

/-- Any actual additive profile channel bounds the full minimax problem from above. -/
theorem profileLocationMinimaxRisk_le_additive
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {κ : ℝ}
    (K : ProfileKernel κ E E) (P Q : ProbabilityMeasure E)
    (hK : ∀ x, K.kernel x = (Q : Measure E).map (fun z => x + z))
    (loss : E → ℝ≥0∞) (hloss : Measurable loss) :
    profileLocationMinimaxRisk κ P loss ≤
      ∫⁻ z, loss z ∂(additiveOutputProbabilityMeasure P Q : Measure E) := by
  apply le_trans (iInf_le _ K)
  exact iSup_le (fun t => (K.locationRisk_additive P Q hK t loss hloss).le)

end FormalDP
