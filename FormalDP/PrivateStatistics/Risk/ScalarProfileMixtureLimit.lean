import FormalDP.PrivateStatistics.Risk.ScalarProfileFolner
import FormalDP.Probability.AdditiveWeakConvergence
import FormalDP.Probability.KernelWeakConvergence

/-!
# Weak limits of actual scalar Følner mixtures

The zero-input Følner limit controls every fixed-input fiber.  Integrating
those fiber limits against a fixed input law gives the weak limit of the
actual bind output.  The same output convergence yields the lower
semicontinuity statement for the extended quadratic moment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FormalDP
namespace ProfileKernel

/-- The actual output probability law of a scalar Følner average at a fixed
input law. -/
noncomputable def scalarFolnerOutputProbabilityMeasure
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (T : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ :=
  kernelOutputProbabilityMeasure (scalarFolnerAverage K T hκ hκ1).kernel P

@[simp] theorem scalarFolnerOutputProbabilityMeasure_coe
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (T : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : ProbabilityMeasure ℝ) :
    (scalarFolnerOutputProbabilityMeasure K T hκ hκ1 P : Measure ℝ) =
      (P : Measure ℝ).bind (scalarFolnerAverage K T hκ hκ1).kernel := rfl

/- The fixed-input output laws converge to the independent sum of the input
law and the additive profile obtained from the zero fiber. -/
theorem scalarFolnerOutputProbabilityMeasure_tendsto
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto (fun n => scalarFolnerZeroLaw K (T n) hκ hκ1)
      atTop (𝓝 μ)) (P : ProbabilityMeasure ℝ) :
    Tendsto
      (fun n => scalarFolnerOutputProbabilityMeasure K (T n) hκ hκ1 P)
      atTop (𝓝 (additiveOutputProbabilityMeasure P μ)) := by
  rw [← additiveNoiseBindProbabilityMeasure_eq_output P μ]
  refine kernelOutputProbabilityMeasure_tendsto_of_fiberwise
    (fun n => (scalarFolnerAverage K (T n) hκ hκ1).kernel)
    (additiveNoiseKernel μ) P (Eventually.of_forall fun x => ?_)
  rw [show (⟨additiveNoiseKernel μ x, inferInstance⟩ : ProbabilityMeasure ℝ) =
    translatedProbabilityMeasure x μ from Subtype.ext (additiveNoiseKernel_apply μ x)]
  exact scalarFolnerAverage_tendsto_additive_of_zero K hκ hκ1 T hT μ hμ x

/- A uniform extended quadratic-moment bound passes to the actual additive
limit.  The conclusion is meaningful also when the bound is infinite. -/
theorem scalarFolnerOutputProbabilityMeasure_secondMoment_le
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto (fun n => scalarFolnerZeroLaw K (T n) hκ hκ1)
      atTop (𝓝 μ)) (P : ProbabilityMeasure ℝ) (C : ℝ≥0∞)
    (hC : ∀ n, (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
      (scalarFolnerOutputProbabilityMeasure K (T n) hκ hκ1 P : Measure ℝ)) ≤ C) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
      (additiveOutputProbabilityMeasure P μ : Measure ℝ)) ≤ C := by
  have hweak := scalarFolnerOutputProbabilityMeasure_tendsto K hκ hκ1
    T hT μ hμ P
  have hlsc := real_secondMoment_le_liminf_of_weak_tendsto
    (fun n => scalarFolnerOutputProbabilityMeasure K (T n) hκ hκ1 P)
    (additiveOutputProbabilityMeasure P μ) hweak
  exact hlsc.trans (liminf_le_of_frequently_le'
    (Filter.Frequently.of_forall hC))

end ProfileKernel
end FormalDP
