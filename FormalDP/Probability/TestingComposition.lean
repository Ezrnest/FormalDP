import FormalDP.Analysis.PositivePartMoments
import FormalDP.Probability.TestingDivergence
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Positive-part comparisons for adaptive experiments

Conditional likelihood comparisons are uniform over histories. The independent
reference factors are compared successively, without replacing the adaptive law
by a product law.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

/-- Uniform conditional positive-part bounds and a first-stage bound control
the product likelihood under the actual adaptive joint measure. -/
theorem lintegral_adaptive_mul_sub_le
    {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure X) (P₀ : Measure U) (Q₀ : Measure V)
    [SFinite P] [SFinite P₀] [SFinite Q₀]
    (K : Kernel X Y) [IsSFiniteKernel K]
    (f : X → ℝ≥0∞) (g : X × Y → ℝ≥0∞)
    (f₀ : U → ℝ≥0∞) (g₀ : V → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (hf₀ : Measurable f₀) (hg₀ : Measurable g₀)
    (hf_fin : ∀ᵐ x ∂P, f x ≠ ⊤) (hg₀_fin : ∀ᵐ v ∂Q₀, g₀ v ≠ ⊤)
    (hbase : ∀ t : ℝ≥0∞, t ≠ ⊤ → (∫⁻ x, f x - t ∂P) ≤ ∫⁻ u, f₀ u - t ∂P₀)
    (hstage : ∀ x, ∀ t : ℝ≥0∞, t ≠ ⊤ →
      (∫⁻ y, g (x,y) - t ∂K x) ≤ ∫⁻ v, g₀ v - t ∂Q₀)
    (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    (∫⁻ z, f z.1 * g z - t ∂(P ⊗ₘ K)) ≤
      ∫⁻ z, f₀ z.1 * g₀ z.2 - t ∂(P₀.prod Q₀) := by
  rw [Measure.lintegral_compProd (by fun_prop), lintegral_prod_symm _ (by fun_prop)]
  calc
    _ ≤ ∫⁻ x, ∫⁻ v, f x * g₀ v - t ∂Q₀ ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hf_fin] with x hx
      exact lintegral_mul_sub_le_of_sub_le (K x) Q₀ (fun y => g (x,y)) g₀
        (hg.comp (by fun_prop)) hg₀ (hstage x) (f x) t hx ht
    _ = ∫⁻ v, ∫⁻ x, f x * g₀ v - t ∂P ∂Q₀ :=
      lintegral_lintegral_swap (by fun_prop)
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hg₀_fin] with v hv
      simpa only [mul_comm] using lintegral_mul_sub_le_of_sub_le P P₀ f f₀ hf hf₀
        hbase (g₀ v) t hv ht

end FormalDP
end
