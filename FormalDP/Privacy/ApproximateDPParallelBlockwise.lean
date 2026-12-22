import FormalDP.Privacy.ApproximateDPComposition

/-!
# Privacy / blockwise parallel composition

`isApproxDPKernel_parallel` covers the disjoint-block adjacency relation in
which at most one block changes and therefore charges the maximum budget.
This file records the complementary composition interface: when both blocks
are allowed to change, the parallel release has the affine sequential budget.
The relation and its budget remain explicit, so callers can choose the
appropriate branch rather than silently using one composition rule for both
notions of adjacency.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {D₁ D₂ Z W : Type*}
  [MeasurableSpace D₁] [MeasurableSpace D₂]
  [MeasurableSpace Z] [MeasurableSpace W]

/-- The relation in which both input blocks satisfy their respective
component relations. -/
def BlockwiseRelation (R₁ : D₁ → D₁ → Prop) (R₂ : D₂ → D₂ → Prop)
    (x y : D₁ × D₂) : Prop :=
  R₁ x.1 y.1 ∧ R₂ x.2 y.2

private theorem prod_event_le_left'
    (μ μ' : Measure Z) (ν : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν] (c d : ℝ≥0∞)
    (h : ∀ B : Set Z, MeasurableSet B → μ B ≤ c * μ' B + d)
    {A : Set (Z × W)} (hA : MeasurableSet A) :
    μ.prod ν A ≤ c * μ'.prod ν A + d := by
  rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
  let f : W → ℝ≥0∞ := fun w => μ ((fun z => (z, w)) ⁻¹' A)
  let g : W → ℝ≥0∞ := fun w => μ' ((fun z => (z, w)) ⁻¹' A)
  have hf : Measurable f := measurable_measure_prodMk_right hA
  have hg : Measurable g := measurable_measure_prodMk_right hA
  calc
    (∫⁻ w, f w ∂ν) ≤ ∫⁻ w, c * g w + d ∂ν := by
      exact lintegral_mono fun w => h _ (measurable_prodMk_right hA)
    _ = c * (∫⁻ w, g w ∂ν) + d := by
      rw [lintegral_add_left (hg.const_mul c), lintegral_const_mul c hg]
      simp

private theorem prod_event_le_right'
    (μ : Measure Z) (ν ν' : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (c d : ℝ≥0∞)
    (h : ∀ B : Set W, MeasurableSet B → ν B ≤ c * ν' B + d)
    {A : Set (Z × W)} (hA : MeasurableSet A) :
    μ.prod ν A ≤ c * μ.prod ν' A + d := by
  rw [Measure.prod_apply hA, Measure.prod_apply hA]
  let f : Z → ℝ≥0∞ := fun z => ν (Prod.mk z ⁻¹' A)
  let g : Z → ℝ≥0∞ := fun z => ν' (Prod.mk z ⁻¹' A)
  have hf : Measurable f := measurable_measure_prodMk_left hA
  have hg : Measurable g := measurable_measure_prodMk_left hA
  calc
    (∫⁻ z, f z ∂μ) ≤ ∫⁻ z, c * g z + d ∂μ := by
      exact lintegral_mono fun z => h _ (measurable_prodMk_left hA)
    _ = c * (∫⁻ z, g z ∂μ) + d := by
      rw [lintegral_add_left (hg.const_mul c), lintegral_const_mul c hg]
      simp

/-- If both components of a parallel release change, the affine budget is
`(ε₁ + ε₂, exp(ε₂) * δ₁ + δ₂)`.  This is the exact sequential affine budget
for the independent product, expressed on the natural product input space. -/
theorem isApproxDPKernel_parallel_blockwise
    (K : Kernel D₁ Z) (L : Kernel D₂ W)
    [IsMarkovKernel K] [IsMarkovKernel L]
    {R₁ : D₁ → D₁ → Prop} {R₂ : D₂ → D₂ → Prop}
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hK : IsApproxDPKernel K R₁ ε₁ δ₁)
    (hL : IsApproxDPKernel L R₂ ε₂ δ₂) :
    IsApproxDPKernel (K ∥ₖ L) (BlockwiseRelation R₁ R₂)
      (ε₁ + ε₂) (Real.exp ε₂ * δ₁ + δ₂) := by
  intro x y hxy A hA
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  rcases hxy with ⟨hR₁, hR₂⟩
  rw [Kernel.parallelComp_apply, Kernel.parallelComp_apply]
  have hL' := prod_event_le_right' (K x₁) (L x₂) (L y₂)
    (approxDPFactor ε₂) (approxDPDefect δ₂)
    (fun B hB => hL x₂ y₂ hR₂ B hB) hA
  have hK' := prod_event_le_left' (K x₁) (K y₁) (L y₂)
    (approxDPFactor ε₁) (approxDPDefect δ₁)
    (fun B hB => hK x₁ y₁ hR₁ B hB) hA
  calc
    (K x₁).prod (L x₂) A ≤
        approxDPFactor ε₂ * (K x₁).prod (L y₂) A +
          approxDPDefect δ₂ := hL'
    _ ≤ approxDPFactor ε₂ *
        (approxDPFactor ε₁ * (K y₁).prod (L y₂) A +
          approxDPDefect δ₁) + approxDPDefect δ₂ := by
      exact add_le_add
        (by simpa only [mul_comm] using
          mul_le_mul_left hK' (approxDPFactor ε₂)) le_rfl
    _ = approxDPFactor (ε₁ + ε₂) * (K y₁).prod (L y₂) A +
        approxDPDefect (Real.exp ε₂ * δ₁ + δ₂) := by
      have hfac : approxDPFactor ε₂ * approxDPFactor ε₁ =
          approxDPFactor (ε₁ + ε₂) := by
        simp only [approxDPFactor]
        rw [← ENNReal.ofReal_mul (Real.exp_pos ε₂).le, ← Real.exp_add]
        congr 1
        ring_nf
      have hdef : approxDPDefect (Real.exp ε₂ * δ₁ + δ₂) =
          approxDPFactor ε₂ * approxDPDefect δ₁ +
            approxDPDefect δ₂ := by
        change ENNReal.ofReal (Real.exp ε₂ * δ₁ + δ₂) =
          ENNReal.ofReal (Real.exp ε₂) * ENNReal.ofReal δ₁ +
            ENNReal.ofReal δ₂
        rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε₂).le hδ₁) hδ₂,
          ← ENNReal.ofReal_mul (Real.exp_pos ε₂).le]
      simp only [mul_add]
      rw [← mul_assoc, hfac, hdef]
      ac_rfl

end FormalDP
end
