import FormalDP.Statistics.DensityModels.MixedProductTV
import FormalDP.PrivateStatistics.ProfileRisk

/-!
# PrivateStatistics / Risk / MixedProduct

Finite mixed-chain total-variation bounds can be converted into risk bounds
for a fixed profile kernel.  The transition errors and the initial input-law
distance remain explicit; this file does not assert a product-sigma extension
or a weak-limit conclusion.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace FormalDP

variable {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
  [PseudoMetricSpace E]

/-- A bounded loss after a fixed profile kernel changes by at most the
finite mixed-chain TV budget.  The initial input-law TV and each transition
TV error remain explicit; this is a risk bridge only, not a product-sigma or
weak-limit theorem. -/
theorem profileRisk_toReal_sub_le_mixedKernelChain
    {κ : ℝ} (K : ProfileKernel κ E Z)
    (P Q : Measure E) (T U : ℕ → Kernel E E) (d : ℕ → ℝ≥0∞) (r : ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [hT : ∀ i, IsMarkovKernel (T i)]
    [hU : ∀ i, IsMarkovKernel (U i)]
    (hd : ∀ i < r, d i ≠ ∞)
    (hTU : ∀ i < r, ∀ x, probabilityTV (T i x) (U i x) ≤ d i)
    (loss : Z → ℝ≥0∞) (hloss : Measurable loss)
    (B : NNReal) (hB : ∀ z, loss z ≤ B) :
    |(profileRisk K (mixedKernelChain P T r) loss).toReal -
        (profileRisk K (mixedKernelChain Q U r) loss).toReal| ≤
      (B : ℝ) *
        (probabilityTV P Q + ∑ i ∈ Finset.range r, d i).toReal := by
  let P_r : Measure E := mixedKernelChain P T r
  let Q_r : Measure E := mixedKernelChain Q U r
  have hTV : probabilityTV P_r Q_r ≤
      probabilityTV P Q + ∑ i ∈ Finset.range r, d i := by
    exact probabilityTV_mixedKernelChain_le_sum P Q T U d r hd hTU
  have hsum : (probabilityTV P Q + ∑ i ∈ Finset.range r, d i) ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    constructor
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one _ _)
    · exact (ENNReal.sum_ne_top).2 (by
        intro i hi
        exact hd i (Finset.mem_range.mp hi))
  have hbound := profileRisk_toReal_sub_le_input_probabilityTV K P_r Q_r
    loss hloss B hB
  change |(profileRisk K P_r loss).toReal -
      (profileRisk K Q_r loss).toReal| ≤ _ at hbound
  calc
    |(profileRisk K P_r loss).toReal -
        (profileRisk K Q_r loss).toReal| ≤
        (B : ℝ) * (probabilityTV P_r Q_r).toReal := hbound
    _ ≤ (B : ℝ) *
        (probabilityTV P Q + ∑ i ∈ Finset.range r, d i).toReal := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ENNReal.toReal_mono hsum hTV

end FormalDP
