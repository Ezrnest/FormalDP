import FormalDP.Analysis.PositivePartMoments
import FormalDP.Privacy.GDP.Basic
import FormalDP.Privacy.Gaussian

/-!
# Rényi comparison and the GDP-to-zCDP inclusion

Testing order implies positive-part order and hence every real power-moment
order. Absolute continuity is derived from the zero-significance endpoint;
finite moments are a conclusion of the Gaussian comparison, not an assumption.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace FormalDP
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- A testing comparison with a dominated reference experiment controls all
Rényi moments, even for experiments on different output spaces. -/
theorem renyiMoment_le_of_tradeoff_le (a : RenyiOrder) (P Q : Measure Y) (P₀ Q₀ : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀] (h₀ : P₀ ≪ Q₀)
    (h : ∀ t : ℝ≥0∞, t ≤ 1 → testTradeoff Q₀ P₀ t ≤ testTradeoff Q P t) :
    renyiMoment a P Q ≤ renyiMoment a P₀ Q₀ := by
  have hPQ : P ≪ Q := by
    apply (testTradeoff_zero_eq_one_iff Q P).mp
    apply le_antisymm (by simpa using testTradeoff_le_one_sub Q P 0 bot_le)
    simpa only [testTradeoff_zero_of_absolutelyContinuous Q₀ P₀ h₀] using h 0 bot_le
  rw [renyiMoment_of_ac a P Q hPQ, renyiMoment_of_ac a P₀ Q₀ h₀]
  apply lintegral_rpow_le_of_positivePart_le Q Q₀ (P.rnDeriv Q) (P₀.rnDeriv Q₀)
    (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_ne_top _ _) (Measure.rnDeriv_ne_top _ _) _ (a : ℝ) a.property
  intro t _
  exact lintegral_rnDeriv_sub_le_of_tradeoff_le Q P Q₀ P₀ hPQ h₀ h _ ENNReal.ofReal_ne_top

/-- Rényi divergences inherit the same testing order. -/
theorem renyiDivergence_le_of_tradeoff_le (a : RenyiOrder) (P Q : Measure Y) (P₀ Q₀ : Measure Z)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀] (h₀ : P₀ ≪ Q₀)
    (h : ∀ t : ℝ≥0∞, t ≤ 1 → testTradeoff Q₀ P₀ t ≤ testTradeoff Q P t) :
    renyiDivergence a P Q ≤ renyiDivergence a P₀ Q₀ := by
  apply mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (renyiMoment_le_of_tradeoff_le a P Q P₀ Q₀ h₀ h))
  exact EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr a.property.le))

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- The exact Gaussian power-moment bound for every adjacent output pair. -/
theorem IsGDP.renyiMoment_le (M : Mechanism X Z n) {μ : ℝ} (h : IsGDP M μ)
    (S T : Dataset X n) (hST : Adjacent S T) (a : RenyiOrder) :
    renyiMoment a (M.kernel S) (M.kernel T) ≤
      ENNReal.ofReal (Real.exp ((a : ℝ) * ((a : ℝ) - 1) * μ ^ 2 / 2)) := by
  have hh := renyiMoment_le_of_tradeoff_le a (M.kernel S) (M.kernel T)
    (gaussianReal μ 1) (gaussianReal 0 1)
    (gaussianReal_ac_gaussianReal μ 0 1 (by norm_num)) (h T S hST.symm)
  simpa only [renyiMoment_gaussianReal a μ 0 1 (by norm_num), sub_zero, NNReal.coe_one, mul_one] using hh

/-- GDP implies zCDP with the exact budget μ²/2, directly from the original
randomized-testing definition and without a standard Borel restriction. -/
theorem IsGDP.isZCDP (M : Mechanism X Z n) {μ : ℝ} (h : IsGDP M μ) :
    IsZCDP M (μ ^ 2 / 2) := by
  intro S T hST a
  have hh := renyiDivergence_le_of_tradeoff_le a (M.kernel S) (M.kernel T)
    (gaussianReal μ 1) (gaussianReal 0 1)
    (gaussianReal_ac_gaussianReal μ 0 1 (by norm_num)) (h T S hST.symm)
  simpa only [renyiDivergence_gaussianReal a μ 0 1 (by norm_num), sub_zero,
    NNReal.coe_one, mul_one, mul_div_assoc] using hh

end FormalDP
end
