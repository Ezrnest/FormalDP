import FormalDP.Probability.RecordMap
import FormalDP.Privacy.ZCDP
import FormalDP.Privacy.ApproximateDP
import FormalDP.Privacy.GDP.Basic

/-!
# Privacy after recordwise preprocessing

The image of a neighboring pair may consist of equal datasets. The
at-most-one-change criteria cover this case for each privacy definition.
-/

namespace FormalDP
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {n : ℕ}

/-- A measurable map of each record preserves zCDP at a nonnegative budget. -/
theorem Mechanism.mapRecords_isZCDP (M : Mechanism X Z n) (f : Y → X) (hf : Measurable f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : IsZCDP M ρ) : IsZCDP (M.mapRecords f hf) ρ := by
  rw [isZCDP_iff_atMostOneChange _ _ hρ] at hM ⊢
  exact fun _ _ h => hM _ _ (h.mapRecords f)

/-- Recordwise preprocessing preserves event-wise approximate DP. -/
theorem Mechanism.mapRecords_isApproxDP (M : Mechanism X Z n) (f : Y → X)
    (hf : Measurable f) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP (M.mapRecords f hf) ε δ := by
  rw [isApproxDP_iff_atMostOneChange _ hε hδ] at hM ⊢
  exact fun _ _ h => hM _ _ (h.mapRecords f)

/-- Recordwise preprocessing preserves GDP even when distinct records collapse. -/
theorem Mechanism.mapRecords_isGDP (M : Mechanism X Z n) (f : Y → X) (hf : Measurable f)
    {μ : ℝ} (hM : IsGDP M μ) : IsGDP (M.mapRecords f hf) μ := by
  rw [isGDP_iff_atMostOneChange] at hM ⊢
  exact fun _ _ h => hM _ _ (h.mapRecords f)

end FormalDP
