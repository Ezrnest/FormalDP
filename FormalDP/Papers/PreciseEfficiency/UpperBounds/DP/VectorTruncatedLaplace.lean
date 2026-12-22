import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramRelease
import FormalDP.Privacy.ApproximateDPFiniteProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / VectorTruncatedLaplace

This file assembles the scalar calibrated truncated-Laplace histogram
coordinates into a finite vector release.  The privacy conclusion deliberately
exposes `approxDPBudgetFin`: the finite product theorem gives the exact affine
composition budget, while a simpler closed form is left to a separate
specialization.  The zero-dimensional case is included explicitly so that the
definition never divides by the dimension.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace FormalDP

variable {d n : ℕ}

/-! ## Vector release -/

/-- The finite vector of calibrated truncated-Laplace releases of the
nonbaseline histogram counts.  Positivity is part of the interface because
each scalar truncated-Laplace kernel needs a positive rate and defect. -/
def categoricalCountVectorTruncatedLaplaceRelease
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j) :
    Mechanism (Option (Fin d)) (E d) n :=
  (Mechanism.finiteProd d
      (fun j : Fin d =>
        categoricalCountTruncatedLaplaceRelease (n := n) j (ε j) (δ j)
          (hε j) (hδ j))).postprocess
    (fun z : Fin d → ℝ => WithLp.toLp 2 z)
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable

@[simp] theorem categoricalCountVectorTruncatedLaplaceRelease_apply
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ).kernel S =
      ((Mechanism.finiteProd d
          (fun j : Fin d =>
            categoricalCountTruncatedLaplaceRelease (n := n) j (ε j) (δ j)
              (hε j) (hδ j))).kernel S).map
        (fun z : Fin d → ℝ => WithLp.toLp 2 z) := by
  exact Mechanism.postprocess_apply _ _ _ S

/-! ## Privacy with explicit finite composition budget -/

/-- The arbitrary-dimensional histogram vector release is
`(approxDPBudgetFin d ε δ).1, (approxDPBudgetFin d ε δ).2`-DP whenever every
coordinate has calibrated radius at least one.  No simplification of the
second budget is hidden in this statement. -/
theorem isApproxDP_categoricalCountVectorTruncatedLaplaceRelease
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hL : ∀ j, 1 ≤ dpTruncatedLaplaceRadius (ε j) (δ j)) :
    IsApproxDP
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ)
      (approxDPBudgetFin d ε δ).1 (approxDPBudgetFin d ε δ).2 := by
  have hcoord : ∀ j : Fin d,
      IsApproxDP
        (categoricalCountTruncatedLaplaceRelease (n := n) j (ε j) (δ j)
          (hε j) (hδ j)) (ε j) (δ j) := by
    intro j
    exact isApproxDP_categoricalCountTruncatedLaplaceRelease j
      (hε j) (hδ j) (hL j)
  have hprod := isApproxDP_mechanism_finiteProd d
    (fun j : Fin d =>
      categoricalCountTruncatedLaplaceRelease (n := n) j (ε j) (δ j)
        (hε j) (hδ j)) ε δ
    (fun j => (hδ j).le) hcoord
  have hpost := IsApproxDP.postprocess _ hprod
    (fun z : Fin d → ℝ => WithLp.toLp 2 z)
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  simpa [categoricalCountVectorTruncatedLaplaceRelease] using hpost

/- The radius condition follows from the canonical calibration whenever every
coordinate defect is at most one half.  The conclusion still keeps the
finite affine budget visible. -/
theorem isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hδhalf : ∀ j, δ j ≤ 1 / 2) :
    IsApproxDP
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ)
      (approxDPBudgetFin d ε δ).1 (approxDPBudgetFin d ε δ).2 := by
  apply isApproxDP_categoricalCountVectorTruncatedLaplaceRelease ε δ hε hδ
  intro j
  exact one_le_dpTruncatedLaplaceRadius (hε j) (hδ j) (hδhalf j)

/-! ## Target-budget bridge -/

/- The finite-product budget is the exact privacy certificate produced above.
   This bridge records the routine but useful weakening to any requested
   target budget dominating both coordinates. -/
theorem isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_budget
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hL : ∀ j, 1 ≤ dpTruncatedLaplaceRadius (ε j) (δ j))
    {ε' δ' : ℝ}
    (hε' : (approxDPBudgetFin d ε δ).1 ≤ ε')
    (hδ' : (approxDPBudgetFin d ε δ).2 ≤ δ') :
    IsApproxDP
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ) ε' δ' := by
  exact isApproxDP_mono _
    (isApproxDP_categoricalCountVectorTruncatedLaplaceRelease ε δ hε hδ hL)
    hε' hδ'

/- The constant-coordinate case exposes the closed form of the finite affine
   budget, which is convenient when all histogram cells use one calibration. -/
theorem isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_constant_budget
    (ε₀ δ₀ : ℝ) (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀)
    (hL : 1 ≤ dpTruncatedLaplaceRadius ε₀ δ₀)
    {ε' δ' : ℝ}
    (hε' : (d : ℝ) * ε₀ ≤ ε')
    (hδ' : δ₀ * ∑ j ∈ Finset.range d, Real.exp ((j : ℝ) * ε₀) ≤ δ') :
    IsApproxDP
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        (fun _ : Fin d => ε₀) (fun _ : Fin d => δ₀)
        (fun _ => hε₀) (fun _ => hδ₀)) ε' δ' := by
  apply isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_budget
    (fun _ : Fin d => ε₀) (fun _ : Fin d => δ₀)
    (fun _ => hε₀) (fun _ => hδ₀) (fun _ => hL)
  · simpa only [approxDPBudgetFin_const] using hε'
  · simpa only [approxDPBudgetFin_const] using hδ'

/- The finite-alphabet count channel inherits the same exact budget.  This is
   the profile-side bridge needed before any count-law or risk calculation. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_countChannel_isApproxDP
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (hL : ∀ j, 1 ≤ dpTruncatedLaplaceRadius (ε j) (δ j)) :
    ∀ c c' : DatasetCountProfile (Option (Fin d)) n,
      CountAdjacent c c' → ∀ A : Set (E d), MeasurableSet A →
        (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
          ε δ hε hδ).countChannel c A ≤
          approxDPFactor (approxDPBudgetFin d ε δ).1 *
            (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
              ε δ hε hδ).countChannel c' A +
          approxDPDefect (approxDPBudgetFin d ε δ).2 := by
  have hεbudget : 0 ≤ (approxDPBudgetFin d ε δ).1 := by
    rw [approxDPBudgetFin_fst]
    exact Finset.sum_nonneg (fun j _ => (hε j).le)
  have hδbudget : 0 ≤ (approxDPBudgetFin d ε δ).2 :=
    approxDPBudgetFin_nonneg_delta d ε δ (fun j => (hδ j).le)
  exact Mechanism.countChannel_isApproxDP _ hεbudget hδbudget
    (isApproxDP_categoricalCountVectorTruncatedLaplaceRelease ε δ hε hδ hL)

/- The count-channel reduction preserves the iid output law of this concrete
   vector release, so the channel can be used directly in finite histogram
   risk calculations. -/
theorem categoricalCountVectorTruncatedLaplaceRelease_countChannel_iidLaw
    (ε δ : Fin d → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j)
    (P : Measure (Option (Fin d))) [IsProbabilityMeasure P] :
    (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
      ε δ hε hδ).countChannel ∘ₘ iidCountLaw P n =
      (categoricalCountVectorTruncatedLaplaceRelease (d := d) (n := n)
        ε δ hε hδ).kernel ∘ₘ iidLaw P n := by
  exact Mechanism.countChannel_iidLaw _ P

/-! ## Zero-dimensional endpoint -/

/-- At `d = 0` the finite product is deterministic.  This endpoint is private
at `(0,0)` for arbitrary stage functions, and hence at the explicit finite
budget `(approxDPBudgetFin 0 ε δ).1, (approxDPBudgetFin 0 ε δ).2`. -/
theorem isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_zero
    (ε δ : Fin 0 → ℝ) (hε : ∀ j, 0 < ε j) (hδ : ∀ j, 0 < δ j) :
    IsApproxDP
      (categoricalCountVectorTruncatedLaplaceRelease (d := 0) (n := n)
        ε δ hε hδ)
      (approxDPBudgetFin 0 ε δ).1 (approxDPBudgetFin 0 ε δ).2 := by
  have hprod := isApproxDP_mechanism_finiteProd 0
    (fun j : Fin 0 =>
      categoricalCountTruncatedLaplaceRelease (n := n) j (ε j) (δ j)
        (hε j) (hδ j)) ε δ
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  have hpost := IsApproxDP.postprocess _ hprod
    (fun z : Fin 0 → ℝ => WithLp.toLp 2 z)
    (PiLp.continuous_toLp 2 (fun _ : Fin 0 => ℝ)).measurable
  simpa [categoricalCountVectorTruncatedLaplaceRelease, approxDPBudgetFin] using hpost

end FormalDP
end
