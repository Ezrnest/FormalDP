import FormalDP.PrivateStatistics.Histogram

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramRelease

This file turns the finite-alphabet coordinate interface into a concrete
dataset-level mechanism.  The privacy statement is deliberately for one
coordinate of the histogram.  The simultaneous vector release and its
efficiency analysis remain separate obligations.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {d n : ℕ}

/-! ## Dataset-level release -/

/-- The calibrated truncated-Laplace release of one categorical count
coordinate.  The positivity arguments are carried in the definition so that
its kernel is an actual Markov kernel at every later use. -/
def categoricalCountTruncatedLaplaceRelease
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Mechanism (Option (Fin d)) ℝ n :=
  truncatedLaplaceRelease
    (categoricalCountCoordinate (n := n) j)
    (categoricalCountCoordinate_measurable (n := n) j)
    ε (dpTruncatedLaplaceRadius ε δ) hε
    (dpTruncatedLaplaceRadius_pos hε hδ)

theorem categoricalCountTruncatedLaplaceRelease_apply
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ).kernel S =
      truncatedLaplaceLocationDensityLaw ε
        (dpTruncatedLaplaceRadius ε δ)
        (categoricalCountCoordinate j S) := by
  unfold categoricalCountTruncatedLaplaceRelease
  exact truncatedLaplaceRelease_apply
    (categoricalCountCoordinate (n := n) j)
    (categoricalCountCoordinate_measurable (n := n) j)
    ε (dpTruncatedLaplaceRadius ε δ) hε
    (dpTruncatedLaplaceRadius_pos hε hδ) S

theorem categoricalCountTruncatedLaplaceRelease_event
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (S : Dataset (Option (Fin d)) n) (A : Set ℝ) (_hA : MeasurableSet A) :
    (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ).kernel S A =
      truncatedLaplaceLocationDensityLaw ε
        (dpTruncatedLaplaceRadius ε δ)
        (categoricalCountCoordinate j S) A := by
  rw [categoricalCountTruncatedLaplaceRelease_apply]

/-- The dataset-level privacy bridge for a single coordinate.  The exact
 sensitivity condition is exposed as `≤ min radius 1`; it is the condition
 consumed by the existing calibrated-radius theorem. -/
theorem isApproxDP_categoricalCountTruncatedLaplaceRelease_of_sensitivity
    (j : Fin d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hSens : ∀ S T : Dataset (Option (Fin d)) n, Adjacent S T →
      |categoricalCountCoordinate j S - categoricalCountCoordinate j T| ≤
        min (dpTruncatedLaplaceRadius ε δ) 1) :
    IsApproxDP
      (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ)
      ε δ := by
  unfold categoricalCountTruncatedLaplaceRelease
  exact isApproxDP_truncatedLaplaceRelease_of_dpRadius
    (categoricalCountCoordinate (n := n) j)
    (categoricalCountCoordinate_measurable (n := n) j) hε hδ hSens

/-- The usual concrete coordinate certificate.  Since replacement changes a
 coordinate by at most one, it applies whenever the calibrated radius is at
 least one. -/
theorem isApproxDP_categoricalCountTruncatedLaplaceRelease
    (j : Fin d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hL : 1 ≤ dpTruncatedLaplaceRadius ε δ) :
    IsApproxDP
      (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ)
      ε δ := by
  apply isApproxDP_categoricalCountTruncatedLaplaceRelease_of_sensitivity
    j hε hδ
  intro S T hST
  have hcoord := categoricalCountCoordinate_adjacent_sensitivity j hST
  exact le_min (hcoord.trans hL) hcoord

/-- The dataset release factors exactly through the attainable count profile
 kernel already used by the finite-alphabet interface. -/
theorem categoricalCountTruncatedLaplaceRelease_kernel_eq_profile
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalCountTruncatedLaplaceRelease (n := n) j ε δ hε hδ).kernel S =
      categoricalCountProfileTruncatedLaplaceKernel (n := n) j ε δ hε hδ
        (datasetCountProfile S) := by
  rw [categoricalCountTruncatedLaplaceRelease_apply,
    categoricalCountProfileTruncatedLaplaceKernel_apply,
    categoricalCountProfileCoordinate_dataset]

end FormalDP
end
