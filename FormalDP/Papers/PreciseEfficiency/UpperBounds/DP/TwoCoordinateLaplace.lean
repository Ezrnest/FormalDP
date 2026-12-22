import FormalDP.PrivateStatistics.Histogram
import FormalDP.Privacy.ApproximateDPLaplace
import FormalDP.Privacy.ApproximateDPComposition

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / TwoCoordinateLaplace

This file gives a concrete two-coordinate joint release.  Each coordinate is
released with pure budget `ε / 2`, and `Mechanism.prod` combines the two
independent releases.  The result is a finite, dataset-level `(ε, 0)`-DP
certificate for the pair.  It is a reusable joint-noise interface only; it
does not assert the paper's vector efficiency or attainment theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {d n : ℕ}

/-! ## The paired release -/

/-- Two nonbaseline histogram coordinates with independent Laplace noise.

The positivity proof is retained in the definition so that every exported
release is indexed by a valid total privacy budget.  Each coordinate uses
the noise scale `(ε / 2)⁻¹`, corresponding to a pure `ε / 2` certificate.
-/
def categoricalTwoCoordinateLaplaceRelease
    (j k : Fin d) (ε : ℝ) (_hε : 0 < ε) :
    Mechanism (Option (Fin d)) (ℝ × ℝ) n :=
  (laplaceRelease
      (categoricalCountCoordinate (n := n) j)
      (categoricalCountCoordinate_measurable (n := n) j)
      (ε / 2)⁻¹).prod
    (laplaceRelease
      (categoricalCountCoordinate (n := n) k)
      (categoricalCountCoordinate_measurable (n := n) k)
      (ε / 2)⁻¹)

@[simp] theorem categoricalTwoCoordinateLaplaceRelease_apply
    (j k : Fin d) (ε : ℝ) (hε : 0 < ε)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalTwoCoordinateLaplaceRelease (n := n) j k ε hε).kernel S =
      (laplaceLocationLaw (categoricalCountCoordinate j S) (ε / 2)⁻¹).prod
        (laplaceLocationLaw (categoricalCountCoordinate k S) (ε / 2)⁻¹) := by
  unfold categoricalTwoCoordinateLaplaceRelease
  rw [Mechanism.prod_apply, laplaceRelease_apply, laplaceRelease_apply]

theorem categoricalTwoCoordinateLaplaceRelease_event
    (j k : Fin d) (ε : ℝ) (hε : 0 < ε)
    (S : Dataset (Option (Fin d)) n)
    (A : Set (ℝ × ℝ)) (_hA : MeasurableSet A) :
    (categoricalTwoCoordinateLaplaceRelease (n := n) j k ε hε).kernel S A =
      ((laplaceLocationLaw (categoricalCountCoordinate j S) (ε / 2)⁻¹).prod
        (laplaceLocationLaw (categoricalCountCoordinate k S) (ε / 2)⁻¹)) A := by
  rw [categoricalTwoCoordinateLaplaceRelease_apply]

/-! ## The finite pure-DP certificate -/

/-- The paired coordinate release is pure `ε`-DP by two applications of the
unit-sensitivity Laplace certificate and product composition. -/
theorem isApproxDP_categoricalTwoCoordinateLaplaceRelease
    (j k : Fin d) {ε : ℝ} (hε : 0 < ε) :
    IsApproxDP
      (categoricalTwoCoordinateLaplaceRelease (n := n) j k ε hε) ε 0 := by
  have hε₂ : 0 < ε / 2 := by linarith
  have hJ : IsApproxDP
      (laplaceRelease
        (categoricalCountCoordinate (n := n) j)
        (categoricalCountCoordinate_measurable (n := n) j)
        (ε / 2)⁻¹) (ε / 2) 0 := by
    apply isApproxDP_laplaceRelease_unit
      (categoricalCountCoordinate (n := n) j)
      (categoricalCountCoordinate_measurable (n := n) j) hε₂
    intro S T hST
    exact categoricalCountCoordinate_adjacent_sensitivity j hST
  have hK : IsApproxDP
      (laplaceRelease
        (categoricalCountCoordinate (n := n) k)
        (categoricalCountCoordinate_measurable (n := n) k)
        (ε / 2)⁻¹) (ε / 2) 0 := by
    apply isApproxDP_laplaceRelease_unit
      (categoricalCountCoordinate (n := n) k)
      (categoricalCountCoordinate_measurable (n := n) k) hε₂
    intro S T hST
    exact categoricalCountCoordinate_adjacent_sensitivity k hST
  have hprod := isApproxDP_mechanism_prod
    (laplaceRelease
      (categoricalCountCoordinate (n := n) j)
      (categoricalCountCoordinate_measurable (n := n) j)
      (ε / 2)⁻¹)
    (laplaceRelease
      (categoricalCountCoordinate (n := n) k)
      (categoricalCountCoordinate_measurable (n := n) k)
      (ε / 2)⁻¹)
    (hδ₁ := (show (0 : ℝ) ≤ 0 by rfl))
    (hδ₂ := (show (0 : ℝ) ≤ 0 by rfl)) hJ hK
  unfold categoricalTwoCoordinateLaplaceRelease
  convert hprod using 1 <;> ring

end FormalDP
end
