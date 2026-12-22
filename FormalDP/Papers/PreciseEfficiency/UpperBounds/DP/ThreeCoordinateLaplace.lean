import FormalDP.PrivateStatistics.Histogram
import FormalDP.Privacy.ApproximateDPLaplace
import FormalDP.Privacy.ApproximateDPComposition

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / ThreeCoordinateLaplace

This file records a concrete three-coordinate pure-DP histogram release.
The nested output association is explicit and the privacy proof reuses the
generic finite product interface.  It remains a finite construction only; no
claim about the full vector attainment theorem is made here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {d n : ℕ}

/-- Three nonbaseline histogram coordinates with independent Laplace noise,
each coordinate receiving one third of the total pure-DP budget. -/
def categoricalThreeCoordinateLaplaceRelease
    (j k l : Fin d) (ε : ℝ) (_hε : 0 < ε) :
    Mechanism (Option (Fin d)) ((ℝ × ℝ) × ℝ) n :=
  (laplaceRelease
      (categoricalCountCoordinate (n := n) j)
      (categoricalCountCoordinate_measurable (n := n) j)
      (ε / 3)⁻¹).prod3
    (laplaceRelease
      (categoricalCountCoordinate (n := n) k)
      (categoricalCountCoordinate_measurable (n := n) k)
      (ε / 3)⁻¹)
    (laplaceRelease
      (categoricalCountCoordinate (n := n) l)
      (categoricalCountCoordinate_measurable (n := n) l)
      (ε / 3)⁻¹)

@[simp] theorem categoricalThreeCoordinateLaplaceRelease_apply
    (j k l : Fin d) (ε : ℝ) (hε : 0 < ε)
    (S : Dataset (Option (Fin d)) n) :
    (categoricalThreeCoordinateLaplaceRelease (n := n) j k l ε hε).kernel S =
      ((laplaceLocationLaw (categoricalCountCoordinate j S) (ε / 3)⁻¹).prod
        (laplaceLocationLaw (categoricalCountCoordinate k S) (ε / 3)⁻¹)).prod
        (laplaceLocationLaw (categoricalCountCoordinate l S) (ε / 3)⁻¹) := by
  unfold categoricalThreeCoordinateLaplaceRelease
  rw [Mechanism.prod3_apply, laplaceRelease_apply, laplaceRelease_apply,
    laplaceRelease_apply]

theorem categoricalThreeCoordinateLaplaceRelease_event
    (j k l : Fin d) (ε : ℝ) (hε : 0 < ε)
    (S : Dataset (Option (Fin d)) n)
    (A : Set (((ℝ × ℝ) × ℝ))) (_hA : MeasurableSet A) :
    (categoricalThreeCoordinateLaplaceRelease (n := n) j k l ε hε).kernel S A =
      (((laplaceLocationLaw (categoricalCountCoordinate j S) (ε / 3)⁻¹).prod
        (laplaceLocationLaw (categoricalCountCoordinate k S) (ε / 3)⁻¹)).prod
        (laplaceLocationLaw (categoricalCountCoordinate l S) (ε / 3)⁻¹)) A := by
  rw [categoricalThreeCoordinateLaplaceRelease_apply]

/-- The three-coordinate release is pure `ε`-DP by the unit-sensitivity
    Laplace certificate and nested product composition. -/
theorem isApproxDP_categoricalThreeCoordinateLaplaceRelease
    (j k l : Fin d) {ε : ℝ} (hε : 0 < ε) :
    IsApproxDP
      (categoricalThreeCoordinateLaplaceRelease (n := n) j k l ε hε) ε 0 := by
  have hε₃ : 0 < ε / 3 := by linarith
  have hJ : IsApproxDP
      (laplaceRelease
        (categoricalCountCoordinate (n := n) j)
        (categoricalCountCoordinate_measurable (n := n) j)
        (ε / 3)⁻¹) (ε / 3) 0 := by
    apply isApproxDP_laplaceRelease_unit
      (categoricalCountCoordinate (n := n) j)
      (categoricalCountCoordinate_measurable (n := n) j) hε₃
    intro S T hST
    exact categoricalCountCoordinate_adjacent_sensitivity j hST
  have hK : IsApproxDP
      (laplaceRelease
        (categoricalCountCoordinate (n := n) k)
        (categoricalCountCoordinate_measurable (n := n) k)
        (ε / 3)⁻¹) (ε / 3) 0 := by
    apply isApproxDP_laplaceRelease_unit
      (categoricalCountCoordinate (n := n) k)
      (categoricalCountCoordinate_measurable (n := n) k) hε₃
    intro S T hST
    exact categoricalCountCoordinate_adjacent_sensitivity k hST
  have hL : IsApproxDP
      (laplaceRelease
        (categoricalCountCoordinate (n := n) l)
        (categoricalCountCoordinate_measurable (n := n) l)
        (ε / 3)⁻¹) (ε / 3) 0 := by
    apply isApproxDP_laplaceRelease_unit
      (categoricalCountCoordinate (n := n) l)
      (categoricalCountCoordinate_measurable (n := n) l) hε₃
    intro S T hST
    exact categoricalCountCoordinate_adjacent_sensitivity l hST
  have hprod := isApproxDP_mechanism_prod3_pure
    (laplaceRelease
      (categoricalCountCoordinate (n := n) j)
      (categoricalCountCoordinate_measurable (n := n) j)
      (ε / 3)⁻¹)
    (laplaceRelease
      (categoricalCountCoordinate (n := n) k)
      (categoricalCountCoordinate_measurable (n := n) k)
      (ε / 3)⁻¹)
    (laplaceRelease
      (categoricalCountCoordinate (n := n) l)
      (categoricalCountCoordinate_measurable (n := n) l)
      (ε / 3)⁻¹)
    hJ hK hL
  unfold categoricalThreeCoordinateLaplaceRelease
  convert hprod using 1 <;> ring

end FormalDP
end
