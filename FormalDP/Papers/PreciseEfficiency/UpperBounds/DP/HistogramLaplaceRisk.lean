import FormalDP.Statistics.Models.Categorical.HistogramMoments
import FormalDP.PrivateStatistics.Risk.ApproximateDPLaplace

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / HistogramLaplaceRisk

Finite-sample risk identities for a pure-DP Laplace histogram coordinate.
This module complements the calibrated truncated-Laplace interfaces: it
connects the concrete coordinate release used by the finite vector mechanism
to the exact categorical sampling variance and the Laplace noise variance.
No vector efficiency or asymptotic attainment statement is made here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {d n : ℕ}

/-! ## Coordinate release -/

/-- Pure-DP Laplace release of one nonbaseline categorical count coordinate.
The argument `ε` is the coordinate privacy budget; a vector release may split
its total budget across several such coordinates. -/
def categoricalCountLaplaceRelease
    (j : Fin d) (ε : ℝ) :
    Mechanism (Option (Fin d)) ℝ n :=
  laplaceRelease
    (categoricalCountCoordinate (n := n) j)
    (categoricalCountCoordinate_measurable (n := n) j)
    ε⁻¹

@[simp] theorem categoricalCountLaplaceRelease_apply
    (j : Fin d) (ε : ℝ) (S : Dataset (Option (Fin d)) n) :
    (categoricalCountLaplaceRelease (n := n) j ε).kernel S =
      laplaceLocationLaw (categoricalCountCoordinate j S) ε⁻¹ := by
  exact laplaceRelease_apply
    (categoricalCountCoordinate (n := n) j)
    (categoricalCountCoordinate_measurable (n := n) j) ε⁻¹ S

/-- The coordinate release is pure `ε`-DP under the exact replacement
sensitivity inherited from the categorical count identity. -/
theorem isApproxDP_categoricalCountLaplaceRelease
    (j : Fin d) {ε : ℝ} (hε : 0 < ε) :
    IsApproxDP (categoricalCountLaplaceRelease (n := n) j ε) ε 0 := by
  apply isApproxDP_laplaceRelease_unit
    (categoricalCountCoordinate (n := n) j)
    (categoricalCountCoordinate_measurable (n := n) j) hε
  intro S T hST
  exact categoricalCountCoordinate_adjacent_sensitivity j hST

/-! ## Exact finite-sample risk -/

/-- The released count has exact squared risk around its expected count:
sampling variance plus the centred Laplace noise variance `2 ε⁻²`. -/
theorem categoricalCountLaplaceRelease_iidRisk
    (q : CategoricalParameter d) (j : Fin d) (ε : ℝ) :
    mechanismRisk
      (categoricalCountLaplaceRelease (n := n) j ε)
      (iidLaw (categoricalLaw q) n)
      (fun z : ℝ => ENNReal.ofReal ((z - (n : ℝ) * q.val j) ^ 2)) =
      ENNReal.ofReal ((n : ℝ) * q.val j * (1 - q.val j)) +
        ENNReal.ofReal (2 * (ε⁻¹) ^ 2) := by
  unfold categoricalCountLaplaceRelease
  rw [mechanismRisk_laplaceRelease_additive]
  have hmem := categoricalCountVector_memLp q n
  have hcoord := hmem.continuousLinearMap_comp
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) j)
  have hcoord' : MemLp
      (fun S : Dataset (Option (Fin d)) n =>
        categoricalCountCoordinate j S - (n : ℝ) * q.val j) 2
      (iidLaw (categoricalLaw q) n) := by
    simpa [categoricalCountCoordinate, categoricalCountVector,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hcoord
  have hInt :
      (∫⁻ S : Dataset (Option (Fin d)) n,
        ENNReal.ofReal
          ((categoricalCountCoordinate j S - (n : ℝ) * q.val j) ^ 2)
        ∂iidLaw (categoricalLaw q) n) =
        ENNReal.ofReal ((n : ℝ) * q.val j * (1 - q.val j)) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      hcoord'.integrable_sq
      (Filter.Eventually.of_forall (fun S => sq_nonneg _))]
    rw [categoricalCountCoordinate_centered_secondMoment]
  rw [hInt]

end FormalDP
end
