import FormalDP.PrivateStatistics.Histogram
import FormalDP.Privacy.ApproximateDPLaplace
import FormalDP.Privacy.ApproximateDPFiniteProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {d n : ℕ}

def categoricalCountVectorLaplaceRelease
    (ε : ℝ) :
    Mechanism (Option (Fin d)) (E d) n :=
  (Mechanism.finiteProd d
      (fun j : Fin d =>
        laplaceRelease
          (categoricalCountCoordinate (n := n) j)
          (categoricalCountCoordinate_measurable (n := n) j)
          (ε / (d : ℝ))⁻¹)).postprocess
    (fun z : Fin d → ℝ => WithLp.toLp 2 z)
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable

theorem isApproxDP_categoricalCountVectorLaplaceRelease
    {ε : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    IsApproxDP
      (categoricalCountVectorLaplaceRelease (d := d) (n := n) ε) ε 0 := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hεd : 0 < ε / (d : ℝ) := div_pos hε hd'
  have hcoord : ∀ j : Fin d,
      IsApproxDP
        (laplaceRelease
          (categoricalCountCoordinate (n := n) j)
          (categoricalCountCoordinate_measurable (n := n) j)
          (ε / (d : ℝ))⁻¹)
        (ε / (d : ℝ)) 0 := by
    intro j
    apply isApproxDP_laplaceRelease_unit
      (categoricalCountCoordinate (n := n) j)
      (categoricalCountCoordinate_measurable (n := n) j) hεd
    intro S T hST
    exact categoricalCountCoordinate_adjacent_sensitivity j hST
  have hprod := isApproxDP_mechanism_finiteProd_pure d
    (fun j : Fin d =>
      laplaceRelease
        (categoricalCountCoordinate (n := n) j)
        (categoricalCountCoordinate_measurable (n := n) j)
        (ε / (d : ℝ))⁻¹)
    (fun _ : Fin d => ε / (d : ℝ)) hcoord
  have hpost := IsApproxDP.postprocess _ hprod
    (fun z : Fin d → ℝ => WithLp.toLp 2 z)
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  unfold categoricalCountVectorLaplaceRelease
  have hsum : (∑ _ : Fin d, ε / (d : ℝ)) = ε := by
    rw [Finset.sum_const, Finset.card_fin]
    simp only [nsmul_eq_mul]
    field_simp
  simpa [hsum] using hpost

/- The zero-dimensional endpoint is deterministic and therefore private at
   every budget; keeping it separate avoids dividing by the dimension. -/
theorem isApproxDP_categoricalCountVectorLaplaceRelease_zero
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxDP
      (categoricalCountVectorLaplaceRelease (d := 0) (n := n) ε) ε 0 := by
  have hprod := isApproxDP_mechanism_finiteProd_pure 0
    (fun j : Fin 0 =>
      laplaceRelease
        (categoricalCountCoordinate (d := 0) (n := n) j)
        (categoricalCountCoordinate_measurable (d := 0) (n := n) j)
        0)
    (fun _ : Fin 0 => ε) (fun j => Fin.elim0 j)
  have hpost := IsApproxDP.postprocess _ hprod
    (fun z : Fin 0 → ℝ => WithLp.toLp 2 z)
    (PiLp.continuous_toLp 2 (fun _ : Fin 0 => ℝ)).measurable
  have hpost0 : IsApproxDP
      (categoricalCountVectorLaplaceRelease (d := 0) (n := n) ε) 0 0 := by
    simpa [categoricalCountVectorLaplaceRelease, Mechanism.finiteProd] using hpost
  exact isApproxDP_mono _ hpost0 hε le_rfl

end FormalDP
end
