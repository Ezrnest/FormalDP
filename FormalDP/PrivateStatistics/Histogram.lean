import FormalDP.Statistics.Models.Categorical.Counts
import FormalDP.PrivateStatistics.DPCountReadout
import FormalDP.Privacy.ApproximateDPComposition
import FormalDP.Privacy.ApproximateDPTruncatedLaplaceCalibration

/-!
# PrivateStatistics / Histogram

This file isolates a finite-alphabet interface for one released histogram
coordinate.  The coordinate has replacement sensitivity one, including the
baseline cell through the `Option (Fin d)` observation alphabet.  We then
provide two concrete bridges:

* a calibrated truncated-Laplace kernel on the attainable count profiles; and
* the usual count-channel readout bridge for any already private mechanism.

The first bridge is deliberately a coordinate release.  It does not claim the
full vector histogram theorem or the paper's asymptotic attainment result.
Both require a joint finite-dimensional construction of the noise
and the profile kernel.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

variable {d n : ℕ}

/-- Add truncated-Laplace noise to one attainable histogram coordinate.

The radius and positivity hypotheses are explicit in the definition because
the truncated-Laplace law is only defined through its positive parameters.
-/
def categoricalCountProfileTruncatedLaplaceKernel
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Kernel (DatasetCountProfile (Option (Fin d)) n) ℝ :=
  (truncatedLaplaceKernel ε (dpTruncatedLaplaceRadius ε δ)).comap
    (categoricalCountProfileCoordinate (n := n) j)
    (categoricalCountProfileCoordinate_measurable (n := n) j)

instance categoricalCountProfileTruncatedLaplaceKernel_isMarkov
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    IsMarkovKernel
      (categoricalCountProfileTruncatedLaplaceKernel (n := n) j ε δ hε hδ) := by
  letI : IsMarkovKernel
      (truncatedLaplaceKernel ε (dpTruncatedLaplaceRadius ε δ)) :=
    truncatedLaplaceKernel_isMarkov ε (dpTruncatedLaplaceRadius ε δ) hε
      (dpTruncatedLaplaceRadius_pos hε hδ)
  unfold categoricalCountProfileTruncatedLaplaceKernel
  infer_instance

theorem categoricalCountProfileTruncatedLaplaceKernel_apply
    (j : Fin d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (c : DatasetCountProfile (Option (Fin d)) n) :
    categoricalCountProfileTruncatedLaplaceKernel (n := n) j ε δ hε hδ c =
      truncatedLaplaceLocationDensityLaw ε
        (dpTruncatedLaplaceRadius ε δ)
        (categoricalCountProfileCoordinate j c) := by
  unfold categoricalCountProfileTruncatedLaplaceKernel
  rw [Kernel.comap_apply,
    truncatedLaplaceKernel_apply ε (dpTruncatedLaplaceRadius ε δ)
      (categoricalCountProfileCoordinate j c) hε
      (dpTruncatedLaplaceRadius_pos hε hδ),
    truncatedLaplaceLocationLaw_eq_map ε
      (dpTruncatedLaplaceRadius ε δ)
      (categoricalCountProfileCoordinate j c) hε
      (dpTruncatedLaplaceRadius_pos hε hδ)]

/-! The event-wise profile theorem keeps the radius condition visible.  This
is the finite-profile version of the sensitivity obligation used by the
paper's calibrated release. -/
theorem isApproxDPKernel_categoricalCountProfileTruncatedLaplace
    (j : Fin d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hL : 1 ≤ dpTruncatedLaplaceRadius ε δ) :
    IsApproxDPKernel
      (categoricalCountProfileTruncatedLaplaceKernel (n := n) j ε δ hε hδ)
      CountAdjacent ε δ := by
  let q : Dataset (Option (Fin d)) n → ℝ :=
    categoricalCountCoordinate j
  have hq : Measurable q := categoricalCountCoordinate_measurable j
  have hM : IsApproxDP
      (truncatedLaplaceRelease q hq ε
        (dpTruncatedLaplaceRadius ε δ) hε
        (dpTruncatedLaplaceRadius_pos hε hδ)) ε δ := by
    apply isApproxDP_truncatedLaplaceRelease_of_dpRadius q hq hε hδ
    intro S T hST
    have hcoord := categoricalCountCoordinate_adjacent_sensitivity j hST
    exact le_min (hcoord.trans hL) hcoord
  intro c c' hcc A hA
  obtain ⟨S, T, hST, rfl, rfl⟩ := hcc
  have hbound := by
    exact hM S T hST A hA
  simpa only [q, truncatedLaplaceRelease_apply,
    categoricalCountProfileTruncatedLaplaceKernel_apply,
    categoricalCountProfileCoordinate_dataset] using hbound

/- The radius condition is automatic for the common finite-budget range
   `δ ≤ 1/2`; the explicit corollary keeps that numerical assumption visible. -/
theorem isApproxDPKernel_categoricalCountProfileTruncatedLaplace_of_delta_le_half
    (j : Fin d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδhalf : δ ≤ 1 / 2) :
    IsApproxDPKernel
      (categoricalCountProfileTruncatedLaplaceKernel (n := n) j ε δ hε hδ)
      CountAdjacent ε δ := by
  exact isApproxDPKernel_categoricalCountProfileTruncatedLaplace j hε hδ
    (one_le_dpTruncatedLaplaceRadius hε hδ hδhalf)

/-! ## Readouts after count factorization -/

/-- A measurable readout of any private count-channel output retains its
event-wise budget on count-adjacent profiles.  This specialization exposes the
finite categorical input at the call site while reusing the general readout
bridge in `PrivateStatistics/DPCountReadout`. -/
theorem categoricalCountReadout_isApproxDP
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (M : Mechanism (Option (Fin d)) Y n) (f : Y → Z) (hf : Measurable f)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ) :
    ∀ c c', CountAdjacent c c' → ∀ A : Set Z, MeasurableSet A →
      M.countReadoutChannel f hf c A ≤
        approxDPFactor ε * M.countReadoutChannel f hf c' A +
          approxDPDefect δ := by
  exact Mechanism.countReadoutChannel_isApproxDP M f hf hε hδ hM

end FormalDP
end
