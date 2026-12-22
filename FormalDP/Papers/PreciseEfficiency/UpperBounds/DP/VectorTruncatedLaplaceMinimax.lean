import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.VectorTruncatedLaplaceProfile
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.VectorTruncatedLaplaceRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.HistogramRisk
import FormalDP.PrivateStatistics.Risk.ApproximateDP

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / VectorTruncatedLaplaceMinimax

This file supplies the finite-alphabet upper-bound interface for the concrete
vector release.  The statement keeps the exact finite-product `(ε,δ)` budget
and the two normalized risk contributions visible.  It is deliberately a
sequence-level upper bound on a singleton parameter window; no sampling
efficiency or matching lower bound is inferred from it.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace FormalDP

/-! ## Singleton-window minimax upper bound -/

/--
The normalized finite-alphabet vector release gives an approximate-DP minimax
upper bound along a budget sequence.  The coordinate budgets are positive and
at most one half in their defect coordinates, which supplies the exact finite
product DP certificate.  The sampling and noise terms are supplied as real
limits through the already established finite-sample risk identity.

The parameter window is the singleton `{q}`.  This records the common fixed
categorical-law interface without claiming a uniform histogram or sampling
efficiency theorem over a larger parameter class.
-/
theorem categoricalCountVectorMeanTruncatedLaplaceRelease_approxDP_minimax_limsup_le
    {d : ℕ} (q : CategoricalParameter d)
    (ε δ : ℕ → Fin d → ℝ) (a : ℕ → ℝ) (C : ℝ)
    (hε : ∀ n j, 0 < ε n j) (hδ : ∀ n j, 0 < δ n j)
    (hδhalf : ∀ n j, δ n j ≤ 1 / 2)
    (hpos : ∀ᶠ n in atTop, 0 < n)
    (ha : ∀ n, 0 ≤ a n)
    (hquery : Tendsto
      (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
        ((n : ℝ) * Matrix.trace (categoricalCovariance q.val)))
      atTop (𝓝 0))
    (hnoise : Tendsto
      (fun n => a n * (n : ℝ)⁻¹ ^ 2 *
        ∑ j : Fin d, ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw
          (ε n j) (dpTruncatedLaplaceRadius (ε n j) (δ n j)))
      atTop (𝓝 C)) :
    limsup (fun n => ENNReal.ofReal (a n) *
      approxDPMinimaxRisk
        (fun q : CategoricalParameter d => categoricalLaw q)
        (fun q : CategoricalParameter d => q.val) n
        (approxDPBudgetFin d (ε n) (δ n)).1
        (approxDPBudgetFin d (ε n) (δ n)).2
        (ContinuousLinearMap.id ℝ (E d))
        ({q} : Set (CategoricalParameter d))) atTop ≤
      ENNReal.ofReal C := by
  let P : CategoricalParameter d → Measure (Option (Fin d)) :=
    fun q => categoricalLaw q
  let T : ℕ → Set (CategoricalParameter d) := fun _ => ({q} : Set (CategoricalParameter d))
  let M : ∀ n : ℕ, Mechanism (Option (Fin d)) (E d) n := fun n =>
    categoricalCountVectorMeanTruncatedLaplaceRelease (n := n)
      (ε n) (δ n) (hε n) (hδ n)
  have hM : ∀ n, IsApproxDP (M n)
      (approxDPBudgetFin d (ε n) (δ n)).1
      (approxDPBudgetFin d (ε n) (δ n)).2 := by
    intro n
    dsimp [M]
    exact IsApproxDP.postprocess _
      (isApproxDP_categoricalCountVectorTruncatedLaplaceRelease_of_delta_le_half
        (ε n) (δ n) (hε n) (hδ n) (hδhalf n))
      (fun z : E d => (n : ℝ)⁻¹ • z) (by fun_prop)
  have hupper := approxDP_mechanismSequence_risk_limsup_upperBound
    P (fun q : CategoricalParameter d => q.val)
      (fun n => (approxDPBudgetFin d (ε n) (δ n)).1)
      (fun n => (approxDPBudgetFin d (ε n) (δ n)).2)
      (ContinuousLinearMap.id ℝ (E d)) T a M hM
      (fun _ : ℕ => fun z : E d => z)
      (fun _ => measurable_id)
  apply hupper.trans
  have hWorstEq (n : ℕ) :
      mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
          (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n) =
        mechanismRisk (M n) (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) := by
    unfold mechanismWorstCaseRisk
    apply le_antisymm
    · apply iSup_le
      intro u
      have hu : u.val = q := Set.mem_singleton_iff.mp u.property
      rw [hu]
      rw [show (fun z : E d => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
          q.val ((fun z : E d => z) z)) =
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2)) by
            funext z
            simp only [quadraticLoss, ContinuousLinearMap.id_apply]
            rw [real_inner_self_eq_norm_sq]]
    · have hle := le_iSup (fun u : T n =>
        mechanismRisk (M n) (iidLaw (P u.val) n)
          (fun z => quadraticLoss (ContinuousLinearMap.id ℝ (E d))
            u.val ((fun z : E d => z) z))) ⟨q, by simp [T]⟩
      simpa [P, quadraticLoss, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq] using hle
  have hRiskFinite : ∀ᶠ n in atTop,
      (mechanismRisk (M n) (iidLaw (categoricalLaw q) n)
        (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2))) ≠ ⊤ := by
    filter_upwards [hpos] with n hn
    rw [show M n = categoricalCountVectorMeanTruncatedLaplaceRelease
      (n := n) (ε n) (δ n) (hε n) (hδ n) by rfl]
    rw [categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk
      (n := n) q (ε n) (δ n) (hε n) (hδ n) hn]
    apply ENNReal.mul_ne_top
    · exact ENNReal.ofReal_ne_top
    · apply ENNReal.add_ne_top.mpr
      constructor
      · exact ENNReal.ofReal_ne_top
      · apply ENNReal.sum_ne_top.mpr
        intro j hj
        exact ENNReal.ofReal_ne_top
  have hrisk := categoricalCountVectorMeanTruncatedLaplaceRelease_iidRisk_tendsto
    q ε δ a C hε hδ hpos hquery hnoise
  have hright :
      limsup (fun n => ENNReal.ofReal (a n) *
        mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
          (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n)) atTop =
      ENNReal.ofReal C := by
    have heq :
        (fun n => ENNReal.ofReal (a n) *
          mechanismWorstCaseRisk P (fun q : CategoricalParameter d => q.val)
            (M n) (fun z : E d => z) (ContinuousLinearMap.id ℝ (E d)) (T n)) =ᶠ[atTop]
        (fun n => ENNReal.ofReal (a n) *
          ENNReal.ofReal
            (mechanismRisk (M n) (iidLaw (categoricalLaw q) n)
              (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2))).toReal) := by
      filter_upwards [hRiskFinite] with n hn
      rw [hWorstEq n, ENNReal.ofReal_toReal hn]
    rw [limsup_congr heq]
    exact limsup_ofReal_mul_ofReal_eq_of_tendsto
      a (fun n =>
        (mechanismRisk (M n) (iidLaw (categoricalLaw q) n)
          (fun z : E d => ENNReal.ofReal (‖z - q.val‖ ^ 2))).toReal)
      C ha hrisk
  exact (le_of_eq (by simpa [P, T] using hright))

end FormalDP
