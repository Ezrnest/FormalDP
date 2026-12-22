import FormalDP.Analysis.DirectionalSobolev
import FormalDP.Statistics.Models.Sobolev

/-!
# Regression classes defined by differences inside the cube

The norm uses the squared L² norm and the integrated squared directional
differences of order `m > α`. The pointwise representative is continuous
above the threshold `d/2`. Membership uses no values outside the cube.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace Sobolev
open TrigonometricSystem

variable {d m : ℕ} {α : ℝ}

def differenceBall (d m : ℕ) (α R : ℝ) : Set (RegressionFunction (uniform d)) :=
  {f | (d / (2 : ℝ) < α → Continuous f.eval) ∧
    differenceNormSq f.eval m α ≤ ENNReal.ofReal (R^2)}

theorem difference_blocks (hd : 0 < d) (hα : 0 < α) (hm : α < m) (R : ℝ) :
    HasSpectralBlocks (differenceBall d m α R) (2 * α / d) (R^2 / differenceConstant d m α) := by
  intro p hp
  obtain ⟨j,hj⟩ := frequencies hd hp
  refine ⟨features j, fun θ hθ => ?_⟩
  rw [differenceBall, Set.mem_setOf, eval_features]
  refine ⟨fun _ => series_continuous _ _ _, (differenceNormSq_le hα hm j θ hp hj).trans ?_⟩
  have hc := differenceConstant_pos hα hm d
  have hs : ∑ r, (θ r)^2 = ‖θ‖^2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [hs, ← mul_assoc, mul_comm _ (‖θ‖^2)]
  rw [div_div] at hθ
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mp hθ)

def order (α : ℝ) := ⌊α⌋₊ + 1

theorem lt_order (α : ℝ) : α < order α := by
  simpa only [order, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one α

def intrinsicBall (d : ℕ) (α R : ℝ) := differenceBall d (order α) α R

def intrinsicConstant (d : ℕ) (α : ℝ) := differenceConstant d (order α) α

theorem intrinsicConstant_pos (d : ℕ) (hα : 0 < α) : 0 < intrinsicConstant d α :=
  differenceConstant_pos hα (lt_order α) d

theorem intrinsic_blocks (hd : 0 < d) (hα : 0 < α) (R : ℝ) :
    HasSpectralBlocks (intrinsicBall d α R) (2 * α / d) (R^2 / intrinsicConstant d α) :=
  difference_blocks hd hα (lt_order α) R

theorem intrinsic_interval (hα : 0 < α) (R : ℝ) :
    HasSpectralBlocks (intrinsicBall 1 α R) (2 * α) (1 / (intrinsicConstant 1 α / R^2)) := by
  rw [one_div, inv_div]
  simpa only [Nat.cast_one, div_one] using intrinsic_blocks Nat.one_pos hα R

end Sobolev
end FormalDP
end
