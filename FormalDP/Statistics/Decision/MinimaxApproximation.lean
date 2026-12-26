import FormalDP.Statistics.Decision.Minimax
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Approximate simulations of decision problems

A common additive error is paid only once when taking the minimax value.
If arbitrarily small errors can be achieved at finite budgets, the infimum
over budgets equals the unrestricted risk. Monotonicity then gives a limit.
-/

noncomputable section
open Filter
open scoped ENNReal Topology
namespace FormalDP.Minimax

variable {C D Θ Ξ : Type*}

/-- A simulation with multiplicative distortion and a uniform additive error. -/
theorem compare_affine (r : C → Θ → ℝ≥0∞) (s : D → Ξ → ℝ≥0∞)
    {a b : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤) (convert : D → C)
    (h : ∀ d θ, ∃ ξ, r (convert d) θ ≤ a * s d ξ + b) :
    value r ≤ a * value s + b := by
  refine le_mul_value_add ha ha' fun d => (value_le r (convert d)).trans (iSup_le fun θ => ?_)
  obtain ⟨ξ, hξ⟩ := h d θ
  exact hξ.trans (add_le_add (mul_le_mul_right (le_iSup (s d) ξ) a) le_rfl)

/-- In particular, a candidate can be regularized uniformly over the same risk set. -/
theorem compareOn_add (r : C → Θ → ℝ≥0∞) (s : D → Θ → ℝ≥0∞)
    {S : Set Θ} {b : ℝ≥0∞} (convert : D → C)
    (h : ∀ d θ, θ ∈ S → r (convert d) θ ≤ s d θ + b) :
    valueOn r S ≤ valueOn s S + b := by
  rw [valueOn_eq, valueOn_eq, ← one_mul (value (fun d (θ : S) => s d θ.val))]
  refine compare_affine _ _ one_ne_zero ENNReal.one_ne_top convert fun d θ => ⟨θ, ?_⟩
  rw [one_mul]
  exact h d θ.val θ.property

/-- No uniform bound on the budgets realizing the approximations is needed. -/
theorem iInf_eq_of_approx {I : Type*} {S : Set I} {R : I → ℝ≥0∞} {b : ℝ≥0∞}
    (hl : ∀ i ∈ S, b ≤ R i)
    (hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ i ∈ S, R i ≤ b + ENNReal.ofReal t) :
    (⨅ i ∈ S, R i) = b := by
  refine le_antisymm ?_ (le_iInf₂ hl)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let t := min (ε : ℝ) (1 / 2)
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by exact_mod_cast hε) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  obtain ⟨i, hi, h⟩ := hu t ht
  exact (iInf₂_le i hi).trans (h.trans (add_le_add_right
    (ENNReal.ofReal_le_coe.mpr (min_le_left _ _)) _))

/-- A lower cutoff on the budget does not affect the limit of a decreasing risk. -/
theorem tendsto_of_iInf {I : Type*} [LinearOrder I] {R : I → ℝ≥0∞} {b : ℝ≥0∞}
    {i₀ : I} (ha : Antitone R) (he : (⨅ i ≥ i₀, R i) = b) :
    Tendsto R atTop (𝓝 b) := by
  have hi : (⨅ i, R i) = ⨅ i ≥ i₀, R i :=
    le_antisymm (le_iInf₂ fun i _ => iInf_le R i)
      (le_iInf fun i => (iInf₂_le (max i₀ i) (le_max_left _ _)).trans (ha (le_max_right _ _)))
  rw [← he, ← hi]
  exact tendsto_atTop_iInf ha

end FormalDP.Minimax
end
