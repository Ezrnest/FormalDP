import FormalDP.Papers.FederatedVanTrees.Functional.CommonGridRisk

/-!
# Radius endpoints for the function-valued applications

At zero mean radius the target is identically zero as an L² element.
Under spatial L² control the fluctuation radius may be zero. Both grid
bounds follow from indistinguishability on a finite grid.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Resolution TrigonometricSystem Sobolev SobolevRegression CurveRates
namespace WeakSobolevRates

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ρ : ι → ℝ} {d k : ℕ} {α R B : ℝ}

theorem regression_radius_zero (α σ : ℝ) (Q : ι → Measure (Box d))
    [∀ i, IsProbabilityMeasure (Q i)] (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    minimax n ρ Q σ (weakBall d α 0) = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using regression_upper α 0 σ Q n hρ)

theorem independent_radius_zero (α B : ℝ) (Q : ι → Measure (Box 1))
    [∀ i, IsProbabilityMeasure (Q i)] (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    independentRiskOn (weakBall 1 α 0) B Q k n ρ = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using independent_upper α 0 B Q k n hρ)

theorem common_radius_zero (α B : ℝ) (t : Fin k → Box 1) (n : ι → ℕ)
    (hρ : ∀ i, 0 ≤ ρ i) : commonRiskOn (weakBall 1 α 0) B t n ρ = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using common_upper α 0 B t n hρ)

/-- The general IV.9 display has a strictly positive term at p=1. -/
theorem independent_need_radius (α B : ℝ) (Q : ι → Measure (Box 1))
    [∀ i, IsProbabilityMeasure (Q i)] (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (C : ℝ≥0∞) :
    C * independentRiskOn (weakBall 1 α 0) B Q k n ρ <
      ⨆ p : ℕ, ⨆ _ : 0 < p, ENNReal.ofReal (((p:ℝ)^(2*α) +
        ∑ i, independentPrecision (2*α) p (k i) (n i) (ρ i))⁻¹) := by
  rw [independent_radius_zero α B Q k n hρ,mul_zero]
  refine lt_of_lt_of_le ?_ (le_iSup_of_le (1:ℕ) (le_iSup_of_le Nat.one_pos le_rfl))
  rw [ENNReal.ofReal_pos,Nat.cast_one,Real.one_rpow]
  have h (i : ι) : 0 ≤ independentPrecision (2*α) 1 (k i) (n i) (ρ i) := by
    have := hρ i
    unfold independentPrecision
    positivity
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => h i))

theorem common_need_radius (α B : ℝ) (t : Fin k → Box 1) (hk : 0 < k)
    (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) (C : ℝ≥0∞) :
    C * commonRiskOn (weakBall 1 α 0) B t n ρ < ENNReal.ofReal ((k:ℝ)^(-(2*α))) := by
  rw [common_radius_zero α B t n hρ,mul_zero,ENNReal.ofReal_pos]
  positivity

/-- Spatial L² control on an arbitrary finite grid, including zero L²
variation. No assumption on privacy or grid spacing enters this bound. -/
theorem common_grid_lower (α R : ℝ) (hB : 0 ≤ B) (t : Fin k → Box 1) (n : ι → ℕ)
    (ρ : ι → ℝ) :
    ENNReal.ofReal (R^2) ≤ commonRiskOn (weakBall 1 α R) B t n ρ :=
  common_lower_of_flat t n hB (flat_mem (c := R) le_rfl) (flat_mem (neg_sq R).le)
    (fun _ h _ => h) ρ

theorem common_nonnegative (hα : 0 ≤ α) (hR : 0 < R) (hB : 0 ≤ B)
    (hk : 0 < k) (γ : ℝ) (t : Fin k → Box 1) (n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    ENNReal.ofReal ((k : ℝ)^(-(2*α))) +
      (⨆ p : ℕ, ⨆ _ : 0 < p, ⨆ _ : (p : ℝ) ≤ γ*k,
        ENNReal.ofReal (((p:ℝ)^(2*α) + ∑ i, commonPrecision p (n i) (ρ i))⁻¹)) ≤
      ENNReal.ofReal (2 / R^2) * commonRiskOn (weakBall 1 α R) B t n ρ := by
  refine le_trans ?_ (mul_le_mul_right (common_grid_lower α R hB t n ρ) _)
  rw [← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ (by positivity),show (2:ℝ) = 1+1 by norm_num,
    ENNReal.ofReal_add zero_le_one zero_le_one]
  refine add_le_add (ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hk) (by linarith))) (iSup₂_le fun p hp => iSup_le fun _ => ?_)
  have hm (i : ι) : 0 ≤ commonPrecision p (n i) (ρ i) := by
    have := hρ i
    unfold commonPrecision
    positivity
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (le_add_of_le_of_nonneg
    (Real.one_le_rpow (by exact_mod_cast hp) (by positivity)) (Finset.sum_nonneg fun i _ => hm i)))

theorem common_homogeneous_nonnegative (α : ℝ) (hR : 0 < R) (hB : 0 ≤ B)
    (t : Fin k → Box 1) (N : ℕ) {ε : ℝ} (_hε : 0 ≤ ε) :
    let m : ℝ := Fintype.card ι
    min 1 ((ENNReal.ofReal (m * N))⁻¹ + ENNReal.ofReal ((k : ℝ)^(-(2*α))) +
      (ENNReal.ofReal (ε * m * (N : ℝ)^2)) ^ (-(2*α / (2*α+1)))) ≤
      ENNReal.ofReal (1 / R^2) *
        commonRiskOn (weakBall 1 α R) B t (fun _ : ι => N) (fun _ => ε) := by
  intro m
  refine le_trans ?_ (mul_le_mul_right (common_grid_lower α R hB t _ _) _)
  rw [← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ (by positivity),ENNReal.ofReal_one]
  exact min_le_left _ _

end WeakSobolevRates
end FormalDP
end
