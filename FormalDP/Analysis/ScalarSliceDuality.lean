import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Support functions and norm-preserving extensions for finite-dimensional
linear slices of real normed spaces. -/

noncomputable section
open Set
namespace FormalDP

private theorem scalar_unitBall_maximizer
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (f : H →L[ℝ] ℝ) :
    ∃ x : H, ‖x‖ ≤ 1 ∧ f x = ‖f‖ := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : H) 1).exists_isMaxOn
    ⟨0, by simp⟩ f.continuous.continuousOn
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  have hnonneg : 0 ≤ f x := by simpa using hmax (by simp : (0 : H) ∈ Metric.closedBall 0 1)
  have hnorm : ‖f‖ ≤ f x := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hnonneg
    intro y hy
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hn : f (-y) ≤ f x := hmax (by simp [hy] : -y ∈ Metric.closedBall 0 1)
      simpa using (neg_le_neg hn)
    · exact hmax (by simp [hy] : y ∈ Metric.closedBall 0 1)
  refine ⟨x, hx', le_antisymm ?_ hnorm⟩
  exact (le_abs_self (f x)).trans ((f.le_opNorm x).trans
    (mul_le_of_le_one_right (norm_nonneg f) hx'))

/-- Support function of the unit ball induced by an injective linear slice. -/
def scalarSliceDualNorm
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : H →L[ℝ] V) (a : H →L[ℝ] ℝ) : ℝ :=
  sSup {r : ℝ | ∃ h : H, ‖A h‖ ≤ 1 ∧ a h = r}

/-- Finite-dimensional slice duality: the support value is attained, and
extends to the ambient space with exactly the same operator norm. -/
theorem scalarSliceDualNorm_duality
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : H →L[ℝ] V) (a : H →L[ℝ] ℝ) (hA : Function.Injective A) :
    0 ≤ scalarSliceDualNorm A a ∧
    (∃ h : H, ‖A h‖ ≤ 1 ∧ a h = scalarSliceDualNorm A a) ∧
    ∃ L : V →L[ℝ] ℝ, (∀ h, L (A h) = a h) ∧ ‖L‖ = scalarSliceDualNorm A a := by
  let e : H ≃L[ℝ] A.range :=
    (LinearEquiv.ofInjective A.toLinearMap hA).toContinuousLinearEquiv
  let T : A.range →L[ℝ] ℝ := a.comp e.symm.toContinuousLinearMap
  have he (h : H) : (e h : V) = A h := rfl
  have hT (h : H) : T (e h) = a h := by simp [T]
  obtain ⟨x, hx, hTx⟩ := scalar_unitBall_maximizer T
  have hnorm (h : H) (hh : ‖A h‖ ≤ 1) : a h ≤ ‖T‖ := by
    rw [← hT h]
    exact (le_abs_self _).trans ((T.le_opNorm (e h)).trans
      (mul_le_of_le_one_right (norm_nonneg T) (by simpa [he] using hh)))
  have hball : ‖A (e.symm x)‖ ≤ 1 := by simpa [← he] using hx
  have hvalue : a (e.symm x) = ‖T‖ := hTx
  have hne : ({r : ℝ | ∃ h : H, ‖A h‖ ≤ 1 ∧ a h = r} : Set ℝ).Nonempty :=
    ⟨0, 0, by simp, by simp⟩
  have hbdd : BddAbove {r : ℝ | ∃ h : H, ‖A h‖ ≤ 1 ∧ a h = r} := by
    refine ⟨‖T‖, ?_⟩
    rintro r ⟨h, hh, rfl⟩
    exact hnorm h hh
  have hd : scalarSliceDualNorm A a = ‖T‖ := by
    apply le_antisymm
    · exact csSup_le hne (by rintro r ⟨h, hh, rfl⟩; exact hnorm h hh)
    · exact le_csSup hbdd ⟨e.symm x, hball, hvalue⟩
  obtain ⟨L, hL, hLn⟩ := exists_extension_norm_eq A.range T
  refine ⟨by rw [hd]; exact norm_nonneg T, ⟨e.symm x, hball, hvalue.trans hd.symm⟩,
    L, ?_, hLn.trans hd.symm⟩
  intro h
  exact (hL (e h)).trans (hT h)

/-- An identifiable slice has zero dual sensitivity exactly for the zero target. -/
theorem scalarSliceDualNorm_eq_zero_iff
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : H →L[ℝ] V) (a : H →L[ℝ] ℝ) (hA : Function.Injective A) :
    scalarSliceDualNorm A a = 0 ↔ a = 0 := by
  obtain ⟨_, ⟨h, _, hah⟩, L, hL, hLn⟩ := scalarSliceDualNorm_duality A a hA
  constructor
  · intro hd
    have hL0 : L = 0 := norm_eq_zero.mp (hLn.trans hd)
    ext k
    rw [← hL k, hL0]
    rfl
  · intro ha
    simpa [ha] using hah.symm

/-- Every nonzero target on an identifiable finite-dimensional slice has
strictly positive dual sensitivity. -/
theorem scalarSliceDualNorm_pos
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : H →L[ℝ] V) (a : H →L[ℝ] ℝ) (hA : Function.Injective A) (ha : a ≠ 0) :
    0 < scalarSliceDualNorm A a := by
  exact lt_of_le_of_ne (scalarSliceDualNorm_duality A a hA).1
    (Ne.symm (fun hd => ha ((scalarSliceDualNorm_eq_zero_iff A a hA).mp hd)))

end FormalDP
