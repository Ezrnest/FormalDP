import FormalDP.Analysis.TrigonometricTranslations

/-!
# Real plane waves on the unit cube

Choose all frequencies strictly positive. Integrating out one coordinate
then proves orthogonality for arbitrary phases. A translation in an
arbitrary direction changes just one phase per wave.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {d p : ℕ}

def planeAngle (k : Fin d → ℕ) (h : Point d) : ℝ :=
  ∑ i, omega (k i) * h i

theorem planeAngle_add (k : Fin d → ℕ) (x h : Point d) :
    planeAngle k (x + h) = planeAngle k x + planeAngle k h := by
  simp [planeAngle, mul_add, Finset.sum_add_distrib]

def planeWave (k : Fin d → ℕ) (φ : ℝ) (x : Box d) : ℝ :=
  √2 * Real.cos (planeAngle k (point x) + φ)

theorem planeWave_continuous (k : Fin d → ℕ) (φ : ℝ) : Continuous (planeWave k φ) := by
  unfold planeWave planeAngle point embed
  fun_prop

private theorem planeWave_split (i : Fin (d + 1)) (k : Fin (d + 1) → ℕ)
    (φ : ℝ) (x : unitInterval) (y : Box d) :
    planeWave k φ (i.insertNth (α := fun _ => unitInterval) x y) =
      phaseMode (fun _ => planeAngle (k ∘ i.succAbove) (point y) + φ) (k i) x := by
  unfold planeWave planeAngle
  rw [Fin.sum_univ_succAbove _ i]
  simp only [point, WithLp.ofLp_toLp, embed, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Function.comp_apply, phaseMode, phaseWave, omega,
    add_assoc, Int.cast_add, Int.cast_one, Int.cast_natCast]

theorem planeWave_correlation (hd : 0 < d) (k l : Fin d → ℕ) (φ ψ : ℝ) :
    (∫ x, planeWave k φ x * planeWave l ψ x ∂uniform d) =
      if k = l then Real.cos (φ - ψ) else 0 := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨i,hi⟩ : ∃ i, k i = l i → k = l := by
      by_cases h : k = l
      · exact ⟨0,fun _ => h⟩
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact ⟨i,fun he => (hi he).elim⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => unitInterval) i
    have he : MeasurePreserving e (uniform (d + 1)) (interval.prod (uniform d)) :=
      measurePreserving_piFinSuccAbove (fun _ => interval) i
    have hi' := ((planeWave_continuous k φ).mul (planeWave_continuous l ψ)).integrable_of_hasCompactSupport
      (μ := uniform (d + 1)) (HasCompactSupport.of_compactSpace _)
    rw [← (he.symm e).integral_comp']
    erw [integral_prod_symm _
      (((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr hi')]
    change (∫ y, ∫ x, planeWave k φ (i.insertNth (α := fun _ => unitInterval) x y) *
      planeWave l ψ (i.insertNth (α := fun _ => unitInterval) x y) ∂interval ∂uniform d) = _
    simp_rw [planeWave_split, phaseMode_correlation]
    by_cases h : k = l
    · simp [h]
    · simp [h,mt hi h]

theorem planeWave_orthogonal (hd : 0 < d) (k l : Fin d → ℕ) (φ : ℝ) :
    (∫ x, planeWave k φ x * planeWave l φ x ∂uniform d) = if k = l then 1 else 0 := by
  simp [planeWave_correlation hd]

def planeSeries (j : Fin p ↪ (Fin d → ℕ)) (φ a : Fin p → ℝ) (x : Box d) : ℝ :=
  ∑ r, a r * planeWave (j r) (φ r) x

theorem planeSeries_continuous (j : Fin p ↪ (Fin d → ℕ)) (φ a : Fin p → ℝ) :
    Continuous (planeSeries j φ a) :=
  continuous_finsetSum _ fun r _ => continuous_const.mul (planeWave_continuous (j r) (φ r))

theorem planeSeries_component (hd : 0 < d) (j : Fin p ↪ (Fin d → ℕ)) (φ a : Fin p → ℝ)
    (r : Fin p) : (∫ x, planeSeries j φ a x * planeWave (j r) (φ r) x ∂uniform d) = a r := by
  simp only [planeSeries, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp [integral_const_mul, planeWave_correlation hd, j.injective.eq_iff]
  · exact fun t _ => (continuous_const.mul
      ((planeWave_continuous _ _).mul (planeWave_continuous _ _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem planeSeries_norm_sq (hd : 0 < d) (j : Fin p ↪ (Fin d → ℕ)) (φ a : Fin p → ℝ) :
    (∫ x, (planeSeries j φ a x)^2 ∂uniform d) = ∑ r, (a r)^2 := by
  have he (x : Box d) : planeSeries j φ a x ^ 2 =
      ∑ r, a r * (planeSeries j φ a x * planeWave (j r) (φ r) x) := by
    rw [sq]
    unfold planeSeries
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, planeSeries_component hd, sq]
  · exact fun r _ => (continuous_const.mul
      ((planeSeries_continuous _ _ _).mul (planeWave_continuous _ _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem planeAngle_le {N : ℝ} (hN : 0 ≤ N) (k : Fin d → ℕ)
    (hk : ∀ i, (k i : ℝ) + 1 ≤ 2 * N) (h : Point d) :
    |planeAngle k h| ≤ (√(d : ℝ) * (4 * Real.pi)) * N * ‖h‖ := by
  have hω : (∑ i, omega (k i)^2) ≤ d * (4 * Real.pi * N)^2 := by
    calc
      _ ≤ ∑ _i : Fin d, (4 * Real.pi * N)^2 := by
        exact Finset.sum_le_sum fun i _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (omega_le (hk i)) 2
      _ = _ := by simp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, planeAngle]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => omega (k i))
    (fun i => h i)).trans ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [mul_assoc (d : ℝ), ← mul_pow]
  exact mul_le_mul_of_nonneg_right hω (by positivity)

end TrigonometricSystem
end FormalDP
end
