import FormalDP.Analysis.TrigonometricSystem

/-!
# Orthogonality of trigonometric blocks with frequency-dependent phases

Changing the phase of each positive frequency preserves orthogonality.
This allows one to estimate finite differences of tensor polynomials
without an extra factor for the number of terms.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

def phaseWave (n : ℤ) (φ : ℝ) (x : unitInterval) : ℝ :=
  Real.cos ((n : ℝ) * (2 * Real.pi) * x.val + φ)

theorem phaseWave_continuous (n : ℤ) (φ : ℝ) : Continuous (phaseWave n φ) := by
  unfold phaseWave
  fun_prop

theorem integral_phaseWave (n : ℤ) (φ : ℝ) :
    (∫ x, phaseWave n φ x ∂interval) = if n = 0 then Real.cos φ else 0 := by
  split_ifs with h
  · simp [phaseWave, h]
  have hn : (n : ℝ) * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h) (by positivity)
  rw [show (∫ x, phaseWave n φ x ∂interval) = ∫ x in Set.Icc (0 : ℝ) 1,
      Real.cos ((n : ℝ) * (2 * Real.pi) * x + φ) from
        integral_subtype_comap measurableSet_Icc
          (fun x => Real.cos ((n : ℝ) * (2 * Real.pi) * x + φ)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos (x + φ)) hn,
    intervalIntegral.integral_comp_add_right Real.cos φ, integral_cos,
    mul_one, mul_zero, zero_add, add_comm _ φ, Real.sin_add_int_mul_two_pi, sub_self, smul_zero]

def phaseMode (φ : ℕ → ℝ) (n : ℕ) (x : unitInterval) : ℝ :=
  √2 * phaseWave (n + 1) (φ n) x

theorem phaseMode_zero (n : ℕ) (x : unitInterval) :
    phaseMode 0 n x = mode n x := by
  unfold phaseMode phaseWave mode wave
  simp only [Pi.zero_apply, add_zero]
  push_cast
  ring_nf

theorem phaseMode_continuous (φ : ℕ → ℝ) (n : ℕ) : Continuous (phaseMode φ n) :=
  continuous_const.mul (phaseWave_continuous _ _)

theorem phaseMode_product_phases (φ ψ : ℕ → ℝ) (n m : ℕ) (x : unitInterval) :
    phaseMode φ n x * phaseMode ψ m x =
      phaseWave ((n + 1 : ℤ) + (m + 1 : ℤ)) (φ n + ψ m) x +
      phaseWave ((n + 1 : ℤ) - (m + 1 : ℤ)) (φ n - ψ m) x := by
  unfold phaseMode phaseWave
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rw [show ((n + 1 : ℝ) + (m + 1 : ℝ)) * (2 * Real.pi) * x.val + (φ n + ψ m) =
          ((n + 1 : ℝ) * (2 * Real.pi) * x.val + φ n) +
          ((m + 1 : ℝ) * (2 * Real.pi) * x.val + ψ m) by ring,
      show ((n + 1 : ℝ) - (m + 1 : ℝ)) * (2 * Real.pi) * x.val + (φ n - ψ m) =
          ((n + 1 : ℝ) * (2 * Real.pi) * x.val + φ n) -
          ((m + 1 : ℝ) * (2 * Real.pi) * x.val + ψ m) by ring,
      Real.cos_sub]
  rw [Real.cos_add ((n + 1 : ℝ) * (2 * Real.pi) * x.val + φ n)]
  ring

theorem phaseMode_product (φ : ℕ → ℝ) (n m : ℕ) (x : unitInterval) :
    phaseMode φ n x * phaseMode φ m x =
      phaseWave ((n + 1 : ℤ) + (m + 1 : ℤ)) (φ n + φ m) x +
      phaseWave ((n + 1 : ℤ) - (m + 1 : ℤ)) (φ n - φ m) x := by
  exact phaseMode_product_phases φ φ n m x

theorem phaseMode_correlation (φ ψ : ℕ → ℝ) (n m : ℕ) :
    (∫ x, phaseMode φ n x * phaseMode ψ m x ∂interval) = if n = m then Real.cos (φ n - ψ m) else 0 := by
  have hi (k : ℤ) (t : ℝ) : Integrable (phaseWave k t) interval :=
    (phaseWave_continuous k t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [phaseMode_product_phases]
  rw [integral_add (hi _ _) (hi _ _), integral_phaseWave, integral_phaseWave,
    ite_eq_right (by omega), zero_add]
  by_cases hn : n = m
  · simp [hn]
  · rw [ite_eq_right (by omega), ite_eq_right hn]

theorem phaseMode_orthogonal (φ : ℕ → ℝ) (n m : ℕ) :
    (∫ x, phaseMode φ n x * phaseMode φ m x ∂interval) = if n = m then 1 else 0 := by
  rw [phaseMode_correlation]
  by_cases h : n = m <;> simp [h]

variable {d p : ℕ}

def phaseTensor (φ : Fin d → ℕ → ℝ) (j : Fin d → ℕ) (x : Box d) : ℝ :=
  ∏ i, phaseMode (φ i) (j i) (x i)

theorem phaseTensor_zero (j : Fin d → ℕ) (x : Box d) : phaseTensor 0 j x = tensor j x := by
  simp only [phaseTensor, tensor, Pi.zero_apply, phaseMode_zero]

theorem phaseTensor_continuous (φ : Fin d → ℕ → ℝ) (j : Fin d → ℕ) :
    Continuous (phaseTensor φ j) :=
  continuous_finsetProd _ (fun i _ => (phaseMode_continuous _ _).comp (continuous_apply i))

theorem phaseTensor_correlation (φ ψ : Fin d → ℕ → ℝ) (j k : Fin d → ℕ) :
    (∫ x, phaseTensor φ j x * phaseTensor ψ k x ∂uniform d) = if j = k then ∏ i, Real.cos (φ i (j i) - ψ i (k i)) else 0 := by
  simp only [phaseTensor, ← Finset.prod_mul_distrib]
  rw [uniform, integral_fintype_prod_eq_prod
    (fun i x => phaseMode (φ i) (j i) x * phaseMode (ψ i) (k i) x)]
  split_ifs with h
  · simp [phaseMode_correlation, h]
  obtain ⟨i,hi⟩ : ∃ i, j i ≠ k i := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [phaseMode_correlation, ite_eq_right hi])

theorem phaseTensor_orthogonal (φ : Fin d → ℕ → ℝ) (j k : Fin d → ℕ) :
    (∫ x, phaseTensor φ j x * phaseTensor φ k x ∂uniform d) = if j = k then 1 else 0 := by
  rw [phaseTensor_correlation]
  by_cases h : j = k <;> simp [h]

def series (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ) (a : Fin p → ℝ) (x : Box d) : ℝ :=
  ∑ r, a r * phaseTensor φ (j r) x

theorem series_continuous (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ) (a : Fin p → ℝ) :
    Continuous (series j φ a) :=
  continuous_finsetSum _ fun r _ => continuous_const.mul (phaseTensor_continuous φ (j r))

theorem series_phase_component (j : Fin p ↪ (Fin d → ℕ)) (φ ψ : Fin d → ℕ → ℝ) (a : Fin p → ℝ)
    (r : Fin p) : (∫ x, series j φ a x * phaseTensor ψ (j r) x ∂uniform d) =
      a r * ∏ i, Real.cos (φ i (j r i) - ψ i (j r i)) := by
  simp only [series, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp [integral_const_mul, phaseTensor_correlation, j.injective.eq_iff]
  · exact fun t _ => (continuous_const.mul
      ((phaseTensor_continuous _ _).mul (phaseTensor_continuous _ _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem series_component (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ) (a : Fin p → ℝ)
    (r : Fin p) : (∫ x, series j φ a x * phaseTensor φ (j r) x ∂uniform d) = a r := by
  simpa using series_phase_component j φ φ a r

theorem series_correlation (j : Fin p ↪ (Fin d → ℕ)) (φ ψ : Fin d → ℕ → ℝ) (a : Fin p → ℝ) :
    (∫ x, series j φ a x * series j ψ a x ∂uniform d) = ∑ r, (a r)^2 * ∏ i, Real.cos (φ i (j r i) - ψ i (j r i)) := by
  have he (x : Box d) : series j φ a x * series j ψ a x =
      ∑ r, a r * (series j φ a x * phaseTensor ψ (j r) x) := by
    unfold series
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, series_phase_component, sq, mul_assoc]
  · exact fun r _ => (continuous_const.mul
      ((series_continuous _ _ _).mul (phaseTensor_continuous _ _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem series_norm_sq (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ) (a : Fin p → ℝ) :
    (∫ x, (series j φ a x)^2 ∂uniform d) = ∑ r, (a r)^2 := by
  simpa [sq] using series_correlation j φ φ a

theorem series_distance_sq (j : Fin p ↪ (Fin d → ℕ)) (φ ψ : Fin d → ℕ → ℝ)
    (a : Fin p → ℝ) :
    (∫ x, (series j φ a x - series j ψ a x)^2 ∂uniform d) =
      ∑ r, (a r)^2 * (2 * (1 - ∏ i, Real.cos (φ i (j r i) - ψ i (j r i)))) := by
  have hi (χ : Fin d → ℕ → ℝ) := ((series_continuous j χ a).fun_pow 2).integrable_of_hasCompactSupport
    (μ := uniform d) (HasCompactSupport.of_compactSpace _)
  have hc := ((series_continuous j φ a).mul
    (series_continuous j ψ a)).integrable_of_hasCompactSupport
      (μ := uniform d) (HasCompactSupport.of_compactSpace _)
  simp_rw [show ∀ x y : ℝ, (x-y)^2 = x^2 + y^2 - 2*(x*y) by intros; ring]
  erw [integral_sub ((hi φ).add (hi ψ)) (hc.const_mul 2)]
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [integral_add (hi φ) (hi ψ),
    integral_const_mul, series_norm_sq, series_norm_sq, series_correlation, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

end TrigonometricSystem
end FormalDP
end
