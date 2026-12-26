import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Real trigonometric blocks on a unit cube

The frequency indexed by a natural number `n` has `n+1` full periods.
All integrals below are with respect to Lebesgue measure on the closed cube.
-/

noncomputable section
open MeasureTheory
namespace FormalDP
namespace TrigonometricSystem

def interval : Measure unitInterval := Measure.comap Subtype.val (volume : Measure ℝ)

instance : IsProbabilityMeasure interval := by
  constructor
  rw [interval, comap_subtypeVal_apply (s := unitInterval) measurableSet_Icc,
    Set.image_univ, Subtype.range_coe]
  simp [unitInterval, Real.volume_Icc]

abbrev Box (d : ℕ) := Fin d → unitInterval

def uniform (d : ℕ) : Measure (Box d) := Measure.pi fun _ => interval

instance (d : ℕ) : IsProbabilityMeasure (uniform d) := by unfold uniform; infer_instance

def wave (n : ℤ) (x : unitInterval) := Real.cos ((n : ℝ) * Real.pi * x.val)

theorem wave_continuous (n : ℤ) : Continuous (wave n) := by unfold wave; fun_prop

theorem integral_wave (n : ℤ) : (∫ x, wave n x ∂interval) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [wave, h]
  have hn : (n : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast h) Real.pi_ne_zero
  rw [show (∫ x, wave n x ∂interval) = ∫ x in Set.Icc (0 : ℝ) 1,
      Real.cos ((n : ℝ) * Real.pi * x) from integral_subtype_comap measurableSet_Icc
        (fun x => Real.cos ((n : ℝ) * Real.pi * x)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos,
    mul_one, mul_zero, Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

def mode (n : ℕ) (x : unitInterval) := √2 * wave (2 * ((n : ℤ) + 1)) x

theorem mode_continuous (n : ℕ) : Continuous (mode n) :=
  continuous_const.mul (wave_continuous _)

theorem product (n m : ℕ) (x : unitInterval) :
    mode n x * mode m x =
      wave (2 * ((n : ℤ) + 1) + 2 * ((m : ℤ) + 1)) x +
      wave (2 * ((n : ℤ) + 1) - 2 * ((m : ℤ) + 1)) x := by
  unfold mode wave
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Int.cast_add, Int.cast_sub, add_mul, add_mul, sub_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

theorem orthogonal (n m : ℕ) :
    (∫ x, mode n x * mode m x ∂interval) = if n = m then 1 else 0 := by
  have hi (k : ℤ) : Integrable (wave k) interval :=
    (wave_continuous k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [product n m]
  rw [integral_add (hi _) (hi _), integral_wave, integral_wave]
  split_ifs <;> norm_num <;> omega

variable {d : ℕ}

def tensor (j : Fin d → ℕ) (x : Box d) : ℝ := ∏ i, mode (j i) (x i)

theorem tensor_continuous (j : Fin d → ℕ) : Continuous (tensor j) :=
  continuous_finsetProd _ (fun i _ => (mode_continuous (j i)).comp (continuous_apply i))

theorem tensor_orthogonal (j k : Fin d → ℕ) :
    (∫ x, tensor j x * tensor k x ∂uniform d) = if j = k then 1 else 0 := by
  simp only [tensor, ← Finset.prod_mul_distrib]
  rw [uniform, integral_fintype_prod_eq_prod
    (fun i x => mode (j i) x * mode (k i) x)]
  split_ifs with h
  · simp [orthogonal, h]
  obtain ⟨i,hi⟩ : ∃ i, j i ≠ k i := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [orthogonal, ite_eq_right hi])

/-- Select exactly `p` tensor modes without rounding the dimension to a power. -/
theorem frequencies {p : ℕ} (hd : 0 < d) (hp : 0 < p) :
    ∃ j : Fin p ↪ (Fin d → ℕ), ∀ r i, (j r i : ℝ) + 1 ≤ 2 * p ^ (1 / (d : ℝ)) := by
  let x := (p : ℝ) ^ (1 / (d : ℝ))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hx : 1 ≤ x := Real.one_le_rpow hp' (by positivity)
  have he : x ^ d = (p : ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hd'.ne', Real.rpow_one]
  let N := ⌈x⌉₊
  have hl : p ≤ N ^ d := by
    have h : (p : ℝ) ≤ (N : ℝ) ^ d := he ▸
      pow_le_pow_left₀ (by linarith : 0 ≤ x) (Nat.le_ceil x) d
    exact_mod_cast h
  obtain ⟨e⟩ : Nonempty (Fin p ↪ (Fin d → Fin N)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hl)
  let j : Fin p ↪ (Fin d → ℕ) :=
    ⟨fun r i => (e r i).val, fun _ _ h => e.injective (funext fun i => Fin.ext (congrFun h i))⟩
  refine ⟨j, fun r i => ?_⟩
  have ht : (j r i : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (show j r i + 1 ≤ N from (e r i).isLt)
  have hn : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  change _ ≤ 2 * x
  linarith

theorem frequency_weight {p : ℕ} {α : ℝ} (hp : 0 < p) (hα : 0 ≤ α)
    (j : Fin d → ℕ) (hj : ∀ i, (j i : ℝ) + 1 ≤ 2 * p ^ (1 / (d : ℝ))) :
    (1 + ∑ i, ((j i : ℝ) + 1)^2) ^ α ≤ (1 + 4 * (d : ℝ)) ^ α * p ^ (2 * α / (d : ℝ)) := by
  let x := (p : ℝ) ^ (1 / (d : ℝ))
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hp) (by positivity)
  have hs : ∑ i, ((j i : ℝ) + 1)^2 ≤ d * (2 * x)^2 := by
    simpa [x] using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      pow_le_pow_left₀ (by positivity) (hj i) 2
  have h : 1 + ∑ i, ((j i : ℝ) + 1)^2 ≤ (1 + 4 * (d : ℝ)) * x^2 := by
    nlinarith [show 1 ≤ x^2 from one_le_pow₀ hx]
  refine (Real.rpow_le_rpow (by positivity) h hα).trans_eq ?_
  unfold x
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

end TrigonometricSystem
end FormalDP
