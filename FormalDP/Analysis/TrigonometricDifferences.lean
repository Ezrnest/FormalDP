import FormalDP.Analysis.ShiftedTrigonometric
import Mathlib.Topology.Order.ProjIcc

/-!
# Directional forward differences inside a cube

The shift is a total function. The integration region enforces that all
the evaluation points in a forward difference lie in the cube. On this
region every trigonometric summand acquires one multiplier per difference.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {d p : ℕ} (i : Fin d)

def shift (h : ℝ) (x : Box d) : Box d :=
  Function.update x i (Set.projIcc 0 1 zero_le_one ((x i).val + h))

theorem shift_coordinate {h : ℝ} (hh : 0 ≤ h) {x : Box d} (hx : (x i).val + h ≤ 1) :
    (shift i h x i).val = (x i).val + h := by
  rw [shift, Function.update_self, Set.projIcc_of_mem _ (show (x i).val + h ∈ unitInterval from
    ⟨add_nonneg (x i).property.1 hh, hx⟩)]

theorem continuous_shift : Continuous (fun z : ℝ × Box d => shift i z.1 z.2) := by
  exact (continuous_update i).comp (continuous_snd.prodMk
    ((continuous_projIcc (h := zero_le_one)).comp (((continuous_apply i).comp continuous_snd).subtype_val.add
      continuous_fst)))

def difference (h : ℝ) (f : Box d → ℝ) : ℕ → Box d → ℝ
  | 0 => f
  | m + 1 => fun x => difference h f m (shift i h x) - difference h f m x

theorem difference_measurable {f : Box d → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (fun z : ℝ × Box d => difference i z.1 f m z.2) := by
  induction m with
  | zero => exact hf.comp measurable_snd
  | succ m ih => exact (ih.comp (measurable_fst.prodMk (continuous_shift i).measurable)).sub ih

def domain (m : ℕ) (h : ℝ) : Set (Box d) := {x | (x i).val + m * h ≤ 1}

theorem domain_measurable (m : ℕ) (h : ℝ) : MeasurableSet (domain i m h) :=
  measurableSet_le (by fun_prop) measurable_const

def energy (f : Box d → ℝ) (m : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in domain i m h, ENNReal.ofReal ((difference i h f m x)^2) ∂uniform d

theorem energy_measurable {f : Box d → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (energy i f m) := by
  let S := {z : ℝ × Box d | (z.2 i).val + m * z.1 ≤ 1}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have he : energy i f m = fun h =>
      ∫⁻ x, S.indicator (fun z => ENNReal.ofReal (difference i z.1 f m z.2 ^ 2)) (h, x)
        ∂uniform d := by
    funext h
    rw [energy, ← lintegral_indicator (domain_measurable i m h)]
    rfl
  rw [he]
  exact Measurable.lintegral_prod_right'
    (((difference_measurable i hf m).pow_const 2).ennreal_ofReal.indicator hS)

def multiplier (h : ℝ) (n : ℕ) := 2 * Real.sin (((n : ℝ) + 1) * Real.pi * h)

def nextPhase (h : ℝ) (φ : ℕ → ℝ) (n : ℕ) :=
  φ n + ((n : ℝ) + 1) * Real.pi * h + Real.pi / 2

private theorem cos_difference (a b : ℝ) :
    Real.cos (a + 2 * b) - Real.cos a =
      2 * Real.sin b * Real.cos (a + b + Real.pi / 2) := by
  calc
    _ = Real.cos (a + b + b) - Real.cos (a + b - b) := by rw [two_mul, add_assoc, add_sub_cancel_right]
    _ = _ := by
      rw [Real.cos_add_pi_div_two, Real.cos_add (a + b), Real.cos_sub (a + b)]
      ring

theorem phaseMode_shift {h : ℝ} (φ : ℕ → ℝ) (n : ℕ) {x y : unitInterval}
    (hy : y.val = x.val + h) :
    phaseMode φ n y - phaseMode φ n x =
      multiplier h n * phaseMode (nextPhase h φ) n x := by
  unfold phaseMode phaseWave nextPhase multiplier
  push_cast
  rw [← mul_sub, hy, show ((n : ℝ) + 1) * (2 * Real.pi) * (x.val + h) + φ n =
        ((n : ℝ) + 1) * (2 * Real.pi) * x.val + φ n + 2 * (((n : ℝ) + 1) * Real.pi * h) by ring,
      cos_difference, ← add_assoc, ← add_assoc]
  ring

def advance (h : ℝ) (φ : Fin d → ℕ → ℝ) := Function.update φ i (nextPhase h (φ i))

theorem phaseTensor_shift {h : ℝ} (hh : 0 ≤ h) (φ : Fin d → ℕ → ℝ)
    (j : Fin d → ℕ) {x : Box d} (hx : (x i).val + h ≤ 1) :
    phaseTensor φ j (shift i h x) - phaseTensor φ j x =
      multiplier h (j i) * phaseTensor (advance i h φ) j x := by
  let P (ψ : Fin d → ℕ → ℝ) (y : Box d) :=
    ∏ k ∈ Finset.univ.erase i, phaseMode (ψ k) (j k) (y k)
  have he (ψ : Fin d → ℕ → ℝ) (y : Box d) :
      phaseTensor ψ j y = phaseMode (ψ i) (j i) (y i) * P ψ y :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h₁ : P φ (shift i h x) = P φ x := Finset.prod_congr rfl fun k hk => by
    rw [shift, Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have h₂ : P (advance i h φ) x = P φ x := Finset.prod_congr rfl fun k hk => by
    rw [advance, Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [he, he, he, h₁, h₂, ← sub_mul, phaseMode_shift _ _ (shift_coordinate i hh hx),
    advance, Function.update_self, mul_assoc]

theorem difference_series {h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ) :
    ∃ φ : Fin d → ℕ → ℝ, ∀ x ∈ domain i m h,
      difference i h (series j 0 a) m x =
        series j φ (fun r => a r * multiplier h (j r i) ^ m) x := by
  induction m with
  | zero =>
    exact ⟨0, fun x _ => by simp [difference]⟩
  | succ m ih =>
    obtain ⟨φ,hφ⟩ := ih
    refine ⟨advance i h φ, fun x hx => ?_⟩
    change (x i).val + ((m + 1 : ℕ) : ℝ) * h ≤ 1 at hx
    push_cast at hx
    have hu : (x i).val + h ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg m) hh]
    have h₁ : shift i h x ∈ domain i m h := by
      change (shift i h x i).val + m * h ≤ 1
      rw [shift_coordinate i hh hu]
      linarith
    have h₂ : x ∈ domain i m h := by
      change (x i).val + m * h ≤ 1
      linarith
    simp only [difference, hφ _ h₁, hφ _ h₂, series, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_sub, phaseTensor_shift i hh _ _ hu, pow_succ]
    ring

theorem energy_series_le {h A : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ)
    (hA : ∀ r, |multiplier h (j r i)| ≤ A) :
    energy i (series j 0 a) m h ≤ ENNReal.ofReal (A ^ (2 * m) * ∑ r, (a r)^2) := by
  obtain ⟨φ,hφ⟩ := difference_series i hh m j a
  let b := fun r => a r * multiplier h (j r i) ^ m
  have he : energy i (series j 0 a) m h =
      ∫⁻ x in domain i m h, ENNReal.ofReal (series j φ b x ^ 2) ∂uniform d :=
    setLIntegral_congr_fun (domain_measurable i m h) (fun x hx => by rw [hφ x hx])
  have hi := ((series_continuous j φ b).fun_pow 2).integrable_of_hasCompactSupport
    (μ := uniform d) (HasCompactSupport.of_compactSpace _)
  rw [he]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _),
    series_norm_sq, Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun r _ => ?_)
  rw [show (b r)^2 = |multiplier h (j r i)| ^ (2*m) * (a r)^2 by
    unfold b
    rw [pow_mul, sq_abs, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m, mul_comm]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hA r) _) (sq_nonneg _)

theorem energy_frequency_le {h N : ℝ} (hh : 0 ≤ h) (m : ℕ) (j : Fin p ↪ (Fin d → ℕ))
    (a : Fin p → ℝ) (hj : ∀ r, (j r i : ℝ) + 1 ≤ 2 * N) :
    energy i (series j 0 a) m h ≤
      ENNReal.ofReal ((4 * Real.pi * N * h) ^ (2 * m) * ∑ r, (a r)^2) := by
  apply energy_series_le i hh
  intro r
  rw [multiplier, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * |((j r i : ℝ) + 1) * Real.pi * h| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = 2 * (((j r i : ℝ) + 1) * Real.pi * h) := by rw [abs_of_nonneg (by positivity)]
    _ ≤ 2 * (2 * N * Real.pi * h) := by gcongr; exact hj r
    _ = _ := by ring

theorem energy_uniform_le {h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ) :
    energy i (series j 0 a) m h ≤ ENNReal.ofReal (2 ^ (2 * m) * ∑ r, (a r)^2) := by
  apply energy_series_le i hh
  intro r
  rw [multiplier, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)

end TrigonometricSystem
end FormalDP
end
