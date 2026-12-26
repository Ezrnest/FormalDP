import FormalDP.Analysis.ShiftedTrigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Weak mixed derivatives of real trigonometric blocks

A derivative is specified by integration by parts on almost every line
parallel to a coordinate axis. Each differentiation of a tensor series
adds a phase of π/2 and multiplies each coefficient by its angular
frequency in that coordinate. Ordered lists include repeated indices.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {d p : ℕ}

def embed (x : Box d) : Fin d → ℝ := fun i => (x i).val

theorem continuous_embed (d : ℕ) : Continuous (embed (d := d)) :=
  continuous_pi fun i => (continuous_apply i).subtype_val

def omega (n : ℕ) : ℝ := ((n : ℝ) + 1) * (2 * Real.pi)

def carrier (φ : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  √2 * Real.cos (omega n * u + φ n)

def polynomial (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ)
    (a : Fin p → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ r, a r * ∏ i, carrier (φ i) (j r i) (x i)

theorem polynomial_continuous (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ)
    (a : Fin p → ℝ) : Continuous (polynomial j φ a) := by
  unfold polynomial carrier
  fun_prop

theorem polynomial_embed (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ)
    (a : Fin p → ℝ) (x : Box d) :
    polynomial j φ a (embed x) = series j φ a x := by
  unfold polynomial series phaseTensor embed carrier omega phaseMode phaseWave
  push_cast
  rfl

/-- Slice definition with vanishing endpoint tests on the unit interval. -/
def WeakPartial (i : Fin d) (f g : Box d → ℝ) : Prop :=
  ∀ᵐ x ∂uniform d, ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ 0 = 0 → ψ 1 = 0 →
    Integrable (fun t => f (Function.update x i t) * deriv ψ t.val) interval ∧
    Integrable (fun t => g (Function.update x i t) * ψ t.val) interval ∧
    (∫ t, f (Function.update x i t) * deriv ψ t.val ∂interval) =
      -(∫ t, g (Function.update x i t) * ψ t.val ∂interval)

def quarterTurn (i : Fin d) (φ : Fin d → ℕ → ℝ) : Fin d → ℕ → ℝ :=
  Function.update φ i fun n => φ i n + Real.pi / 2

theorem carrier_deriv (φ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (carrier φ n) (omega n * carrier (fun m => φ m + Real.pi/2) n t) t := by
  have h := ((((hasDerivAt_id' t).const_mul (omega n)).add_const (φ n)).cos).const_mul (√2)
  unfold carrier
  rw [← add_assoc, Real.cos_add_pi_div_two]
  convert h using 1 <;> first | rfl | ring

theorem polynomial_deriv (i : Fin d) (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ)
    (a : Fin p → ℝ) (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun u => polynomial j φ a (Function.update x i u))
      (polynomial j (quarterTurn i φ) (fun r => a r * omega (j r i)) (Function.update x i t)) t := by
  unfold polynomial
  refine HasDerivAt.fun_sum fun r _ => ?_
  let P := ∏ k ∈ Finset.univ.erase i, carrier (φ k) (j r k) (x k)
  have he (ψ : Fin d → ℕ → ℝ) (u : ℝ) (hs : ∀ k, k ≠ i → ψ k = φ k) :
      (∏ k, carrier (ψ k) (j r k) (Function.update x i u k)) = carrier (ψ i) (j r i) u * P := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    apply congrArg (carrier (ψ i) (j r i) u * ·)
    exact Finset.prod_congr rfl fun k hk => by
      rw [hs k (Finset.mem_erase.mp hk).1,Function.update_of_ne (Finset.mem_erase.mp hk).1]
  simp only [he φ _ (fun _ _ => rfl), he (quarterTurn i φ) t
    (fun k hk => Function.update_of_ne hk _ _)]
  rw [quarterTurn, Function.update_self]
  convert ((carrier_deriv (φ i) (j r i) t).mul_const P).const_mul (a r) using 1 <;>
    first | rfl | ring

theorem weakPartial_restrict (i : Fin d) (F G : (Fin d → ℝ) → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x t, HasDerivAt (fun u => F (Function.update x i u)) (G (Function.update x i t)) t) :
    WeakPartial i (F ∘ embed) (G ∘ embed) := by
  refine Filter.Eventually.of_forall fun x ψ hψ h₀ h₁ => ?_
  let line := fun u => Function.update (embed x) i u
  have hc : Continuous line := (continuous_update (A := fun _ => ℝ) i).comp
    ((continuous_const (y := embed x)).prodMk continuous_id)
  have he (t : unitInterval) : embed (Function.update x i t) = line t.val :=
    Function.comp_update Subtype.val x i t
  have hd := hψ.continuous_deriv le_rfl
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := F ∘ line) (u' := G ∘ line) (v := ψ) (v' := deriv ψ)
    (a := 0) (b := 1) (hF.comp hc).continuousOn hψ.continuous.continuousOn
    (fun t _ => h (embed x) t) (fun t _ => (hψ.differentiable one_ne_zero t).hasDerivAt)
    ((hG.comp hc).intervalIntegrable _ _) (hd.intervalIntegrable _ _)
  simp only [Function.comp_apply, he]
  refine ⟨(((hF.comp hc).mul hd).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),
    (((hG.comp hc).mul hψ.continuous).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ?_⟩
  rw [interval, integral_subtype_comap measurableSet_Icc (fun t => F (line t) * deriv ψ t),
    integral_subtype_comap measurableSet_Icc (fun t => G (line t) * ψ t),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [Function.comp_apply, h₀,h₁,mul_zero,sub_zero,zero_sub] using hi

theorem series_weakPartial (i : Fin d) (j : Fin p ↪ (Fin d → ℕ)) (φ : Fin d → ℕ → ℝ)
    (a : Fin p → ℝ) :
    WeakPartial i (series j φ a) (series j (quarterTurn i φ) fun r => a r * omega (j r i)) := by
  simpa only [Function.comp_def, polynomial_embed] using
    weakPartial_restrict i _ _ (polynomial_continuous j φ a) (polynomial_continuous j _ _)
      (polynomial_deriv i j φ a)

def derivativePhase : List (Fin d) → Fin d → ℕ → ℝ
  | [] => 0
  | i :: w => quarterTurn i (derivativePhase w)

def derivativeCoeff (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ) :
    List (Fin d) → Fin p → ℝ
  | [] => a
  | i :: w => fun r => derivativeCoeff j a w r * omega (j r i)

def jet (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ) (w : List (Fin d)) : Box d → ℝ :=
  series j (derivativePhase w) (derivativeCoeff j a w)

theorem jet_nil (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ) : jet j a [] = series j 0 a := rfl

theorem jet_cons (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ) (i : Fin d) (w : List (Fin d)) :
    WeakPartial i (jet j a w) (jet j a (i :: w)) :=
  series_weakPartial _ _ _ _

theorem jet_continuous (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ) (w : List (Fin d)) :
    Continuous (jet j a w) := series_continuous _ _ _

theorem omega_le {n : ℕ} {N : ℝ} (hn : (n : ℝ) + 1 ≤ 2 * N) :
    |omega n| ≤ 4 * Real.pi * N := by
  rw [omega, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)

theorem derivativeCoeff_bound {N : ℝ} (hN : 0 ≤ N) (j : Fin p ↪ (Fin d → ℕ))
    (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N) (a : Fin p → ℝ) (w : List (Fin d)) (r : Fin p) :
    |derivativeCoeff j a w r| ≤ |a r| * (4 * Real.pi * N) ^ w.length := by
  induction w with
  | nil => simp [derivativeCoeff]
  | cons i w ih =>
    rw [derivativeCoeff,abs_mul,List.length_cons,pow_succ,← mul_assoc]
    exact mul_le_mul ih (omega_le (hj r i)) (abs_nonneg _) (by positivity)

theorem derivativeCoeff_norm_sq {N : ℝ} (hN : 0 ≤ N) (j : Fin p ↪ (Fin d → ℕ))
    (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N) (a : Fin p → ℝ) (w : List (Fin d)) :
    (∑ r, (derivativeCoeff j a w r)^2) ≤
      ((4 * Real.pi * N)^2)^w.length * ∑ r, (a r)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (derivativeCoeff_bound hN j hj a w r) 2
  rwa [sq_abs,mul_pow,sq_abs,← pow_mul,Nat.mul_comm w.length,pow_mul,mul_comm] at h

theorem jet_norm_sq {N : ℝ} (hN : 0 ≤ N) (j : Fin p ↪ (Fin d → ℕ))
    (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * N) (a : Fin p → ℝ) (w : List (Fin d)) :
    (∫ x, jet j a w x ^ 2 ∂uniform d) ≤ ((4 * Real.pi * N)^2)^w.length * ∑ r, (a r)^2 := by
  rw [jet, series_norm_sq]
  exact derivativeCoeff_norm_sq hN j hj a w

end TrigonometricSystem
end FormalDP
end
