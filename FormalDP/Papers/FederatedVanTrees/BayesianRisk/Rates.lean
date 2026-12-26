import FormalDP.Papers.FederatedVanTrees.BayesianRisk.Minimax

/-!
# Rates for isotropic Fisher envelopes

We keep real-valued precisions, so a client with no data or zero
privacy budget contributes zero. The equivalence with the extended
reciprocal convention is proved before using these quantities.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior
namespace FedRate

/-- A capped quotient with the usual infinite cost at zero precision. -/
def capped (r v s : ℝ) : ℝ := if s = 0 then r else min r (v / s)

theorem capped_ofReal {r v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) :
    ENNReal.ofReal (capped r v s) =
      min (ENNReal.ofReal r) (ENNReal.ofReal v / ENNReal.ofReal s) := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    simp [capped, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hv).ne']
  · rw [capped, ite_eq_right hp.ne', ENNReal.ofReal_min, ENNReal.ofReal_div_of_pos hp]

theorem capped_le (r v s : ℝ) : capped r v s ≤ r := by
  unfold capped
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem capped_mul_le {r v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) : capped r v s * s ≤ v := by
  rcases hs.eq_or_lt with he | hp
  · simpa only [← he, mul_zero] using hv
  · rw [capped, ite_eq_right hp.ne']
    exact (le_div_iff₀ hp).mp (min_le_right _ _)

theorem capped_nonneg {r v s : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    0 ≤ capped r v s := by
  unfold capped
  split
  · exact hr
  · exact le_min hr (div_nonneg hv hs)

/-- Inverse of the larger of the two per-client squared errors. -/
def precision (d n ρ : ℝ) := min (n / d) (ρ * n^2 / d^2)

theorem precision_nonneg {d n ρ : ℝ} (hd : 0 < d) (hn : 0 ≤ n) (hρ : 0 ≤ ρ) :
    0 ≤ precision d n ρ := by unfold precision; positivity

theorem precision_ofReal {d : ℝ} (hd : 0 < d) (n ρ : ℝ) :
    ENNReal.ofReal (precision d n ρ) =
      (max (ENNReal.ofReal d / ENNReal.ofReal n)
        (ENNReal.ofReal (d^2) / ENNReal.ofReal (ρ * n^2)))⁻¹ := by
  have he (x y : ℝ≥0∞) : (max x y)⁻¹ = min x⁻¹ y⁻¹ := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_right (ENNReal.inv_le_inv.mpr h)]
    · rw [max_eq_left h, min_eq_left (ENNReal.inv_le_inv.mpr h)]
  rw [precision, ENNReal.ofReal_min, he,
    ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top) (Or.inr (ENNReal.ofReal_pos.mpr hd).ne'),
    ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top)
      (Or.inr (ENNReal.ofReal_pos.mpr (pow_pos hd 2)).ne'),
    ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_div_of_pos (pow_pos hd 2)]

def factor (C : ℝ) := 2 * Real.exp (2 * C)

theorem factor_pos (C : ℝ) : 0 < factor C := by unfold factor; positivity

theorem one_le_factor {C : ℝ} (hC : 0 ≤ C) : 1 ≤ factor C := by
  unfold factor
  linarith [Real.one_le_exp (show 0 ≤ 2 * C by positivity)]

theorem kappa_le {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : ρ ≤ C) :
    Real.exp (2 * ρ) - 1 ≤ factor C * ρ := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * ρ))) (Real.exp_pos (2 * ρ)).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at h
  unfold factor
  nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (show 2 * ρ ≤ 2 * C by linarith)) hρ]

theorem client_bound {d n ρ C : ℝ} (hd : 0 < d) (hn : 0 ≤ n)
    (hρ : 0 ≤ ρ) (hC : ρ ≤ C) :
    n * min d ((Real.exp (2 * ρ) - 1) * n) ≤ factor C * d^2 * precision d n ρ := by
  have hf := factor_pos C
  rw [precision, mul_min_of_nonneg _ _ (show 0 ≤ factor C * d^2 by positivity)]
  apply le_min
  · calc
      _ ≤ n * d := mul_le_mul_of_nonneg_left (min_le_left _ _) hn
      _ ≤ factor C * (n * d) := le_mul_of_one_le_left (by positivity) (one_le_factor (hρ.trans hC))
      _ = _ := by field_simp
  · calc
      _ ≤ n * ((Real.exp (2 * ρ) - 1) * n) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hn
      _ ≤ n * (factor C * ρ * n) := by gcongr; exact kappa_le hρ hC
      _ = _ := by field_simp

theorem capped_lower {d a v k s : ℝ} (hd : 0 < d) (ha : 0 < a) (hv : 0 < v)
    (hk : 0 ≤ k) (hs : 0 ≤ s) :
    capped (d * a^2) v s / (Real.pi^2 + k) ≤ d / (information a + k * v⁻¹ * d * s) := by
  have hp := information_pos ha
  have h₁ := mul_le_mul_of_nonneg_right (capped_le (d * a^2) v s) hp.le
  have h₂ := mul_le_mul_of_nonneg_right
    (capped_mul_le (r := d * a^2) hv.le hs) (show 0 ≤ k * v⁻¹ * d by positivity)
  have he : d * a^2 * information a = d * Real.pi^2 := by
    unfold information
    field_simp
  have he' : v * (k * v⁻¹ * d) = k * d := by field_simp
  rw [he] at h₁
  rw [he'] at h₂
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination h₁ + h₂

end FedRate

namespace FederatedSample
open FedRate
variable {p d : ℕ} {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {U : Set (E p)}
    (F : FederatedSample U X n)
variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- IV.1–2 and the finite-dimensional reduction for IV.8. The multiplier
depends only on the uniform raw information and privacy bounds. -/
theorem isotropic_rate {a v c C : ℝ} (hp : 0 < p) (ha : 0 < a) (hv : 0 < v)
    (hc : 0 ≤ c) (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) (hs : cube p a ⊆ U)
    (h : ∀ θ ∈ cube p a, ∀ i, ((c * v⁻¹ * (n i : ℝ)) •
      (1 : Matrix (Fin p) (Fin p) ℝ) - F.info θ i).PosSemidef) :
    ENNReal.ofReal (capped (p * a^2) v (∑ i, precision p (n i) (ρ i)) /
      (Real.pi^2 + c * factor C)) ≤ federatedMinimaxRisk n ρ U F.law id := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hf := factor_pos C
  have hs' : 0 ≤ ∑ i, precision p (n i) (ρ i) :=
    Finset.sum_nonneg fun i _ => precision_nonneg hp' (Nat.cast_nonneg _) (hρ i)
  refine (ENNReal.ofReal_le_ofReal (capped_lower hp' ha hv (by positivity) hs')).trans ?_
  apply F.trace_minimax ha hρ hp hs _ (fun i => by positivity) h (by positivity)
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := client_bound hp' (Nat.cast_nonneg (n i)) (hρ i) (hC i)
  convert! mul_le_mul_of_nonneg_left hh (show 0 ≤ c * v⁻¹ by positivity) using 1 <;> ring

end FederatedSample
end FormalDP
end
