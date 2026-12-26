import FormalDP.Analysis.TrigonometricDifferences

/-!
# Integrated directional differences of finite trigonometric blocks

The exponent in the weight is `-1 - t`. Taking `t = 2 * α` and an integer
order `m > α` gives the squared directional seminorm on the unit cube.
The estimate is uniform over all blocks with the same frequency cutoff.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace TrigonometricSystem

variable {a b c t N W : ℝ} {k : ℕ}

private theorem weighted_power_integral {r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hr : -1 < r ∨ r ≠ -1 ∧ 0 ∉ Set.uIcc a b) :
    (∫⁻ h in Set.Ioc a b, ENNReal.ofReal (c * h^r)) =
      ENNReal.ofReal (c * ((b^(r+1) - a^(r+1)) / (r+1))) := by
  have hi : IntegrableOn (fun h => h^r) (Set.Ioc a b) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    rcases hr with h | h
    · exact intervalIntegral.intervalIntegrable_rpow' h
    · exact intervalIntegral.intervalIntegrable_rpow (Or.inr h.2)
  have hn : ∀ᵐ h ∂volume.restrict (Set.Ioc a b), 0 ≤ c * h^r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    exact mul_nonneg hc (Real.rpow_nonneg (ha.trans hh.1.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul c) hn, integral_const_mul,
    ← intervalIntegral.integral_of_le hab, integral_rpow hr]

theorem near_integral (hN : 0 < N) (hW : 0 ≤ W) (htk : t < k) :
    (∫⁻ h in Set.Ioc 0 N⁻¹, ENNReal.ofReal (h^(-1 - t)) *
      ENNReal.ofReal ((4 * Real.pi * N * h)^k * W)) =
      ENNReal.ofReal ((4 * Real.pi)^k / ((k : ℝ) - t) * (N^t * W)) := by
  let c := (4 * Real.pi * N)^k * W
  let r := (-1 - t) + (k : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : -1 < r := by unfold r; linarith
  have he (h : ℝ) (hh : h ∈ Set.Ioc 0 N⁻¹) :
      ENNReal.ofReal (h^(-1 - t)) * ENNReal.ofReal ((4 * Real.pi * N * h)^k * W) =
        ENNReal.ofReal (c * h^r) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hh.1.le _)]
    congr 1
    unfold r
    rw [Real.rpow_add hh.1, Real.rpow_natCast, mul_pow]
    unfold c
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc he, weighted_power_integral (le_refl 0)
      (by positivity) hc (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero,
    show r+1 = (k : ℝ) - t by unfold r; ring, Real.inv_rpow hN.le, Real.rpow_sub hN,
    Real.rpow_natCast]
  unfold c
  rw [mul_pow]
  congr 1
  field_simp

theorem far_integral (hN : 1 ≤ N) (hW : 0 ≤ W) (ht : 0 < t) (k : ℕ) :
    (∫⁻ h in Set.Ioc N⁻¹ 1, ENNReal.ofReal (h^(-1 - t)) *
      ENNReal.ofReal (2^k * W)) ≤ ENNReal.ofReal (2^k / t * (N^t * W)) := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hd : 0 < N⁻¹ := by positivity
  have hu : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
  have hr : 0 ∉ Set.uIcc N⁻¹ 1 := by rw [Set.uIcc_of_le hu]; exact fun h => hd.not_ge h.1
  have he (h : ℝ) (_ : h ∈ Set.Ioc N⁻¹ 1) :
      ENNReal.ofReal (h^(-1 - t)) * ENNReal.ofReal (2^k * W) =
        ENNReal.ofReal (2^k * W * h^(-1 - t)) := by
    rw [mul_comm, ENNReal.ofReal_mul (by positivity : 0 ≤ 2^k * W)]
  rw [setLIntegral_congr_fun measurableSet_Ioc he, weighted_power_integral hd.le hu
    (by positivity) (Or.inr ⟨by linarith, hr⟩),
    show -1 - t + 1 = -t by ring, Real.one_rpow, Real.rpow_neg hd.le, Real.inv_rpow hN'.le, inv_inv]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_neg, ← neg_div, neg_sub]
  calc
    _ ≤ 2^k * W * (N^t / t) := by gcongr; exact sub_le_self _ zero_le_one
    _ = _ := by ring

variable {d p m : ℕ}

def directional (i : Fin d) (f : Box d → ℝ) (m : ℕ) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (h^(-1 - 2*α)) * energy i f m h

def directionalConstant (m : ℕ) (α : ℝ) :=
  (4 * Real.pi)^(2*m) / (((2*m : ℕ) : ℝ) - 2*α) + 2^(2*m) / (2*α)

variable {α : ℝ} (hα : 0 < α) (hm : α < m)

include hα hm in
theorem directionalConstant_pos : 0 < directionalConstant m α := by
  have ht : 0 < ((2*m : ℕ) : ℝ) - 2*α := by push_cast; linarith
  unfold directionalConstant
  positivity

include hα hm in
theorem directional_le (i : Fin d) (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ)
    (hN : 1 ≤ N) (hj : ∀ r, (j r i : ℝ) + 1 ≤ 2 * N) :
    directional i (series j 0 a) m α ≤
      ENNReal.ofReal (directionalConstant m α * (N^(2*α) * ∑ r, (a r)^2)) := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hd : 0 < N⁻¹ := by positivity
  have hu : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
  have hdis : Disjoint (Set.Ioc 0 N⁻¹) (Set.Ioc N⁻¹ 1) :=
    Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have hW : 0 ≤ ∑ r, (a r)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 2*α < ((2*m : ℕ) : ℝ) := by push_cast; linarith
  rw [directional, ← Set.Ioc_union_Ioc_eq_Ioc hd.le hu, lintegral_union measurableSet_Ioc hdis,
    directionalConstant, add_mul, ENNReal.ofReal_add (by
      have := sub_pos.mpr ht
      positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · rw [← near_integral hN' hW ht]
    exact setLIntegral_mono' measurableSet_Ioc fun h hh =>
      mul_le_mul_right (energy_frequency_le i hh.1.le m j a hj) _
  · refine le_trans ?_ (far_integral hN hW (by positivity : 0 < 2 * α) (2 * m))
    exact setLIntegral_mono' measurableSet_Ioc fun h hh =>
      mul_le_mul_right (energy_uniform_le i (hd.trans hh.1).le m j a) _

/-- Squared inhomogeneous norm, allowing an infinite value. -/
def differenceNormSq (f : Box d → ℝ) (m : ℕ) (α : ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂uniform d) + ∑ i, directional i f m α

def differenceConstant (d m : ℕ) (α : ℝ) := 1 + d * directionalConstant m α

include hα hm in
theorem differenceConstant_pos (d : ℕ) : 0 < differenceConstant d m α := by
  have := directionalConstant_pos hα hm
  unfold differenceConstant
  positivity

include hα hm in
theorem differenceNormSq_le (j : Fin p ↪ (Fin d → ℕ)) (a : Fin p → ℝ)
    (hp : 0 < p) (hj : ∀ r i, (j r i : ℝ) + 1 ≤ 2 * p ^ (1 / (d : ℝ))) :
    differenceNormSq (series j 0 a) m α ≤
      ENNReal.ofReal (differenceConstant d m α * (p ^ (2*α / (d : ℝ)) * ∑ r, (a r)^2)) := by
  let N := (p : ℝ) ^ (1 / (d : ℝ))
  have hN : 1 ≤ N := Real.one_le_rpow (by exact_mod_cast hp) (by positivity)
  have he : N ^ (2*α) = (p : ℝ) ^ (2*α / d) := by
    unfold N
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hW : 0 ≤ ∑ r, (a r)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC := directionalConstant_pos hα hm
  have hi := ((series_continuous j 0 a).fun_pow 2).integrable_of_hasCompactSupport
    (μ := uniform d) (HasCompactSupport.of_compactSpace _)
  rw [differenceNormSq, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => sq_nonneg _), series_norm_sq, ← he,
    differenceConstant, add_mul, one_mul, mul_assoc (d : ℝ),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hW
    (Real.one_le_rpow hN (by positivity)))) ?_
  refine (Finset.sum_le_sum fun i _ =>
    directional_le hα hm i j a hN (fun r => hj r i)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]

end TrigonometricSystem
end FormalDP
end
