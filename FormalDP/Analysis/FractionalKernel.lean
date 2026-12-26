import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A radial estimate for fractional differences

For a normed space of positive dimension d, integrate the weight
‖h‖^(-d-t) against an order-k bound near zero and a constant bound
away from zero. Both pieces scale exactly as N^t for 0 < t < k. The case k = 2
is used for first-order differences.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FormalDP
namespace FractionalKernel
variable {N t C : ℝ} {k : ℕ}

def powerProfile (d k : ℕ) (t C N r : ℝ) :=
  r ^ (-(d : ℝ) - t) * (if r ≤ N⁻¹ then (C * N * r)^k else 2^k)

def powerFactor (k : ℕ) (C t : ℝ) := C^k / ((k : ℝ) - t) + 2^k / t

theorem powerFactor_pos (hC : 0 ≤ C^k) (ht : 0 < t) (ht' : t < k) :
    0 < powerFactor k C t :=
  add_pos_of_nonneg_of_pos (div_nonneg hC (sub_nonneg.mpr ht'.le)) (by positivity)

private theorem powerProfile_nonneg (d : ℕ) (t : ℝ) (hC : 0 ≤ C^k) (hN : 0 ≤ N)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ powerProfile d k t C N r := by
  unfold powerProfile
  simp only [mul_pow]
  split_ifs <;> positivity

theorem powerProfile_integral {d : ℕ} (hd : 0 < d) (ht : 0 < t) (ht' : t < k)
    (hN : 0 < N) (C : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ (d-1) • powerProfile d k t C N r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), r ^ (d-1) • powerProfile d k t C N r) = powerFactor k C t * N^t := by
  let f := fun r : ℝ => r ^ (d-1) • powerProfile d k t C N r
  have hN' : 0 < N⁻¹ := by positivity
  have he (r : ℝ) (hr : 0 < r) :
      f r = r ^ (-1 - t) * (if r ≤ N⁻¹ then (C * N * r)^k else 2^k) := by
    unfold f powerProfile
    rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub hd, Nat.cast_one]
    rw [show (d : ℝ) - 1 + (-d - t) = -1 - t by ring]
  have h₁ : EqOn f (fun r => (C*N)^k * r^((k : ℝ)-1-t)) (Ioc 0 N⁻¹) := by
    intro r hr
    dsimp only
    rw [he r hr.1, ite_eq_left hr.2, show (k : ℝ) - 1 - t = (-1 - t) + k by ring,
      Real.rpow_add hr.1,Real.rpow_natCast,mul_pow]
    ring
  have h₂ : EqOn f (fun r => 2^k * r^(-1-t)) (Ioi N⁻¹) := by
    intro r hr
    rw [he r (hN'.trans hr), ite_eq_right (not_le_of_gt hr), mul_comm]
  have hnear : -1 < (k : ℝ) - 1 - t := by linarith
  have hfar : -1 - t < -1 := by linarith
  have hi : IntegrableOn f (Ioc 0 N⁻¹) :=
    (integrableOn_congr_fun h₁ measurableSet_Ioc).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hN'.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hnear)).const_mul _)
  have hj : IntegrableOn f (Ioi N⁻¹) :=
    (integrableOn_congr_fun h₂ measurableSet_Ioi).mpr ((integrableOn_Ioi_rpow_of_lt hfar hN').const_mul _)
  rw [← Ioc_union_Ioi_eq_Ioi hN'.le]
  refine ⟨hi.union hj, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi hj,
    setIntegral_congr_fun measurableSet_Ioc h₁, setIntegral_congr_fun measurableSet_Ioi h₂,
    integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hN'.le,
    integral_rpow (Or.inl hnear), integral_Ioi_rpow_of_lt hfar hN',
    show (k : ℝ)-1-t+1 = k-t by ring, show -1-t+1 = -t by ring,
    Real.zero_rpow (sub_pos.mpr ht').ne',
    sub_zero, Real.inv_rpow hN.le, Real.inv_rpow hN.le, Real.rpow_neg hN.le, inv_inv,
    Real.rpow_sub hN, Real.rpow_natCast, powerFactor]
  field_simp
  rw [mul_pow]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure]

def powerCost (k : ℕ) (C t : ℝ) : ℝ :=
  (Module.finrank ℝ V : ℝ) * μ.real (Metric.ball 0 1) * powerFactor k C t

theorem powerRadial_integral (ht : 0 < t) (ht' : t < k) (hN : 0 < N) (hC : 0 ≤ C^k) :
    (∫⁻ h : V, ENNReal.ofReal (powerProfile (Module.finrank ℝ V) k t C N ‖h‖) ∂μ) =
      ENNReal.ofReal (powerCost μ k C t * N^t) := by
  obtain ⟨hi,he⟩ := powerProfile_integral (Module.finrank_pos (R := ℝ) (M := V)) ht ht' hN C
  have h := (integrable_fun_norm_addHaar μ).mpr hi
  rw [← ofReal_integral_eq_lintegral_ofReal h
    (Filter.Eventually.of_forall fun x => powerProfile_nonneg _ _ hC hN.le (norm_nonneg x)),
    integral_fun_norm_addHaar, he, powerCost, nsmul_eq_mul, smul_eq_mul]
  congr 1
  ring

theorem powerRadial_bound (ht : 0 < t) (ht' : t < k) (hN : 0 < N) (hC : 0 ≤ C^k)
    {W : ℝ} (hW : 0 ≤ W) :
    (∫⁻ h : V, ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ V : ℝ) - t)) *
      ENNReal.ofReal (min (2^k) ((C * N * ‖h‖)^k) * W) ∂μ) ≤
      ENNReal.ofReal (powerCost μ k C t * (N^t * W)) := by
  have hc : 0 ≤ powerCost μ k C t := by
    have := powerFactor_pos hC ht ht'
    unfold powerCost
    positivity
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ powerCost μ k C t * N^t),
    ← powerRadial_integral μ ht ht' hN hC, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun h => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg h) _),
    ← ENNReal.ofReal_mul (powerProfile_nonneg _ _ hC hN.le (norm_nonneg h)),powerProfile,mul_assoc _ _ W]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ hW) (by positivity))
  split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

def profile (d : ℕ) (t C N r : ℝ) :=
  r ^ (-(d : ℝ) - t) * (if r ≤ N⁻¹ then (C * N * r)^2 else 4)

theorem profile_nonneg (d : ℕ) (t C N : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ profile d t C N r := by
  unfold profile
  split_ifs <;> positivity

def factor (C t : ℝ) := C^2 / (2-t) + 4 / t

theorem factor_pos (C : ℝ) (ht : 0 < t) (ht' : t < 2) : 0 < factor C t := by
  have := sub_pos.mpr ht'
  unfold factor
  positivity

theorem profile_integral {d : ℕ} (hd : 0 < d) (ht : 0 < t) (ht' : t < 2)
    (hN : 0 < N) (C : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ (d-1) • profile d t C N r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), r ^ (d-1) • profile d t C N r) = factor C t * N^t := by
  simpa only [powerProfile, powerFactor, Nat.cast_ofNat, show (2:ℝ)^2 = 4 by norm_num,
    factor,profile] using powerProfile_integral (k := 2) hd ht (by simpa using ht') hN C

def cost (C t : ℝ) : ℝ :=
  (Module.finrank ℝ V : ℝ) * μ.real (Metric.ball 0 1) * factor C t

omit [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V] [μ.IsAddHaarMeasure] in
theorem cost_nonneg (C : ℝ) (ht : 0 < t) (ht' : t < 2) : 0 ≤ cost μ C t := by
  have := factor_pos C ht ht'
  unfold cost
  positivity

theorem radial_integral (ht : 0 < t) (ht' : t < 2) (hN : 0 < N) (C : ℝ) :
    (∫⁻ h : V, ENNReal.ofReal (profile (Module.finrank ℝ V) t C N ‖h‖) ∂μ) =
      ENNReal.ofReal (cost μ C t * N^t) := by
  simpa only [powerProfile, powerFactor, Nat.cast_ofNat, show (2:ℝ)^2 = 4 by norm_num,
    factor,profile,powerCost,cost] using powerRadial_integral μ ht (by simpa using ht') hN (sq_nonneg C)

theorem radial_bound (ht : 0 < t) (ht' : t < 2) (hN : 0 < N) (C : ℝ)
    {W : ℝ} (hW : 0 ≤ W) :
    (∫⁻ h : V, ENNReal.ofReal (‖h‖ ^ (-(Module.finrank ℝ V : ℝ) - t)) *
      ENNReal.ofReal (min 4 ((C * N * ‖h‖)^2) * W) ∂μ) ≤
      ENNReal.ofReal (cost μ C t * (N^t * W)) := by
  simpa only [powerFactor, Nat.cast_ofNat, show (2:ℝ)^2 = 4 by norm_num, factor,powerCost,cost]
    using powerRadial_bound μ ht (by simpa using ht') hN (sq_nonneg C) hW

end FractionalKernel
end FormalDP
end
