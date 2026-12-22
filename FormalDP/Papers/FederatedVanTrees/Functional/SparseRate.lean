import FormalDP.Papers.FederatedVanTrees.Functional.SparseLower

/-!
# Optimizing the sparse curve lower bound

This bound assumes only spatial L² control of fluctuations. The privacy
budgets are for entire curve records. The one-site specialization is
already sufficient to test the matching-rate claim in the introduction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open TrigonometricSystem Sobolev
namespace CurveRates
variable {α L B R : ℝ} {ι : Type*} [Fintype ι]

def sparseConstant (α L B : ℝ) := min L (B^2) / 33^(2*α) / 64

theorem sparseConstant_pos (α : ℝ) (hL : 0 < L) (hB : 0 < B) :
    0 < sparseConstant α L B := by unfold sparseConstant; positivity

theorem sparse_resolution (hα : 1/2 < α) (hL : 0 < L) (hB : 0 < B) (d : ℝ) :
    ∃ p : ℕ, 24 ≤ p ∧ 32*d ≤ (p:ℝ)^(2*α) * Real.sqrt p ∧
      sparseConstant α L B * (max 1 d)^(-(2*α / (2*α + 1/2))) ≤
        min L (B^2) / (p:ℝ)^(2*α) / 64 := by
  let u := max 1 d
  let r := 2*α + 1/2
  let y := u ^ r⁻¹
  let p := ⌈32*y⌉₊
  have hr : 1 ≤ r := by unfold r; linarith
  have hr' := zero_lt_one.trans_le hr
  have hu : 1 ≤ u := le_max_left _ _
  have hu' := zero_lt_one.trans_le hu
  have hy : 1 ≤ y := Real.one_le_rpow hu (by positivity)
  have hy' := zero_lt_one.trans_le hy
  have hp : 32*y ≤ (p:ℝ) := Nat.le_ceil _
  have hp' : (0:ℝ) < p := by linarith
  have hpu : (p:ℝ) ≤ 33*y := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*y)).le.trans
    (by linarith)
  have he : 32 ≤ (32:ℝ)^r := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 32) hr
  refine ⟨p,by exact_mod_cast (show (24:ℝ) ≤ p by linarith),?_,?_⟩
  · rw [Real.sqrt_eq_rpow,← Real.rpow_add hp']
    have hh := Real.rpow_le_rpow (by positivity) hp hr'.le
    rw [Real.mul_rpow (by norm_num) hy'.le,show y^r = u from Real.rpow_inv_rpow hu'.le hr'.ne'] at hh
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 d) (by norm_num : (0:ℝ) ≤ 32)).trans
      ((mul_le_mul_of_nonneg_right he hu'.le).trans hh)
  · have hs : 0 < 2*α := by linarith
    have hh := Real.rpow_le_rpow hp'.le hpu hs.le
    rw [Real.mul_rpow (by norm_num) hy'.le,
      show y^(2*α) = u^(2*α/r) by rw [div_eq_inv_mul,Real.rpow_mul hu'.le]] at hh
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hh) (by norm_num : (0:ℝ) ≤ 64))
    change sparseConstant α L B * u ^ (-(2*α/r)) ≤ _
    rw [sparseConstant,Real.rpow_neg hu'.le]
    exact le_of_eq (by ring)

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ρ : ι → ℝ} {S : Set (RegressionFunction (uniform 1))}

/-- Arbitrary design distributions and heterogeneous budgets. -/
theorem sparse_rate (hS : HasSpectralBlocks S (2*α) L)
    (hα : 1/2 < α) (hL : 0 < L) (hB : 0 < B)
    (Q : ι → Measure (Box 1)) [∀ i, IsProbabilityMeasure (Q i)]
    (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    ENNReal.ofReal (sparseConstant α L B *
      (max 1 (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ)))) ^ (-(2*α / (2*α + 1/2)))) ≤
        independentRiskOn S B Q k n ρ := by
  obtain ⟨p,hp,hd,he⟩ := sparse_resolution hα hL hB
    (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ)))
  exact (ENNReal.ofReal_le_ofReal he).trans (sparse_interval hS hL hB Q k n hρ hp hd)

/-- One client, one private location per curve, and budget 1/n. -/
def singleRisk (S : Set (RegressionFunction (uniform 1))) (B : ℝ)
    (Q : Measure (Box 1)) (n : ℕ) :=
  independentRiskOn S B (fun _ : Unit => Q) (fun _ => 1) (fun _ => n)
    (fun _ => (n:ℝ)⁻¹)

theorem sparse_single (hS : HasSpectralBlocks S (2*α) L)
    (hα : 1/2 < α) (hL : 0 < L) (hB : 0 < B)
    (Q : Measure (Box 1)) [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (sparseConstant α L B * (n:ℝ)^(-(2*α / (4*α + 1)))) ≤
      singleRisk S B Q n := by
  have hh := sparse_rate hS hα hL hB (fun _ : Unit => Q) (fun _ => 1) (fun _ => n)
    (ρ := fun _ => (n:ℝ)⁻¹) (fun _ => by positivity)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : Real.sqrt ((n:ℝ)⁻¹) * n = Real.sqrt n := by
    rw [Real.sqrt_inv,mul_comm,← div_eq_mul_inv,div_eq_iff (by positivity),
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn'
  have hu : (Real.sqrt n)^(-(2*α / (2*α + 1/2))) = (n:ℝ)^(-(2*α / (4*α+1))) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    have ha : 0 < α := by linarith
    field_simp
    ring
  simpa only [singleRisk,Fintype.sum_unique,Nat.cast_one,mul_one,he,max_eq_right hs,hu] using hh

end CurveRates

namespace WeakSobolevRates
open CurveRates
variable {α R B : ℝ}

theorem independent_sparse_rate {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {ρ : ι → ℝ}
    (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)
    (Q : ι → Measure (Box 1)) [∀ i, IsProbabilityMeasure (Q i)]
    (k n : ι → ℕ) (hρ : ∀ i, 0 ≤ ρ i) :
    ENNReal.ofReal (sparseConstant α (R^2 / weakConstant 1 α) B *
      (max 1 (∑ i, Real.sqrt (ρ i) * (n i * (k i:ℝ)))) ^ (-(2*α / (2*α + 1/2)))) ≤
        independentRiskOn (weakBall 1 α R) B Q k n ρ := by
  have ha : 0 ≤ α := by linarith
  have hs := weak_interval ha R
  rw [one_div,inv_div] at hs
  exact sparse_rate hs hα (div_pos (pow_pos hR _) (weakConstant_pos 1 ha)) hB Q k n hρ

theorem independent_single (hα : 1/2 < α) (hR : 0 < R) (hB : 0 < B)
    (Q : Measure (Box 1)) [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (sparseConstant α (R^2 / weakConstant 1 α) B *
      (n:ℝ)^(-(2*α / (4*α+1)))) ≤ singleRisk (weakBall 1 α R) B Q n := by
  have ha : 0 ≤ α := by linarith
  have hs := weak_interval ha R
  rw [one_div,inv_div] at hs
  exact sparse_single hs hα (div_pos (pow_pos hR _) (weakConstant_pos 1 ha)) hB Q hn

end WeakSobolevRates
end FormalDP
end
