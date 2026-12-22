import FormalDP.Papers.PreciseEfficiency.Setup.DPScales
import FormalDP.Privacy.ApproximateDPGroup
import FormalDP.Privacy.Profile
import Mathlib.Algebra.Field.GeomSum
/-!
# Group privacy on shrinking count lattices

The deterministic-count step of `lem:finite-window-count-transfer`.
If the number of replacements times gamma tends to d, the actual finite
group-privacy coefficients tend to the profile coefficients. The zero-share
case permits positive and zero epsilon values to alternate.
-/

noncomputable section
open Filter
open scoped Topology ENNReal NNReal BigOperators
namespace FormalDP

private theorem approxDPGeom_exp_eq_ofReal (ε : ℝ) (r : ℕ) :
    approxDPGeom (approxDPFactor ε) r =
      ENNReal.ofReal (∑ j ∈ Finset.range r, (Real.exp ε) ^ j) := by
  rw [approxDPGeom_eq_sum]
  simp only [approxDPFactor, ← ENNReal.ofReal_pow (Real.exp_nonneg ε)]
  exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg (Real.exp_nonneg ε) j)).symm

theorem dpGroup_exponent_tendsto
    (ε δ : ℕ → ℝ) (r : ℕ → ℕ) {κ d : ℝ}
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hd : Tendsto (fun n => (r n : ℝ) * dpGamma (ε n) (δ n)) atTop (𝓝 d)) :
    Tendsto (fun n => (r n : ℝ) * ε n) atTop (𝓝 (κ * d)) := by
  have he := dpEpsilonRatio_tendsto ε δ hε0 (by simpa only [dpKappa_eq_ratio] using hκ)
  apply (he.mul hd).congr'
  filter_upwards [hγ] with n hn
  field_simp

theorem dpGroup_factor_tendsto
    (ε δ : ℕ → ℝ) (r : ℕ → ℕ) {κ d : ℝ}
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hd : Tendsto (fun n => (r n : ℝ) * dpGamma (ε n) (δ n)) atTop (𝓝 d)) :
    Tendsto (fun n => approxDPFactor (ε n) ^ r n) atTop (𝓝 (profileFactor κ d)) := by
  have he := (Real.continuous_exp.tendsto (κ * d)).comp
    (dpGroup_exponent_tendsto ε δ r hε0 hκ hγ hd)
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
  simpa only [Function.comp_def, Real.exp_nat_mul,
    ENNReal.ofReal_pow (Real.exp_nonneg _), approxDPFactor, profileFactor] using h

private theorem dpGroup_real_defect_bounds {ε δ : ℝ} (r : ℕ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (r : ℝ) * δ ≤ δ * ∑ j ∈ Finset.range r, (Real.exp ε) ^ j ∧
      δ * ∑ j ∈ Finset.range r, (Real.exp ε) ^ j ≤
        ((r : ℝ) * δ) * Real.exp ((r : ℝ) * ε) := by
  have hlow : (r : ℝ) ≤ ∑ j ∈ Finset.range r, (Real.exp ε) ^ j := by
    calc
      (r : ℝ) = ∑ _j ∈ Finset.range r, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => one_le_pow₀ (Real.one_le_exp_iff.mpr hε))
  have hupp : (∑ j ∈ Finset.range r, (Real.exp ε) ^ j) ≤
      (r : ℝ) * Real.exp ((r : ℝ) * ε) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range r, Real.exp ((r : ℝ) * ε) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le) hε
      _ = _ := by simp [nsmul_eq_mul]
  constructor
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left hlow hδ
  · simpa [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hupp hδ


theorem dpGroup_defect_tendsto
    (ε δ : ℕ → ℝ) (r : ℕ → ℕ) {κ d : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hd0 : 0 ≤ d)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hd : Tendsto (fun n => (r n : ℝ) * dpGamma (ε n) (δ n)) atTop (𝓝 d)) :
    Tendsto (fun n => approxDPDefect (δ n) *
      approxDPGeom (approxDPFactor (ε n)) (r n)) atTop (𝓝 (profileDefect κ d)) := by
  have hk : Tendsto (fun n => (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n))
      atTop (𝓝 κ) := by simpa only [dpKappa_eq_ratio] using hκ
  have hδr := dpDeltaRatio_tendsto ε δ hk hγ
  have hrδ : Tendsto (fun n => (r n : ℝ) * δ n) atTop (𝓝 ((1 - κ) * d)) := by
    apply (hδr.mul hd).congr'
    filter_upwards [hγ] with n hn
    field_simp
  have hexp := (Real.continuous_exp.tendsto (κ * d)).comp
    (dpGroup_exponent_tendsto ε δ r hε0 hκ hγ hd)
  have hreal : Tendsto
      (fun n => δ n * ∑ j ∈ Finset.range (r n), (Real.exp (ε n)) ^ j)
      atTop (𝓝 (dpProfileDelta κ d)) := by
    by_cases hkzero : κ = 0
    · subst κ
      have hlow : Tendsto (fun n => (r n : ℝ) * δ n) atTop (𝓝 d) := by
        simpa using hrδ
      have hupp : Tendsto (fun n => ((r n : ℝ) * δ n) *
          Real.exp ((r n : ℝ) * ε n)) atTop (𝓝 d) := by
        simpa using hrδ.mul hexp
      rw [dpProfileDelta_zero hd0]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
        (fun n => (dpGroup_real_defect_bounds (r n) (hε n) (hδ n)).1)
        (fun n => (dpGroup_real_defect_bounds (r n) (hε n) (hδ n)).2)
    · have hkpos : 0 < κ := lt_of_le_of_ne hκ0 (Ne.symm hkzero)
      have hlim := (hδr.div hk hkzero).mul (hexp.sub (tendsto_const_nhds (x := (1 : ℝ))))
      have heq : ((1 - κ) / κ) * (Real.exp (κ * d) - 1) = dpProfileDelta κ d := by
        rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hkpos]
        ring
      rw [heq] at hlim
      apply hlim.congr'
      have hkne : ∀ᶠ n in atTop,
          (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n) ≠ 0 :=
        hk.eventually (eventually_ne_nhds hkzero)
      filter_upwards [hγ, hkne] with n hn hkn
      have hene : Real.exp (ε n) - 1 ≠ 0 := (div_ne_zero_iff.mp hkn).1
      dsimp only [Function.comp_def, Pi.div_apply]
      rw [geom_sum_eq (sub_ne_zero.mp hene), Real.exp_nat_mul]
      field_simp
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have heq (n : ℕ) : approxDPDefect (δ n) *
      approxDPGeom (approxDPFactor (ε n)) (r n) =
      ENNReal.ofReal (δ n * ∑ j ∈ Finset.range (r n), (Real.exp (ε n)) ^ j) := by
    rw [approxDPGeom_exp_eq_ofReal, ENNReal.ofReal_mul (hδ n)]
    rfl
  simpa only [Function.comp_def, ← heq, profileDefect] using h

end FormalDP
