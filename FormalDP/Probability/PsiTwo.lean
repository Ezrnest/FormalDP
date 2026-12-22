import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Pointwise exponential-square moments from sub-Gaussian tails. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FormalDP

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {B : ℝ}

/-- The exponential-square convention for a ψ₂ bound at a positive radius.
The nonnegative integral cannot assign zero to a divergent moment. -/
def HasPsiTwoBound (X : Ω → ℝ) (B : ℝ) (μ : Measure Ω) : Prop :=
  0 < B ∧ (∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω)^2 / B^2)) ∂μ) ≤ 2

variable [IsProbabilityMeasure μ]

theorem HasPsiTwoBound.zero (hB : 0 < B) : HasPsiTwoBound (fun _ => 0) B μ := by
  exact ⟨hB, by simp⟩

private lemma exp_square_tail {t : ℝ} (ht : 1 < t) (hB : 0 < B)
    (h : HasSubgaussianMGF X ⟨B^2/8, by positivity⟩ μ) :
    μ {ω | t ≤ Real.exp ((X ω)^2 / B^2)} ≤ ENNReal.ofReal (2*t^(-4:ℝ)) := by
  have ht' : 0 < t := by linarith
  let u := B * Real.sqrt (Real.log t)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu2 : u^2 = B^2 * Real.log t := by
    unfold u
    rw [mul_pow, Real.sq_sqrt (Real.log_pos ht).le]
  have sub : {ω | t ≤ Real.exp ((X ω)^2 / B^2)} ⊆ {ω | u ≤ X ω} ∪ {ω | u ≤ -X ω} := by
    intro ω hω
    have le := (le_div_iff₀ (by positivity : 0 < B^2)).mp
      ((Real.log_le_iff_le_exp ht').mpr hω)
    have hux : u ≤ |X ω| := by
      rw [← sq_le_sq₀ hu (abs_nonneg _), sq_abs, hu2, mul_comm]
      exact le
    rw [abs_eq_max_neg] at hux
    exact le_max_iff.mp hux
  have key : Real.exp (-u^2 / (2 * (B^2/8))) = t^(-4:ℝ) := by
    rw [hu2, Real.rpow_def_of_pos ht']
    congr 1
    field_simp
    ring
  have bound {Y : Ω → ℝ} (hy : HasSubgaussianMGF Y ⟨B^2/8, by positivity⟩ μ) :
      μ {ω | u ≤ Y ω} ≤ ENNReal.ofReal (t^(-4:ℝ)) := by
    have aux := ENNReal.ofReal_le_ofReal ((hy.measure_ge_le hu).trans_eq key)
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at aux
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (bound h) (bound h.neg)

/-- A variance proxy at most B²/8 suffices under the exponential-square convention. -/
theorem HasPsiTwoBound.of_subgaussian {c : ℝ≥0} (hB : 0 < B)
    (h : HasSubgaussianMGF X c μ) (hc : 8*(c:ℝ) ≤ B^2) : HasPsiTwoBound X B μ := by
  have hd : HasSubgaussianMGF X ⟨B^2/8, by positivity⟩ μ := by
    refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (c:ℝ) ≤ B^2/8 by linarith) (sq_nonneg _)) (by norm_num)
  refine ⟨hB, ?_⟩
  have hm := h.aemeasurable
  rw [lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall fun _ =>
    (Real.exp_pos _).le) (by fun_prop), ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [show (2 : ℝ≥0∞) = 1+1 by norm_num]
  apply add_le_add
  · refine (lintegral_mono (g := fun _ => 1) (fun _ => prob_le_one)).trans ?_
    simp
  · refine (lintegral_mono_ae (g := fun t => ENNReal.ofReal (2*t^(-4:ℝ))) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact exp_square_tail ht hB hd
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ)< -1)
      (by norm_num : (0:ℝ)<1)).const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    · norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : 0 < t := lt_trans zero_lt_one ht
      change 0 ≤ 2*t^(-4:ℝ)
      positivity

end FormalDP
end
