import Mathlib.Probability.Moments.Variance

/-! Weighted reconstruction from independent, unbiased site releases. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {ι : Type*} [Fintype ι]

/-- The output-scale weights used in the pure privacy branch of the
heterogeneous common-mean and prevalence problems. -/
def federatedWeightedReadout (c s m : ι → ℝ) (θ₀ : ℝ) (y : ι → ℝ) : ℝ :=
  θ₀ + (∑ i, c i * s i * (y i - m i)) / ∑ i, c i * s i ^ 2

theorem measurable_federatedWeightedReadout (c s m : ι → ℝ) (θ₀ : ℝ) :
    Measurable (federatedWeightedReadout c s m θ₀) := by
  unfold federatedWeightedReadout
  fun_prop

/-- Inverse-variance weighting with affine, possibly zero slopes. This bound
uses the actual product measure of the observed releases. -/
theorem federatedWeightedReadout_risk (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (c s m : ι → ℝ) (θ₀ θ K : ℝ) (hc : ∀ i, 0 ≤ c i)
    (hμ : ∀ i, MemLp (fun x : ℝ => x) 2 (μ i))
    (hmean : ∀ i, (∫ x, x ∂μ i) = m i + s i * (θ - θ₀))
    (hvar : ∀ i, c i * variance id (μ i) ≤ K)
    (hD : 0 < ∑ i, c i * s i ^ 2) :
    (∫ y, (federatedWeightedReadout c s m θ₀ y - θ) ^ 2 ∂Measure.pi μ) ≤
      K / ∑ i, c i * s i ^ 2 := by
  let D := ∑ i, c i * s i ^ 2
  let a (i : ι) := c i * s i / D
  let f (i : ι) (x : ℝ) := a i * (x - (m i + s i * (θ - θ₀)))
  have hdecomp (y : ι → ℝ) : federatedWeightedReadout c s m θ₀ y - θ = ∑ i, f i (y i) := by
    unfold federatedWeightedReadout f a
    change θ₀ + (∑ i, c i * s i * (y i - m i)) / D - θ = _
    have hs (i : ι) : c i * s i / D * (y i - (m i + s i * (θ - θ₀))) =
        c i * s i * (y i - m i) / D - ((c i * s i ^ 2) * (θ - θ₀)) / D := by ring
    simp_rw [hs]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
    change _ = _ - D * (θ - θ₀) / D
    have hd : D * (θ - θ₀) / D = θ - θ₀ := by
      rw [mul_comm, mul_div_cancel_right₀ _ hD.ne']
    rw [hd]
    ring
  have hf (i : ι) : MemLp (f i) 2 (μ i) :=
    ((hμ i).sub (memLp_const _)).const_mul _
  have hzero (i : ι) : ∫ x, f i x ∂μ i = 0 := by
    unfold f
    rw [integral_const_mul, integral_sub ((hμ i).integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, hmean i, sub_self, mul_zero]
  have hzeroSum : (∫ y : ι → ℝ, (∑ i, f i (y i)) ∂Measure.pi μ) = 0 := by
    rw [integral_finsetSum]
    · have hi (i : ι) : (∫ y : ι → ℝ, f i (y i) ∂Measure.pi μ) = 0 := by
        have h := integral_map (μ := Measure.pi μ) (measurable_pi_apply i).aemeasurable
          (f := f i) (by
            rw [(measurePreserving_eval μ i).map_eq]
            exact (hf i).aestronglyMeasurable)
        rw [(measurePreserving_eval μ i).map_eq, hzero] at h
        exact h.symm
      simp only [hi, Finset.sum_const_zero]
    · intro i _
      exact ((hf i).comp_measurePreserving (measurePreserving_eval μ i)).integrable (by norm_num)
  have hs (i : ι) : variance (f i) (μ i) ≤ c i * s i ^ 2 * K / D ^ 2 := by
    have hshift : variance (fun x : ℝ => x - (m i + s i * (θ - θ₀))) (μ i) =
        variance (id : ℝ → ℝ) (μ i) := by
      simp_rw [sub_eq_add_neg]
      exact variance_add_const measurable_id.aestronglyMeasurable (μ := μ i) _
    unfold f
    rw [variance_const_mul, hshift]
    calc
      _ = (c i * s i ^ 2 / D ^ 2) * (c i * variance id (μ i)) := by dsimp [a]; ring
      _ ≤ (c i * s i ^ 2 / D ^ 2) * K := mul_le_mul_of_nonneg_left (hvar i)
        (div_nonneg (mul_nonneg (hc i) (sq_nonneg _)) (sq_nonneg _))
      _ = _ := by ring
  simp_rw [hdecomp]
  have hm : AEMeasurable (fun y : ι → ℝ => ∑ i, f i (y i)) (Measure.pi μ) := by
    apply Measurable.aemeasurable
    unfold f
    fun_prop
  have hv := variance_sum_pi (μ := μ) hf
  rw [show (∑ i, fun ω : ι → ℝ => f i (ω i)) = (fun y : ι → ℝ => ∑ i, f i (y i)) by
    funext y
    rw [Finset.sum_apply]] at hv
  rw [variance_eq_integral hm, hzeroSum] at hv
  simp only [sub_zero] at hv
  rw [hv]
  calc
    _ ≤ ∑ i, c i * s i ^ 2 * K / D ^ 2 := Finset.sum_le_sum (fun i _ => hs i)
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
      change D * K / D ^ 2 = K / D
      field_simp [hD.ne']

end FormalDP
end
