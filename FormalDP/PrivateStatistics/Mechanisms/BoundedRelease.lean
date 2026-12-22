import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease

/-!
# Gaussian means calibrated to a general diameter bound

The supplied statistic is not required to have unit diameter. The actual
variance is D²/(2n²ρ), including zero diameter and empty datasets.
-/
noncomputable section
open MeasureTheory
open scoped NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- Empirical average of an arbitrary Euclidean-valued observation map. -/
def empiricalAverage (f : X → E d) (n : ℕ) (S : Dataset X n) : E d :=
  (n : ℝ)⁻¹ • ∑ i, f (S i)

theorem empiricalAverage_measurable (f : X → E d) (hf : Measurable f) (n : ℕ) :
    Measurable (empiricalAverage f n) := by
  unfold empiricalAverage
  fun_prop

omit [MeasurableSpace X] in
/-- Global record replacement sensitivity for any nonnegative diameter bound. -/
theorem empiricalAverage_sensitivity (f : X → E d) {D : ℝ} (hD : DiameterLE f D)
    {n : ℕ} {S T : Dataset X n} (hST : Adjacent S T) :
    ‖empiricalAverage f n S - empiricalAverage f n T‖ ≤ D / n := by
  obtain ⟨i, _, hrest⟩ := hST
  have he : empiricalAverage f n S - empiricalAverage f n T =
      (n : ℝ)⁻¹ • (f (S i) - f (T i)) := by
    rw [empiricalAverage, empiricalAverage, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [hrest j hj, sub_self]
    · simp
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  simpa only [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left (hD (S i) (T i)) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Actual Gaussian mean release with the supplied diameter calibration. -/
def boundedGaussianMean (f : X → E d) (hf : Measurable f) (D : ℝ) (n : ℕ) (ρ : ℝ) :
    Mechanism X (E d) n :=
  gaussianMechanism (empiricalAverage f n) (empiricalAverage_measurable f hf n)
    (Real.toNNReal (D ^ 2 / (2 * (n : ℝ) ^ 2 * ρ)))

theorem boundedGaussianMean_apply (f : X → E d) (hf : Measurable f)
    (D : ℝ) (n : ℕ) (ρ : ℝ) (S : Dataset X n) :
    (boundedGaussianMean f hf D n ρ).kernel S =
      coordinateGaussian (empiricalAverage f n S) (Real.toNNReal (D ^ 2 / (2 * (n : ℝ)^2 * ρ))) :=
  gaussianMechanism_apply _ _ _ S

/-- Exact calibration is private even for D=0 and n=0. -/
theorem boundedGaussianMean_isZCDP (f : X → E d) (hf : Measurable f)
    {D : ℝ} (hD : 0 ≤ D) (hd : DiameterLE f D) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsZCDP (boundedGaussianMean f hf D n ρ) ρ := by
  have hv : D ^ 2 / (2 * (n : ℝ)^2 * ρ) = (D / n)^2 / (2 * ρ) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  unfold boundedGaussianMean
  rw [hv]
  exact isZCDP_gaussian_calibrated _ _ _ _ (div_nonneg hD (Nat.cast_nonneg n)) hρ
    (fun _ _ hST => empiricalAverage_sensitivity f hd hST)

/-- Positive diameter normalization preserves the mean pointwise. -/
theorem empiricalAverage_normalize (f : X → E d) (hf : Measurable f)
    {D : ℝ} (hD : 0 < D) (hd : DiameterLE f D) (n : ℕ) (S : Dataset X n) :
    D • empiricalMean (statisticOfDiameter f hf hD hd) n S = empiricalAverage f n S := by
  simp only [empiricalMean, statisticOfDiameter, ← Finset.smul_sum, smul_smul, empiricalAverage]
  congr 1
  field_simp

/-- The exact calibrated law is the rescaled unit-diameter release, not merely
a mechanism satisfying a compatible privacy bound. -/
theorem boundedGaussianMean_normalized_law (f : X → E d) (hf : Measurable f)
    {D : ℝ} (hD : 0 < D) (hd : DiameterLE f D) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (S : Dataset X n) :
    ((gaussianEmpiricalMean (statisticOfDiameter f hf hD hd) n ρ).kernel S).map
      (fun z => D • z) = (boundedGaussianMean f hf D n ρ).kernel S := by
  rw [gaussianEmpiricalMean_apply, coordinateGaussian_map_smul,
    empiricalAverage_normalize, boundedGaussianMean_apply]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  rw [mul_pow, Real.sq_sqrt hρ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- At zero diameter the actual release adds no noise. -/
theorem boundedGaussianMean_zero (f : X → E d) (hf : Measurable f)
    (n : ℕ) (ρ : ℝ) (S : Dataset X n) :
    (boundedGaussianMean f hf 0 n ρ).kernel S = Measure.dirac (empiricalAverage f n S) := by
  rw [boundedGaussianMean_apply]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, Real.toNNReal_zero]
  exact coordinateGaussian_zero_variance _

omit [MeasurableSpace X] in
/-- A zero-diameter statistic is globally constant, including outside model support. -/
theorem eq_of_diameterLE_zero (f : X → E d) (hd : DiameterLE f 0) (x y : X) :
    f x = f y := sub_eq_zero.mp (norm_le_zero_iff.mp (hd x y))

/-- Calibrate to the exact finite global diameter, rather than a larger bound. -/
theorem boundedGaussianMean_exact_diameter_isZCDP (f : X → E d) (hf : Measurable f)
    (hd : diameter f ≠ ⊤) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsZCDP (boundedGaussianMean f hf (diameter f).toReal n ρ) ρ := by
  apply boundedGaussianMean_isZCDP f hf ENNReal.toReal_nonneg _ n hρ
  apply (diameter_le_iff f ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hd]

/-- Every measurable readout has exactly the same output kernel after positive
normalization and rescaling. This transfers localization rates without changing
which estimator is being analyzed. -/
theorem boundedGaussianMean_postprocess_normalized (f : X → E d) (hf : Measurable f)
    {D : ℝ} (hD : 0 < D) (hd : DiameterLE f D) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Z : Type*} [MeasurableSpace Z] (F : E d → Z) (hF : Measurable F) :
    ((boundedGaussianMean f hf D n ρ).postprocess F hF).kernel =
      ((gaussianEmpiricalMean (statisticOfDiameter f hf hD hd) n ρ).postprocess
        (fun z => F (D • z)) (hF.comp (by fun_prop))).kernel := by
  ext S A hA
  rw [Mechanism.postprocess_apply, Mechanism.postprocess_apply,
    ← boundedGaussianMean_normalized_law f hf hD hd n hρ,
    Measure.map_map hF (by fun_prop)]
  rfl

end FormalDP
end
