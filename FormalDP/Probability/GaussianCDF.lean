import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian CDF smoothness and local inverse bounds

The real Gaussian CDF has its actual density as derivative and is C∞ at
positive variance. Positivity and a compact minimum of this density give
an inverse Lipschitz bound on every compact interval. Translation and positive
standardization identify the original probability CDF, not an unrelated
antiderivative. These facts support bounded coordinate identification for
Gaussian location models.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ContDiff
namespace FormalDP

theorem gaussianPDFReal_contDiff (μ : ℝ) (v : ℝ≥0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (gaussianPDFReal μ v) := by
  unfold gaussianPDFReal
  fun_prop

theorem gaussianReal_cdf_eq_integral (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal μ v) x = ∫ y in Iic x, gaussianPDFReal μ v y := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral μ hv]
  exact ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg μ v y)

theorem gaussianReal_cdf_hasDerivAt (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal μ v)) (gaussianPDFReal μ v x) x := by
  have hc := (gaussianPDFReal_contDiff μ v 1).continuous
  have hi := integrable_gaussianPDFReal μ v
  have he : (cdf (gaussianReal μ v) : ℝ → ℝ) =
      fun t => (∫ y in Iic 0, gaussianPDFReal μ v y) + ∫ y in (0 : ℝ)..t, gaussianPDFReal μ v y := by
    funext t
    rw [gaussianReal_cdf_eq_integral μ hv]
    have hh := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic 0))
      (hi.integrableOn (s := Iic t))
    linarith
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

theorem gaussianReal_cdf_contDiff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ContDiff ℝ ∞ (cdf (gaussianReal μ v) : ℝ → ℝ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (gaussianReal_cdf_hasDerivAt μ hv x).differentiableAt, ?_⟩
  have he : deriv (cdf (gaussianReal μ v)) = gaussianPDFReal μ v := by
    funext x; exact (gaussianReal_cdf_hasDerivAt μ hv x).deriv
  rw [he]
  exact gaussianPDFReal_contDiff μ v ∞

theorem gaussianReal_cdf_inverse_lipschitz_Icc (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ L : ℝ≥0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      dist x y ≤ L * dist (cdf (gaussianReal μ v) x) (cdf (gaussianReal μ v) y) := by
  have hc := (gaussianPDFReal_contDiff μ v 1).continuous
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  let c := gaussianPDFReal μ v z
  have hcpos : 0 < c := gaussianPDFReal_pos μ v z hv
  have hf := gaussianReal_cdf_contDiff μ hv
  have hl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      c * (y-x) ≤ cdf (gaussianReal μ v) y-cdf (gaussianReal μ v) x := by
    apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
      (fun x _ => (gaussianReal_cdf_hasDerivAt μ hv x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(gaussianReal_cdf_hasDerivAt μ hv x).deriv]
    exact hmin (interior_subset hx)
  refine ⟨⟨c⁻¹, inv_nonneg.mpr hcpos.le⟩, ?_⟩
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
  have hh := hl x hx y hy hxy
  have hm := monotone_cdf (gaussianReal μ v) hxy
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
    abs_of_nonpos (sub_nonpos.mpr hm)]
  change -(x-y) ≤ c⁻¹ * -(cdf (gaussianReal μ v) x-cdf (gaussianReal μ v) y)
  calc
    _ = c⁻¹ * (c*(y-x)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : c*(y-x) ≤
      -(cdf (gaussianReal μ v) x-cdf (gaussianReal μ v) y)) (inv_nonneg.mpr hcpos.le)

/-- Translation acts on the actual Gaussian CDF, including zero variance. -/
theorem gaussianReal_cdf_translate (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    cdf (gaussianReal μ v) x = cdf (gaussianReal 0 v) (x-μ) := by
  apply (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (cdf_nonneg _ _)).mp
  rw [ofReal_cdf, ofReal_cdf]
  have he : (gaussianReal 0 v).map (fun y => μ+y) = gaussianReal μ v := by
    simpa using (gaussianReal_map_const_add (μ := 0) (v := v) μ)
  rw [← he, Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext y
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro h <;> linarith

/-- The usual standard-normal expression, with the positive standard deviation explicit. -/
theorem gaussianReal_cdf_standardize (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (gaussianReal μ (σ^2).toNNReal) x = cdf (gaussianReal 0 1) ((x-μ)/σ) := by
  rw [gaussianReal_cdf_translate]
  apply (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (cdf_nonneg _ _)).mp
  rw [ofReal_cdf, ofReal_cdf]
  have he : (gaussianReal 0 1).map (fun y => σ*y) = gaussianReal 0 (σ^2).toNNReal := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp [sq_nonneg]
  rw [← he, Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext y
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hσ]
  simp only [mul_comm]
end FormalDP
