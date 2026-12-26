import FormalDP.Probability.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF

/-!
# Scalar reference simulations of Euclidean Gaussian laws
-/
noncomputable section
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Replace the component along u by the supplied scalar, retaining orthogonal noise. -/
def gaussianDirectionalReadout (u : E p) (q : ℝ × E p) : E p :=
  q.1 • u + (q.2 - ⟪u, q.2⟫ • u)

theorem gaussianDirectionalReadout_inner (u t : E p) (q : ℝ × E p) :
    ⟪gaussianDirectionalReadout u q, t⟫ =
      q.1 * ⟪u, t⟫ + ⟪q.2, t - ⟪u, t⟫ • u⟫ := by
  simp only [gaussianDirectionalReadout, inner_add_left, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm q.2 u]
  ring

theorem orthogonalNoise_norm_sq (u t : E p) (hu : ‖u‖ = 1) :
    ‖t - ⟪u,t⟫ • u‖ ^ 2 + ⟪u,t⟫ ^ 2 = ‖t‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_comm t u]
  ring

/-- A standard scalar and independent orthogonal Gaussian noise reconstruct
the full standard Euclidean Gaussian law. -/
theorem gaussianDirectionalReadout_standard (u : E p) (hu : ‖u‖ = 1) :
    ((gaussianReal 0 1).prod (stdGaussian (E p))).map (gaussianDirectionalReadout u) =
      stdGaussian (E p) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (by unfold gaussianDirectionalReadout; fun_prop) (by fun_prop)]
  simp_rw [gaussianDirectionalReadout_inner, ofReal_add, add_mul, exp_add]
  rw [integral_prod_mul (fun z : ℝ => Complex.exp ((z * ⟪u,t⟫ : ℝ) * I))
    (fun w : E p => Complex.exp ((⟪w, t - ⟪u,t⟫ • u⟫ : ℝ) * I))]
  simp_rw [ofReal_mul, mul_comm (_ : ℂ) (⟪u,t⟫ : ℂ)]
  rw [← charFun_apply_real, ← charFun_apply]
  rw [charFun_gaussianReal, charFun_stdGaussian, charFun_stdGaussian]
  simp only [NNReal.coe_one, ofReal_zero, mul_zero, zero_mul, ofReal_one, one_mul, zero_sub]
  rw [← exp_add]
  congr 1
  have hh : (‖t - ⟪u,t⟫ • u‖ : ℂ)^2 + (⟪u,t⟫ : ℂ)^2 = (‖t‖ : ℂ)^2 := by
    exact_mod_cast orthogonalNoise_norm_sq u t hu
  linear_combination -hh / 2

/-- A shifted scalar changes exactly the mean in the chosen unit direction. -/
theorem gaussianDirectionalReadout_shift (u : E p) (hu : ‖u‖ = 1) (m : ℝ) :
    ((gaussianReal m 1).prod (stdGaussian (E p))).map (gaussianDirectionalReadout u) =
      (stdGaussian (E p)).map (fun w => m • u + w) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (by unfold gaussianDirectionalReadout; fun_prop) (by fun_prop)]
  simp_rw [gaussianDirectionalReadout_inner, ofReal_add, add_mul, exp_add]
  rw [integral_prod_mul (fun z : ℝ => Complex.exp ((z * ⟪u,t⟫ : ℝ) * I))
    (fun w : E p => Complex.exp ((⟪w, t - ⟪u,t⟫ • u⟫ : ℝ) * I))]
  simp_rw [ofReal_mul, mul_comm (_ : ℂ) (⟪u,t⟫ : ℂ)]
  rw [← charFun_apply_real, ← charFun_apply]
  rw [charFun_gaussianReal, charFun_stdGaussian, charFun_map_const_add, charFun_stdGaussian]
  simp only [NNReal.coe_one, ofReal_one, one_mul]
  rw [← exp_add, ← exp_add]
  congr 1
  have hh : (‖t - ⟪u,t⟫ • u‖ : ℂ)^2 + (⟪u,t⟫ : ℂ)^2 = (‖t‖ : ℂ)^2 := by
    exact_mod_cast orthogonalNoise_norm_sq u t hu
  simp only [real_inner_smul_left, ofReal_mul]
  linear_combination -hh / 2

/-- The two standard Gaussian representations agree with the standard Borel structure. -/
theorem stdGaussian_eq_coordinateGaussian : stdGaussian (E p) = coordinateGaussian (0 : E p) 1 := by
  have hh := (map_pi_eq_stdGaussian (ι := Fin p)).symm
  exact hh

/-- Standard Gaussian scaling and translation give the actual coordinate law. -/
theorem stdGaussian_map_affine (b : E p) (s : ℝ) :
    (stdGaussian (E p)).map (fun z => b + s • z) =
      coordinateGaussian b ⟨s ^ 2, sq_nonneg s⟩ := by
  rw [stdGaussian_eq_coordinateGaussian]
  change (coordinateGaussian (0 : E p) 1).map
    ((fun x : E p => b+x) ∘ (fun z : E p => s • z)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), coordinateGaussian_map_smul]
  rw [smul_zero, mul_one, show (fun x : E p => b + x) = (fun x => x + b) from funext (add_comm b),
    coordinateGaussian_map_add, zero_add]
  rfl

/-- Scaled directional reconstruction has the full isotropic covariance. -/
theorem gaussianDirectionalReadout_affine (u b : E p) (hu : ‖u‖ = 1) (m s : ℝ) :
    ((gaussianReal m 1).prod (stdGaussian (E p))).map
      (fun q => b + s • gaussianDirectionalReadout u q) =
      coordinateGaussian (b + (s * m) • u) ⟨s ^ 2, sq_nonneg s⟩ := by
  change (((gaussianReal m 1).prod (stdGaussian (E p))).map
    ((fun z : E p => b + s • z) ∘ gaussianDirectionalReadout u)) = _
  rw [← Measure.map_map (by fun_prop) (by unfold gaussianDirectionalReadout; fun_prop),
    gaussianDirectionalReadout_shift u hu m, Measure.map_map (by fun_prop) (by fun_prop)]
  convert stdGaussian_map_affine (b + (s * m) • u) s using 1
  congr 1
  funext z
  simp [smul_add, smul_smul, add_assoc]

/-- Reading both coordinates identifies the two-dimensional Gaussian with the
actual product of its scalar coordinate laws. -/
theorem coordinateGaussian_map_pair (m : E 2) (v : ℝ≥0) :
    (coordinateGaussian m v).map (fun z => (z 0, z 1)) =
      (gaussianReal (m 0) v).prod (gaussianReal (m 1) v) := by
  unfold coordinateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_piFinTwo (fun i => gaussianReal (m i) v)).map_eq

/-- Atomless real probability laws have a continuous distribution function. -/
theorem continuous_cdf_of_noAtoms (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P] :
    Continuous (cdf P) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (monotone_cdf P).continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf P).rightLim_eq]
  have hh := (cdf P).measure_singleton x
  rw [measure_cdf, measure_singleton] at hh
  have hle := ENNReal.ofReal_eq_zero.mp hh.symm
  exact le_antisymm ((monotone_cdf P).leftLim_le le_rfl) (sub_nonpos.mp hle)

/-- Every interior significance level is realized by a standard Gaussian tail. -/
theorem exists_standardGaussian_tail (a : ℝ≥0∞) (ha : 0 < a) (ha1 : a < 1) :
    ∃ c : ℝ, gaussianReal 0 1 (Set.Ioi c) = a := by
  letI := nullSingletonClass_gaussianReal (μ := 0) (by norm_num : (1 : ℝ≥0) ≠ 0)
  have haf : a ≠ ⊤ := ne_top_of_lt ha1
  have har : 0 < a.toReal := ENNReal.toReal_pos ha.ne' haf
  have har1 : a.toReal < 1 := by exact_mod_cast (ENNReal.toReal_lt_toReal haf ENNReal.one_ne_top).mpr ha1
  obtain ⟨c, _, hc⟩ := isPreconnected_univ.intermediate_value_Ioo
    (by simp : Filter.atBot ≤ Filter.principal (Set.univ : Set ℝ))
    (by simp : Filter.atTop ≤ Filter.principal (Set.univ : Set ℝ))
    (continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousOn
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _)
    (show 1 - a.toReal ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> linarith)
  refine ⟨c, ?_⟩
  have he : gaussianReal 0 1 (Set.Iic c) = 1 - a := by
    rw [← ofReal_cdf, hc, ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal haf]
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, he]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top ha1.le

end FormalDP
end
