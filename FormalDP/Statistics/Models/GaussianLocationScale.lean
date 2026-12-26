import FormalDP.Statistics.DQM.ObservedScore
import FormalDP.Probability.Gaussian
import FormalDP.Analysis.Lp
import FormalDP.Statistics.DQM.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian location--scale scores and quantile directions

The observation is scalar Gaussian with both its location and positive scale
unknown.  This file records the actual two-coordinate score at a fixed
location--scale point and the rank-one direction used by the Gaussian
quantile calculation.  The local minimax risk theorem is an application-level
statement and is kept separate from this model interface.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators RealInnerProductSpace NNReal ENNReal Topology ContDiff
namespace FormalDP

variable {μ σ : ℝ}

/-! The scalar Gaussian law is kept as the primary observation model. -/

def gaussianLocationScaleLaw (μ σ : ℝ) : Measure ℝ :=
  gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))

instance gaussianLocationScaleLaw_isProbability (μ σ : ℝ) :
    IsProbabilityMeasure (gaussianLocationScaleLaw μ σ) := by
  unfold gaussianLocationScaleLaw
  infer_instance

def gaussianLocationScaleParameterDomain : Set (E 2) :=
  {θ | 0 < θ 1}

theorem gaussianLocationScaleParameterDomain_isOpen :
    IsOpen gaussianLocationScaleParameterDomain := by
  unfold gaussianLocationScaleParameterDomain
  exact isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

def gaussianLocationScaleReference : Measure ℝ := volume

def gaussianLocationScalePDF (θ : E 2) (x : ℝ) : ℝ :=
  gaussianPDFReal (θ 0) (NNReal.mk ((θ 1) ^ 2) (sq_nonneg _)) x

theorem gaussianLocationScalePDF_nonneg (θ : E 2) (x : ℝ) :
    0 ≤ gaussianLocationScalePDF θ x := by
  exact gaussianPDFReal_nonneg _ _ _

theorem gaussianLocationScalePDF_measurable (θ : E 2) :
    Measurable (gaussianLocationScalePDF θ) := by
  unfold gaussianLocationScalePDF
  fun_prop

theorem gaussianLocationScalePDF_pos {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (x : ℝ) :
    0 < gaussianLocationScalePDF θ x := by
  change 0 < gaussianPDFReal (θ 0)
    (NNReal.mk ((θ 1) ^ 2) (sq_nonneg _)) x
  apply gaussianPDFReal_pos
  change (NNReal.mk ((θ 1) ^ 2) (sq_nonneg (θ 1)) : ℝ≥0) ≠ 0
  apply ne_of_gt
  change 0 < (θ 1) ^ 2
  exact sq_pos_of_pos hθ

theorem gaussianLocationScalePDF_eq_radial (θ : E 2) (x : ℝ) :
    gaussianLocationScalePDF θ x =
      (Real.sqrt (2 * Real.pi * (θ 1) ^ 2))⁻¹ *
        Real.exp (-(x - θ 0) ^ 2 / (2 * (θ 1) ^ 2)) := by
  unfold gaussianLocationScalePDF gaussianPDFReal
  simp only [NNReal.coe_mk]

/-! The exact Gaussian overlap used for the two-parameter DQM proof. -/

def gaussianLocationScaleOverlapCenter (θ η : E 2) : ℝ :=
  (((η 1) ^ 2) * θ 0 + ((θ 1) ^ 2) * η 0) /
    ((θ 1) ^ 2 + (η 1) ^ 2)

def gaussianLocationScaleOverlapVariance (θ η : E 2) : ℝ :=
  (2 * (θ 1) ^ 2 * (η 1) ^ 2) /
    ((θ 1) ^ 2 + (η 1) ^ 2)

def gaussianLocationScaleOverlapFactor (θ η : E 2) : ℝ :=
  Real.sqrt (2 * (θ 1) * (η 1) /
      ((θ 1) ^ 2 + (η 1) ^ 2)) *
    Real.exp (-((θ 0 - η 0) ^ 2) /
      (4 * ((θ 1) ^ 2 + (η 1) ^ 2)))

theorem gaussianLocationScaleOverlapVariance_pos {θ η : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (hη : η ∈ gaussianLocationScaleParameterDomain) :
    0 < gaussianLocationScaleOverlapVariance θ η := by
  change 0 < θ 1 at hθ
  change 0 < η 1 at hη
  unfold gaussianLocationScaleOverlapVariance
  apply div_pos
  · exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hθ)) (sq_pos_of_pos hη)
  · exact add_pos (sq_pos_of_pos hθ) (sq_pos_of_pos hη)

theorem gaussianLocationScaleOverlapFactor_nonneg {θ η : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (hη : η ∈ gaussianLocationScaleParameterDomain) :
    0 ≤ gaussianLocationScaleOverlapFactor θ η := by
  change 0 < θ 1 at hθ
  change 0 < η 1 at hη
  unfold gaussianLocationScaleOverlapFactor
  positivity

theorem gaussianLocationScaleOverlapCenter_self {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    gaussianLocationScaleOverlapCenter θ θ = θ 0 := by
  unfold gaussianLocationScaleOverlapCenter
  field_simp [show θ 1 ≠ 0 from ne_of_gt hθ]

theorem gaussianLocationScaleOverlapVariance_self {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    gaussianLocationScaleOverlapVariance θ θ = (θ 1) ^ 2 := by
  unfold gaussianLocationScaleOverlapVariance
  field_simp [show θ 1 ≠ 0 from ne_of_gt hθ]
  ring

theorem gaussianLocationScaleOverlapFactor_self {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    gaussianLocationScaleOverlapFactor θ θ = 1 := by
  have hσ : 0 < θ 1 := hθ
  unfold gaussianLocationScaleOverlapFactor
  have hs : 2 * (θ 1) * (θ 1) /
      ((θ 1) ^ 2 + (θ 1) ^ 2) = (1 : ℝ) := by
    field_simp [hσ.ne']
    ring
  rw [hs]
  simp

theorem gaussianLocationScalePDF_mul_overlap {θ η : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (hη : η ∈ gaussianLocationScaleParameterDomain) (x : ℝ) :
    Real.sqrt (gaussianLocationScalePDF θ x) *
        Real.sqrt (gaussianLocationScalePDF η x) =
      gaussianLocationScaleOverlapFactor θ η *
        gaussianPDFReal (gaussianLocationScaleOverlapCenter θ η)
          (NNReal.mk (gaussianLocationScaleOverlapVariance θ η)
            (le_of_lt (gaussianLocationScaleOverlapVariance_pos hθ hη))) x := by
  have hσ : 0 < θ 1 := hθ
  have hτ : 0 < η 1 := hη
  have hD : 0 < (θ 1) ^ 2 + (η 1) ^ 2 := by positivity
  have hA : 0 ≤ 2 * (θ 1) * (η 1) /
      ((θ 1) ^ 2 + (η 1) ^ 2) := by positivity
  have hA' : 0 ≤ Real.sqrt (2 * (θ 1) * (η 1) /
      ((θ 1) ^ 2 + (η 1) ^ 2)) := Real.sqrt_nonneg _
  have hsqA : (Real.sqrt (2 * (θ 1) * (η 1) /
      ((θ 1) ^ 2 + (η 1) ^ 2))) ^ 2 =
      2 * (θ 1) * (η 1) /
        ((θ 1) ^ 2 + (η 1) ^ 2) := Real.sq_sqrt hA
  have hleft : 0 ≤ Real.sqrt (gaussianLocationScalePDF θ x) *
      Real.sqrt (gaussianLocationScalePDF η x) := by positivity
  have hright : 0 ≤ gaussianLocationScaleOverlapFactor θ η *
      gaussianPDFReal (gaussianLocationScaleOverlapCenter θ η)
        (NNReal.mk (gaussianLocationScaleOverlapVariance θ η)
          (le_of_lt (gaussianLocationScaleOverlapVariance_pos hθ hη))) x := by
    exact mul_nonneg (gaussianLocationScaleOverlapFactor_nonneg hθ hη)
      (gaussianPDFReal_nonneg _ _ _)
  apply (sq_eq_sq₀ hleft hright).mp
  rw [mul_pow, Real.sq_sqrt (gaussianLocationScalePDF_nonneg θ x),
    mul_pow, Real.sq_sqrt (gaussianLocationScalePDF_nonneg η x)]
  simp only [gaussianLocationScalePDF_eq_radial, gaussianPDFReal,
    NNReal.coe_mk]
  simp only [gaussianLocationScaleOverlapFactor, mul_pow, Real.sq_sqrt hA]
  have hexp_sq (y : ℝ) : Real.exp y ^ 2 = Real.exp (2 * y) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [show
      (Real.sqrt (2 * Real.pi * (θ 1) ^ 2))⁻¹ *
          Real.exp (-(x - θ 0) ^ 2 / (2 * (θ 1) ^ 2)) *
          ((Real.sqrt (2 * Real.pi * (η 1) ^ 2))⁻¹ *
            Real.exp (-(x - η 0) ^ 2 / (2 * (η 1) ^ 2))) =
        ((Real.sqrt (2 * Real.pi * (θ 1) ^ 2))⁻¹ *
          (Real.sqrt (2 * Real.pi * (η 1) ^ 2))⁻¹) *
          (Real.exp (-(x - θ 0) ^ 2 / (2 * (θ 1) ^ 2)) *
            Real.exp (-(x - η 0) ^ 2 / (2 * (η 1) ^ 2))) by ring]
  rw [show
      Real.exp (-(x - θ 0) ^ 2 / (2 * (θ 1) ^ 2)) *
          Real.exp (-(x - η 0) ^ 2 / (2 * (η 1) ^ 2)) =
        Real.exp (-(x - θ 0) ^ 2 / (2 * (θ 1) ^ 2) +
          -(x - η 0) ^ 2 / (2 * (η 1) ^ 2)) by rw [← Real.exp_add]]
  rw [hexp_sq, hexp_sq]
  rw [show
      (2 * (θ 1) * (η 1) / ((θ 1) ^ 2 + (η 1) ^ 2)) *
          Real.exp (2 * (-(θ 0 - η 0) ^ 2 /
            (4 * ((θ 1) ^ 2 + (η 1) ^ 2))) ) *
          ((Real.sqrt (2 * Real.pi * gaussianLocationScaleOverlapVariance θ η))⁻¹ ^ 2 *
            Real.exp (2 * (-(x - gaussianLocationScaleOverlapCenter θ η) ^ 2 /
              (2 * gaussianLocationScaleOverlapVariance θ η)))) =
        ((2 * (θ 1) * (η 1) / ((θ 1) ^ 2 + (η 1) ^ 2)) *
          (Real.sqrt (2 * Real.pi * gaussianLocationScaleOverlapVariance θ η))⁻¹ ^ 2) *
          (Real.exp (2 * (-(θ 0 - η 0) ^ 2 /
            (4 * ((θ 1) ^ 2 + (η 1) ^ 2))) ) *
            Real.exp (2 * (-(x - gaussianLocationScaleOverlapCenter θ η) ^ 2 /
              (2 * gaussianLocationScaleOverlapVariance θ η)))) by ring]
  rw [← Real.exp_add]
  rw [show
      2 * (-(θ 0 - η 0) ^ 2 / (4 * ((θ 1) ^ 2 + (η 1) ^ 2))) +
          2 * (-(x - gaussianLocationScaleOverlapCenter θ η) ^ 2 /
            (2 * gaussianLocationScaleOverlapVariance θ η)) =
        -(x - θ 0) ^ 2 / (2 * (θ 1) ^ 2) +
          -(x - η 0) ^ 2 / (2 * (η 1) ^ 2) by
    unfold gaussianLocationScaleOverlapCenter gaussianLocationScaleOverlapVariance
    field_simp [hσ.ne', hτ.ne', hD.ne']
    ring]
  rw [show
      (Real.sqrt (2 * Real.pi * (θ 1) ^ 2))⁻¹ *
          (Real.sqrt (2 * Real.pi * (η 1) ^ 2))⁻¹ =
        (2 * (θ 1) * (η 1) / ((θ 1) ^ 2 + (η 1) ^ 2)) *
          (Real.sqrt (2 * Real.pi * gaussianLocationScaleOverlapVariance θ η))⁻¹ ^ 2 by
    have hrootσ : Real.sqrt (2 * Real.pi * (θ 1) ^ 2) =
        Real.sqrt (2 * Real.pi) * (θ 1) := by
      rw [show 2 * Real.pi * (θ 1) ^ 2 = (2 * Real.pi) * (θ 1) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hσ]
    have hrootτ : Real.sqrt (2 * Real.pi * (η 1) ^ 2) =
        Real.sqrt (2 * Real.pi) * (η 1) := by
      rw [show 2 * Real.pi * (η 1) ^ 2 = (2 * Real.pi) * (η 1) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hτ]
    have hvpos : 0 < gaussianLocationScaleOverlapVariance θ η :=
      gaussianLocationScaleOverlapVariance_pos hθ hη
    have hrootv : (Real.sqrt (2 * Real.pi * gaussianLocationScaleOverlapVariance θ η)) ^ 2 =
        2 * Real.pi * gaussianLocationScaleOverlapVariance θ η :=
      Real.sq_sqrt (mul_nonneg (by positivity) hvpos.le)
    have hrootv' : (Real.sqrt (Real.pi * gaussianLocationScaleOverlapVariance θ η * 2)) ^ 2 =
        Real.pi * gaussianLocationScaleOverlapVariance θ η * 2 := by
      convert hrootv using 1 <;> ring
    have hrootpi : (Real.sqrt (Real.pi * 2)) ^ 2 = Real.pi * 2 :=
      Real.sq_sqrt (by positivity)
    rw [hrootσ, hrootτ]
    field_simp [hσ.ne', hτ.ne', hD.ne']
    have hrootpi' : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi :=
      Real.sq_sqrt (by positivity)
    rw [hrootv, hrootpi']
    unfold gaussianLocationScaleOverlapVariance
    field_simp [hD.ne']]

def gaussianLocationScaleDensity (θ : E 2) (x : ℝ) : ℝ≥0 :=
  ⟨gaussianLocationScalePDF θ x, gaussianLocationScalePDF_nonneg θ x⟩

theorem gaussianLocationScaleDensity_measurable (θ : E 2) :
    Measurable (gaussianLocationScaleDensity θ) := by
  exact measurable_coe_nnreal_real_iff.mp (gaussianLocationScalePDF_measurable θ)

theorem gaussianLocationScaleDensity_law {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    (gaussianLocationScaleReference).withDensity
        (fun x => (gaussianLocationScaleDensity θ x : ℝ≥0∞)) =
      gaussianLocationScaleLaw (θ 0) (θ 1) := by
  unfold gaussianLocationScaleReference gaussianLocationScaleLaw
  let v : ℝ≥0 := NNReal.mk ((θ 1) ^ 2) (sq_nonneg (θ 1))
  have hv : v ≠ 0 := by
    apply ne_of_gt
    change 0 < (θ 1) ^ 2
    exact sq_pos_of_pos hθ
  rw [gaussianReal_of_var_ne_zero (θ 0) hv]
  apply Measure.ext
  intro s hs
  simp only [withDensity_apply _ hs, gaussianPDF_def,
    gaussianLocationScaleDensity, gaussianLocationScalePDF]
  apply setLIntegral_congr_fun hs
  intro x hx
  change (↑(NNReal.mk (gaussianPDFReal (θ 0) v x)
      (gaussianPDFReal_nonneg _ _ _)) : ℝ≥0∞) =
    ENNReal.ofReal (gaussianPDFReal (θ 0) v x)
  symm
  simpa only [NNReal.coe_mk] using
    (ENNReal.ofReal_coe_nnreal
      (p := NNReal.mk (gaussianPDFReal (θ 0) v x)
        (gaussianPDFReal_nonneg _ _ _)))

/-- Standardization of a positive-scale Gaussian observation. -/
def gaussianLocationScaleStandardize (μ σ x : ℝ) : ℝ := (x - μ) / σ

theorem gaussianLocationScaleStandardize_measurable (μ σ : ℝ) :
    Measurable (gaussianLocationScaleStandardize μ σ) := by
  unfold gaussianLocationScaleStandardize
  fun_prop

theorem gaussianLocationScaleStandardize_hasLaw (μ σ : ℝ) (hσ : 0 < σ) :
    HasLaw (gaussianLocationScaleStandardize μ σ)
      (gaussianReal 0 1) (gaussianLocationScaleLaw μ σ) := by
  unfold gaussianLocationScaleLaw gaussianLocationScaleStandardize
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  have hsub := gaussianReal_sub_const
    (P := gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
    (HasLaw.id : HasLaw id (gaussianReal μ
      (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) μ
  have hdiv := gaussianReal_div_const hsub σ
  have hv : (NNReal.mk (σ ^ 2) (sq_nonneg σ)) /
      (NNReal.mk (σ ^ 2) (sq_nonneg σ)) = 1 := by
    apply div_self
    intro h
    have hs : σ ^ 2 = 0 := by
      simpa using congrArg (fun v : ℝ≥0 => (v : ℝ)) h
    exact (ne_of_gt (sq_pos_of_pos hσ)) hs
  rw [hv] at hdiv
  simpa [Function.comp_def, gaussianLocationScaleStandardize, sub_self, zero_div] using hdiv

def gaussianLocationScaleCoordinate (μ σ : ℝ) (j : Fin 2) (x : ℝ) : ℝ :=
  if j = 0 then
    σ⁻¹ * gaussianLocationScaleStandardize μ σ x
  else
    σ⁻¹ * (gaussianLocationScaleStandardize μ σ x ^ 2 - 1)

theorem gaussianLocationScaleCoordinate_measurable (μ σ : ℝ) (j : Fin 2) :
    Measurable (gaussianLocationScaleCoordinate μ σ j) := by
  unfold gaussianLocationScaleCoordinate
  split_ifs
  · exact measurable_const.mul (gaussianLocationScaleStandardize_measurable μ σ)
  · have hz := (gaussianLocationScaleStandardize_measurable μ σ).pow_const 2
    exact measurable_const.mul (hz.sub
      (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))))

theorem gaussianLocationScale_standardized_memLp_four (_hσ : 0 < σ) :
    MemLp (gaussianLocationScaleStandardize μ σ) 4
      (gaussianLocationScaleLaw μ σ) := by
  have hx : MemLp id 4 (gaussianLocationScaleLaw μ σ) := by
    unfold gaussianLocationScaleLaw
    exact memLp_id_gaussianReal 4
  have h := (MemLp.sub hx (memLp_const μ)).const_mul σ⁻¹
  change MemLp (fun x : ℝ => (x - μ) / σ) 4 (gaussianLocationScaleLaw μ σ)
  simpa [div_eq_mul_inv, mul_comm] using h

theorem gaussianLocationScale_standardized_sq_memLp_two (hσ : 0 < σ) :
    MemLp (fun x => gaussianLocationScaleStandardize μ σ x ^ 2) 2
      (gaussianLocationScaleLaw μ σ) := by
  have hz := gaussianLocationScale_standardized_memLp_four (μ := μ) (σ := σ) hσ
  have h := hz.norm_rpow_div (q := 2) (by norm_num) (by norm_num)
  convert h using 1
  · funext x
    norm_num [Real.norm_eq_abs, sq_abs]
  · rw [ENNReal.div_eq_inv_mul]
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel] <;> norm_num

theorem gaussianLocationScale_scoreCoordinate_memLp (hσ : 0 < σ) (j : Fin 2) :
    MemLp (gaussianLocationScaleCoordinate μ σ j) 2
      (gaussianLocationScaleLaw μ σ) := by
  unfold gaussianLocationScaleCoordinate
  split_ifs with hj
  · have hz := gaussianLocationScale_standardized_memLp_four (μ := μ) (σ := σ) hσ
    have hz' : MemLp (gaussianLocationScaleStandardize μ σ) (2 : ENNReal)
        (gaussianLocationScaleLaw μ σ) :=
      MemLp.mono_exponent (μ := gaussianLocationScaleLaw μ σ)
        (p := (2 : ENNReal)) (q := (4 : ENNReal)) hz (by norm_num)
    exact hz'.const_mul σ⁻¹
  · have hz := gaussianLocationScale_standardized_sq_memLp_two (μ := μ) (σ := σ) hσ
    exact ((hz.sub (memLp_const 1)).const_mul σ⁻¹)

theorem gaussianLocationScale_scoreCoordinate_centered (hσ : 0 < σ) (j : Fin 2) :
    ∫ x, gaussianLocationScaleCoordinate μ σ j x
      ∂gaussianLocationScaleLaw μ σ = 0 := by
  have hstd := gaussianLocationScaleStandardize_hasLaw μ σ hσ
  unfold gaussianLocationScaleCoordinate
  split_ifs with hj
  · rw [integral_const_mul]
    have hi := hstd.integral_comp (f := id) measurable_id.aestronglyMeasurable
    have hi' : ∫ x, gaussianLocationScaleStandardize μ σ x
        ∂gaussianLocationScaleLaw μ σ = ∫ z, z ∂gaussianReal 0 1 := by
      simpa [Function.comp_def] using hi
    rw [hi']
    simp
  · rw [integral_const_mul, integral_sub]
    · have hpow := hstd.integral_comp (f := fun z : ℝ => z ^ 2)
        (by fun_prop : AEStronglyMeasurable (fun z : ℝ => z ^ 2) (gaussianReal 0 1))
      have hpow' : ∫ x, gaussianLocationScaleStandardize μ σ x ^ 2
          ∂gaussianLocationScaleLaw μ σ = ∫ z, z ^ 2 ∂gaussianReal 0 1 := by
        simpa [Function.comp_def] using hpow
      rw [hpow']
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      have hsecond : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
        have hv := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ))
          (v := (1 : ℝ≥0)) 2)
        rw [variance_id_gaussianReal] at hv
        change (1 : ℝ) = (∫ z, z ^ 2 ∂gaussianReal 0 1) -
          (∫ z, z ∂gaussianReal 0 1) ^ 2 at hv
        simp at hv
        exact hv.symm
      rw [hsecond]
      simp
    · simpa only [Real.norm_eq_abs, sq_abs] using
        (gaussianLocationScale_standardized_sq_memLp_two (μ := μ) (σ := σ) hσ).integrable
          (by norm_num)
    · exact integrable_const _

/-- The two-coordinate score at a positive-scale location--scale point. -/
def gaussianLocationScaleScore (μ σ : ℝ) (hσ : 0 < σ) :
    Score (gaussianLocationScaleLaw μ σ) 2 :=
  scoreFromCoordinates (gaussianLocationScaleCoordinate μ σ)
    (fun j => gaussianLocationScale_scoreCoordinate_memLp (μ := μ) (σ := σ) hσ j)
    (fun j => gaussianLocationScale_scoreCoordinate_centered (μ := μ) (σ := σ) hσ j)

theorem gaussianLocationScaleScore_apply (hσ : 0 < σ) (x : ℝ) (j : Fin 2) :
    (gaussianLocationScaleScore μ σ hσ).toFun x j =
      gaussianLocationScaleCoordinate μ σ j x := by
  apply scoreFromCoordinates_apply

theorem gaussianLocationScaleScore_coordinates (hσ : 0 < σ) (x : ℝ) :
    (gaussianLocationScaleScore μ σ hσ).toFun x 0 =
        σ⁻¹ * gaussianLocationScaleStandardize μ σ x ∧
      (gaussianLocationScaleScore μ σ hσ).toFun x 1 =
        σ⁻¹ * (gaussianLocationScaleStandardize μ σ x ^ 2 - 1) := by
  constructor <;> rw [gaussianLocationScaleScore_apply]
  · simp only [gaussianLocationScaleCoordinate]
    split_ifs <;> rfl
  · simp only [gaussianLocationScaleCoordinate]
    norm_num

theorem gaussianLocationScalePDF_hasFDerivAt {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (x : ℝ) :
    HasFDerivAt (fun t : E 2 => gaussianLocationScalePDF t x)
      (gaussianLocationScalePDF θ x •
        innerSL ℝ ((gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x)) θ := by
  have hσ : 0 < θ 1 := hθ
  have hq := ((hasFDerivAt_const (x := θ) x).sub
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).pow 2
  have hv := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    (x := θ)).pow 2
  have hden := hv.const_mul (2 : ℝ)
  have hden0 : (2 * (θ 1) ^ 2) ≠ 0 := by
    positivity
  have hquot := hq.neg.mul ((hasFDerivAt_inv hden0).comp θ hden)
  have hexp := hquot.exp
  have hscale := (hv.const_mul (2 * Real.pi)).sqrt (by positivity :
    (2 * Real.pi * (θ 1) ^ 2) ≠ 0)
  have hpref := (hasFDerivAt_inv (by positivity :
    Real.sqrt (2 * Real.pi * (θ 1) ^ 2) ≠ 0)).comp θ hscale
  have hprod := hpref.mul hexp
  convert! hprod using 1
  apply ContinuousLinearMap.ext
  intro h
  have hscores : ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫ =
      (x - θ 0) / (θ 1) ^ 2 * h 0 +
        ((x - θ 0) ^ 2 / (θ 1) ^ 3 - (θ 1)⁻¹) * h 1 := by
    change ⟪∑ i : Fin 2, gaussianLocationScaleCoordinate (θ 0) (θ 1) i x •
      EuclideanSpace.basisFun (Fin 2) ℝ i, h⟫ = _
    simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
      gaussianLocationScaleCoordinate, ite_eq_left rfl,
      ite_eq_right (by norm_num : (1 : Fin 2) ≠ 0), EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, Pi.single_apply, if_true, if_false]
    dsimp [gaussianLocationScaleStandardize]
    field_simp [hσ.ne']
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [gaussianLocationScalePDF_eq_radial]
  simp only [smul_apply, innerSL_apply_apply]
  rw [hscores]
  simp [Function.comp_def, EuclideanSpace.proj, PiLp.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  field_simp [hσ.ne']
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * (θ 1) ^ 2)]
  ring

theorem gaussianLocationScaleSqrtPDF_hasFDerivAt {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (x : ℝ) :
    HasFDerivAt (fun t : E 2 => Real.sqrt (gaussianLocationScalePDF t x))
      (((1 / 2 : ℝ) * Real.sqrt (gaussianLocationScalePDF θ x)) •
        innerSL ℝ ((gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x)) θ := by
  have hpos := gaussianLocationScalePDF_pos hθ x
  have hh := (gaussianLocationScalePDF_hasFDerivAt hθ x).sqrt hpos.ne'
  rw [smul_smul] at hh
  have he : (1 / 2 : ℝ) * Real.sqrt (gaussianLocationScalePDF θ x) =
      (1 / (2 * Real.sqrt (gaussianLocationScalePDF θ x))) *
        gaussianLocationScalePDF θ x := by
    have hs := Real.sq_sqrt hpos.le
    have hp := Real.sqrt_pos.mpr hpos
    field_simp
    nlinarith
  rw [← he] at hh
  exact hh

/-! The dominated-model score is the same score, transported through the
Lebesgue density presentation of the Gaussian law. -/

def gaussianLocationScaleDensityScore {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    Score (gaussianLocationScaleReference.withDensity
      (fun x => (gaussianLocationScaleDensity θ x : ℝ≥0∞))) 2 where
  toFun := (gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun
  memLp := by
    rw [gaussianLocationScaleDensity_law hθ]
    exact (gaussianLocationScaleScore (θ 0) (θ 1) hθ).memLp
  centered := by
    rw [gaussianLocationScaleDensity_law hθ]
    exact (gaussianLocationScaleScore (θ 0) (θ 1) hθ).centered

theorem gaussianLocationScale_sqrt_mul_memLp {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hLp : MemLp f 2 (gaussianLocationScaleLaw (θ 0) (θ 1))) :
    MemLp (fun x => Real.sqrt (gaussianLocationScalePDF θ x) * f x) 2
      gaussianLocationScaleReference := by
  apply (memLp_two_iff_integrable_sq
    (((gaussianLocationScalePDF_measurable θ).sqrt).fun_mul hf).aestronglyMeasurable).mpr
  have hi : Integrable (fun x => f x ^ 2)
      (gaussianLocationScaleReference.withDensity
        (fun x => (gaussianLocationScaleDensity θ x : ℝ≥0∞))) := by
    rw [gaussianLocationScaleDensity_law hθ]
    exact hLp.integrable_sq
  have hh : Integrable (fun x => (gaussianLocationScaleDensity θ x : ℝ) * f x ^ 2)
      gaussianLocationScaleReference :=
    (integrable_withDensity_iff_integrable_smul
      (gaussianLocationScaleDensity_measurable θ)).mp hi
  convert hh using 1
  funext x
  simp only [mul_pow, Real.sq_sqrt (gaussianLocationScalePDF_nonneg θ x),
    NNReal.smul_def, smul_eq_mul]
  rfl

theorem gaussianLocationScaleSqrtPDF_memLp {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    MemLp (fun x => Real.sqrt (gaussianLocationScalePDF θ x)) 2
      gaussianLocationScaleReference := by
  simpa only [mul_one] using gaussianLocationScale_sqrt_mul_memLp hθ
    measurable_const (memLp_const (1 : ℝ))

noncomputable def gaussianLocationScaleSqrtMap (θ : E 2) :
    Lp ℝ 2 gaussianLocationScaleReference := by
  classical
  exact if hθ : θ ∈ gaussianLocationScaleParameterDomain then
    (gaussianLocationScaleSqrtPDF_memLp hθ).toLp
      (fun x => Real.sqrt (gaussianLocationScalePDF θ x))
  else 0

theorem gaussianLocationScaleSqrtMap_coe {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    gaussianLocationScaleSqrtMap θ =ᵐ[gaussianLocationScaleReference]
      fun x => Real.sqrt (gaussianLocationScalePDF θ x) := by
  rw [gaussianLocationScaleSqrtMap, dite_eq_left hθ]
  exact (gaussianLocationScaleSqrtPDF_memLp hθ).coeFn_toLp

theorem gaussianLocationScaleScore_inner {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (x : ℝ) (h : E 2) :
    ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫ =
      (x - θ 0) / (θ 1) ^ 2 * h 0 +
        ((x - θ 0) ^ 2 / (θ 1) ^ 3 - (θ 1)⁻¹) * h 1 := by
  have hσ : 0 < θ 1 := hθ
  change ⟪∑ i : Fin 2, gaussianLocationScaleCoordinate (θ 0) (θ 1) i x •
      EuclideanSpace.basisFun (Fin 2) ℝ i, h⟫ = _
  simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
    gaussianLocationScaleCoordinate, ite_eq_left rfl,
    ite_eq_right (by norm_num : (1 : Fin 2) ≠ 0), EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, Pi.single_apply, if_true, if_false]
  dsimp [gaussianLocationScaleStandardize]
  field_simp [hσ.ne']
  simp only [starRingEnd_apply, star_trivial]
  ring

theorem gaussianLocationScalePDF_integral {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    (∫ x, gaussianLocationScalePDF θ x ∂gaussianLocationScaleReference) = 1 := by
  have he := integral_withDensity_eq_integral_smul₀
    (μ := gaussianLocationScaleReference)
    (gaussianLocationScaleDensity_measurable θ).aemeasurable
    (fun _ : ℝ => (1 : ℝ))
  rw [gaussianLocationScaleDensity_law hθ] at he
  simp only [integral_const, probReal_univ, smul_eq_mul, NNReal.smul_def,
    mul_one] at he
  convert he.symm using 1
  rfl

theorem gaussianLocationScale_pdf_score_integral {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (h : E 2) :
    (∫ x, gaussianPDFReal m v x *
      ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫
      ∂gaussianLocationScaleReference) =
      (m - θ 0) / (θ 1) ^ 2 * h 0 +
        (((v : ℝ) + (m - θ 0) ^ 2) / (θ 1) ^ 3 - (θ 1)⁻¹) * h 1 := by
  have hσ : 0 < θ 1 := hθ
  have hx : Integrable id (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable (by norm_num)
  have hx2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) := by
    have hh := (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_norm_pow'
    convert hh using 1
    funext x
    simp [Real.norm_eq_abs, sq_abs]
  have hshift : Integrable (fun x : ℝ => x - θ 0) (gaussianReal m v) :=
    hx.sub (integrable_const _)
  have hshift2 : Integrable (fun x : ℝ => (x - θ 0) ^ 2) (gaussianReal m v) := by
    have hh : Integrable (fun x : ℝ => x ^ 2 - 2 * θ 0 * x + (θ 0) ^ 2)
        (gaussianReal m v) :=
      (hx2.sub (hx.const_mul (2 * θ 0))).add (integrable_const _)
    convert hh using 1
    funext x
    ring
  have hsecond : (∫ x, x ^ 2 ∂gaussianReal m v) = (v : ℝ) + m ^ 2 := by
    have hh := variance_eq_sub
      (memLp_id_gaussianReal (μ := m) (v := v) 2)
    rw [variance_id_gaussianReal] at hh
    change (v : ℝ) = (∫ x, x ^ 2 ∂gaussianReal m v) -
      (∫ x, x ∂gaussianReal m v) ^ 2 at hh
    rw [integral_id_gaussianReal] at hh
    nlinarith
  have hmean_shift : (∫ x, (x - θ 0) / (θ 1) ^ 2 ∂gaussianReal m v) =
      (m - θ 0) / (θ 1) ^ 2 := by
    calc
      _ = ∫ x, ((θ 1) ^ 2)⁻¹ * (x - θ 0) ∂gaussianReal m v := by
        congr 1
        funext x
        simp only [div_eq_mul_inv]
        ring
      _ = ((θ 1) ^ 2)⁻¹ * ∫ x, (x - θ 0) ∂gaussianReal m v :=
        integral_const_mul _ _
      _ = (m - θ 0) / (θ 1) ^ 2 := by
        have hshift_mean : (∫ x, x - θ 0 ∂gaussianReal m v) = m - θ 0 := by
          have hi := integral_sub (μ := gaussianReal m v) hx
            (integrable_const (θ 0))
          simpa only [id_eq, Pi.sub_apply, integral_id_gaussianReal,
            integral_const, probReal_univ, one_smul] using hi
        rw [hshift_mean, div_eq_mul_inv]
        ring
  have hcenter_second : (∫ x, (x - θ 0) ^ 2 ∂gaussianReal m v) =
      (v : ℝ) + (m - θ 0) ^ 2 := by
    calc
      _ = ∫ x, x ^ 2 - 2 * θ 0 * x + (θ 0) ^ 2 ∂gaussianReal m v := by
        congr 1
        funext x
        ring
      _ = (∫ x, x ^ 2 - 2 * θ 0 * x ∂gaussianReal m v) +
          ∫ x, (θ 0) ^ 2 ∂gaussianReal m v := by
        have hi := integral_add (μ := gaussianReal m v)
          (hx2.sub (hx.const_mul (2 * θ 0))) (integrable_const ((θ 0) ^ 2))
        simpa only [Pi.add_apply, Pi.sub_apply, id_eq] using hi
      _ = (v : ℝ) + (m - θ 0) ^ 2 := by
        have hi := integral_sub hx2 (hx.const_mul (2 * θ 0))
        have hi' : (∫ x, x ^ 2 - 2 * θ 0 * x ∂gaussianReal m v) =
            (∫ x, x ^ 2 ∂gaussianReal m v) -
              ∫ x, 2 * θ 0 * x ∂gaussianReal m v := by
          simpa only [id_eq, Pi.sub_apply] using hi
        rw [hi', integral_const_mul, integral_id_gaussianReal, integral_const,
          probReal_univ, hsecond]
        ring
  have hsecond_shift :
      (∫ x, (x - θ 0) ^ 2 / (θ 1) ^ 3 ∂gaussianReal m v) =
        ((v : ℝ) + (m - θ 0) ^ 2) / (θ 1) ^ 3 := by
    calc
      _ = ∫ x, ((θ 1) ^ 3)⁻¹ * (x - θ 0) ^ 2 ∂gaussianReal m v := by
        congr 1
        funext x
        simp only [div_eq_mul_inv]
        ring
      _ = ((θ 1) ^ 3)⁻¹ * ∫ x, (x - θ 0) ^ 2 ∂gaussianReal m v :=
        integral_const_mul _ _
      _ = ((v : ℝ) + (m - θ 0) ^ 2) / (θ 1) ^ 3 := by
        rw [hcenter_second, div_eq_mul_inv]
        ring
  have hfirst_integrable : Integrable
      (fun x => (x - θ 0) / (θ 1) ^ 2) (gaussianReal m v) := by
    have hi := hshift.const_mul ((θ 1) ^ 2)⁻¹
    convert hi using 1
    funext x
    simp only [div_eq_mul_inv]
    ring
  have hsecond_integrable : Integrable
      (fun x => (x - θ 0) ^ 2 / (θ 1) ^ 3) (gaussianReal m v) := by
    have hi := hshift2.const_mul ((θ 1) ^ 3)⁻¹
    convert hi using 1
    funext x
    simp only [div_eq_mul_inv]
    ring
  have hscore_gaussian :
      (∫ x, ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫
        ∂gaussianReal m v) =
        (m - θ 0) / (θ 1) ^ 2 * h 0 +
          (((v : ℝ) + (m - θ 0) ^ 2) / (θ 1) ^ 3 - (θ 1)⁻¹) * h 1 := by
    calc
      _ = ∫ x, h 0 * ((x - θ 0) / (θ 1) ^ 2) +
          h 1 * ((x - θ 0) ^ 2 / (θ 1) ^ 3 - (θ 1)⁻¹)
          ∂gaussianReal m v := by
        congr 1
        funext x
        rw [gaussianLocationScaleScore_inner hθ x h]
        ring
      _ = (∫ x, h 0 * ((x - θ 0) / (θ 1) ^ 2) ∂gaussianReal m v) +
          ∫ x, h 1 * ((x - θ 0) ^ 2 / (θ 1) ^ 3 - (θ 1)⁻¹)
            ∂gaussianReal m v := by
        have hi0 := hfirst_integrable.const_mul (h 0)
        have hi1 := (hsecond_integrable.sub
          (integrable_const ((θ 1)⁻¹))).const_mul (h 1)
        have hi := integral_add (μ := gaussianReal m v) hi0 hi1
        simpa only [Pi.add_apply, Pi.sub_apply] using hi
      _ = h 0 * (∫ x, (x - θ 0) / (θ 1) ^ 2 ∂gaussianReal m v) +
          h 1 * ((∫ x, (x - θ 0) ^ 2 / (θ 1) ^ 3 ∂gaussianReal m v) -
            ∫ x, (θ 1)⁻¹ ∂gaussianReal m v) := by
        rw [integral_const_mul, integral_const_mul,
          integral_sub hsecond_integrable (integrable_const ((θ 1)⁻¹))]
      _ = _ := by
        rw [hmean_shift, hsecond_shift, integral_const, probReal_univ]
        ring
  have he := integral_gaussianReal_eq_integral_smul (μ := m) (v := v) (E := ℝ)
    (f := fun x => ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫) hv
  calc
    _ = ∫ x, ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫
        ∂gaussianReal m v := by
      change (∫ x, gaussianPDFReal m v x •
          ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫
          ∂volume) = _
      exact he.symm
    _ = _ := hscore_gaussian

theorem gaussianLocationScale_standard_fourth_moment :
    (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) = 3 := by
  let f : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2)
  have h1 : deriv f = fun t => t * f t := by
    funext t
    dsimp [f]
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
      DifferentiableAt.fun_pow, deriv_fun_pow, deriv_id'', Nat.add_one_sub_one,
      pow_one, mul_one]
    ring
  have h2 : deriv (fun t => t * f t) = fun t => (1 + t ^ 2) * f t := by
    funext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    simp only [deriv_id'', one_mul]
    ring
  have hp2 : deriv (fun t : ℝ => 1 + t ^ 2) = fun t => 2 * t := by
    funext t
    simpa [id_eq] using ((hasDerivAt_const t (1 : ℝ)).add
      ((hasDerivAt_id t).pow 2)).deriv
  have h3 : deriv (fun t => (1 + t ^ 2) * f t) =
      fun t => (3 * t + t ^ 3) * f t := by
    funext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), hp2, h1]
    ring
  have hp3 : deriv (fun t : ℝ => 3 * t + t ^ 3) =
      fun t => 3 + 3 * t ^ 2 := by
    funext t
    have hh := (((hasDerivAt_const t (3 : ℝ)).mul
      (hasDerivAt_id t)).add ((hasDerivAt_id t).pow 3)).deriv
    have hfun : (fun x : ℝ => (3 : ℝ)) * id + id ^ 3 =
        (fun x : ℝ => 3 * x + x ^ 3) := by
      funext x
      simp [id_eq]
    rw [hfun] at hh
    simpa [id_eq] using hh
  have h4 : deriv (fun t => (3 * t + t ^ 3) * f t) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * f t := by
    funext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), hp3, h1]
    ring
  have hh := iteratedDeriv_mgf_zero (X := fun z : ℝ => z)
    (μ := gaussianReal 0 1) (by simp) 4
  rw [mgf_fun_id_gaussianReal] at hh
  norm_num at hh
  change iteratedDeriv 4 f 0 = ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 at hh
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, h3, h4] at hh
  norm_num at hh
  rw [show f 0 = 1 by simp [f]] at hh
  simpa using hh.symm

theorem gaussianLocationScale_standard_third_moment :
    (∫ z : ℝ, z ^ 3 ∂gaussianReal 0 1) = 0 := by
  let f : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2)
  have h1 : deriv f = fun t => t * f t := by
    funext t
    dsimp [f]
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
      DifferentiableAt.fun_pow, deriv_fun_pow, deriv_id'', Nat.add_one_sub_one,
      pow_one, mul_one]
    ring
  have h2 : deriv (fun t => t * f t) = fun t => (1 + t ^ 2) * f t := by
    funext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    simp only [deriv_id'', one_mul]
    ring
  have hp2 : deriv (fun t : ℝ => 1 + t ^ 2) = fun t => 2 * t := by
    funext t
    simpa [id_eq] using ((hasDerivAt_const t (1 : ℝ)).add
      ((hasDerivAt_id t).pow 2)).deriv
  have h3 : deriv (fun t => (1 + t ^ 2) * f t) =
      fun t => (3 * t + t ^ 3) * f t := by
    funext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), hp2, h1]
    ring
  have hh := iteratedDeriv_mgf_zero (X := fun z : ℝ => z)
    (μ := gaussianReal 0 1) (by simp) 3
  rw [mgf_fun_id_gaussianReal] at hh
  norm_num at hh
  change iteratedDeriv 3 f 0 = ∫ z : ℝ, z ^ 3 ∂gaussianReal 0 1 at hh
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, h1, h2, h3] at hh
  norm_num at hh
  simpa using hh.symm

def gaussianLocationScaleFisherOperator (σ : ℝ) : E 2 →L[ℝ] E 2 :=
  (σ⁻¹ ^ 2 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    ((2 * σ⁻¹ ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

theorem gaussianLocationScaleFisherOperator_apply (σ : ℝ) (h : E 2) :
    gaussianLocationScaleFisherOperator σ h =
      (σ⁻¹ ^ 2 * h 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (2 * σ⁻¹ ^ 2 * h 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  simp [gaussianLocationScaleFisherOperator, smul_smul]

theorem gaussianLocationScaleFisherOperator_selfAdjoint (σ : ℝ) :
    (gaussianLocationScaleFisherOperator σ).adjoint =
      gaussianLocationScaleFisherOperator σ := by
  apply ContinuousLinearMap.ext
  intro h
  apply ext_inner_right ℝ
  intro k
  rw [ContinuousLinearMap.adjoint_inner_left,
    gaussianLocationScaleFisherOperator_apply,
    gaussianLocationScaleFisherOperator_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_basisFun_real, real_inner_comm, starRingEnd_apply,
    star_trivial]
  ring

theorem gaussianLocationScaleFisherOperator_quadratic (σ : ℝ) (h : E 2) :
    ⟪h, gaussianLocationScaleFisherOperator σ h⟫ =
      σ⁻¹ ^ 2 * h 0 ^ 2 + 2 * σ⁻¹ ^ 2 * h 1 ^ 2 := by
  rw [gaussianLocationScaleFisherOperator_apply]
  simp only [inner_add_right, inner_smul_right, EuclideanSpace.inner_basisFun_real]
  ring

theorem gaussianLocationScaleScore_fisher_quadratic (μ σ : ℝ) (hσ : 0 < σ)
    (h : E 2) :
    ⟪h, fisherInformation (gaussianLocationScaleScore μ σ hσ) h⟫ =
      σ⁻¹ ^ 2 * h 0 ^ 2 + 2 * σ⁻¹ ^ 2 * h 1 ^ 2 := by
  have hstd := gaussianLocationScaleStandardize_hasLaw μ σ hσ
  have hinner (x : ℝ) :
      ⟪(gaussianLocationScaleScore μ σ hσ).toFun x, h⟫ =
        σ⁻¹ * (gaussianLocationScaleStandardize μ σ x * h 0 +
          (gaussianLocationScaleStandardize μ σ x ^ 2 - 1) * h 1) := by
    change ⟪∑ i : Fin 2, gaussianLocationScaleCoordinate μ σ i x •
        EuclideanSpace.basisFun (Fin 2) ℝ i, h⟫ = _
    simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
      gaussianLocationScaleCoordinate, ite_eq_left rfl,
      ite_eq_right (by norm_num : (1 : Fin 2) ≠ 0), EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, Pi.single_apply, if_true, if_false]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hz (k : ℕ) (hk : k ≤ 4) :
      Integrable (fun z : ℝ => z ^ k) (gaussianReal 0 1) := by
    simpa only [id_eq] using
      (integrable_pow_of_memLp_four
        (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 4) hk)
  have hpoly (a b : ℝ) :
      (∫ z : ℝ, (z * a + (z ^ 2 - 1) * b) ^ 2 ∂gaussianReal 0 1) =
        a ^ 2 + 2 * b ^ 2 := by
    have h4 := hz 4 (by norm_num)
    have h3 := hz 3 (by norm_num)
    have h2 := hz 2 (by norm_num)
    have h1 := hz 1 (by norm_num)
    have hA : Integrable (fun z : ℝ => b ^ 2 * z ^ 4 +
        (2 * a * b) * z ^ 3) (gaussianReal 0 1) :=
      (h4.const_mul (b ^ 2)).add (h3.const_mul (2 * a * b))
    have hB : Integrable (fun z : ℝ => (a ^ 2 - 2 * b ^ 2) * z ^ 2)
        (gaussianReal 0 1) := h2.const_mul _
    have hC : Integrable (fun z : ℝ => (-2 * a * b) * z) (gaussianReal 0 1) := by
      simpa only [pow_one] using h1.const_mul (-2 * a * b)
    have hAB := hA.add hB
    have hABC := hAB.add hC
    calc
      (∫ z : ℝ, (z * a + (z ^ 2 - 1) * b) ^ 2 ∂gaussianReal 0 1) =
          ∫ z : ℝ, (((b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3) +
            (a ^ 2 - 2 * b ^ 2) * z ^ 2) + (-2 * a * b) * z) + b ^ 2
              ∂gaussianReal 0 1 := by
        apply integral_congr_ae
        filter_upwards [] with z
        ring
      _ = ((∫ z : ℝ, b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3 ∂gaussianReal 0 1) +
          ∫ z : ℝ, (a ^ 2 - 2 * b ^ 2) * z ^ 2 ∂gaussianReal 0 1) +
          ∫ z : ℝ, (-2 * a * b) * z ∂gaussianReal 0 1 +
          ∫ z : ℝ, b ^ 2 ∂gaussianReal 0 1 := by
        have h1' := integral_add hABC (integrable_const (b ^ 2))
        have h2' := integral_add hAB hC
        have h3' := integral_add hA hB
        have h1'' :
            (∫ z : ℝ, (((b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3) +
              (a ^ 2 - 2 * b ^ 2) * z ^ 2) + (-2 * a * b) * z)
                ∂gaussianReal 0 1) =
              (∫ z : ℝ, b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3 +
                (a ^ 2 - 2 * b ^ 2) * z ^ 2 ∂gaussianReal 0 1) +
                ∫ z : ℝ, (-2 * a * b) * z ∂gaussianReal 0 1 := by
          simpa only [Pi.add_apply] using h2'
        have h2'' :
            (∫ z : ℝ, b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3 +
              (a ^ 2 - 2 * b ^ 2) * z ^ 2 ∂gaussianReal 0 1) =
              (∫ z : ℝ, b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3
                ∂gaussianReal 0 1) +
                ∫ z : ℝ, (a ^ 2 - 2 * b ^ 2) * z ^ 2 ∂gaussianReal 0 1 := by
          simpa only [Pi.add_apply] using h3'
        calc
          _ = (∫ z : ℝ, (((b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3) +
              (a ^ 2 - 2 * b ^ 2) * z ^ 2) + (-2 * a * b) * z)
                ∂gaussianReal 0 1) +
              ∫ z : ℝ, b ^ 2 ∂gaussianReal 0 1 := by
            simpa only [Pi.add_apply] using h1'
          _ = ((∫ z : ℝ, b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3 +
              (a ^ 2 - 2 * b ^ 2) * z ^ 2 ∂gaussianReal 0 1) +
              ∫ z : ℝ, (-2 * a * b) * z ∂gaussianReal 0 1) +
              ∫ z : ℝ, b ^ 2 ∂gaussianReal 0 1 := by rw [h1'']
          _ = _ := by rw [h2'']
      _ = a ^ 2 + 2 * b ^ 2 := by
        have hsecond : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by
          have hv := variance_eq_sub
            (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2)
          rw [variance_id_gaussianReal] at hv
          change (1 : ℝ) = (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) -
            (∫ z : ℝ, z ∂gaussianReal 0 1) ^ 2 at hv
          simp at hv
          exact hv.symm
        have hA' :
            (∫ z : ℝ, b ^ 2 * z ^ 4 + (2 * a * b) * z ^ 3
              ∂gaussianReal 0 1) =
              b ^ 2 * (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) +
                (2 * a * b) * (∫ z : ℝ, z ^ 3 ∂gaussianReal 0 1) := by
          rw [integral_add (h4.const_mul _) (h3.const_mul _),
            integral_const_mul, integral_const_mul]
        have hB' :
            (∫ z : ℝ, (a ^ 2 - 2 * b ^ 2) * z ^ 2 ∂gaussianReal 0 1) =
              (a ^ 2 - 2 * b ^ 2) * (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) := by
          rw [integral_const_mul]
        have hC' :
            (∫ z : ℝ, (-2 * a * b) * z ∂gaussianReal 0 1) =
              (-2 * a * b) * (∫ z : ℝ, z ∂gaussianReal 0 1) := by
          rw [integral_const_mul]
        have hD' : (∫ z : ℝ, b ^ 2 ∂gaussianReal 0 1) = b ^ 2 := by
          rw [integral_const]
          simp
        rw [hA', hB', hC', hD', hsecond,
          gaussianLocationScale_standard_third_moment,
          gaussianLocationScale_standard_fourth_moment]
        simp
        ring
  rw [fisherInformation_quadratic]
  have hc := hstd.integral_comp
    (f := fun z : ℝ => (z * h 0 + (z ^ 2 - 1) * h 1) ^ 2)
    (by fun_prop : AEStronglyMeasurable
      (fun z : ℝ => (z * h 0 + (z ^ 2 - 1) * h 1) ^ 2) (gaussianReal 0 1))
  have hc' :
      (∫ x : ℝ, (gaussianLocationScaleStandardize μ σ x * h 0 +
        (gaussianLocationScaleStandardize μ σ x ^ 2 - 1) * h 1) ^ 2
          ∂gaussianLocationScaleLaw μ σ) =
        ∫ z : ℝ, (z * h 0 + (z ^ 2 - 1) * h 1) ^ 2 ∂gaussianReal 0 1 := by
    simpa [Function.comp_def] using hc
  calc
    (∫ x : ℝ, ⟪(gaussianLocationScaleScore μ σ hσ).toFun x, h⟫ ^ 2
        ∂gaussianLocationScaleLaw μ σ) =
        ∫ x : ℝ, (σ⁻¹ * (gaussianLocationScaleStandardize μ σ x * h 0 +
          (gaussianLocationScaleStandardize μ σ x ^ 2 - 1) * h 1)) ^ 2
            ∂gaussianLocationScaleLaw μ σ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hinner]
    _ = σ⁻¹ ^ 2 * ∫ x : ℝ,
        (gaussianLocationScaleStandardize μ σ x * h 0 +
          (gaussianLocationScaleStandardize μ σ x ^ 2 - 1) * h 1) ^ 2
            ∂gaussianLocationScaleLaw μ σ := by
      simp_rw [mul_pow]
      rw [integral_const_mul]
    _ = σ⁻¹ ^ 2 * (h 0 ^ 2 + 2 * h 1 ^ 2) := by rw [hc', hpoly]
    _ = σ⁻¹ ^ 2 * h 0 ^ 2 + 2 * σ⁻¹ ^ 2 * h 1 ^ 2 := by ring

theorem gaussianLocationScaleScore_fisher (μ σ : ℝ) (hσ : 0 < σ) :
    fisherInformation (gaussianLocationScaleScore μ σ hσ) =
      gaussianLocationScaleFisherOperator σ := by
  apply selfAdjoint_eq_of_quadratic_eq
    (fisherInformation_selfAdjoint _) (gaussianLocationScaleFisherOperator_selfAdjoint σ)
  intro h
  rw [gaussianLocationScaleScore_fisher_quadratic,
    gaussianLocationScaleFisherOperator_quadratic]

theorem gaussianLocationScaleSqrtPDF_overlap {θ η : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (hη : η ∈ gaussianLocationScaleParameterDomain) :
    (∫ x, Real.sqrt (gaussianLocationScalePDF θ x) *
      Real.sqrt (gaussianLocationScalePDF η x) ∂gaussianLocationScaleReference) =
      gaussianLocationScaleOverlapFactor θ η := by
  have hv := gaussianLocationScaleOverlapVariance_pos hθ hη
  have hv0 : NNReal.mk (gaussianLocationScaleOverlapVariance θ η)
      (le_of_lt hv) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hv)
  simp_rw [gaussianLocationScalePDF_mul_overlap hθ hη]
  rw [integral_const_mul]
  simp only [gaussianLocationScaleReference]
  rw [integral_gaussianPDFReal_eq_one _ hv0, mul_one]

theorem gaussianLocationScaleSqrtPDF_distance_sq {θ η : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (hη : η ∈ gaussianLocationScaleParameterDomain) :
    (∫ x, (Real.sqrt (gaussianLocationScalePDF θ x) -
      Real.sqrt (gaussianLocationScalePDF η x)) ^ 2
      ∂gaussianLocationScaleReference) =
      2 * (1 - gaussianLocationScaleOverlapFactor θ η) := by
  have hθ' := gaussianLocationScaleSqrtPDF_memLp hθ
  have hη' := gaussianLocationScaleSqrtPDF_memLp hη
  have hp : Integrable (fun x => 2 * (Real.sqrt (gaussianLocationScalePDF θ x) *
      Real.sqrt (gaussianLocationScalePDF η x))) gaussianLocationScaleReference :=
    (hθ'.integrable_mul hη').const_mul 2
  have hs : Integrable (fun x => Real.sqrt (gaussianLocationScalePDF θ x) ^ 2 -
      2 * (Real.sqrt (gaussianLocationScalePDF θ x) *
        Real.sqrt (gaussianLocationScalePDF η x))) gaussianLocationScaleReference :=
    hθ'.integrable_sq.sub hp
  simp_rw [sub_sq, mul_assoc]
  rw [integral_add hs hη'.integrable_sq, integral_sub hθ'.integrable_sq hp]
  simp_rw [Real.sq_sqrt (gaussianLocationScalePDF_nonneg θ _),
    Real.sq_sqrt (gaussianLocationScalePDF_nonneg η _)]
  rw [integral_const_mul, gaussianLocationScalePDF_integral hθ,
    gaussianLocationScalePDF_integral hη,
    gaussianLocationScaleSqrtPDF_overlap hθ hη]
  ring

def gaussianLocationScaleSqrtTangent {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (h : E 2) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (gaussianLocationScalePDF θ x) *
    ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫

theorem gaussianLocationScaleSqrtTangent_cross {θ η : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (hη : η ∈ gaussianLocationScaleParameterDomain) (h : E 2) :
    (∫ x, Real.sqrt (gaussianLocationScalePDF η x) *
      gaussianLocationScaleSqrtTangent hθ h x ∂gaussianLocationScaleReference) =
      ((1 / 2 : ℝ) * gaussianLocationScaleOverlapFactor θ η) *
        ((gaussianLocationScaleOverlapCenter θ η - θ 0) / (θ 1) ^ 2 * h 0 +
          (((gaussianLocationScaleOverlapVariance θ η : ℝ) +
            (gaussianLocationScaleOverlapCenter θ η - θ 0) ^ 2) /
              (θ 1) ^ 3 - (θ 1)⁻¹) * h 1) := by
  have hv := gaussianLocationScaleOverlapVariance_pos hθ hη
  have hv0 : NNReal.mk (gaussianLocationScaleOverlapVariance θ η)
      (le_of_lt hv) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast hv)
  have hpoint (x : ℝ) :
      Real.sqrt (gaussianLocationScalePDF η x) *
          gaussianLocationScaleSqrtTangent hθ h x =
        ((1 / 2 : ℝ) * gaussianLocationScaleOverlapFactor θ η) *
          (gaussianPDFReal (gaussianLocationScaleOverlapCenter θ η)
            (NNReal.mk (gaussianLocationScaleOverlapVariance θ η)
              (le_of_lt hv)) x *
            ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫) := by
    rw [gaussianLocationScaleSqrtTangent]
    calc
      _ = (1 / 2 : ℝ) *
          (Real.sqrt (gaussianLocationScalePDF θ x) *
            Real.sqrt (gaussianLocationScalePDF η x)) *
            ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫ := by ring
      _ = _ := by rw [gaussianLocationScalePDF_mul_overlap hθ hη]; ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  change ((1 / 2 : ℝ) * gaussianLocationScaleOverlapFactor θ η) *
      (∫ x, gaussianPDFReal (gaussianLocationScaleOverlapCenter θ η)
        (NNReal.mk (gaussianLocationScaleOverlapVariance θ η)
          (le_of_lt hv)) x *
        ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫
        ∂gaussianLocationScaleReference) = _
  rw [show gaussianLocationScaleReference = volume by rfl]
  have hσ : 0 < θ 1 := hθ
  have hscore := gaussianLocationScale_pdf_score_integral (θ := θ) hσ
    (gaussianLocationScaleOverlapCenter θ η)
    (NNReal.mk (gaussianLocationScaleOverlapVariance θ η) (le_of_lt hv)) hv0 h
  have hscore_proof : gaussianLocationScaleScore (θ 0) (θ 1) hθ =
      gaussianLocationScaleScore (θ 0) (θ 1) hσ := by
    congr
  rw [hscore_proof]
  have hscore_mul := congrArg
    (fun q : ℝ => ((1 / 2 : ℝ) * gaussianLocationScaleOverlapFactor θ η) * q)
    hscore
  simpa [gaussianLocationScaleReference] using hscore_mul

theorem gaussianLocationScaleSqrtTangent_memLp {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (h : E 2) :
    MemLp (gaussianLocationScaleSqrtTangent hθ h) 2
      gaussianLocationScaleReference := by
  have hm' : Measurable (fun x =>
      ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫) := by
    change Measurable (fun x => ⟪∑ i : Fin 2,
      gaussianLocationScaleCoordinate (θ 0) (θ 1) i x •
        EuclideanSpace.basisFun (Fin 2) ℝ i, h⟫)
    simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left]
    exact (gaussianLocationScaleCoordinate_measurable (θ 0) (θ 1) 0).mul_const _ |>.add
      ((gaussianLocationScaleCoordinate_measurable (θ 0) (θ 1) 1).mul_const _)
  have hh := gaussianLocationScale_sqrt_mul_memLp hθ
    hm'
    ((gaussianLocationScaleScore (θ 0) (θ 1) hθ).memLp.inner_const h)
  change MemLp (fun x => (1 / 2 : ℝ) *
    Real.sqrt (gaussianLocationScalePDF θ x) *
      ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫) 2
    gaussianLocationScaleReference
  simpa only [mul_assoc] using hh.const_mul (1 / 2 : ℝ)

def gaussianLocationScaleSqrtDerivative {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    E 2 →L[ℝ] Lp ℝ 2 gaussianLocationScaleReference :=
  LinearMap.toContinuousLinearMap {
    toFun h := (gaussianLocationScaleSqrtTangent_memLp hθ h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(gaussianLocationScaleSqrtTangent_memLp hθ (h+k)).coeFn_toLp,
        (gaussianLocationScaleSqrtTangent_memLp hθ h).coeFn_toLp,
        (gaussianLocationScaleSqrtTangent_memLp hθ k).coeFn_toLp,
        Lp.coeFn_add ((gaussianLocationScaleSqrtTangent_memLp hθ h).toLp _)
          ((gaussianLocationScaleSqrtTangent_memLp hθ k).toLp _)] with x hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk]
      simpa [gaussianLocationScaleSqrtTangent, inner_add_right, mul_add, mul_assoc]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(gaussianLocationScaleSqrtTangent_memLp hθ (c • h)).coeFn_toLp,
        (gaussianLocationScaleSqrtTangent_memLp hθ h).coeFn_toLp,
        Lp.coeFn_smul c ((gaussianLocationScaleSqrtTangent_memLp hθ h).toLp _)] with x hch hh hsmul
      simp only [Pi.smul_apply] at hsmul
      simp only [RingHom.id_apply]
      rw [hsmul, hch, hh]
      simp only [gaussianLocationScaleSqrtTangent, inner_smul_right,
        smul_eq_mul]
      ring }

theorem gaussianLocationScaleSqrtDerivative_coe {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (h : E 2) :
    gaussianLocationScaleSqrtDerivative hθ h =ᵐ[gaussianLocationScaleReference]
      gaussianLocationScaleSqrtTangent hθ h :=
  (gaussianLocationScaleSqrtTangent_memLp hθ h).coeFn_toLp

theorem gaussianLocationScaleSqrtTangent_integral_sq {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (h : E 2) :
    (∫ x, (gaussianLocationScaleSqrtTangent hθ h x) ^ 2
      ∂gaussianLocationScaleReference) =
      (1 / 4 : ℝ) * ((θ 1)⁻¹ ^ 2 * h 0 ^ 2 + 2 * (θ 1)⁻¹ ^ 2 * h 1 ^ 2) := by
  have he := integral_withDensity_eq_integral_smul₀
    (μ := gaussianLocationScaleReference)
    (gaussianLocationScaleDensity_measurable θ).aemeasurable
    (fun x => ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫ ^ 2)
  rw [gaussianLocationScaleDensity_law hθ] at he
  change (∫ x, ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫ ^ 2
      ∂gaussianLocationScaleLaw (θ 0) (θ 1)) =
    ∫ x, gaussianLocationScalePDF θ x *
      ⟪(gaussianLocationScaleScore (θ 0) (θ 1) hθ).toFun x, h⟫ ^ 2
        ∂gaussianLocationScaleReference at he
  simp only [gaussianLocationScaleSqrtTangent, mul_pow,
    Real.sq_sqrt (gaussianLocationScalePDF_nonneg θ _)]
  simp_rw [mul_assoc]
  erw [integral_const_mul, ← he, ← fisherInformation_quadratic,
    gaussianLocationScaleScore_fisher_quadratic]
  ring

theorem gaussianLocationScaleSqrtDerivative_norm_sq {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (h : E 2) :
    ‖gaussianLocationScaleSqrtDerivative hθ h‖ ^ 2 =
      (1 / 4 : ℝ) * ((θ 1)⁻¹ ^ 2 * h 0 ^ 2 + 2 * (θ 1)⁻¹ ^ 2 * h 1 ^ 2) := by
  rw [real_l2_norm_sq, ← gaussianLocationScaleSqrtTangent_integral_sq hθ h]
  exact integral_congr_ae ((gaussianLocationScaleSqrtDerivative_coe hθ h).fun_comp
    (fun r => r ^ 2))

private noncomputable def gaussianLocationScaleSqrtMap_inner_kernel
    (θ η h : E 2) : ℝ :=
  ((1 / 2 : ℝ) * gaussianLocationScaleOverlapFactor θ η) *
    ((gaussianLocationScaleOverlapCenter θ η - θ 0) / (θ 1) ^ 2 * h 0 +
      ((gaussianLocationScaleOverlapVariance θ η +
        (gaussianLocationScaleOverlapCenter θ η - θ 0) ^ 2) /
        (θ 1) ^ 3 - (θ 1)⁻¹) * h 1)

private theorem gaussianLocationScaleSqrtMap_inner_kernel_contDiffOn :
    ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 =>
        gaussianLocationScaleSqrtMap_inner_kernel p.1 p.2.1 p.2.2)
      (gaussianLocationScaleParameterDomain ×ˢ
        gaussianLocationScaleParameterDomain ×ˢ Set.univ) := by
  let U := gaussianLocationScaleParameterDomain
  let S := U ×ˢ U ×ˢ (Set.univ : Set (E 2))
  have hσ (p : E 2 × E 2 × E 2) (hp : p ∈ S) : 0 < p.1 1 := hp.1
  have hη (p : E 2 × E 2 × E 2) (hp : p ∈ S) : 0 < p.2.1 1 := hp.2.1
  have hA : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      2 * p.1 1 * p.2.1 1 / (p.1 1 ^ 2 + p.2.1 1 ^ 2)) S := by
    have hden : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
        p.1 1 ^ 2 + p.2.1 1 ^ 2) S := by fun_prop
    have hnum : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
        2 * p.1 1 * p.2.1 1) S := by fun_prop
    apply hnum.div hden
    intro p hp
    have hs : 0 < p.1 1 := hσ p hp
    have ht : 0 < p.2.1 1 := hη p hp
    have hpos : 0 < p.1 1 ^ 2 + p.2.1 1 ^ 2 := by positivity
    exact ne_of_gt hpos
  have hroot : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 => Real.sqrt
      (2 * p.1 1 * p.2.1 1 / (p.1 1 ^ 2 + p.2.1 1 ^ 2))) S := by
    apply hA.sqrt
    intro p hp
    have hs : 0 < p.1 1 := hσ p hp
    have ht : 0 < p.2.1 1 := hη p hp
    have hpos : 0 < 2 * p.1 1 * p.2.1 1 /
        (p.1 1 ^ 2 + p.2.1 1 ^ 2) := by positivity
    exact ne_of_gt hpos
  have hexp : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      Real.exp (-(p.1 0 - p.2.1 0)^2 /
        (4 * (p.1 1 ^ 2 + p.2.1 1 ^ 2)))) S := by
    apply ContDiffOn.exp
    have hnum : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
        -(p.1 0 - p.2.1 0)^2) S := by fun_prop
    have hden : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
        4 * (p.1 1 ^ 2 + p.2.1 1 ^ 2)) S := by fun_prop
    apply hnum.div hden
    intro p hp
    have hs : 0 < p.1 1 := hσ p hp
    have ht : 0 < p.2.1 1 := hη p hp
    have hpos : 0 < 4 * (p.1 1 ^ 2 + p.2.1 1 ^ 2) := by positivity
    exact ne_of_gt hpos
  have hfactor : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 =>
        gaussianLocationScaleOverlapFactor p.1 p.2.1) S := by
    simpa [gaussianLocationScaleOverlapFactor] using hroot.mul hexp
  have hcenter : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 =>
        gaussianLocationScaleOverlapCenter p.1 p.2.1) S := by
    unfold gaussianLocationScaleOverlapCenter
    have hnum : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
        (p.2.1 1)^2 * p.1 0 + (p.1 1)^2 * p.2.1 0) S := by fun_prop
    exact hnum.div (by fun_prop) (by
      intro p hp
      have hs : 0 < p.1 1 := hσ p hp
      have ht : 0 < p.2.1 1 := hη p hp
      have hpos : 0 < p.1 1 ^ 2 + p.2.1 1 ^ 2 := by positivity
      exact ne_of_gt hpos)
  have hvariance : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 =>
        gaussianLocationScaleOverlapVariance p.1 p.2.1) S := by
    unfold gaussianLocationScaleOverlapVariance
    have hnum : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
        2 * (p.1 1)^2 * (p.2.1 1)^2) S := by fun_prop
    exact hnum.div (by fun_prop) (by
      intro p hp
      have hs : 0 < p.1 1 := hσ p hp
      have ht : 0 < p.2.1 1 := hη p hp
      have hpos : 0 < p.1 1 ^ 2 + p.2.1 1 ^ 2 := by positivity
      exact ne_of_gt hpos)
  have hθ0 : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 => p.1 0) S := by fun_prop
  have hθ1 : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 => p.1 1) S := by fun_prop
  have hh0 : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 => p.2.2 0) S := by fun_prop
  have hh1 : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 => p.2.2 1) S := by fun_prop
  have hcenterdiff : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 =>
        gaussianLocationScaleOverlapCenter p.1 p.2.1 - p.1 0) S :=
    hcenter.sub hθ0
  have hterm0 : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      (gaussianLocationScaleOverlapCenter p.1 p.2.1 - p.1 0) /
        (p.1 1)^2 * p.2.2 0) S := by
    have hden : ContDiffOn ℝ ∞
        (fun p : E 2 × E 2 × E 2 => (p.1 1)^2) S := hθ1.pow 2
    have hfrac := hcenterdiff.div hden (by
      intro p hp
      have hs : 0 < p.1 1 := hσ p hp
      exact ne_of_gt (sq_pos_of_pos hs))
    exact hfrac.mul hh0
  have hcentersq : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      (gaussianLocationScaleOverlapCenter p.1 p.2.1 - p.1 0)^2) S :=
    hcenterdiff.pow 2
  have hvarplus : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      gaussianLocationScaleOverlapVariance p.1 p.2.1 +
        (gaussianLocationScaleOverlapCenter p.1 p.2.1 - p.1 0)^2) S :=
    hvariance.add hcentersq
  have hden3 : ContDiffOn ℝ ∞
      (fun p : E 2 × E 2 × E 2 => (p.1 1)^3) S := hθ1.pow 3
  have hfrac1 : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      (gaussianLocationScaleOverlapVariance p.1 p.2.1 +
        (gaussianLocationScaleOverlapCenter p.1 p.2.1 - p.1 0)^2) /
        (p.1 1)^3) S := by
    exact hvarplus.div hden3 (by
      intro p hp
      exact ne_of_gt (pow_pos (hσ p hp) 3))
  have hterm1 : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      ((gaussianLocationScaleOverlapVariance p.1 p.2.1 +
        (gaussianLocationScaleOverlapCenter p.1 p.2.1 - p.1 0)^2) /
        (p.1 1)^3 - (p.1 1)⁻¹) * p.2.2 1) S := by
    have hinv : ContDiffOn ℝ ∞
        (fun p : E 2 × E 2 × E 2 => (p.1 1)⁻¹) S := by
      have hi := (((contDiffOn_const : ContDiffOn ℝ ∞
        (fun _ : E 2 × E 2 × E 2 => (1 : ℝ)) S).div hθ1) (by
          intro p hp
          exact ne_of_gt (hσ p hp)))
      exact hi.congr (fun p hp => by simp [one_div])
    exact (hfrac1.sub hinv).mul hh1
  have hinner : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      (gaussianLocationScaleOverlapCenter p.1 p.2.1 - p.1 0) /
          (p.1 1)^2 * p.2.2 0 +
        ((gaussianLocationScaleOverlapVariance p.1 p.2.1 +
          (gaussianLocationScaleOverlapCenter p.1 p.2.1 - p.1 0)^2) /
            (p.1 1)^3 - (p.1 1)⁻¹) * p.2.2 1) S := hterm0.add hterm1
  have hscale : ContDiffOn ℝ ∞ (fun p : E 2 × E 2 × E 2 =>
      (1 / 2 : ℝ) * gaussianLocationScaleOverlapFactor p.1 p.2.1) S :=
    contDiffOn_const.mul hfactor
  simpa [gaussianLocationScaleSqrtMap_inner_kernel] using hscale.mul hinner

private noncomputable def gaussianLocationScaleSqrtDerivative' (θ : E 2) :
    E 2 →L[ℝ] Lp ℝ 2 gaussianLocationScaleReference :=
  by
    classical
    exact if hθ : θ ∈ gaussianLocationScaleParameterDomain then
      gaussianLocationScaleSqrtDerivative hθ
    else 0

private theorem gaussianLocationScaleSqrtDerivative'_eq {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    gaussianLocationScaleSqrtDerivative' θ =
      gaussianLocationScaleSqrtDerivative hθ := by
  classical
  simp [gaussianLocationScaleSqrtDerivative', hθ]

theorem gaussianLocationScaleSqrtMap_inner_derivative {θ η : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (hη : η ∈ gaussianLocationScaleParameterDomain) (h : E 2) :
    ⟪gaussianLocationScaleSqrtMap η,
      gaussianLocationScaleSqrtDerivative hθ h⟫ =
      ((1 / 2 : ℝ) * gaussianLocationScaleOverlapFactor θ η) *
        ((gaussianLocationScaleOverlapCenter θ η - θ 0) / (θ 1) ^ 2 * h 0 +
          (((gaussianLocationScaleOverlapVariance θ η : ℝ) +
            (gaussianLocationScaleOverlapCenter θ η - θ 0) ^ 2) /
              (θ 1) ^ 3 - (θ 1)⁻¹) * h 1) := by
  rw [L2.inner_def, ← gaussianLocationScaleSqrtTangent_cross hθ hη h]
  apply integral_congr_ae
  filter_upwards [gaussianLocationScaleSqrtMap_coe hη,
    gaussianLocationScaleSqrtDerivative_coe hθ h] with x hx hy
  rw [hx, hy]
  exact real_inner_comm _ _

theorem gaussianLocationScaleSqrtMap_norm_sub_sq {θ η : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain)
    (hη : η ∈ gaussianLocationScaleParameterDomain) :
    ‖gaussianLocationScaleSqrtMap θ - gaussianLocationScaleSqrtMap η‖ ^ 2 =
      2 * (1 - gaussianLocationScaleOverlapFactor θ η) := by
  rw [real_l2_norm_sq, ← gaussianLocationScaleSqrtPDF_distance_sq hθ hη]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (gaussianLocationScaleSqrtMap θ)
      (gaussianLocationScaleSqrtMap η), gaussianLocationScaleSqrtMap_coe hθ,
    gaussianLocationScaleSqrtMap_coe hη] with x hx hθx hηx
  simp only [Pi.sub_apply] at hx
  rw [hx, hθx, hηx]

theorem gaussianLocationScaleSqrtMap_remainder_sq {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) (h : E 2)
    (hθh : θ + h ∈ gaussianLocationScaleParameterDomain) :
    ‖gaussianLocationScaleSqrtMap (θ + h) - gaussianLocationScaleSqrtMap θ -
        gaussianLocationScaleSqrtDerivative hθ h‖ ^ 2 =
      2 * (1 - gaussianLocationScaleOverlapFactor θ (θ + h)) -
        2 * ((1 / 2 : ℝ) * gaussianLocationScaleOverlapFactor θ (θ + h)) *
          ((gaussianLocationScaleOverlapCenter θ (θ + h) - θ 0) / (θ 1) ^ 2 * h 0 +
            (((gaussianLocationScaleOverlapVariance θ (θ + h) : ℝ) +
              (gaussianLocationScaleOverlapCenter θ (θ + h) - θ 0) ^ 2) /
                (θ 1) ^ 3 - (θ 1)⁻¹) * h 1) +
        (1 / 4 : ℝ) * ((θ 1)⁻¹ ^ 2 * h 0 ^ 2 + 2 * (θ 1)⁻¹ ^ 2 * h 1 ^ 2) := by
  rw [norm_sub_sq_real,
    show ‖gaussianLocationScaleSqrtMap (θ + h) - gaussianLocationScaleSqrtMap θ‖ ^ 2 =
      ‖gaussianLocationScaleSqrtMap θ - gaussianLocationScaleSqrtMap (θ + h)‖ ^ 2 by
        rw [norm_sub_rev],
    gaussianLocationScaleSqrtMap_norm_sub_sq hθ hθh,
    inner_sub_left, gaussianLocationScaleSqrtMap_inner_derivative hθ hθh,
    gaussianLocationScaleSqrtMap_inner_derivative hθ hθ,
    gaussianLocationScaleSqrtDerivative_norm_sq hθ]
  rw [gaussianLocationScaleOverlapFactor_self hθ,
    gaussianLocationScaleOverlapCenter_self hθ,
    gaussianLocationScaleOverlapVariance_self hθ]
  simp only [sub_self, inner_zero_left, mul_zero, zero_add]
  field_simp [show θ 1 ≠ 0 from ne_of_gt hθ]
  ring

/-- The target gradient of the Gaussian `α`-quantile in `(μ,σ)` coordinates. -/
def gaussianQuantileGradient (zα : ℝ) : E 2 :=
  EuclideanSpace.basisFun (Fin 2) ℝ 0 + zα • EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- The scalar Gaussian `α`-quantile as a function of location--scale coordinates. -/
def gaussianQuantileTarget (zα : ℝ) (θ : E 2) : ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) θ +
    zα * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) θ

/-- The continuous linear derivative of the Gaussian quantile target. -/
def gaussianQuantileTargetDerivative (zα : ℝ) : E 2 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    zα • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

theorem gaussianQuantileTargetDerivative_apply (zα : ℝ) (h : E 2) :
    gaussianQuantileTargetDerivative zα h =
      ⟪gaussianQuantileGradient zα, h⟫ := by
  change h 0 + zα * h 1 = _
  rw [gaussianQuantileGradient]
  simp only [EuclideanSpace.basisFun_apply]
  rw [inner_add_left, inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

theorem gaussianQuantileTarget_hasFDerivAt (zα : ℝ) (θ : E 2) :
    HasFDerivAt (gaussianQuantileTarget zα)
      (gaussianQuantileTargetDerivative zα) θ := by
  unfold gaussianQuantileTarget
  fun_prop

/-- The nuisance residual polynomial orthogonal to the quantile direction. -/
def gaussianQuantileNuisance (zα z : ℝ) : ℝ := z ^ 2 - 1 - zα * z

/-- The scalar residual whose Gaussian `L¹` norm defines the quantile constant. -/
def gaussianQuantileResidual (zα a z : ℝ) : ℝ :=
  z - a * gaussianQuantileNuisance zα z

/-- The variational constant in the unknown-scale Gaussian quantile problem. -/
def gaussianQuantileD (zα : ℝ) : ℝ :=
  sInf (Set.range (fun a : ℝ =>
    ∫ z, |gaussianQuantileResidual zα a z| ∂gaussianReal 0 1))

theorem gaussianQuantileNuisance_centered (zα : ℝ) :
    ∫ z, gaussianQuantileNuisance zα z ∂gaussianReal 0 1 = 0 := by
  unfold gaussianQuantileNuisance
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hz2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
    have hh := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2).integrable_norm_pow'
    convert hh using 1
    ext z
    simp [Real.norm_eq_abs, sq_abs]
  have hsecond : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ))
      (v := (1 : ℝ≥0)) 2)
    rw [variance_id_gaussianReal] at hv
    change (1 : ℝ) = (∫ z, z ^ 2 ∂gaussianReal 0 1) -
      (∫ z, z ∂gaussianReal 0 1) ^ 2 at hv
    simp at hv
    nlinarith
  have hsplit : (∫ z, (z ^ 2 - 1) - zα * z ∂gaussianReal 0 1) =
      (∫ z, z ^ 2 - 1 ∂gaussianReal 0 1) -
        ∫ z, zα * z ∂gaussianReal 0 1 := by
    exact integral_sub (hz2.sub (integrable_const _)) (hz.const_mul zα)
  calc
    (∫ z, z ^ 2 - 1 - zα * z ∂gaussianReal 0 1) =
        ∫ z, (z ^ 2 - 1) - zα * z ∂gaussianReal 0 1 := by rfl
    _ = (∫ z, z ^ 2 - 1 ∂gaussianReal 0 1) -
        ∫ z, zα * z ∂gaussianReal 0 1 := hsplit
    _ = 0 := by
      rw [integral_sub hz2 (integrable_const _), hsecond,
        integral_const, integral_const_mul, integral_id_gaussianReal]
      simp

theorem gaussianQuantileNuisance_integrable (zα : ℝ) :
    Integrable (fun z => gaussianQuantileNuisance zα z) (gaussianReal 0 1) := by
  unfold gaussianQuantileNuisance
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hz2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
    have hh := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2).integrable_norm_pow'
    convert hh using 1
    ext z
    simp [Real.norm_eq_abs, sq_abs]
  exact (hz2.sub (integrable_const _)).sub (hz.const_mul zα)

theorem gaussianQuantileResidual_integrable (zα a : ℝ) :
    Integrable (fun z => gaussianQuantileResidual zα a z) (gaussianReal 0 1) := by
  unfold gaussianQuantileResidual
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  exact hz.sub ((gaussianQuantileNuisance_integrable zα).const_mul a)

private noncomputable def gaussianLocationScaleAuxD (θ h : E 2) : ℝ :=
  (θ 1)^2 + (θ 1 + h 1)^2

private noncomputable def gaussianLocationScaleAuxR (θ h : E 2) : ℝ :=
  Real.sqrt (2 * θ 1 * (θ 1 + h 1) / gaussianLocationScaleAuxD θ h)

private noncomputable def gaussianLocationScaleAuxE (θ h : E 2) : ℝ :=
  Real.exp (-(h 0)^2 / (4 * gaussianLocationScaleAuxD θ h))

private noncomputable def gaussianLocationScaleAuxC (θ h : E 2) : ℝ :=
  (gaussianLocationScaleAuxD θ h + θ 1 * h 1) /
    (gaussianLocationScaleAuxD θ h)^2

private noncomputable def gaussianLocationScaleAuxK (θ h : E 2) : ℝ :=
  (2 * θ 1 + h 1) / (θ 1 * gaussianLocationScaleAuxD θ h)

private noncomputable def gaussianLocationScaleAuxB (θ h : E 2) : ℝ :=
  h 0^2 * gaussianLocationScaleAuxC θ h +
    h 1^2 * gaussianLocationScaleAuxK θ h

theorem gaussianLocationScaleOverlapFactor_aux_eq {θ h : E 2} :
    gaussianLocationScaleOverlapFactor θ (θ + h) =
      gaussianLocationScaleAuxR θ h * gaussianLocationScaleAuxE θ h := by
  simp only [gaussianLocationScaleOverlapFactor, gaussianLocationScaleAuxR,
    gaussianLocationScaleAuxE, PiLp.add_apply]
  rw [show θ 0 - (θ 0 + h 0) = -h 0 by ring, neg_sq]
  rfl

theorem gaussianLocationScaleOverlapCross_aux_eq {θ h : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    (gaussianLocationScaleOverlapCenter θ (θ + h) - θ 0) / (θ 1)^2 * h 0 +
        (((gaussianLocationScaleOverlapVariance θ (θ + h) +
          (gaussianLocationScaleOverlapCenter θ (θ + h) - θ 0)^2) /
            (θ 1)^3 - (θ 1)⁻¹) * h 1) =
      gaussianLocationScaleAuxB θ h := by
  unfold gaussianLocationScaleAuxB gaussianLocationScaleAuxC
    gaussianLocationScaleAuxK gaussianLocationScaleAuxD
  unfold gaussianLocationScaleOverlapCenter gaussianLocationScaleOverlapVariance
  simp only [PiLp.add_apply]
  have hD : 0 < (θ 1)^2 + (θ 1 + h 1)^2 := by
    have hs : 0 < θ 1 := hθ
    nlinarith [sq_pos_of_pos hs, sq_nonneg (θ 1 + h 1)]
  field_simp [show θ 1 ≠ 0 from ne_of_gt hθ, hD.ne']
  ring

private lemma gaussianLocationScale_coord_sq_le_norm_sq (h : E 2) (i : Fin 2) :
    h i ^ 2 ≤ ‖h‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  · change h 0 ^ 2 ≤ h 0 ^ 2 + h 1 ^ 2
    linarith [sq_nonneg (h 1)]
  · change h 1 ^ 2 ≤ h 0 ^ 2 + h 1 ^ 2
    linarith [sq_nonneg (h 0)]

private lemma gaussianLocationScale_coord_sq_isBigO_norm_sq (i : Fin 2) :
    (fun h : E 2 => h i ^ 2) =O[𝓝 0] (fun h => ‖h‖ ^ 2) := by
  apply IsBigO.of_bound 1
  filter_upwards [] with h
  rw [norm_pow, Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [one_mul] using gaussianLocationScale_coord_sq_le_norm_sq h i

private lemma gaussianLocationScale_continuousAt_isBigO_one
    {f : E 2 → ℝ} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] (fun _ : E 2 => (1 : ℝ)) := by
  apply IsBigO.of_bound (‖f 0‖ + 1)
  have he := hf.tendsto.eventually (Metric.closedBall_mem_nhds (f 0) one_pos)
  filter_upwards [he] with h hh
  have hh' : ‖f h - f 0‖ ≤ 1 := by
    simpa only [dist_eq_norm] using hh
  calc
    ‖f h‖ = ‖(f h - f 0) + f 0‖ := by ring_nf
    _ ≤ ‖f h - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + 1 := by linarith
    _ = (‖f 0‖ + 1) * ‖(1 : ℝ)‖ := by simp

private lemma gaussianLocationScale_coord_sq_mul_isLittleO {f : E 2 → ℝ}
    (hf : f =o[𝓝 0] (fun _ : E 2 => (1 : ℝ))) (i : Fin 2) :
    (fun h : E 2 => f h * h i ^ 2) =o[𝓝 0] (fun h => ‖h‖ ^ 2) := by
  have hh := hf.mul_isBigO (gaussianLocationScale_coord_sq_isBigO_norm_sq i)
  simpa only [one_mul] using hh

private lemma gaussianLocationScale_norm_sq_sq_isLittleO :
    (fun h : E 2 => (‖h‖ ^ 2) * (‖h‖ ^ 2)) =o[𝓝 0]
      (fun h => ‖h‖ ^ 2) := by
  convert isLittleO_norm_pow_norm_pow (E' := E 2) (m := 2) (n := 4) (by norm_num) using 1
  · funext h
    ring

private lemma gaussianLocationScaleAuxR_remainder_isLittleO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => 1 - gaussianLocationScaleAuxR θ h -
      h 1 ^ 2 / (4 * (θ 1)^2)) =o[𝓝 0] (fun h => ‖h‖^2) := by
  let s : ℝ := θ 1
  let D : E 2 → ℝ := fun h => s ^ 2 + (s + h 1) ^ 2
  let r : E 2 → ℝ := fun h => Real.sqrt (2*s*(s+h 1)/D h)
  let c : E 2 → ℝ := fun h => (D h * (1 + r h))⁻¹ - (4*s^2)⁻¹
  have hs' : 0 < s := by exact hs
  have hD0 : D 0 ≠ 0 := by
    dsimp [D]
    positivity
  have hDcont : ContinuousAt D 0 := by
    dsimp [D]
    fun_prop
  have hrcont : ContinuousAt r 0 := by
    dsimp [r]
    fun_prop (disch := aesop)
  have hr0 : r 0 = 1 := by
    dsimp [r]
    have he : 2*s*(s+0)/(D 0) = (1 : ℝ) := by
      dsimp [D]
      field_simp [hs'.ne']
      ring
    rw [he]
    simp
  have hccont : ContinuousAt c 0 := by
    dsimp [c]
    fun_prop (disch := aesop)
  have hc0 : c 0 = 0 := by
    dsimp [c]
    rw [hr0]
    dsimp [D]
    field_simp [hs'.ne']
    ring
  have hcsmall : c =o[𝓝 0] (fun _ : E 2 => (1 : ℝ)) := by
    apply (isLittleO_const_iff one_ne_zero).mpr
    simpa [hc0] using hccont.tendsto
  have hmul := gaussianLocationScale_coord_sq_mul_isLittleO hcsmall (1 : Fin 2)
  have hpos : ∀ᶠ h : E 2 in 𝓝 0, 0 < s + h 1 := by
    have hst : ContinuousAt (fun h : E 2 => s + h 1) 0 := by
      fun_prop
    simpa using hst.tendsto.eventually (Ioi_mem_nhds (by simpa using hs'))
  have hrsq : ∀ᶠ h : E 2 in 𝓝 0, r h ^ 2 = 2*s*(s+h 1)/D h := by
    filter_upwards [hpos] with h hh
    dsimp [r]
    have hD : 0 < D h := by
      dsimp [D]
      positivity
    rw [Real.sq_sqrt]
    positivity
  have hident : ∀ᶠ h : E 2 in 𝓝 0,
      1 - r h - h 1 ^ 2 / (4*s^2) = h 1 ^ 2 * c h := by
    filter_upwards [hrsq] with h hh
    have hD : 0 < D h := by
      dsimp [D]
      positivity
    have hrnonneg : 0 ≤ r h := by dsimp [r]; positivity
    have h1r : 0 < 1 + r h := by linarith
    dsimp [c]
    field_simp [hs'.ne', hD.ne', h1r.ne']
    have hhr : D h * r h ^ 2 = 2*s*(s+h 1) := by
      rw [hh]
      field_simp [hD.ne']
    ring_nf at hhr ⊢
    nlinarith [hhr]
  have hmul' : (fun h : E 2 => h 1 ^ 2 * c h) =o[𝓝 0]
      (fun h => ‖h‖ ^ 2) := by
    simpa only [mul_comm] using hmul
  have hident' : (fun h : E 2 => h 1 ^ 2 * c h) =ᶠ[𝓝 0]
      (fun h => 1 - r h - h 1 ^ 2 / (4*s^2)) :=
    hident.mono fun h hh => hh.symm
  have hout := hmul'.congr' hident' (EventuallyEq.rfl)
  simpa [s, r, D, gaussianLocationScaleAuxR,
    gaussianLocationScaleAuxD] using hout

private lemma gaussianLocationScaleAuxE_remainder_isLittleO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => 1 - gaussianLocationScaleAuxE θ h -
      h 0 ^ 2 / (4 * gaussianLocationScaleAuxD θ h)) =o[𝓝 0]
      (fun h => ‖h‖^2) := by
  let s : ℝ := θ 1
  let D : E 2 → ℝ := fun h => s ^ 2 + (s + h 1)^2
  let u : E 2 → ℝ := fun h => -(h 0)^2/(4*D h)
  let d : E 2 → ℝ := fun h => -(4*D h)⁻¹
  have hs' : 0 < s := by exact hs
  have hD0 : D 0 ≠ 0 := by
    dsimp [D]
    positivity
  have hDcont : ContinuousAt D 0 := by
    dsimp [D]
    fun_prop
  have hucont : ContinuousAt u 0 := by
    dsimp [u]
    fun_prop (disch := aesop)
  have hu0 : u 0 = 0 := by
    dsimp [u]
    simp
  have hud : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa [hu0] using hucont.tendsto
  have hdcont : ContinuousAt d 0 := by
    dsimp [d]
    fun_prop (disch := aesop)
  have hdO : d =O[𝓝 0] (fun _ : E 2 => (1 : ℝ)) :=
    gaussianLocationScale_continuousAt_isBigO_one hdcont
  have haO : (fun h : E 2 => h 0^2) =O[𝓝 0] (fun h => ‖h‖^2) :=
    gaussianLocationScale_coord_sq_isBigO_norm_sq 0
  have huO : u =O[𝓝 0] (fun h : E 2 => ‖h‖^2) := by
    have hh := haO.mul hdO
    have h1 : (fun h : E 2 => h 0^2 * d h) =ᶠ[𝓝 0] u :=
      Eventually.of_forall (fun h => by dsimp [u, d]; ring)
    have h2 : (fun h : E 2 => (‖h‖^2) * (1 : ℝ)) =ᶠ[𝓝 0]
        (fun h => ‖h‖^2) := Eventually.of_forall (fun h => by simp)
    exact hh.congr' h1 h2
  have hu2O : (fun h : E 2 => u h * u h) =O[𝓝 0]
      (fun h => (‖h‖^2) * (‖h‖^2)) := huO.mul huO
  have hu2little : (fun h : E 2 => u h * u h) =o[𝓝 0]
      (fun h => ‖h‖^2) := hu2O.trans_isLittleO
        gaussianLocationScale_norm_sq_sq_isLittleO
  have hexpO := (Real.exp_sub_sum_range_isBigO_pow 2).comp_tendsto hud
  have hexpO' : (fun h : E 2 => Real.exp (u h) - (1 + u h)) =O[𝓝 0]
      (fun h => u h ^ 2) := by
    simpa [Function.comp_def, Finset.sum_range_succ, Nat.factorial] using hexpO
  have hexplittle : (fun h : E 2 => Real.exp (u h) - (1 + u h)) =o[𝓝 0]
      (fun h => ‖h‖^2) := by
    exact hexpO'.trans_isLittleO (by
      simpa only [pow_two] using hu2little)
  have hident : (fun h : E 2 => 1 - Real.exp (u h) - h 0^2/(4*D h)) =ᶠ[𝓝 0]
      (fun h => -(Real.exp (u h) - (1 + u h))) := by
    filter_upwards [] with h
    dsimp [u]
    ring
  have hident' : (fun h : E 2 => -(Real.exp (u h) - (1 + u h))) =ᶠ[𝓝 0]
      (fun h => 1 - Real.exp (u h) - h 0^2/(4*D h)) :=
    hident.mono fun h hh => hh.symm
  have hout := hexplittle.neg_left.congr' hident' EventuallyEq.rfl
  simpa [s, u, D, gaussianLocationScaleAuxE,
    gaussianLocationScaleAuxD] using hout

private lemma gaussianLocationScaleAuxB_remainder_isLittleO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => gaussianLocationScaleAuxB θ h -
      (h 0^2/(2*(θ 1)^2) + h 1^2/(θ 1)^2)) =o[𝓝 0]
      (fun h => ‖h‖^2) := by
  let s : ℝ := θ 1
  let D : E 2 → ℝ := fun h => s^2 + (s+h 1)^2
  let C : E 2 → ℝ := fun h => (D h+s*h 1)/(D h)^2
  let K : E 2 → ℝ := fun h => (2*s+h 1)/(s*D h)
  let cC : E 2 → ℝ := fun h => C h - (2*s^2)⁻¹
  let cK : E 2 → ℝ := fun h => K h - s⁻¹ ^ 2
  have hs' : 0 < s := by exact hs
  have hD0 : D 0 ≠ 0 := by
    dsimp [D]
    positivity
  have hDcont : ContinuousAt D 0 := by
    dsimp [D]
    fun_prop
  have hCcont : ContinuousAt C 0 := by
    dsimp [C]
    fun_prop (disch := aesop)
  have hKcont : ContinuousAt K 0 := by
    dsimp [K]
    fun_prop (disch := aesop)
  have hC0 : C 0 = (2*s^2)⁻¹ := by
    dsimp [C, D]
    field_simp [hs'.ne']
    ring
  have hK0 : K 0 = s⁻¹ ^ 2 := by
    dsimp [K, D]
    field_simp [hs'.ne']
    ring
  have hcCsmall : cC =o[𝓝 0] (fun _ : E 2 => (1 : ℝ)) := by
    apply (isLittleO_const_iff one_ne_zero).mpr
    have hh := hCcont.tendsto.sub_const ((2*s^2)⁻¹)
    rw [hC0] at hh
    simpa only [sub_self] using hh
  have hcKsmall : cK =o[𝓝 0] (fun _ : E 2 => (1 : ℝ)) := by
    apply (isLittleO_const_iff one_ne_zero).mpr
    have hh := hKcont.tendsto.sub_const (s⁻¹ ^ 2)
    rw [hK0] at hh
    simpa only [sub_self] using hh
  have h0term := gaussianLocationScale_coord_sq_mul_isLittleO hcCsmall (0 : Fin 2)
  have h1term := gaussianLocationScale_coord_sq_mul_isLittleO hcKsmall (1 : Fin 2)
  have hadd := h0term.add h1term
  have hident : (fun h : E 2 => cC h*h 0^2 + cK h*h 1^2) =ᶠ[𝓝 0]
      (fun h => gaussianLocationScaleAuxB θ h -
        (h 0^2/(2*s^2) + h 1^2/s^2)) :=
    Eventually.of_forall (fun h => by
      dsimp [gaussianLocationScaleAuxB, gaussianLocationScaleAuxC,
        gaussianLocationScaleAuxK, gaussianLocationScaleAuxD,
        C, K, cC, cK]
      ring)
  have hout := hadd.congr' hident EventuallyEq.rfl
  simpa [s, gaussianLocationScaleAuxB, gaussianLocationScaleAuxC,
    gaussianLocationScaleAuxK, gaussianLocationScaleAuxD] using hout

private lemma gaussianLocationScaleAuxB0_isBigO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => h 0^2/(2*(θ 1)^2) + h 1^2/(θ 1)^2) =O[𝓝 0]
      (fun h => ‖h‖^2) := by
  let s : ℝ := θ 1
  have hs' : 0 < s := by exact hs
  have h0 := (gaussianLocationScale_coord_sq_isBigO_norm_sq (0 : Fin 2)).const_mul_left
    ((2*s^2)⁻¹)
  have h1 := (gaussianLocationScale_coord_sq_isBigO_norm_sq (1 : Fin 2)).const_mul_left
    (s⁻¹ ^ 2)
  have hadd := h0.add h1
  have hident : (fun h : E 2 => (2*s^2)⁻¹ * h 0^2 + s⁻¹^2 * h 1^2) =ᶠ[𝓝 0]
      (fun h => h 0^2/(2*s^2) + h 1^2/s^2) :=
    Eventually.of_forall (fun h => by
      field_simp [hs'.ne'])
  have hout := hadd.congr' hident EventuallyEq.rfl
  simpa [s] using hout

private lemma gaussianLocationScaleAuxB_isBigO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => gaussianLocationScaleAuxB θ h) =O[𝓝 0]
      (fun h => ‖h‖^2) := by
  have hrem := (gaussianLocationScaleAuxB_remainder_isLittleO θ hs).isBigO
  have hbase := gaussianLocationScaleAuxB0_isBigO θ hs
  have hadd := hrem.add hbase
  have hident : (fun h : E 2 => gaussianLocationScaleAuxB θ h -
      (h 0^2/(2*(θ 1)^2) + h 1^2/(θ 1)^2) +
      (h 0^2/(2*(θ 1)^2) + h 1^2/(θ 1)^2)) =ᶠ[𝓝 0]
      (fun h => gaussianLocationScaleAuxB θ h) :=
    Eventually.of_forall (fun h => by ring)
  exact hadd.congr' hident EventuallyEq.rfl

private lemma gaussianLocationScaleAux_one_minus_r_isBigO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => 1 - gaussianLocationScaleAuxR θ h) =O[𝓝 0]
      (fun h => ‖h‖^2) := by
  let s : ℝ := θ 1
  have hs' : 0 < s := by exact hs
  have hrem := (gaussianLocationScaleAuxR_remainder_isLittleO θ hs).isBigO
  have hbase := (gaussianLocationScale_coord_sq_isBigO_norm_sq (1 : Fin 2)).const_mul_left
    ((4*s^2)⁻¹)
  have hadd := hrem.add hbase
  have hident : (fun h : E 2 => 1 - gaussianLocationScaleAuxR θ h -
      h 1^2/(4*s^2) + (4*s^2)⁻¹*h 1^2) =ᶠ[𝓝 0]
      (fun h => 1 - gaussianLocationScaleAuxR θ h) :=
    Eventually.of_forall (fun h => by
      field_simp [hs'.ne']
      ring)
  have hout := hadd.congr' hident EventuallyEq.rfl
  simpa [s] using hout

private lemma gaussianLocationScaleAux_one_minus_e_isBigO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => 1 - gaussianLocationScaleAuxE θ h) =O[𝓝 0]
      (fun h => ‖h‖^2) := by
  let s : ℝ := θ 1
  let D : E 2 → ℝ := fun h => s^2 + (s+h 1)^2
  have hs' : 0 < s := by exact hs
  have hD0 : D 0 ≠ 0 := by
    dsimp [D]
    positivity
  have hDcont : ContinuousAt D 0 := by
    dsimp [D]
    fun_prop
  have hdcont : ContinuousAt (fun h : E 2 => (4*D h)⁻¹) 0 := by
    fun_prop (disch := aesop)
  have hrem := (gaussianLocationScaleAuxE_remainder_isLittleO θ hs).isBigO
  have ha := (gaussianLocationScale_coord_sq_isBigO_norm_sq (0 : Fin 2)).mul
      (gaussianLocationScale_continuousAt_isBigO_one hdcont)
  have hbase : (fun h : E 2 => h 0^2/(4*D h)) =O[𝓝 0]
      (fun h => ‖h‖^2) := by
    have hident : (fun h : E 2 => h 0^2 * (4*D h)⁻¹) =ᶠ[𝓝 0]
        (fun h => h 0^2/(4*D h)) :=
      Eventually.of_forall (fun h => by dsimp; ring)
    have hnorm : (fun h : E 2 => (‖h‖^2) * (1 : ℝ)) =ᶠ[𝓝 0]
        (fun h => ‖h‖^2) := Eventually.of_forall (fun h => by simp)
    exact ha.congr' hident hnorm
  have hadd := hrem.add hbase
  have hident : (fun h : E 2 =>
      1 - gaussianLocationScaleAuxE θ h - h 0^2/(4*D h) + h 0^2/(4*D h)) =ᶠ[𝓝 0]
      (fun h => 1 - gaussianLocationScaleAuxE θ h) :=
    Eventually.of_forall (fun h => by ring)
  have hout := hadd.congr' hident EventuallyEq.rfl
  simpa [s, D] using hout

private lemma gaussianLocationScaleAux_one_minus_overlap_isBigO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => 1 - gaussianLocationScaleAuxR θ h *
      gaussianLocationScaleAuxE θ h) =O[𝓝 0] (fun h => ‖h‖^2) := by
  have hR := gaussianLocationScaleAux_one_minus_r_isBigO θ hs
  have hE := gaussianLocationScaleAux_one_minus_e_isBigO θ hs
  have hRc : ContinuousAt (gaussianLocationScaleAuxR θ) 0 := by
    change ContinuousAt (fun h : E 2 => Real.sqrt
      (2 * θ 1 * (θ 1 + h 1) /
        ((θ 1)^2 + (θ 1 + h 1)^2))) 0
    fun_prop (disch := aesop)
  have hRmulE : (fun h : E 2 => gaussianLocationScaleAuxR θ h *
      (1 - gaussianLocationScaleAuxE θ h)) =O[𝓝 0]
      (fun h => ‖h‖^2) := by
    have hh := (gaussianLocationScale_continuousAt_isBigO_one hRc).mul hE
    have hnorm : (fun h : E 2 => (1 : ℝ) * ‖h‖^2) =ᶠ[𝓝 0]
        (fun h => ‖h‖^2) := Eventually.of_forall (fun h => by simp)
    exact hh.congr' EventuallyEq.rfl hnorm
  have hadd := hR.add hRmulE
  have hident : (fun h : E 2 => 1 - gaussianLocationScaleAuxR θ h +
      gaussianLocationScaleAuxR θ h * (1 - gaussianLocationScaleAuxE θ h)) =ᶠ[𝓝 0]
      (fun h => 1 - gaussianLocationScaleAuxR θ h *
        gaussianLocationScaleAuxE θ h) :=
    Eventually.of_forall (fun h => by ring)
  exact hadd.congr' hident EventuallyEq.rfl

private lemma gaussianLocationScaleAux_product_isLittleO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => (1 - gaussianLocationScaleAuxR θ h *
      gaussianLocationScaleAuxE θ h) * gaussianLocationScaleAuxB θ h) =o[𝓝 0]
      (fun h => ‖h‖^2) := by
  have hh := (gaussianLocationScaleAux_one_minus_overlap_isBigO θ hs).mul
      (gaussianLocationScaleAuxB_isBigO θ hs)
  exact hh.trans_isLittleO gaussianLocationScale_norm_sq_sq_isLittleO

private lemma gaussianLocationScaleAux_coefficient_isLittleO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => h 0^2 *
      (gaussianLocationScaleAuxR θ h / (2 * gaussianLocationScaleAuxD θ h) -
        (4*(θ 1)^2)⁻¹)) =o[𝓝 0] (fun h => ‖h‖^2) := by
  let s : ℝ := θ 1
  let c : E 2 → ℝ := fun h => gaussianLocationScaleAuxR θ h /
    (2 * gaussianLocationScaleAuxD θ h) - (4*s^2)⁻¹
  have hs' : 0 < s := by exact hs
  have hRc : ContinuousAt (gaussianLocationScaleAuxR θ) 0 := by
    change ContinuousAt (fun h : E 2 => Real.sqrt
      (2 * θ 1 * (θ 1 + h 1) /
        ((θ 1)^2 + (θ 1 + h 1)^2))) 0
    fun_prop (disch := aesop)
  have hcc : ContinuousAt c 0 := by
    change ContinuousAt (fun h : E 2 =>
      Real.sqrt (2 * θ 1 * (θ 1 + h 1) /
        ((θ 1)^2 + (θ 1 + h 1)^2)) /
        (2 * ((θ 1)^2 + (θ 1 + h 1)^2)) - (4*s^2)⁻¹) 0
    fun_prop (disch := aesop)
  have hR0 : gaussianLocationScaleAuxR θ 0 = 1 := by
    simp only [gaussianLocationScaleAuxR, gaussianLocationScaleAuxD,
      PiLp.zero_apply, add_zero]
    have he : 2 * θ 1 * θ 1 / (θ 1^2 + θ 1^2) = (1 : ℝ) := by
      field_simp [hs'.ne']
      ring
    rw [he]
    simp
  have hc0 : c 0 = 0 := by
    dsimp [c]
    rw [hR0]
    simp only [gaussianLocationScaleAuxD, PiLp.zero_apply, add_zero]
    field_simp [hs'.ne']
    ring
  have hcsmall : c =o[𝓝 0] (fun _ : E 2 => (1 : ℝ)) := by
    apply (isLittleO_const_iff one_ne_zero).mpr
    have hh := hcc.tendsto.sub_const ((0 : ℝ))
    rw [hc0] at hh
    simpa only [sub_zero] using hh
  have hh := gaussianLocationScale_coord_sq_mul_isLittleO hcsmall (0 : Fin 2)
  have hident : (fun h : E 2 => c h * h 0^2) =ᶠ[𝓝 0]
      (fun h => h 0^2 * (gaussianLocationScaleAuxR θ h /
        (2 * gaussianLocationScaleAuxD θ h) - (4*(θ 1)^2)⁻¹)) :=
    Eventually.of_forall (fun h => by dsimp [c]; ring)
  have hout := hh.congr' hident EventuallyEq.rfl
  simpa [s, c] using hout

private noncomputable def gaussianLocationScaleAuxQ (θ h : E 2) : ℝ :=
  2 * (1 - gaussianLocationScaleAuxR θ h * gaussianLocationScaleAuxE θ h) -
    gaussianLocationScaleAuxR θ h * gaussianLocationScaleAuxE θ h *
      gaussianLocationScaleAuxB θ h +
    (h 0^2/(4*(θ 1)^2) + h 1^2/(2*(θ 1)^2))

private lemma gaussianLocationScaleAuxQ_isLittleO (θ : E 2) (hs : 0 < θ 1) :
    (fun h : E 2 => gaussianLocationScaleAuxQ θ h) =o[𝓝 0]
      (fun h => ‖h‖^2) := by
  have hRc : ContinuousAt (gaussianLocationScaleAuxR θ) 0 := by
    change ContinuousAt (fun h : E 2 => Real.sqrt
      (2 * θ 1 * (θ 1 + h 1) /
        ((θ 1)^2 + (θ 1 + h 1)^2))) 0
    fun_prop (disch := aesop)
  have hRone := gaussianLocationScale_continuousAt_isBigO_one hRc
  have hroot := (gaussianLocationScaleAuxR_remainder_isLittleO θ hs).const_mul_left 2
  have hexp := gaussianLocationScaleAuxE_remainder_isLittleO θ hs
  have hexpR : (fun h : E 2 => gaussianLocationScaleAuxR θ h *
      (1 - gaussianLocationScaleAuxE θ h -
        h 0^2/(4*gaussianLocationScaleAuxD θ h))) =o[𝓝 0]
      (fun h => ‖h‖^2) := by
    have hh := hexp.mul_isBigO hRone
    have hnorm : (fun h : E 2 => ‖h‖^2 * (1 : ℝ)) =ᶠ[𝓝 0]
        (fun h => ‖h‖^2) := Eventually.of_forall (fun h => by simp)
    have hcomm : (fun h : E 2 =>
        (1 - gaussianLocationScaleAuxE θ h -
          h 0^2/(4*gaussianLocationScaleAuxD θ h)) *
            gaussianLocationScaleAuxR θ h) =ᶠ[𝓝 0]
        (fun h => gaussianLocationScaleAuxR θ h *
          (1 - gaussianLocationScaleAuxE θ h -
            h 0^2/(4*gaussianLocationScaleAuxD θ h))) :=
      Eventually.of_forall (fun h => by ring)
    exact hh.congr' hcomm hnorm
  have hexpR' := hexpR.const_mul_left 2
  have hcoef := gaussianLocationScaleAux_coefficient_isLittleO θ hs
  have hB := (gaussianLocationScaleAuxB_remainder_isLittleO θ hs).neg_left
  have hprod := gaussianLocationScaleAux_product_isLittleO θ hs
  have hsum := hroot.add hexpR'
  have hsum := hsum.add hcoef
  have hsum := hsum.add hB
  have hsum := hsum.add hprod
  have hident : (fun h : E 2 =>
      2 * (1 - gaussianLocationScaleAuxR θ h - h 1^2/(4*(θ 1)^2)) +
      2 * (gaussianLocationScaleAuxR θ h *
        (1 - gaussianLocationScaleAuxE θ h -
          h 0^2/(4*gaussianLocationScaleAuxD θ h))) +
      h 0^2 * (gaussianLocationScaleAuxR θ h /
        (2 * gaussianLocationScaleAuxD θ h) - (4*(θ 1)^2)⁻¹) +
      -(gaussianLocationScaleAuxB θ h -
        (h 0^2/(2*(θ 1)^2) + h 1^2/(θ 1)^2)) +
      (1 - gaussianLocationScaleAuxR θ h *
        gaussianLocationScaleAuxE θ h) * gaussianLocationScaleAuxB θ h) =ᶠ[𝓝 0]
      (fun h => gaussianLocationScaleAuxQ θ h) :=
    Eventually.of_forall (fun h => by
      dsimp [gaussianLocationScaleAuxQ]
      ring)
  exact hsum.congr' hident EventuallyEq.rfl

theorem gaussianLocationScaleScore_nuisance (zα : ℝ) (hσ : 0 < σ) (x : ℝ) :
    σ * ((gaussianLocationScaleScore μ σ hσ).toFun x 1 -
      zα * (gaussianLocationScaleScore μ σ hσ).toFun x 0) =
      gaussianQuantileNuisance zα (gaussianLocationScaleStandardize μ σ x) := by
  have hs := gaussianLocationScaleScore_coordinates (μ := μ) (σ := σ) hσ x
  rw [hs.1, hs.2]
  unfold gaussianQuantileNuisance gaussianLocationScaleStandardize
  field_simp [hσ.ne']

theorem gaussianQuantileResidual_centered_difference (zα a : ℝ) :
    ∫ z, gaussianQuantileResidual zα a z ∂gaussianReal 0 1 = 0 := by
  unfold gaussianQuantileResidual
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hz2 : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
    have hh := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2).integrable_norm_pow'
    convert hh using 1
    ext z
    simp [Real.norm_eq_abs, sq_abs]
  have hH : Integrable (fun z : ℝ => gaussianQuantileNuisance zα z)
      (gaussianReal 0 1) := by
    unfold gaussianQuantileNuisance
    exact (hz2.sub (integrable_const _)).sub (hz.const_mul zα)
  rw [integral_sub hz (hH.const_mul a), integral_const_mul,
    gaussianQuantileNuisance_centered, mul_zero]
  simp

theorem gaussianLocationScaleSqrtMap_remainder_isLittleO {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    (fun h : E 2 =>
      ‖gaussianLocationScaleSqrtMap (θ + h) - gaussianLocationScaleSqrtMap θ -
        gaussianLocationScaleSqrtDerivative hθ h‖ ^ 2) =o[𝓝 0]
      (fun h => ‖h‖ ^ 2) := by
  have hs : 0 < θ 1 := by exact hθ
  have hθh_event : ∀ᶠ h : E 2 in 𝓝 0,
      θ + h ∈ gaussianLocationScaleParameterDomain := by
    have hst : ContinuousAt (fun h : E 2 => (θ + h) 1) 0 := by
      fun_prop
    have he := hst.tendsto.eventually (Ioi_mem_nhds (by simpa using hs))
    simpa [gaussianLocationScaleParameterDomain, PiLp.add_apply] using he
  have hEq : (fun h : E 2 =>
      ‖gaussianLocationScaleSqrtMap (θ + h) - gaussianLocationScaleSqrtMap θ -
        gaussianLocationScaleSqrtDerivative hθ h‖ ^ 2) =ᶠ[𝓝 0]
      (fun h => gaussianLocationScaleAuxQ θ h) := by
    filter_upwards [hθh_event] with h hθh
    rw [gaussianLocationScaleSqrtMap_remainder_sq hθ h hθh,
      gaussianLocationScaleOverlapFactor_aux_eq,
      gaussianLocationScaleOverlapCross_aux_eq hθ]
    dsimp [gaussianLocationScaleAuxQ]
    ring
  have hEq' : (fun h : E 2 => gaussianLocationScaleAuxQ θ h) =ᶠ[𝓝 0]
      (fun h =>
        ‖gaussianLocationScaleSqrtMap (θ + h) - gaussianLocationScaleSqrtMap θ -
          gaussianLocationScaleSqrtDerivative hθ h‖ ^ 2) :=
    hEq.mono fun h hh => hh.symm
  exact (gaussianLocationScaleAuxQ_isLittleO θ hs).congr' hEq' EventuallyEq.rfl

theorem gaussianLocationScaleSqrtMap_hasFDerivAt {θ : E 2}
    (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    HasFDerivAt gaussianLocationScaleSqrtMap
      (gaussianLocationScaleSqrtDerivative hθ) θ := by
  rw [hasFDerivAt_iff_squared_l2_remainder]
  exact gaussianLocationScaleSqrtMap_remainder_isLittleO hθ

private theorem gaussianLocationScaleSqrtDerivative'_cross_continuousOn
    {θ h : E 2} (hθ : θ ∈ gaussianLocationScaleParameterDomain) :
    ContinuousOn (fun η : E 2 =>
      ⟪gaussianLocationScaleSqrtDerivative' η h,
        gaussianLocationScaleSqrtDerivative' θ h⟫)
      gaussianLocationScaleParameterDomain := by
  let U := gaussianLocationScaleParameterDomain
  have hK : ContDiffOn ℝ ∞ (fun η : E 2 =>
      gaussianLocationScaleSqrtMap_inner_kernel θ η h) U := by
    have hc : ContDiffOn ℝ ∞
        (fun η : E 2 => (θ, η, h)) U := by fun_prop
    have hm : Set.MapsTo (fun η : E 2 => (θ, η, h)) U
        (gaussianLocationScaleParameterDomain ×ˢ
          gaussianLocationScaleParameterDomain ×ˢ Set.univ) := by
      intro η hη
      exact ⟨hθ, hη, Set.mem_univ _⟩
    simpa [Function.comp_def] using
      gaussianLocationScaleSqrtMap_inner_kernel_contDiffOn.comp hc hm
  have hfd : ContDiffOn ℝ 0 (fderiv ℝ (fun η : E 2 =>
      gaussianLocationScaleSqrtMap_inner_kernel θ η h)) U :=
    hK.fderiv_of_isOpen gaussianLocationScaleParameterDomain_isOpen (by norm_num)
  have hEval : ContinuousOn (fun η : E 2 =>
      fderiv ℝ (fun y : E 2 =>
        gaussianLocationScaleSqrtMap_inner_kernel θ y h) η h) U :=
    hfd.continuousOn.clm_apply continuousOn_const
  apply hEval.congr
  intro η hη
  have heq : (fun y : E 2 =>
      ⟪gaussianLocationScaleSqrtMap y,
        gaussianLocationScaleSqrtDerivative' θ h⟫) =ᶠ[𝓝 η]
      (fun y : E 2 => gaussianLocationScaleSqrtMap_inner_kernel θ y h) := by
    filter_upwards [gaussianLocationScaleParameterDomain_isOpen.mem_nhds hη] with y hy
    rw [gaussianLocationScaleSqrtDerivative'_eq hθ]
    simpa [gaussianLocationScaleSqrtMap_inner_kernel] using
      gaussianLocationScaleSqrtMap_inner_derivative hθ hy h
  have hfd_eq : fderiv ℝ (fun y : E 2 =>
      ⟪gaussianLocationScaleSqrtMap y,
        gaussianLocationScaleSqrtDerivative' θ h⟫) η =
      fderiv ℝ (fun y : E 2 =>
        gaussianLocationScaleSqrtMap_inner_kernel θ y h) η :=
    heq.fderiv_eq
  have hinner := fderiv_inner_apply ℝ
    (gaussianLocationScaleSqrtMap_hasFDerivAt hη).differentiableAt
    (differentiableAt_const (gaussianLocationScaleSqrtDerivative' θ h)) h
  rw [hfd_eq] at hinner
  have hzero : fderiv ℝ
      (fun x : E 2 => (gaussianLocationScaleSqrtDerivative' θ) h) η = 0 := by
    exact (hasFDerivAt_const (𝕜 := ℝ)
      ((gaussianLocationScaleSqrtDerivative' θ) h) η).fderiv
  rw [hzero, zero_apply, inner_zero_right, zero_add] at hinner
  rw [gaussianLocationScaleSqrtDerivative'_eq hθ] at hinner
  dsimp only
  change ⟪gaussianLocationScaleSqrtDerivative' η h,
      gaussianLocationScaleSqrtDerivative' θ h⟫ =
    fderiv ℝ (fun y : E 2 =>
      gaussianLocationScaleSqrtMap_inner_kernel θ y h) η h
  rw [gaussianLocationScaleSqrtDerivative'_eq hη,
    gaussianLocationScaleSqrtDerivative'_eq hθ]
  simpa only [fderiv_const, zero_apply, inner_zero_left,
    zero_add, (gaussianLocationScaleSqrtMap_hasFDerivAt hη).fderiv] using hinner.symm

private theorem gaussianLocationScaleSqrtDerivative'_apply_continuousOn
    {h : E 2} :
    ContinuousOn (fun θ : E 2 =>
      gaussianLocationScaleSqrtDerivative' θ h) gaussianLocationScaleParameterDomain := by
  intro θ hθ
  let q : E 2 → ℝ := fun η =>
    (1 / 4 : ℝ) * ((η 1)⁻¹ ^ 2 * h 0 ^ 2 +
      2 * (η 1)⁻¹ ^ 2 * h 1 ^ 2)
  have hq : ContinuousAt q θ := by
    dsimp [q]
    have hs : θ 1 ≠ 0 := ne_of_gt hθ
    fun_prop
  have hnorm : ContinuousWithinAt (fun η : E 2 =>
      ‖gaussianLocationScaleSqrtDerivative' η h‖ ^ 2)
      gaussianLocationScaleParameterDomain θ := by
    apply hq.continuousWithinAt.congr
    · intro η hη
      rw [gaussianLocationScaleSqrtDerivative'_eq hη]
      simpa [q] using gaussianLocationScaleSqrtDerivative_norm_sq hη h
    · rw [gaussianLocationScaleSqrtDerivative'_eq hθ]
      simpa [q] using gaussianLocationScaleSqrtDerivative_norm_sq hθ h
  have hcross : ContinuousWithinAt (fun η : E 2 =>
      ⟪gaussianLocationScaleSqrtDerivative' η h,
        gaussianLocationScaleSqrtDerivative' θ h⟫)
      gaussianLocationScaleParameterDomain θ :=
    (gaussianLocationScaleSqrtDerivative'_cross_continuousOn
      (θ := θ) (h := h) hθ).continuousWithinAt hθ
  have hconst : ContinuousWithinAt (fun _ : E 2 =>
      ‖gaussianLocationScaleSqrtDerivative' θ h‖ ^ 2)
      gaussianLocationScaleParameterDomain θ := continuousAt_const.continuousWithinAt
  have hqdiff : ContinuousWithinAt (fun η : E 2 =>
      ‖gaussianLocationScaleSqrtDerivative' η h‖ ^ 2 -
        2 * ⟪gaussianLocationScaleSqrtDerivative' η h,
          gaussianLocationScaleSqrtDerivative' θ h⟫ +
        ‖gaussianLocationScaleSqrtDerivative' θ h‖ ^ 2)
      gaussianLocationScaleParameterDomain θ :=
    (hnorm.sub (hcross.const_mul 2)).add hconst
  have hsq_eq (η : E 2) (hη : η ∈ gaussianLocationScaleParameterDomain) :
      ‖gaussianLocationScaleSqrtDerivative' η h -
          gaussianLocationScaleSqrtDerivative' θ h‖ ^ 2 =
        ‖gaussianLocationScaleSqrtDerivative' η h‖ ^ 2 -
          2 * ⟪gaussianLocationScaleSqrtDerivative' η h,
            gaussianLocationScaleSqrtDerivative' θ h⟫ +
          ‖gaussianLocationScaleSqrtDerivative' θ h‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have hsqcont : ContinuousWithinAt (fun η : E 2 =>
      ‖gaussianLocationScaleSqrtDerivative' η h -
          gaussianLocationScaleSqrtDerivative' θ h‖ ^ 2)
      gaussianLocationScaleParameterDomain θ :=
    hqdiff.congr hsq_eq (hsq_eq θ hθ)
  have hzero :
      (‖gaussianLocationScaleSqrtDerivative' θ h -
          gaussianLocationScaleSqrtDerivative' θ h‖ ^ 2) = 0 := by simp
  have hsq_tendsto : Tendsto (fun η : E 2 =>
      ‖gaussianLocationScaleSqrtDerivative' η h -
          gaussianLocationScaleSqrtDerivative' θ h‖ ^ 2)
      (𝓝[gaussianLocationScaleParameterDomain] θ) (𝓝 0) := by
    simpa [hzero] using hsqcont.tendsto
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_tendsto.sqrt

private theorem gaussianLocationScaleSqrtMap_contDiffOn :
    ContDiffOn ℝ 1 gaussianLocationScaleSqrtMap
      gaussianLocationScaleParameterDomain := by
  apply (contDiffOn_succ_iff_fderiv_of_isOpen
    (n := 0) gaussianLocationScaleParameterDomain_isOpen).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    exact (gaussianLocationScaleSqrtMap_hasFDerivAt hθ).differentiableAt.differentiableWithinAt
  · intro h
    exact False.elim (by simpa using h)
  · rw [contDiffOn_zero]
    apply continuousOn_clm_apply.mpr
    intro h
    apply gaussianLocationScaleSqrtDerivative'_apply_continuousOn.congr
    intro θ hθ
    change fderiv ℝ gaussianLocationScaleSqrtMap θ h =
      gaussianLocationScaleSqrtDerivative' θ h
    rw [(gaussianLocationScaleSqrtMap_hasFDerivAt hθ).fderiv,
      gaussianLocationScaleSqrtDerivative'_eq hθ]

noncomputable def gaussianLocationScaleDQM :
    DQMDensityModel gaussianLocationScaleReference
      gaussianLocationScaleParameterDomain where
  open_domain := gaussianLocationScaleParameterDomain_isOpen
  density := gaussianLocationScaleDensity
  measurable_density := by
    intro θ
    exact (gaussianLocationScaleDensity_measurable θ.val).aemeasurable
  probability := by
    intro θ
    rw [gaussianLocationScaleDensity_law θ.property]
    infer_instance
  score := by
    intro θ
    exact gaussianLocationScaleDensityScore θ.property
  sqrtDensityMap := gaussianLocationScaleSqrtMap
  sqrtDensityMap_eq := by
    intro θ
    exact gaussianLocationScaleSqrtMap_coe θ.property
  derivative := by
    intro θ
    exact gaussianLocationScaleSqrtDerivative θ.property
  dqm := by
    intro θ
    exact gaussianLocationScaleSqrtMap_hasFDerivAt θ.property
  derivative_eq := by
    intro θ h
    filter_upwards [gaussianLocationScaleSqrtDerivative_coe θ.property h] with x hx
    rw [hx]
    change (1 / 2 : ℝ) * Real.sqrt (gaussianLocationScalePDF θ.val x) *
        ⟪(gaussianLocationScaleScore (θ.val 0) (θ.val 1) θ.property).toFun x, h⟫ =
      (1 / 2 : ℝ) *
        ⟪(gaussianLocationScaleScore (θ.val 0) (θ.val 1) θ.property).toFun x, h⟫ *
          Real.sqrt (gaussianLocationScalePDF θ.val x)
    ring

theorem gaussianLocationScaleDQM_densityL1_contDiffOn :
    ContDiffOn ℝ 1 (gaussianLocationScaleDQM).densityL1Map
      gaussianLocationScaleParameterDomain := by
  change ContDiffOn ℝ 1 (fun θ : E 2 => l2MultiplyL1
    (gaussianLocationScaleSqrtMap θ) (gaussianLocationScaleSqrtMap θ))
    gaussianLocationScaleParameterDomain
  apply l2MultiplyL1.isBoundedBilinearMap.contDiff.contDiffOn.comp
    (gaussianLocationScaleSqrtMap_contDiffOn.prodMk
      gaussianLocationScaleSqrtMap_contDiffOn)
  intro θ hθ
  exact Set.mem_univ _

theorem gaussianLocationScaleDQM_law (θ : gaussianLocationScaleParameterDomain) :
    gaussianLocationScaleReference.withDensity
        (fun x => (gaussianLocationScaleDQM.density θ.val x : ENNReal)) =
      gaussianLocationScaleLaw (θ.val 0) (θ.val 1) :=
  gaussianLocationScaleDensity_law θ.property

theorem gaussianLocationScaleDQM_score (θ : gaussianLocationScaleParameterDomain) :
    gaussianLocationScaleDQM.score θ =
      gaussianLocationScaleDensityScore θ.property := rfl

theorem gaussianLocationScaleDQM_fisher (θ : gaussianLocationScaleParameterDomain) :
    fisherInformation (gaussianLocationScaleDQM.score θ) =
      gaussianLocationScaleFisherOperator (θ.val 1) := by
  apply selfAdjoint_eq_of_quadratic_eq
    (fisherInformation_selfAdjoint _) (gaussianLocationScaleFisherOperator_selfAdjoint _)
  intro h
  have hs : 0 < θ.val 1 := by exact θ.property
  rw [fisherInformation_quadratic]
  change (∫ x, ⟪(gaussianLocationScaleScore (θ.val 0) (θ.val 1) hs).toFun x, h⟫ ^ 2
      ∂gaussianLocationScaleReference.withDensity
        (fun x => (gaussianLocationScaleDensity θ.val x : ENNReal))) = _
  rw [gaussianLocationScaleDensity_law hs]
  calc
    _ = ⟪h, fisherInformation
        (gaussianLocationScaleScore (θ.val 0) (θ.val 1) hs) h⟫ := by
      rw [fisherInformation_quadratic]
    _ = (θ.val 1)⁻¹ ^ 2 * h 0 ^ 2 +
        2 * (θ.val 1)⁻¹ ^ 2 * h 1 ^ 2 :=
      gaussianLocationScaleScore_fisher_quadratic _ _ hs h
    _ = ⟪h, gaussianLocationScaleFisherOperator (θ.val 1) h⟫ :=
      (gaussianLocationScaleFisherOperator_quadratic _ _).symm

theorem gaussianLocationScaleFisherOperator_matrix (σ : ℝ) :
    operatorMatrix 2 (gaussianLocationScaleFisherOperator σ) =
      Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then σ⁻¹ ^ 2 else 2 * σ⁻¹ ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    rw [operatorMatrix_apply, gaussianLocationScaleFisherOperator_apply]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right]

theorem gaussianLocationScaleDQM_fisher_posDef
    (θ : gaussianLocationScaleParameterDomain) :
    (operatorMatrix 2 (fisherInformation (gaussianLocationScaleDQM.score θ))).PosDef := by
  rw [gaussianLocationScaleDQM_fisher, gaussianLocationScaleFisherOperator_matrix]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact sq_pos_of_pos (inv_pos.mpr θ.property)
  · exact mul_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr θ.property))



open Set

/-! The specified bounded scale-identifying tail statistic in the Gaussian
quantile proof. These are moments of the actual law, rather than supplied
regularity certificates. -/

/-- Symmetric tail indicator, retaining the manuscript's closed endpoints. -/
def gaussianTailIndicator (c z : ℝ) : ℝ := if c ≤ |z| then 1 else 0

theorem gaussianTailIndicator_measurable (c : ℝ) : Measurable (gaussianTailIndicator c) := by
  unfold gaussianTailIndicator
  exact measurable_const.ite (measurableSet_le measurable_const (by simpa only [Real.norm_eq_abs] using (continuous_norm (E := ℝ)).measurable)) measurable_const

theorem gaussianTailIndicator_firstMoment (c : ℝ) :
    (∫ z, gaussianTailIndicator c z*z ∂gaussianReal 0 1) = 0 := by
  let f : ℝ → ℝ := fun z => gaussianTailIndicator c z*z
  have hf : AEStronglyMeasurable f ((gaussianReal 0 1).map (fun z : ℝ => -z)) :=
    ((gaussianTailIndicator_measurable c).mul measurable_id).aestronglyMeasurable
  have he := integral_map (μ := gaussianReal 0 1) (φ := fun z : ℝ => -z)
    (by fun_prop) hf
  rw [gaussianReal_map_neg, neg_zero] at he
  have hneg : (fun z : ℝ => f (-z)) = fun z => -f z := by
    funext z
    simp only [f, gaussianTailIndicator, abs_neg]
    split_ifs <;> simp
  rw [hneg, integral_neg] at he
  change (∫ z, gaussianTailIndicator c z*z ∂gaussianReal 0 1) =
    -(∫ z, gaussianTailIndicator c z*z ∂gaussianReal 0 1) at he
  linarith

/-- Exact centered second tail moment, at every positive threshold. -/
theorem gaussianTailIndicator_secondMoment {c : ℝ} (hc : 0 < c) :
    (∫ z, gaussianTailIndicator c z*(z^2-1) ∂gaussianReal 0 1) =
      2*c*gaussianPDFReal 0 1 c := by
  have hz : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hzi : Integrable (fun z : ℝ => z^2-1) (gaussianReal 0 1) := hz.sub (integrable_const 1)
  have htotal : (∫ z : ℝ, z^2-1 ∂gaussianReal 0 1) = 0 := by
    have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    have hv' := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2)
    rw [variance_id_gaussianReal] at hv'
    change (1 : ℝ) = (∫ z : ℝ, z^2 ∂gaussianReal 0 1)-(∫ z : ℝ, z ∂gaussianReal 0 1)^2 at hv'
    simp only [integral_id_gaussianReal, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at hv'
    have hv : (∫ z : ℝ, z^2 ∂gaussianReal 0 1) = 1 := hv'.symm
    rw [integral_sub hz (integrable_const 1), hv]
    simp
  have hi : (∫ z in Ioo (-c) c, z^2-1 ∂gaussianReal 0 1) =
      -2*c*gaussianPDFReal 0 1 c := by
    rw [standardNormal_setIntegral _ measurableSet_Ioo]
    have he (z : ℝ) : gaussianPDFReal 0 1 z*(z^2-1) =
        z^2*gaussianPDFReal 0 1 z-gaussianPDFReal 0 1 z := by ring
    simp_rw [he]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -c ≤ c by linarith),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun z : ℝ => z^2*gaussianPDFReal 0 1 z)).intervalIntegrable _ _)
        (continuous_standardNormalPDF.intervalIntegrable _ _),
      standardNormalPDF_interval_secondMoment]
    simp [gaussianPDFReal_def]
    ring
  have he (z : ℝ) : gaussianTailIndicator c z*(z^2-1) =
      (z^2-1)-(Ioo (-c) c).indicator (fun z : ℝ => z^2-1) z := by
    unfold gaussianTailIndicator
    have h : c ≤ |z| ↔ z ∉ Ioo (-c) c := by
      rw [← not_lt, abs_lt]
      rfl
    by_cases ht : c ≤ |z|
    · rw [ite_eq_left ht, Set.indicator_of_notMem (h.mp ht)]
      ring
    · have hm : z ∈ Ioo (-c) c := by simpa only [h, not_not] using ht
      rw [ite_eq_right ht, Set.indicator_of_mem hm]
      ring
  simp_rw [he]
  rw [integral_sub hzi (hzi.indicator measurableSet_Ioo),
    integral_indicator measurableSet_Ioo, htotal, hi]
  ring

def gaussianLocationScaleTailStatistic (μ σ c : ℝ) : UnitDiameterStatistic ℝ ℝ where
  toFun x := gaussianTailIndicator c (gaussianLocationScaleStandardize μ σ x)
  measurable_toFun := (gaussianTailIndicator_measurable c).comp
    (gaussianLocationScaleStandardize_measurable μ σ)
  diameter_le := by
    intro x y
    simp only [gaussianTailIndicator]
    split_ifs <;> norm_num

theorem gaussianLocationScaleTailStatistic_eq {μ σ c : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (gaussianLocationScaleTailStatistic μ σ c).toFun x =
      if c*σ ≤ |x-μ| then 1 else 0 := by
  change (if c ≤ |(x-μ)/σ| then (1 : ℝ) else 0) = _
  simp only [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]



/-- Both coordinates of the specified statistic's actual mean derivative. -/
theorem gaussianLocationScaleTail_scoreCoordinate {μ σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (j : Fin 2) :
    (∫ x, (gaussianLocationScaleTailStatistic μ σ c).toFun x*
      gaussianLocationScaleCoordinate μ σ j x ∂gaussianLocationScaleLaw μ σ) =
      if j = 0 then 0 else (2*c*gaussianPDFReal 0 1 c)/σ := by
  have hstd := gaussianLocationScaleStandardize_hasLaw μ σ hσ
  have h0 := hstd.integral_comp (f := fun z => gaussianTailIndicator c z*z)
    ((gaussianTailIndicator_measurable c).mul measurable_id).aestronglyMeasurable
  have h1 := hstd.integral_comp (f := fun z => gaussianTailIndicator c z*(z^2-1))
    ((gaussianTailIndicator_measurable c).mul (measurable_id.pow_const 2 |>.sub measurable_const)).aestronglyMeasurable
  simp only [Function.comp_def] at h0 h1
  fin_cases j
  · change (∫ x, gaussianTailIndicator c (gaussianLocationScaleStandardize μ σ x)*
      (σ⁻¹*gaussianLocationScaleStandardize μ σ x) ∂gaussianLocationScaleLaw μ σ) = 0
    have he (x : ℝ) : gaussianTailIndicator c (gaussianLocationScaleStandardize μ σ x)*
        (σ⁻¹*gaussianLocationScaleStandardize μ σ x) =
        σ⁻¹*(gaussianTailIndicator c (gaussianLocationScaleStandardize μ σ x)*
          gaussianLocationScaleStandardize μ σ x) := by ring
    simp_rw [he]
    rw [integral_const_mul, h0, gaussianTailIndicator_firstMoment, mul_zero]
  · change (∫ x, gaussianTailIndicator c (gaussianLocationScaleStandardize μ σ x)*
      (σ⁻¹*(gaussianLocationScaleStandardize μ σ x^2-1)) ∂gaussianLocationScaleLaw μ σ) =
        (2*c*gaussianPDFReal 0 1 c)/σ
    have he (x : ℝ) : gaussianTailIndicator c (gaussianLocationScaleStandardize μ σ x)*
        (σ⁻¹*(gaussianLocationScaleStandardize μ σ x^2-1)) =
        σ⁻¹*(gaussianTailIndicator c (gaussianLocationScaleStandardize μ σ x)*
          (gaussianLocationScaleStandardize μ σ x^2-1)) := by ring
    simp_rw [he]
    rw [integral_const_mul, h1, gaussianTailIndicator_secondMoment hc]
    ring

end FormalDP
