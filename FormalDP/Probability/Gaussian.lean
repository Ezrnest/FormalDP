import Mathlib.Probability.Distributions.Gaussian.Fernique
import FormalDP.LinearAlgebra.Euclidean
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Probability / Gaussian

Coordinate Gaussian laws admit explicit moment, scaling and translation formulas.
-/

section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {d : ℕ}
/-- The coordinate map with Mathlib's standard measurable structures. -/
def euclideanCoordinateEquiv (d : ℕ) : (Fin d → ℝ) ≃ᵐ E d :=
  MeasurableEquiv.toLp 2 (Fin d → ℝ)

/-- Gaussian vector with independent coordinates of common variance v and mean μ. -/
def coordinateGaussian (μ : E d) (v : ℝ≥0) : Measure (E d) :=
  (Measure.pi (fun i => gaussianReal (μ i) v)).map (euclideanCoordinateEquiv d)

instance coordinateGaussian_isProbability (μ : E d) (v : ℝ≥0) :
    IsProbabilityMeasure (coordinateGaussian μ v) := by
  unfold coordinateGaussian
  exact Measure.isProbabilityMeasure_map (euclideanCoordinateEquiv d).measurable.aemeasurable

/-- Dimension zero contains just one output, at every variance including zero. -/
theorem coordinateGaussian_zero_dim (μ : E 0) (v : ℝ≥0) :
    coordinateGaussian μ v = Measure.dirac μ := by
  unfold coordinateGaussian
  rw [Measure.pi_of_empty _ (WithLp.ofLp μ), Measure.map_dirac'
    (euclideanCoordinateEquiv 0).measurable]
  rfl
end FormalDP
end

end

section

/-! Translation and degenerate variance for the independent-coordinate Gaussian law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace FormalDP
variable {d : ℕ}

theorem coordinateGaussian_map_add (μ b : E d) (v : ℝ≥0) :
    (coordinateGaussian μ v).map (fun x => x + b) = coordinateGaussian (μ + b) v := by
  classical
  have hp := Measure.pi_map_pi (μ := fun i : Fin d => gaussianReal (μ i) v)
    (f := fun i x => x + b i) (fun _ => (measurable_id.add measurable_const).aemeasurable)
  simp only [gaussianReal_map_add_const] at hp
  unfold coordinateGaussian
  rw [Measure.map_map (by fun_prop) (euclideanCoordinateEquiv d).measurable]
  change _ = (Measure.pi (fun i => gaussianReal (μ i + b i) v)).map (euclideanCoordinateEquiv d)
  rw [← hp, Measure.map_map (euclideanCoordinateEquiv d).measurable (by fun_prop)]
  rfl

theorem coordinateGaussian_eq_add_noise (μ : E d) (v : ℝ≥0) :
    coordinateGaussian μ v = (coordinateGaussian (0 : E d) v).map (fun z => μ + z) := by
  simpa only [zero_add, add_zero, add_comm] using (coordinateGaussian_map_add 0 μ v).symm

theorem coordinateGaussian_zero_variance (μ : E d) :
    coordinateGaussian μ 0 = Measure.dirac μ := by
  classical
  have hp : Measure.pi (fun i : Fin d => gaussianReal (μ i) 0) =
      Measure.dirac (WithLp.ofLp μ) := by
    simp only [gaussianReal_zero_var]
    apply Measure.pi_eq
    intro s hs
    simp [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs _),
      Set.indicator, Set.mem_pi, Finset.prod_ite_zero]
  unfold coordinateGaussian
  rw [hp, Measure.map_dirac' (euclideanCoordinateEquiv d).measurable]
  rfl
end FormalDP
end

end

section

/-! Moments of the actual independent-coordinate Gaussian noise used by the mechanism.
Homogeneity supplies finite dimension-dependent constants, without a separate Gaussian law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {p : ℕ}

/-- All finite moments of the mechanism's Euclidean Gaussian law exist, including
zero variance and zero dimension. -/
theorem coordinateGaussian_memLp (m : E p) (v : ℝ≥0) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (fun z : E p => z) q (coordinateGaussian m v) := by
  let P := Measure.pi (fun i : Fin p => gaussianReal (m i) v)
  have hc (i : Fin p) : MemLp (fun z : Fin p → ℝ => z i) q P := by
    exact (memLp_id_gaussianReal' q hq).comp_measurePreserving
      (measurePreserving_eval (fun i : Fin p => gaussianReal (m i) v) i)
  have hs : MemLp (fun z : Fin p → ℝ =>
      ∑ i : Fin p, z i • EuclideanSpace.basisFun (Fin p) ℝ i) q P :=
    memLp_finsetSum _ (fun i _ => (hc i).continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin p) ℝ i)))
  rw [coordinateGaussian, memLp_map_measure_iff (by fun_prop)
    (euclideanCoordinateEquiv p).measurable.aemeasurable]
  convert hs using 1
  funext z
  apply PiLp.ext
  intro i
  simp [euclideanCoordinateEquiv, EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- Scalar scaling keeps exactly the Gaussian law used for the private release. -/
theorem coordinateGaussian_map_smul (m : E p) (v : ℝ≥0) (c : ℝ) :
    (coordinateGaussian m v).map (fun z => c • z) =
      coordinateGaussian (c • m) (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
  classical
  have hp := Measure.pi_map_pi (μ := fun i : Fin p => gaussianReal (m i) v)
    (f := fun _ x => c * x) (fun _ => (measurable_const.mul measurable_id).aemeasurable)
  simp only [gaussianReal_map_const_mul] at hp
  unfold coordinateGaussian
  rw [Measure.map_map (by fun_prop) (euclideanCoordinateEquiv p).measurable]
  change _ = (Measure.pi (fun i => gaussianReal (c * m i) (NNReal.mk (c ^ 2) (sq_nonneg c) * v))).map _
  rw [← hp, Measure.map_map (euclideanCoordinateEquiv p).measurable (by fun_prop)]
  rfl

/-- Centered noise is a scaled standard coordinate Gaussian, also at variance zero. -/
theorem coordinateGaussian_zero_eq_scaled (v : ℝ≥0) :
    coordinateGaussian (0 : E p) v =
      (coordinateGaussian (0 : E p) 1).map (fun z => Real.sqrt (v : ℝ) • z) := by
  rw [coordinateGaussian_map_smul, smul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mk, mul_one]
  exact (Real.sq_sqrt (NNReal.coe_nonneg v)).symm

/-- Every even norm moment has the exact variance homogeneity. -/
theorem coordinateGaussian_even_moment (v : ℝ≥0) (k : ℕ) :
    (∫ z : E p, ‖z‖ ^ (2 * k) ∂coordinateGaussian 0 v) =
      (v : ℝ) ^ k * (∫ z : E p, ‖z‖ ^ (2 * k) ∂coordinateGaussian 0 1) := by
  rw [coordinateGaussian_zero_eq_scaled,
    integral_map (by fun_prop) (by fun_prop)]
  have he : Real.sqrt (v : ℝ) ^ (2 * k) = (v : ℝ) ^ k := by
    rw [pow_mul]
    exact congrArg (fun t : ℝ => t ^ k) (Real.sq_sqrt (NNReal.coe_nonneg v))
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, he]
  exact integral_const_mul ((v : ℝ) ^ k) (fun z : E p => ‖z‖ ^ (2 * k))
/-- Finite, nonnegative constants control the actual Gaussian second and fourth
moments at every variance. The constants depend only on the fixed output dimension. -/
theorem coordinateGaussian_second_fourth_moments :
    ∃ C₂ C₄ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₄ ∧ ∀ v : ℝ≥0,
      Integrable (fun z : E p => ‖z‖ ^ 2) (coordinateGaussian 0 v) ∧
      Integrable (fun z : E p => ‖z‖ ^ 4) (coordinateGaussian 0 v) ∧
      (∫ z : E p, ‖z‖ ^ 2 ∂coordinateGaussian 0 v) = C₂ * v ∧
      (∫ z : E p, ‖z‖ ^ 4 ∂coordinateGaussian 0 v) = C₄ * (v : ℝ) ^ 2 := by
  refine ⟨∫ z : E p, ‖z‖ ^ 2 ∂coordinateGaussian 0 1,
    ∫ z : E p, ‖z‖ ^ 4 ∂coordinateGaussian 0 1,
    integral_nonneg (fun z => sq_nonneg _), integral_nonneg (fun z => by positivity), ?_⟩
  intro v
  refine ⟨(coordinateGaussian_memLp (0 : E p) v 2 (by norm_num)).integrable_norm_pow',
    (coordinateGaussian_memLp (0 : E p) v 4 (by norm_num)).integrable_norm_pow', ?_, ?_⟩
  · simpa only [show (2 * 1 : ℕ) = 2 from rfl, pow_one, mul_comm] using coordinateGaussian_even_moment (p := p) v 1
  · simpa only [show (2 * 2 : ℕ) = 4 from rfl, mul_comm] using coordinateGaussian_even_moment (p := p) v 2
end FormalDP
end

end

section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace FormalDP

/-- Derivative of the standard normal density, with its normalization retained. -/
theorem standardNormalPDF_hasDerivAt (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x*gaussianPDFReal 0 1 x) x := by
  convert! (((hasDerivAt_pow 2 x).const_mul (-(1/2 : ℝ))).exp.const_mul
    ((Real.sqrt (2*Real.pi))⁻¹)) using 1
  · ext y
    simp [gaussianPDFReal_def, div_eq_mul_inv, mul_comm, mul_left_comm]
  · simp [gaussianPDFReal_def]
    ring_nf

@[fun_prop]
theorem continuous_standardNormalPDF : Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun x => (standardNormalPDF_hasDerivAt x).continuousAt

/-- The standard normal density vanishes at positive infinity. -/
theorem standardNormalPDF_tendsto_zero :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hh := (Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : (-(1/2 : ℝ)) < 0))).const_mul ((Real.sqrt (2*Real.pi))⁻¹)
  simpa [gaussianPDFReal_def, Function.comp_def, div_eq_mul_inv, mul_comm] using hh

/-- Integrability of the density-weighted first normal moment. -/
theorem standardNormalPDF_mul_integrable :
    Integrable (fun x : ℝ => x*gaussianPDFReal 0 1 x) := by
  have hh := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).const_mul
    ((Real.sqrt (2*Real.pi))⁻¹)
  convert hh using 1
  ext x
  simp [gaussianPDFReal_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- First upper-tail moment of the standard normal, at every real threshold. -/
theorem standardNormalPDF_tail_firstMoment (b : ℝ) :
    (∫ x in Ioi b, x*gaussianPDFReal 0 1 x) = gaussianPDFReal 0 1 b := by
  have hd x : HasDerivAt (fun y => -gaussianPDFReal 0 1 y)
      (x*gaussianPDFReal 0 1 x) x := by
    convert! (standardNormalPDF_hasDerivAt x).neg using 1
    simp
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := b) (fun x _ => hd x)
    standardNormalPDF_mul_integrable.integrableOn standardNormalPDF_tendsto_zero.neg
  simpa using hh

/-- Set integrals under the standard normal expressed using its real density. -/
theorem standardNormal_setIntegral (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂gaussianReal 0 1) = ∫ x in s, gaussianPDFReal 0 1 x*f x := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ s <;> simp [hx]

/-- First upper-tail moment under the actual standard normal probability law. -/
theorem standardNormal_tail_firstMoment (b : ℝ) :
    (∫ x in Ioi b, x ∂gaussianReal 0 1) = gaussianPDFReal 0 1 b := by
  rw [standardNormal_setIntegral _ measurableSet_Ioi]
  simpa only [mul_comm] using standardNormalPDF_tail_firstMoment b

/-- Finite interval second moment of the standard normal density. -/
theorem standardNormalPDF_interval_secondMoment (a b : ℝ) :
    (∫ x in a..b, x^2*gaussianPDFReal 0 1 x) =
      (∫ x in a..b, gaussianPDFReal 0 1 x)-b*gaussianPDFReal 0 1 b+a*gaussianPDFReal 0 1 a := by
  have hd x : HasDerivAt (fun y => y*gaussianPDFReal 0 1 y)
      (gaussianPDFReal 0 1 x-x^2*gaussianPDFReal 0 1 x) x := by
    convert! (hasDerivAt_id x).mul (standardNormalPDF_hasDerivAt x) using 1
    simp only [id_eq, one_mul]
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => hd x) (show IntervalIntegrable (fun x => gaussianPDFReal 0 1 x-
      x^2*gaussianPDFReal 0 1 x) volume a b from (by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (gaussianPDFReal 0 1)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => x^2*gaussianPDFReal 0 1 x)).intervalIntegrable _ _)] at hh
  linarith

/-- The one-sided normal excess is a density term minus a tail probability. -/
theorem standardNormal_tail_excess (b : ℝ) :
    (∫ x in Ioi b, x-b ∂gaussianReal 0 1) =
      gaussianPDFReal 0 1 b-b*(gaussianReal 0 1).real (Ioi b) := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  rw [integral_sub hi.integrableOn (integrable_const b),
    standardNormal_tail_firstMoment, integral_const]
  simp [Measure.real, mul_comm]

/-- Symmetry reduces any absolute-value expectation to a positive half-line. -/
theorem standardNormal_integral_abs (f : ℝ → ℝ) :
    (∫ x, f |x| ∂gaussianReal 0 1) =
      2*(∫ x in Ioi 0, gaussianPDFReal 0 1 x*f x) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  calc
    _ = ∫ x : ℝ, gaussianPDFReal 0 1 |x| *f |x| := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp [gaussianPDFReal_def]
    _ = _ := integral_comp_abs (f := fun x => gaussianPDFReal 0 1 x*f x)

/-- The first absolute normal moment, retaining the normalized density at zero. -/
theorem standardNormal_abs_mean :
    (∫ x : ℝ, |x| ∂gaussianReal 0 1) = 2*gaussianPDFReal 0 1 0 := by
  change (∫ x : ℝ, id |x| ∂gaussianReal 0 1) = _
  rw [standardNormal_integral_abs id]
  simpa only [id_eq, mul_comm] using congrArg (fun r : ℝ => 2*r) (standardNormalPDF_tail_firstMoment 0)

/-- The clipped second moment equals the mass of the symmetric clipping interval. -/
theorem standardNormal_clipped_crossMoment {b : ℝ} (hb : 0 ≤ b) :
    (∫ x : ℝ, |x| *min |x| b ∂gaussianReal 0 1) = (gaussianReal 0 1).real (Icc (-b) b) := by
  let f : ℝ → ℝ := fun x => x*min x b*gaussianPDFReal 0 1 x
  have hf : Continuous f := by dsimp [f]; fun_prop
  have htail : ∀ᵐ x ∂(volume.restrict (Ioi b)), f x = b*(x*gaussianPDFReal 0 1 x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [f]
    rw [min_eq_right hx.le]
    ring
  have ht : IntegrableOn f (Ioi b) := (standardNormalPDF_mul_integrable.const_mul b).integrableOn.congr (EventuallyEq.symm htail)
  have hh := intervalIntegral.integral_interval_add_Ioi' (hf.intervalIntegrable 0 b) ht
  have hinside : (∫ x in (0 : ℝ)..b, f x) = ∫ x in (0 : ℝ)..b, x^2*gaussianPDFReal 0 1 x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb] at hx
    dsimp [f]
    rw [min_eq_left hx.2]
    ring
  rw [hinside, integral_congr_ae htail, integral_const_mul, standardNormalPDF_tail_firstMoment,
    standardNormalPDF_interval_secondMoment] at hh
  simp only [zero_mul, add_zero] at hh
  have hfull : (∫ x : ℝ, |x| *min |x| b ∂gaussianReal 0 1) = 2*(∫ x in Ioi 0, f x) := by
    rw [standardNormal_integral_abs (fun x => x*min x b)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [f]; ring
  rw [hfull, ← hh]
  have heven : (∫ x in (-b)..(0 : ℝ), gaussianPDFReal 0 1 x) = ∫ x in (0 : ℝ)..b, gaussianPDFReal 0 1 x := by
    have he := intervalIntegral.integral_comp_neg (f := gaussianPDFReal 0 1) (a := (0 : ℝ)) (b := b)
    simp only [neg_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro x _
    simp [gaussianPDFReal_def]
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_standardNormalPDF.intervalIntegrable (-b) 0) (continuous_standardNormalPDF.intervalIntegrable 0 b)
  rw [heven] at hsum
  have hprob := gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0) (Icc (-b) b)
  have hnon : 0 ≤ ∫ x in Icc (-b) b, gaussianPDFReal 0 1 x := integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _
  have hreal := congrArg ENNReal.toReal hprob
  rw [ENNReal.toReal_ofReal hnon, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -b ≤ b by linarith)] at hreal
  change (gaussianReal 0 1).real (Icc (-b) b) = _ at hreal
  rw [hreal, ← hsum]
  ring

/-- The two-sided standardized tail excess in density and tail-probability form. -/
theorem standardNormal_abs_tail_excess {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, max (|x|/b-1) 0 ∂gaussianReal 0 1) =
      2*(gaussianPDFReal 0 1 b/b-(gaussianReal 0 1).real (Ioi b)) := by
  rw [standardNormal_integral_abs (fun x => max (x/b-1) 0),
    ← standardNormal_setIntegral (Ioi 0) measurableSet_Ioi]
  have he : (∫ x in Ioi 0, max (x/b-1) 0 ∂gaussianReal 0 1) =
      (∫ x in Ioi b, x-b ∂gaussianReal 0 1)/b := by
    calc
      _ = ∫ x in Ioi 0, (Ioi b).indicator (fun x => (x-b)/b) x ∂gaussianReal 0 1 := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          by_cases hx : b < x
          · simp only [Set.indicator, Set.mem_Ioi, if_pos hx]
            rw [max_eq_left (by apply sub_nonneg.mpr; exact (one_le_div hb).mpr hx.le)]
            field_simp
          · simp only [Set.indicator, Set.mem_Ioi, if_neg hx]
            rw [max_eq_right (by apply sub_nonpos.mpr; exact (div_le_one hb).mpr (le_of_not_gt hx))]
      _ = ∫ x in Ioi b, (x-b)/b ∂gaussianReal 0 1 := by
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi hb.le)]
      _ = _ := integral_div b _
  rw [he, standardNormal_tail_excess]
  field_simp

/-- Squared first absolute moment of a standard normal. -/
theorem standardNormal_abs_mean_sq :
    (∫ x : ℝ, |x| ∂gaussianReal 0 1)^2 = 2/Real.pi := by
  have hpdf : gaussianPDFReal 0 1 0 = (Real.sqrt (2*Real.pi))⁻¹ := by
    simp [gaussianPDFReal_def]
  rw [standardNormal_abs_mean, hpdf, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {p : ℕ}
/-- Every linear exponential in the norm is integrable under a finite-dimensional Gaussian law. -/
theorem gaussian_integrable_exp_norm (μ : Measure (E p)) [IsGaussian μ] (a : ℝ) :
    Integrable (fun x : E p => Real.exp (a * ‖x‖)) μ := by
  obtain ⟨C, hC, hi⟩ := IsGaussian.exists_integrable_exp_sq μ
  apply (hi.const_mul (Real.exp (a^2/(4*C)))).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he := sq_nonneg (2*C*‖x‖-a)
  have hc : 0 < 4*C := by positivity
  have hd := div_mul_cancel₀ (a^2) hc.ne'
  nlinarith

/-- Polynomial factors preserve Gaussian integrability of linear norm exponentials. -/
theorem gaussian_integrable_pow_mul_exp_norm (μ : Measure (E p)) [IsGaussian μ]
    (k : ℕ) (a : ℝ) :
    Integrable (fun x : E p => ‖x‖^k * Real.exp (a*‖x‖)) μ := by
  apply ((gaussian_integrable_exp_norm μ (a+1)).const_mul (k.factorial : ℝ)).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  have hk : (0 : ℝ) < k.factorial := by positivity
  have h := (div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) k)
  calc
    _ ≤ ((k.factorial : ℝ)*Real.exp ‖x‖)*Real.exp (a*‖x‖) := by
      gcongr
      simpa only [mul_comm] using h
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The extended second moment equals the variance, also for the Dirac endpoint. -/
theorem centeredGaussian_lintegral_sq (v : ℝ≥0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 v) = (v : ℝ≥0∞) := by
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall sq_nonneg)]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at hv
  simpa using congrArg ENNReal.ofReal hv

/-- A centered Gaussian assigns positive mass to every closed neighborhood of zero. -/
theorem centeredGaussian_smallBall_pos (v : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    0 < gaussianReal 0 v {x : ℝ | |x| ≤ r} := by
  have hs : {x : ℝ | |x| ≤ r} = Icc (-r) r := by ext x; simp [abs_le]
  rw [hs]
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, hr.le]
  · apply pos_iff_ne_zero.mpr
    intro hzero
    have hvol := gaussianReal_absolutelyContinuous' 0 hv hzero
    rw [Real.volume_Icc] at hvol
    have hp : 0 < ENNReal.ofReal (r - -r) := ENNReal.ofReal_pos.mpr (by linarith)
    exact hp.ne' hvol

/-- Scaling a centered Gaussian by the square root scales its variance. -/
theorem centeredGaussian_map_sqrt_mul (a v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x => Real.sqrt (a : ℝ) * x) = gaussianReal 0 (a * v) := by
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero]
  congr 2
  apply NNReal.eq
  exact Real.sq_sqrt a.coe_nonneg

end FormalDP
