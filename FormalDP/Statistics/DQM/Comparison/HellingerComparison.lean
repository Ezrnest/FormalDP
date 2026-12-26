import FormalDP.Statistics.DQM.Experiments.ProductKernel
import FormalDP.Probability.ConditionalRoot
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import FormalDP.Statistics.DQM.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import FormalDP.Statistics.DensityModels.TotalVariation
import FormalDP.Statistics.Scores.Truncation

/-!
# Statistics / DQM / Comparison / HellingerComparison

Affine square-root approximations control Hellinger distances and product total variation.
-/

section

/-! Actual normalized affine square-root experiments on a common reference.
This construction is a basis for bounded-score comparison experiments in the
sampling endpoint of `thm:local-minimax`. Positivity is proved on a local domain;
squaring an unrestricted signed amplitude is not treated as global DQM. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal NNReal
namespace FormalDP
variable {V H X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace X]
  {μ : Measure X}

/-- Smooth normalized affine amplitude with a quadratic, everywhere positive
normalizer. It lies on the unit sphere when f is unit and A is tangent to f. -/
def affineRoot (f : H) (A : V →L[ℝ] H) (θ : V) : H :=
  (Real.sqrt (1 + ‖A θ‖ ^ 2))⁻¹ • (f + A θ)

/-- The square-root normalizer never vanishes, including zero-dimensional tangents. -/
theorem affineRoot_normalizer_pos (A : V →L[ℝ] H) (θ : V) :
    0 < Real.sqrt (1 + ‖A θ‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)

/-- Orthogonality gives the exact normalization identity. -/
theorem affineRoot_norm_sq (f : H) (A : V →L[ℝ] H) (hf : ‖f‖ ^ 2 = 1)
    (hA : ∀ θ, ⟪f, A θ⟫ = 0) (θ : V) : ‖affineRoot f A θ‖ ^ 2 = 1 := by
  rw [affineRoot, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖A θ‖ ^ 2), norm_add_sq_real, hf, hA θ]
  have hp : 1 + ‖A θ‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- The amplitude is smooth on the whole parameter space; positivity of its
representative is a separate local requirement for square-root DQM. -/
theorem affineRoot_contDiff (f : H) (A : V →L[ℝ] H) (k : WithTop ℕ∞) :
    ContDiff ℝ k (affineRoot f A) := by
  have hn : ContDiff ℝ k (fun θ => 1 + ‖A θ‖ ^ 2) :=
    contDiff_const.add (A.contDiff.norm_sq ℝ)
  exact (hn.sqrt (fun θ => ne_of_gt (by positivity))).inv
    (fun θ => (affineRoot_normalizer_pos A θ).ne') |>.smul (contDiff_const.add A.contDiff)

/-- The affine experiment preserves its central amplitude. -/
theorem affineRoot_zero (f : H) (A : V →L[ℝ] H) : affineRoot f A 0 = f := by
  simp [affineRoot]

/-- A smooth ambient amplitude has a continuous derivative field. -/
theorem affineRoot_derivative_continuous (f : H) (A : V →L[ℝ] H) :
    Continuous (fderiv ℝ (affineRoot f A)) :=
  (affineRoot_contDiff f A 2).continuous_fderiv (by norm_num)

/-- Explicit derivative of the normalized affine amplitude. -/
def affineRootDerivative (f : H) (A : V →L[ℝ] H) (θ : V) : V →L[ℝ] H :=
  (Real.sqrt (1 + ‖A θ‖ ^ 2))⁻¹ • A -
    (Real.sqrt (1 + ‖A θ‖ ^ 2))⁻¹ ^ 3 •
      (((innerSL ℝ (A θ)).comp A).smulRight (f + A θ))

/-- Actual Fréchet differentiation at every parameter, before restricting to the
positivity domain that makes the amplitude a genuine square root. -/
theorem affineRoot_hasFDerivAt (f : H) (A : V →L[ℝ] H) (θ : V) :
    HasFDerivAt (affineRoot f A) (affineRootDerivative f A θ) θ := by
  have hn : HasFDerivAt (fun t : V => 1 + ‖A t‖ ^ 2)
      (2 • (innerSL ℝ (A θ)).comp A) θ := by
    convert! (hasFDerivAt_const (1 : ℝ) θ).add A.hasFDerivAt.norm_sq using 1
    simp only [zero_add]
  have hs := (hasDerivAt_inv (affineRoot_normalizer_pos A θ).ne').comp_hasFDerivAt
    θ (hn.sqrt (ne_of_gt (by positivity : 0 < 1 + ‖A θ‖ ^ 2)))
  have hd := hs.smul ((hasFDerivAt_const f θ).add A.hasFDerivAt)
  change HasFDerivAt (affineRoot f A) _ θ at hd
  convert hd using 1
  ext h
  simp [affineRootDerivative, smul_smul, div_eq_mul_inv, mul_inv_rev, inv_pow]
  module

/-- The explicit derivative formula is a continuous operator-valued field. -/
theorem affineRootDerivative_continuous (f : H) (A : V →L[ℝ] H) :
    Continuous (affineRootDerivative f A) := by
  convert! affineRoot_derivative_continuous f A using 1
  funext θ
  exact (affineRoot_hasFDerivAt f A θ).fderiv.symm

/-- At the center, normalization has zero derivative and the tangent is A. -/
theorem affineRoot_hasFDerivAt_zero (f : H) (A : V →L[ℝ] H) :
    HasFDerivAt (affineRoot f A) A 0 := by
  simpa [affineRootDerivative] using affineRoot_hasFDerivAt f A 0

/-- Natural open parameter domain for a relative tangent bound C. -/
def affineRootDomain (C : ℝ) : Set V := {θ | C * ‖θ‖ < 1}

omit [NormedSpace ℝ V] in
theorem affineRootDomain_isOpen (C : ℝ) : IsOpen (affineRootDomain (V := V) C) :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_const

omit [NormedSpace ℝ V] in
theorem zero_mem_affineRootDomain (C : ℝ) : (0 : V) ∈ affineRootDomain C := by
  simp [affineRootDomain]

/-- Squared normalized L² amplitudes define actual nonnegative densities. -/
def affineRootDensity (f : Lp ℝ 2 μ) (A : V →L[ℝ] Lp ℝ 2 μ) (θ : V) : X → ℝ≥0 :=
  l2SquareDensity (affineRoot f A θ)

theorem affineRootDensity_aemeasurable (f : Lp ℝ 2 μ) (A : V →L[ℝ] Lp ℝ 2 μ) (θ : V) :
    AEMeasurable (affineRootDensity f A θ) μ := l2SquareDensity_aemeasurable _

/-- Unit normalization gives probability mass one over the original reference,
without requiring that reference to be finite or the density to be positive. -/
theorem affineRootDensity_probability (f : Lp ℝ 2 μ) (A : V →L[ℝ] Lp ℝ 2 μ)
    (hf : ‖f‖ ^ 2 = 1) (hA : ∀ θ, ⟪f, A θ⟫ = 0) (θ : V) :
    IsProbabilityMeasure (μ.withDensity (fun x => (affineRootDensity f A θ x : ℝ≥0∞))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi := (Lp.memLp (affineRoot f A θ)).integrable_sq
  have he : (∫ x, (affineRoot f A θ x)^2 ∂μ) = 1 := by
    rw [← real_l2_norm_sq, affineRoot_norm_sq f A hf hA θ]
  have hlin := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg (affineRoot f A θ x))
  rw [he] at hlin
  calc
    _ = ∫⁻ x, ENNReal.ofReal ((affineRoot f A θ x)^2) ∂μ := by
      apply lintegral_congr
      intro x
      exact (ENNReal.ofReal_coe_nnreal (p := l2SquareDensity (affineRoot f A θ) x)).symm
    _ = _ := by simpa using hlin.symm

/-- The central law is exactly the law obtained by squaring the given central root. -/
theorem affineRootDensity_zero (f : Lp ℝ 2 μ) (A : V →L[ℝ] Lp ℝ 2 μ) :
    affineRootDensity f A 0 = l2SquareDensity f := by
  simp [affineRootDensity, affineRoot_zero]

/-- A relative pointwise tangent bound makes the affine amplitude nonnegative
on its natural local ball, including the common zero-density set. -/
theorem affineRoot_nonnegative (f : Lp ℝ 2 μ) (A : V →L[ℝ] Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (C : ℝ)
    (hA : ∀ θ, ∀ᵐ x ∂μ, |A θ x| ≤ C * ‖θ‖ * f x)
    (θ : V) (hθ : C * ‖θ‖ ≤ 1) : ∀ᵐ x ∂μ, 0 ≤ affineRoot f A θ x := by
  filter_upwards [hf, hA θ, Lp.coeFn_add f (A θ),
    Lp.coeFn_smul ((Real.sqrt (1 + ‖A θ‖ ^ 2))⁻¹) (f + A θ)] with x hfx hax hadd hsmul
  change 0 ≤ (((Real.sqrt (1 + ‖A θ‖ ^ 2))⁻¹) • (f + A θ) : Lp ℝ 2 μ) x
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply]
  apply mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hab := neg_abs_le (A θ x)
  have hm := mul_le_mul_of_nonneg_right hθ hfx
  nlinarith

/-- On the local positivity domain, the constructed amplitude really is the
nonnegative square root of its actual density. -/
theorem affineRoot_sqrtDensity (f : Lp ℝ 2 μ) (A : V →L[ℝ] Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (C : ℝ)
    (hA : ∀ θ, ∀ᵐ x ∂μ, |A θ x| ≤ C * ‖θ‖ * f x)
    (θ : V) (hθ : C * ‖θ‖ ≤ 1) :
    ⇑(affineRoot f A θ) =ᵐ[μ] fun x => Real.sqrt (affineRootDensity f A θ x : ℝ) := by
  filter_upwards [affineRoot_nonnegative f A hf C hA θ hθ] with x hx
  exact (Real.sqrt_sq hx).symm

end FormalDP
end

end

section

/-! Bounded, centered scores produce supported affine square-root tangents on
the original dominating measure. This supplies actual comparison densities,
including original models with zero density. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- Bounded score directions times a square root belong to L² over the reference. -/
theorem boundedRootDirection_memLp (f : Lp ℝ 2 μ) (t : X → E p) (ht : Measurable t)
    (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B) (h : E p) :
    MemLp (fun x => (1 / 2 : ℝ) * ⟪t x, h⟫ * f x) 2 μ := by
  apply (Lp.memLp f).of_le_mul
    ((measurable_const.fun_mul (ht.inner (𝕜 := ℝ) measurable_const)).fun_mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  filter_upwards [] with x
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have hi := (abs_real_inner_le_norm (t x) h).trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg h))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (norm_nonneg (f x))

/-- The finite-dimensional linear map of bounded score directions. -/
def boundedRootTangent (f : Lp ℝ 2 μ) (t : X → E p) (ht : Measurable t)
    (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B) : E p →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => (boundedRootDirection_memLp f t ht B hB h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(boundedRootDirection_memLp f t ht B hB (h + k)).coeFn_toLp,
        (boundedRootDirection_memLp f t ht B hB h).coeFn_toLp,
        (boundedRootDirection_memLp f t ht B hB k).coeFn_toLp,
        Lp.coeFn_add ((boundedRootDirection_memLp f t ht B hB h).toLp _)
          ((boundedRootDirection_memLp f t ht B hB k).toLp _)] with x h1 h2 h3 h4
      rw [h1, h4, Pi.add_apply, h2, h3, inner_add_right]
      ring
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(boundedRootDirection_memLp f t ht B hB (c • h)).coeFn_toLp,
        (boundedRootDirection_memLp f t ht B hB h).coeFn_toLp,
        Lp.coeFn_smul c ((boundedRootDirection_memLp f t ht B hB h).toLp _)] with x h1 h2 h3
      simp only [RingHom.id_apply]
      rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, inner_smul_right]
      ring }

theorem boundedRootTangent_coe (f : Lp ℝ 2 μ) (t : X → E p) (ht : Measurable t)
    (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B) (h : E p) :
    ⇑(boundedRootTangent f t ht B hB h) =ᵐ[μ] fun x => (1 / 2 : ℝ) * ⟪t x, h⟫ * f x :=
  (boundedRootDirection_memLp f t ht B hB h).coeFn_toLp

/-- The pointwise domination required by the positive affine-root construction. -/
theorem boundedRootTangent_relative_bound (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (t : X → E p) (ht : Measurable t) (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B) (h : E p) :
    ∀ᵐ x ∂μ, |boundedRootTangent f t ht B hB h x| ≤ (B / 2) * ‖h‖ * f x := by
  filter_upwards [hf, boundedRootTangent_coe f t ht B hB h] with x hfx hx
  rw [hx, abs_mul, abs_mul, abs_of_nonneg hfx, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hi := (abs_real_inner_le_norm (t x) h).trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg h))
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 1 / 2)) hfx
  nlinarith

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Centering a bounded score under the actual central law makes its root tangent
orthogonal to the original root. The candidate score may differ from the original. -/
theorem boundedRootTangent_orthogonal (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) (h : E p) :
    ⟪M.sqrtDensityMap θ₀.val, boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB h⟫ = 0 := by
  have hz := score_mean_inner t h
  rw [integral_withDensity_eq_integral_smul₀ (M.measurable_density θ₀)] at hz
  rw [L2.inner_def]
  calc
    _ = (1 / 2 : ℝ) * ∫ x, (M.density θ₀.val x : ℝ) * ⟪t.toFun x, h⟫ ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [M.sqrtDensityMap_eq θ₀,
        boundedRootTangent_coe (M.sqrtDensityMap θ₀.val) t.toFun ht B hB h] with x hx ha
      rw [Real.inner_apply, ha, hx]
      have hs := Real.sq_sqrt (NNReal.coe_nonneg (M.density θ₀.val x))
      linear_combination (1 / 2 * ⟪t.toFun x, h⟫) * hs
    _ = 0 := by simpa only [NNReal.smul_def, smul_eq_mul, mul_zero] using congrArg (fun z : ℝ => (1 / 2) * z) hz

/-- Every bounded centered candidate score gives actual probability comparison
laws on the original reference, preserving the central distribution. -/
theorem boundedAffine_probability (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) (h : E p) :
    IsProbabilityMeasure (μ.withDensity fun x =>
      (affineRootDensity (M.sqrtDensityMap θ₀.val)
        (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB) h x : ℝ≥0∞)) :=
  affineRootDensity_probability _ _ (M.sqrtDensity_norm_sq θ₀)
    (M.boundedRootTangent_orthogonal θ₀ t ht B hB) h

/-- The normalized comparison family has exactly the original central law. -/
theorem boundedAffine_center_law (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) :
    (μ.withDensity fun x => (affineRootDensity (M.sqrtDensityMap θ₀.val)
      (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB) 0 x : ℝ≥0∞)) =
      μ.withDensity (fun x => M.density θ₀.val x) := by
  rw [affineRootDensity_zero]
  apply withDensity_congr_ae
  filter_upwards [M.sqrtDensityMap_eq θ₀] with x hx
  apply congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞))
  apply NNReal.eq
  change (M.sqrtDensityMap θ₀.val x)^2 = (M.density θ₀.val x : ℝ)
  rw [hx, Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- Exact error identity: the candidate root tangent is compared with the
original DQM derivative under the actual central probability law. -/
theorem boundedRootTangent_error_sq (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) (h : E p) :
    ‖boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB h - M.derivative θ₀ h‖ ^ 2 =
      (1 / 4 : ℝ) * ∫ x, ⟪t.toFun x - (M.score θ₀).toFun x, h⟫ ^ 2
        ∂μ.withDensity (fun x => M.density θ₀.val x) := by
  rw [real_l2_norm_sq, integral_withDensity_eq_integral_smul₀ (M.measurable_density θ₀),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
      (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB h) (M.derivative θ₀ h),
    boundedRootTangent_coe (M.sqrtDensityMap θ₀.val) t.toFun ht B hB h,
    M.derivative_eq θ₀ h, M.sqrtDensityMap_eq θ₀] with x hsub ha hd hf
  rw [hsub, Pi.sub_apply, ha, hd, hf, inner_sub_left]
  simp only [NNReal.smul_def, smul_eq_mul]
  have hs := Real.sq_sqrt (NNReal.coe_nonneg (M.density θ₀.val x))
  linear_combination (1 / 4 * (⟪t.toFun x, h⟫ - ⟪(M.score θ₀).toFun x, h⟫)^2) * hs

/-- Mean-square score approximation controls the complete L² derivative in
operator norm, uniformly over all directions. -/
theorem boundedRootTangent_error_le (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) :
    ‖boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB - M.derivative θ₀‖ ≤
      (1 / 2 : ℝ) * Real.sqrt (∫ x, ‖t.toFun x - (M.score θ₀).toFun x‖ ^ 2
        ∂μ.withDensity (fun x => M.density θ₀.val x)) := by
  let P := μ.withDensity (fun x => (M.density θ₀.val x : ℝ≥0∞))
  let e := ∫ x, ‖t.toFun x - (M.score θ₀).toFun x‖ ^ 2 ∂P
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hb : (∫ x, ⟪t.toFun x - (M.score θ₀).toFun x, h⟫ ^ 2 ∂P) ≤ ‖h‖ ^ 2 * e := by
    have hi := (t.memLp.sub (M.score θ₀).memLp).norm.integrable_sq
    rw [show ‖h‖ ^ 2 * e = ∫ x, ‖h‖ ^ 2 * ‖t.toFun x - (M.score θ₀).toFun x‖ ^ 2 ∂P by
      rw [integral_const_mul]]
    apply integral_mono ((t.memLp.sub (M.score θ₀).memLp).inner_const h).integrable_sq (hi.const_mul _)
    intro x
    dsimp only [Pi.sub_apply]
    have hh := abs_real_inner_le_norm (t.toFun x - (M.score θ₀).toFun x) h
    have hs := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hh
    simpa only [sq_abs, mul_pow, mul_comm] using hs
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖boundedRootTangent _ _ ht B hB h - M.derivative θ₀ h‖ ^ 2 ≤ _
  rw [M.boundedRootTangent_error_sq θ₀ t ht B hB h]
  change (1 / 4 : ℝ) * _ ≤ ((1 / 2 : ℝ) * Real.sqrt e * ‖h‖) ^ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt he]
  nlinarith

/-- A bounded centered candidate produces genuine square roots on its open
positivity domain, with the explicit continuous Fréchet derivative. -/
theorem boundedAffine_local_sqrt (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B)
    (h : affineRootDomain (V := E p) (B / 2)) :
    ⇑(affineRoot (M.sqrtDensityMap θ₀.val)
      (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB) h.val) =ᵐ[μ]
      fun x => Real.sqrt (affineRootDensity (M.sqrtDensityMap θ₀.val)
        (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB) h.val x : ℝ) := by
  have hf : ∀ᵐ x ∂μ, 0 ≤ M.sqrtDensityMap θ₀.val x :=
    (M.sqrtDensityMap_eq θ₀).mono fun x hx => hx ▸ Real.sqrt_nonneg _
  exact affineRoot_sqrtDensity _ _ hf (B / 2)
    (boundedRootTangent_relative_bound _ hf t.toFun ht B hB) h.val h.property.le

end DQMDensityModel
end FormalDP
end

end

section

/-! Square-root comparison of actual dominated iid experiments. The probability
TV convention is the supremum over events, hence half the L¹ density distance. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Affinity multiplies under independent products of L² amplitudes. -/
theorem l2Product_inner (f f' : Lp ℝ 2 μ) (g g' : Lp ℝ 2 ν) :
    ⟪l2Product f g, l2Product f' g'⟫ = ⟪f, f'⟫ * ⟪g, g'⟫ := by
  simp only [L2.inner_def, Real.inner_apply]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [l2Product_coe f g, l2Product_coe f' g'] with z hz hz'
  rw [hz, hz']
  ring

omit [SFinite μ] in
/-- Hölder's exact norm bound for pointwise multiplication on one sample space. -/
theorem l2MultiplyL1_norm_le (f g : Lp ℝ 2 μ) :
    ‖l2MultiplyL1 f g‖ ≤ ‖f‖ * ‖g‖ := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := 1) f g
  exact h.trans (by
    have hm := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    calc
      _ ≤ 1 * ‖f‖ * ‖g‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (norm_nonneg f)) (norm_nonneg g)
      _ = _ := by ring)

omit [SFinite μ] in
/-- Squaring unit L² amplitudes is Lipschitz into L¹ with constant two. -/
theorem l2Square_unit_distance_le (f g : Lp ℝ 2 μ) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    ‖l2MultiplyL1 f f - l2MultiplyL1 g g‖ ≤ 2 * ‖f - g‖ := by
  have he : l2MultiplyL1 f f - l2MultiplyL1 g g =
      l2MultiplyL1 (f - g) f + l2MultiplyL1 g (f - g) := by
    simp only [map_sub, sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by
    have h1 := l2MultiplyL1_norm_le (f - g) f
    have h2 := l2MultiplyL1_norm_le g (f - g)
    rw [hf, mul_one] at h1
    rw [hg, one_mul] at h2
    linarith)

namespace DQMDensityModel
variable {p : ℕ} {U : Set (E p)} (M N : DQMDensityModel μ U)

omit [SFinite μ] in
/-- The actual single-observation square-root affinity is nonnegative. -/
theorem sqrtDensity_inner_nonneg (θ η : U) :
    0 ≤ ⟪M.sqrtDensityMap θ.val, N.sqrtDensityMap η.val⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [M.sqrtDensityMap_eq θ, N.sqrtDensityMap_eq η] with x hx hy
  rw [hx, hy, Real.inner_apply]
  positivity

omit [SFinite μ] in
/-- Probability TV is bounded by the L² distance of the actual square roots. -/
theorem probabilityTV_le_sqrtDensity_distance (θ η : U) :
    probabilityTV (μ.withDensity (fun x => M.density θ.val x))
      (μ.withDensity (fun x => N.density η.val x)) ≤
      ENNReal.ofReal ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap η.val‖ := by
  have he (A : DQMDensityModel μ U) (t : U) :
      (probabilityDensity_integrable _ (A.measurable_density t)).toL1
        (fun x => (A.density t.val x : ℝ)) = A.densityL1Map t.val := by
    apply Lp.ext
    exact (probabilityDensity_integrable _ (A.measurable_density t)).coeFn_toL1.trans
      (A.densityL1Map_coe t).symm
  rw [probabilityTV_withDensity_eq _ _ (M.measurable_density θ) (N.measurable_density η)]
  apply ENNReal.ofReal_le_ofReal
  rw [densityHalfL1_eq_norm _ _ (probabilityDensity_integrable _ (M.measurable_density θ))
    (probabilityDensity_integrable _ (N.measurable_density η)), he M θ, he N η]
  have hf : ‖M.sqrtDensityMap θ.val‖ = 1 := by
    nlinarith [M.sqrtDensity_norm_sq θ, norm_nonneg (M.sqrtDensityMap θ.val)]
  have hg : ‖N.sqrtDensityMap η.val‖ = 1 := by
    nlinarith [N.sqrtDensity_norm_sq η, norm_nonneg (N.sqrtDensityMap η.val)]
  have hb := l2Square_unit_distance_le (M.sqrtDensityMap θ.val) (N.sqrtDensityMap η.val) hf hg
  change ‖l2MultiplyL1 _ _ - l2MultiplyL1 _ _‖ / 2 ≤ _
  linarith

variable [SigmaFinite μ]

/-- Actual iid square-root affinity is the nth power of the one-observation affinity. -/
theorem iid_sqrtDensity_inner (n : ℕ) (θ η : U) :
    ⟪(M.iid n).sqrtDensityMap θ.val, (N.iid n).sqrtDensityMap η.val⟫ =
      ⟪M.sqrtDensityMap θ.val, N.sqrtDensityMap η.val⟫ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ⟪(M.iid 0).sqrtDensityMap θ.val, (M.iid 0).sqrtDensityMap θ.val⟫ = 1
    rw [real_inner_self_eq_norm_sq, (M.iid 0).sqrtDensity_norm_sq θ]
  | succ n ih =>
    change ⟪(Lp.compMeasurePreservingₗᵢ ℝ _ _)
      (l2Product (M.sqrtDensityMap θ.val) ((M.iid n).sqrtDensityMap θ.val)),
      (Lp.compMeasurePreservingₗᵢ ℝ _ _)
      (l2Product (N.sqrtDensityMap η.val) ((N.iid n).sqrtDensityMap η.val))⟫ = _
    rw [LinearIsometry.inner_map_map, l2Product_inner, ih, pow_succ, mul_comm]

/-- Squared Hellinger distance of n observations is at most n times the
single-observation squared distance, including n = 0 and singular densities. -/
theorem iid_sqrtDensity_distance_sq_le (n : ℕ) (θ η : U) :
    ‖(M.iid n).sqrtDensityMap θ.val - (N.iid n).sqrtDensityMap η.val‖^2 ≤
      (n : ℝ) * ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap η.val‖^2 := by
  let a := ⟪M.sqrtDensityMap θ.val, N.sqrtDensityMap η.val⟫
  have ha : 0 ≤ a := M.sqrtDensity_inner_nonneg N θ η
  have ha1 : a ≤ 1 := by
    have h := norm_sub_sq_real (M.sqrtDensityMap θ.val) (N.sqrtDensityMap η.val)
    rw [M.sqrtDensity_norm_sq θ, N.sqrtDensity_norm_sq η] at h
    nlinarith [sq_nonneg ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap η.val‖]
  have hb : ∀ n : ℕ, 1 - a^n ≤ (n : ℝ) * (1 - a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := mul_le_mul_of_nonneg_left ih ha
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (1 - a))]
  rw [norm_sub_sq_real, norm_sub_sq_real, (M.iid n).sqrtDensity_norm_sq θ,
    (N.iid n).sqrtDensity_norm_sq η, M.sqrtDensity_norm_sq θ,
    N.sqrtDensity_norm_sq η, M.iid_sqrtDensity_inner N n θ η]
  nlinarith [hb n]
/-- Actual iid TV is controlled by √n times the one-observation square-root
error. This is the experiment-comparison bound, not a Fisher-continuity claim. -/
theorem iid_probabilityTV_le_sqrtDensity_distance (n : ℕ) (θ η : U) :
    probabilityTV
      ((iidLaw μ n).withDensity (fun S => (M.iid n).density θ.val S))
      ((iidLaw μ n).withDensity (fun S => (N.iid n).density η.val S)) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap η.val‖) := by
  apply ((M.iid n).probabilityTV_le_sqrtDensity_distance (N.iid n) θ η).trans
  apply ENNReal.ofReal_le_ofReal
  have hb := M.iid_sqrtDensity_distance_sq_le N n θ η
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hp : 0 ≤ Real.sqrt (n : ℝ) * ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap η.val‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hp).mp
  simpa only [mul_pow, hs] using hb

omit [SFinite μ] [SigmaFinite μ] in
/-- At a common central square root, the difference experiment has tangent equal
to the difference of the two DQM derivatives, with a genuine little-o remainder. -/
theorem difference_remainder_isLittleO (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val) :
    (fun h => M.sqrtDensityMap (θ₀.val + h) - N.sqrtDensityMap (θ₀.val + h) -
      (M.derivative θ₀ - N.derivative θ₀) h) =o[𝓝 0] (fun h : E p => h) := by
  have h := (M.remainder_isLittleO θ₀).sub (N.remainder_isLittleO θ₀)
  exact h.congr_left fun h => by rw [hroot]; simp only [sub_apply]; abel

omit [SFinite μ] [SigmaFinite μ] in
/-- Equal central square roots and tangents imply an o(‖h‖) comparison error.
This uses pointwise DQM only, without continuity of Fisher information. -/
theorem sameTangent_isLittleO (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (hder : M.derivative θ₀ = N.derivative θ₀) :
    (fun h => M.sqrtDensityMap (θ₀.val + h) - N.sqrtDensityMap (θ₀.val + h))
      =o[𝓝 0] (fun h : E p => h) := by
  simpa only [hder, sub_self, zero_apply, sub_zero] using
    M.difference_remainder_isLittleO N θ₀ hroot

/-- Quantitative local comparison: a tangent approximation error costs at most
R times its operator norm in iid probability TV on a radius-R root-n window. -/
theorem iid_probabilityTV_eventually_le_of_commonCenter (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
      probabilityTV (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
        (iidLaw (μ.withDensity (fun x => N.density θ.val x)) n) ≤
          ENNReal.ofReal (‖M.derivative θ₀ - N.derivative θ₀‖ * R + ε) := by
  have hc : 0 < ε / (R + 1) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp
    ((M.difference_remainder_isLittleO N θ₀ hroot).bound hc)
  have hn : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_gt_atTop (R / δ + 1)] with n hn
  have hs : 0 < Real.sqrt (n : ℝ) := by
    have : 0 ≤ R / δ := div_nonneg hR hδ.le
    linarith
  intro θ hθ
  have hd : dist (θ.val - θ₀.val) 0 < δ := by
    rw [dist_zero_right]
    apply hθ.trans_lt
    apply (div_lt_iff₀ hs).mpr
    have := (div_lt_iff₀ hδ).mp (show R / δ < Real.sqrt (n : ℝ) by linarith)
    simpa [mul_comm] using this
  have he := hbound hd
  rw [add_sub_cancel] at he
  have herr : ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap θ.val‖ ≤
      (‖M.derivative θ₀ - N.derivative θ₀‖ + ε / (R + 1)) * ‖θ.val - θ₀.val‖ := by
    calc
      _ ≤ ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap θ.val -
          (M.derivative θ₀ - N.derivative θ₀) (θ.val - θ₀.val)‖ +
          ‖(M.derivative θ₀ - N.derivative θ₀) (θ.val - θ₀.val)‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / (R + 1) * ‖θ.val - θ₀.val‖ +
          ‖M.derivative θ₀ - N.derivative θ₀‖ * ‖θ.val - θ₀.val‖ :=
        add_le_add he ((M.derivative θ₀ - N.derivative θ₀).le_opNorm _)
      _ = _ := by ring
  have hb := M.iid_probabilityTV_le_sqrtDensity_distance N n θ θ
  simp only [M.iid_law, N.iid_law] at hb
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcR : ε / (R + 1) * R ≤ ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith : 0 < R + 1)).mpr
    nlinarith
  calc
    _ ≤ Real.sqrt (n : ℝ) *
        ((‖M.derivative θ₀ - N.derivative θ₀‖ + ε / (R + 1)) * ‖θ.val - θ₀.val‖) :=
      mul_le_mul_of_nonneg_left herr hs.le
    _ = (‖M.derivative θ₀ - N.derivative θ₀‖ + ε / (R + 1)) *
        (Real.sqrt (n : ℝ) * ‖θ.val - θ₀.val‖) := by ring
    _ ≤ (‖M.derivative θ₀ - N.derivative θ₀‖ + ε / (R + 1)) * R :=
      mul_le_mul_of_nonneg_left
        (by simpa only [mul_comm] using (le_div_iff₀ hs).mp hθ)
        (add_nonneg (norm_nonneg _) hc.le)
    _ ≤ _ := by nlinarith

/-- On every fixed root-n local window, actual iid experiments with the same
central square root and tangent are uniformly close in probability TV. -/
theorem iid_probabilityTV_eventually_le_of_sameTangent (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (hder : M.derivative θ₀ = N.derivative θ₀)
    (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ) →
      probabilityTV (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
        (iidLaw (μ.withDensity (fun x => N.density θ.val x)) n) ≤ ENNReal.ofReal ε := by
  simpa only [hder, sub_self, norm_zero, zero_mul, zero_add] using
    M.iid_probabilityTV_eventually_le_of_commonCenter N θ₀ hroot R hR ε hε

/-- Uniform total-variation convergence on a fixed root-n local window.
The supremum ranges over all parameters in the window, not a selected sequence. -/
theorem iid_probabilityTV_uniform_tendsto_of_sameTangent (θ₀ : U)
    (hroot : M.sqrtDensityMap θ₀.val = N.sqrtDensityMap θ₀.val)
    (hder : M.derivative θ₀ = N.derivative θ₀)
    (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ⨆ (θ : U)
      (_ : ‖θ.val - θ₀.val‖ ≤ R / Real.sqrt (n : ℝ)),
      probabilityTV (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
        (iidLaw (μ.withDensity (fun x => N.density θ.val x)) n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · simp [htop]
  have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  filter_upwards [M.iid_probabilityTV_eventually_le_of_sameTangent N θ₀
    hroot hder R hR ε.toReal he] with n hn
  apply iSup_le
  intro θ
  apply iSup_le
  intro hθ
  simpa only [ENNReal.ofReal_toReal htop] using hn θ hθ

end DQMDensityModel
end FormalDP
end

end

section

/-! Constructed affine comparison experiments with arbitrarily accurate central
tangents. The original model requires pointwise DQM only. Full Score packaging
away from the center and the sampling minimax lower bound are separate steps. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal NNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
  {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The actual centered truncation determines a supported L² tangent. -/
def truncatedRootTangent (θ₀ : U) (n : ℕ) : E p →L[ℝ] Lp ℝ 2 μ :=
  boundedRootTangent (M.sqrtDensityMap θ₀.val) (centeredTruncatedScore (M.score θ₀) n).toFun
    (centeredTruncatedScore_measurable _ _) (2 * ((n : ℝ) + 1)) (centeredTruncatedScore_norm_le _ _)

/-- The constructed tangents converge in operator norm, not just along selected directions. -/
theorem truncatedRootTangent_tendsto (θ₀ : U) :
    Tendsto (M.truncatedRootTangent θ₀) atTop (𝓝 (M.derivative θ₀)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb := fun n => M.boundedRootTangent_error_le θ₀ (centeredTruncatedScore (M.score θ₀) n)
    (centeredTruncatedScore_measurable _ _) (2 * ((n : ℝ) + 1)) (centeredTruncatedScore_norm_le _ _)
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.sqrt
      (∫ x, ‖(centeredTruncatedScore (M.score θ₀) n).toFun x - (M.score θ₀).toFun x‖ ^ 2
        ∂μ.withDensity (fun x => M.density θ₀.val x))) atTop (𝓝 0) := by
    simpa using ((centeredTruncatedScore_error_sq_tendsto_zero (M.score θ₀)).sqrt).const_mul (1 / 2 : ℝ)
  exact squeeze_zero (fun n => norm_nonneg _) hb ht

/-- The constructed central tangent information converges to the original
Fisher operator. Identifying the off-center Gram with a packaged model's Fisher
still requires its actual score construction. -/
theorem truncatedRootInformation_tendsto (θ₀ : U) :
    Tendsto (fun n : ℕ => (4 : ℝ) • gram (M.truncatedRootTangent θ₀ n)) atTop
      (𝓝 (fisherInformation (M.score θ₀))) := by
  rw [M.fisherInformation_eq_derivative_gram θ₀]
  exact ((gram_continuous.tendsto _).comp (M.truncatedRootTangent_tendsto θ₀)).const_smul 4

/-- Unlike the original model's derivative field, the constructed affine root
information is continuous by construction, without an extra original assumption. -/
theorem affineRootInformation_continuous (θ₀ : U) (n : ℕ) :
    Continuous (fun h : E p => (4 : ℝ) • gram
      (affineRootDerivative (M.sqrtDensityMap θ₀.val) (M.truncatedRootTangent θ₀ n) h)) :=
  continuous_const.fun_smul (gram_continuous.comp (affineRootDerivative_continuous
    (M.sqrtDensityMap θ₀.val) (M.truncatedRootTangent θ₀ n)))

/-- For every prescribed tangent accuracy there is an actual dominated probability
family with the same central law and root, genuine nonnegative square roots on
an open ball, a smooth L² root map and a central derivative within that accuracy.
No continuity of the original Fisher information or positive-density assumption
is added. The family is parametrized by displacement from the original center. -/
theorem exists_affineRoot_comparison (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : E p → X → ℝ≥0, ∃ F : E p → Lp ℝ 2 μ,
      ∃ A : E p →L[ℝ] Lp ℝ 2 μ,
      (∀ h, AEMeasurable (q h) μ) ∧
      (∀ h, IsProbabilityMeasure (μ.withDensity fun x => (q h x : ℝ≥0∞))) ∧
      (μ.withDensity fun x => (q 0 x : ℝ≥0∞)) =
        μ.withDensity (fun x => M.density θ₀.val x) ∧
      F 0 = M.sqrtDensityMap θ₀.val ∧
      (∀ h, ‖h‖ < r → ⇑(F h) =ᵐ[μ] fun x => Real.sqrt (q h x : ℝ)) ∧
      ContDiff ℝ 2 F ∧ HasFDerivAt F A 0 ∧ ‖A - M.derivative θ₀‖ ≤ ε := by
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp (M.truncatedRootTangent_tendsto θ₀)).eventually
    (gt_mem_nhds hε)).exists
  let t := centeredTruncatedScore (M.score θ₀) n
  let B : ℝ := 2 * ((n : ℝ) + 1)
  let f := M.sqrtDensityMap θ₀.val
  let A := M.truncatedRootTangent θ₀ n
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨((n : ℝ) + 1)⁻¹, inv_pos.mpr hpos, affineRootDensity f A,
    affineRoot f A, A, affineRootDensity_aemeasurable f A, ?_, ?_,
    affineRoot_zero f A, ?_, affineRoot_contDiff f A 2, affineRoot_hasFDerivAt_zero f A, hn.le⟩
  · exact M.boundedAffine_probability θ₀ t (centeredTruncatedScore_measurable _ _) B
      (centeredTruncatedScore_norm_le _ _)
  · exact M.boundedAffine_center_law θ₀ t (centeredTruncatedScore_measurable _ _) B
      (centeredTruncatedScore_norm_le _ _)
  · intro h hh
    have hball : h ∈ affineRootDomain (B / 2) := by
      change (2 * ((n : ℝ) + 1) / 2) * ‖h‖ < 1
      have hm := mul_lt_mul_of_pos_left hh hpos
      rw [mul_inv_cancel₀ hpos.ne'] at hm
      nlinarith
    exact M.boundedAffine_local_sqrt θ₀ t (centeredTruncatedScore_measurable _ _) B
      (centeredTruncatedScore_norm_le _ _) ⟨h, hball⟩

end FormalDP.DQMDensityModel
end

end

section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The actual iid comparison bound uses only two probability densities and
 their square roots. A sigma-finite restriction is constructed for this pair,
 so no sigma-finiteness of the original common reference is required. -/
theorem iid_probabilityTV_withDensity_le_sqrtDensity_distance
    (f g : X → ℝ≥0) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    [IsProbabilityMeasure (μ.withDensity fun x => f x)]
    [IsProbabilityMeasure (μ.withDensity fun x => g x)]
    (F G : Lp ℝ 2 μ)
    (hF : F =ᵐ[μ] fun x => Real.sqrt (f x : ℝ))
    (hG : G =ᵐ[μ] fun x => Real.sqrt (g x : ℝ)) (n : ℕ) :
    probabilityTV (iidLaw (μ.withDensity fun x => f x) n)
      (iidLaw (μ.withDensity fun x => g x) n) ≤
        ENNReal.ofReal (Real.sqrt (n : ℝ) * ‖F - G‖) := by
  obtain ⟨s, hs, hσ, hfs, hgs⟩ :=
    probabilityDensities_exists_sigmaFinite_restriction f g hf hg
  letI : SigmaFinite (μ.restrict s) := hσ
  letI : IsProbabilityMeasure ((μ.restrict s).withDensity fun x => f x) := by
    rw [hfs]
    infer_instance
  letI : IsProbabilityMeasure ((μ.restrict s).withDensity fun x => g x) := by
    rw [hgs]
    infer_instance
  have hFr : lpRestrict s F =ᵐ[μ.restrict s] fun x => Real.sqrt (f x : ℝ) :=
    (lpRestrict_coe s F).trans (ae_restrict_of_ae hF)
  have hGr : lpRestrict s G =ᵐ[μ.restrict s] fun x => Real.sqrt (g x : ℝ) :=
    (lpRestrict_coe s G).trans (ae_restrict_of_ae hG)
  let A (d : X → ℝ≥0) (hd : AEMeasurable d (μ.restrict s))
      (hp : IsProbabilityMeasure ((μ.restrict s).withDensity fun x => d x))
      (r : Lp ℝ 2 (μ.restrict s))
      (hr : r =ᵐ[μ.restrict s] fun x => Real.sqrt (d x : ℝ)) :
      DQMDensityModel (μ.restrict s) (Set.univ : Set (E 0)) := {
    open_domain := isOpen_univ
    density := fun _ => d
    measurable_density := fun _ => hd
    probability := fun _ => hp
    score := fun _ => {
      toFun := fun _ => 0
      memLp := by simp
      centered := integral_zero _ _ }
    sqrtDensityMap := fun _ => r
    sqrtDensityMap_eq := fun _ => hr
    derivative := fun _ => 0
    dqm := fun _ => hasFDerivAt_const _ _
    derivative_eq := fun _ h => by
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ.restrict s)] with x hx
      simpa using hx }
  have hb := DQMDensityModel.iid_probabilityTV_le_sqrtDensity_distance
      (A f hf.restrict inferInstance (lpRestrict s F) hFr)
      (A g hg.restrict inferInstance (lpRestrict s G) hGr) n
      ⟨0, Set.mem_univ _⟩ ⟨0, Set.mem_univ _⟩
  have hP := ((A f hf.restrict inferInstance (lpRestrict s F) hFr).iid_law n
    ⟨0, Set.mem_univ _⟩).trans (congrArg (fun P => iidLaw P n) hfs)
  have hQ := ((A g hg.restrict inferInstance (lpRestrict s G) hGr).iid_law n
    ⟨0, Set.mem_univ _⟩).trans (congrArg (fun P => iidLaw P n) hgs)
  rw [probabilityTV_congr_measure hP hQ] at hb
  change probabilityTV (iidLaw (μ.withDensity fun x => f x) n)
    (iidLaw (μ.withDensity fun x => g x) n) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * ‖lpRestrict s F - lpRestrict s G‖) at hb
  apply hb.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← map_sub]
  exact lpRestrict_norm_le s (F - G)

end FormalDP
end
end
