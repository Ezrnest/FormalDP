import FormalDP.Probability.UniformInterval
import FormalDP.Probability.TruncatedLaplace
import FormalDP.Probability.Laplace
import FormalDP.Probability.Gaussian
import FormalDP.Probability.GaussianSimulation
import FormalDP.LinearAlgebra.Euclidean
import FormalDP.Probability.Kernels
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Moments.Basic

/-!
# Finite-dimensional centered noise

This file records the part of the finite-dimensional profile-noise interface
which is independent of a particular optimality argument.  A noise law is a
probability measure on a finite-dimensional Euclidean space, with a centered
square-integrable identity map.  Its directional second moments provide the
covariance interface needed by the sampling endpoint.  No privacy or
optimality claim is built into this abstraction: those properties belong to
the profile-kernel and paper layers.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

namespace FormalDP

/-! ## The abstract finite-dimensional interface -/

/- A centered finite-dimensional noise law with finite second moment. -/
structure FiniteDimensionalCenteredNoise (d : ℕ) where
  law : Measure (E d)
  probability : IsProbabilityMeasure law
  memLp_two : MemLp (fun z : E d => z) 2 law
  centered : ∫ z : E d, z ∂law = 0

/- Package the law of a finite-dimensional centered noise as a probability
   measure, retaining the actual law and its probability instance. -/
def centeredNoiseProbabilityMeasure {d : ℕ}
    (N : FiniteDimensionalCenteredNoise d) : ProbabilityMeasure (E d) :=
  ⟨N.law, N.probability⟩

@[simp] theorem centeredNoiseProbabilityMeasure_coe {d : ℕ}
    (N : FiniteDimensionalCenteredNoise d) :
    (centeredNoiseProbabilityMeasure N : Measure (E d)) = N.law := rfl

namespace FiniteDimensionalCenteredNoise

variable {d : ℕ} (N : FiniteDimensionalCenteredNoise d)

instance : IsProbabilityMeasure N.law := N.probability

/-- The identity map is integrable under every finite-dimensional noise law. -/
theorem integrable_id : Integrable (fun z : E d => z) N.law :=
  N.memLp_two.integrable (by norm_num)

/-- The centered first moment recorded in the interface. -/
theorem integral_id : (∫ z : E d, z ∂N.law) = 0 := N.centered

/-- Directional second moment, i.e. the covariance quadratic form. -/
def directionalSecondMoment (u : E d) : ℝ :=
  ∫ z : E d, ⟪z, u⟫ ^ 2 ∂N.law

/-- The covariance bilinear form represented by the actual noise law. -/
def covariance (u v : E d) : ℝ :=
  ∫ z : E d, ⟪z, u⟫ * ⟪z, v⟫ ∂N.law

theorem directional_integrable (u : E d) :
    Integrable (fun z : E d => ⟪z, u⟫ ^ 2) N.law := by
  exact (N.memLp_two.inner_const (𝕜 := ℝ) u).integrable_sq

theorem covariance_integrable (u v : E d) :
    Integrable (fun z : E d => ⟪z, u⟫ * ⟪z, v⟫) N.law := by
  exact (N.memLp_two.inner_const (𝕜 := ℝ) u).integrable_mul
    (N.memLp_two.inner_const (𝕜 := ℝ) v)

theorem covariance_eq_directionalSecondMoment (u : E d) :
    N.covariance u u = N.directionalSecondMoment u := by
  unfold covariance directionalSecondMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by ring

theorem covariance_comm (u v : E d) : N.covariance u v = N.covariance v u := by
  unfold covariance
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by ring

theorem directionalSecondMoment_eq_integral (u : E d) :
    N.directionalSecondMoment u = ∫ z : E d, ⟪z, u⟫ ^ 2 ∂N.law := rfl

theorem directionalSecondMoment_nonneg (u : E d) :
    0 ≤ N.directionalSecondMoment u := by
  exact integral_nonneg (fun z => sq_nonneg _)

theorem covariance_self_nonneg (u : E d) : 0 ≤ N.covariance u u := by
  rw [N.covariance_eq_directionalSecondMoment]
  exact N.directionalSecondMoment_nonneg u

theorem directionalSecondMoment_smul (a : ℝ) (u : E d) :
    N.directionalSecondMoment (a • u) = a ^ 2 * N.directionalSecondMoment u := by
  unfold directionalSecondMoment
  have he : (fun z : E d => ⟪z, a • u⟫ ^ 2) =
      fun z => a ^ 2 * ⟪z, u⟫ ^ 2 := by
    funext z
    simp only [inner_smul_right]
    ring
  rw [he, integral_const_mul]

theorem directionalSecondMoment_zero : N.directionalSecondMoment (0 : E d) = 0 := by
  simp [directionalSecondMoment]

/-- Total noise energy, the trace of the covariance in Euclidean coordinates. -/
def secondMoment : ℝ := ∫ z : E d, ‖z‖ ^ 2 ∂N.law

theorem secondMoment_eq_integral :
    N.secondMoment = ∫ z : E d, ‖z‖ ^ 2 ∂N.law := rfl

/-- The centered second-order energy seen by a continuous linear weight.

The weight need not be positive for this real-valued definition.  Positivity
is imposed by the risk lemmas that turn it into an extended nonnegative loss.
-/
def weightedSecondMoment (W : E d →L[ℝ] E d) : ℝ :=
  ∫ z : E d, ⟪z, W z⟫ ∂N.law

theorem weightedSecondMoment_eq_integral (W : E d →L[ℝ] E d) :
    N.weightedSecondMoment W = ∫ z : E d, ⟪z, W z⟫ ∂N.law := rfl

theorem secondMoment_nonneg : 0 ≤ N.secondMoment := by
  exact integral_nonneg (fun z => sq_nonneg _)

theorem secondMoment_integrable : Integrable (fun z : E d => ‖z‖ ^ 2) N.law :=
  N.memLp_two.integrable_norm_pow'

/-- The actual weighted noise energy is bounded by its Euclidean second
moment times the operator norm, without any sign or nonsingularity assumption
on the weight. -/
theorem weightedSecondMoment_le_opNorm (W : E d →L[ℝ] E d) :
    N.weightedSecondMoment W ≤ ‖W‖ * N.secondMoment := by
  have hb (z : E d) : ‖⟪z, W z⟫‖ ≤ ‖W‖ * ‖z‖ ^ 2 := by
    calc
      _ ≤ ‖z‖ * ‖W z‖ := norm_inner_le_norm _ _
      _ ≤ ‖z‖ * (‖W‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (W.le_opNorm z) (norm_nonneg _)
      _ = _ := by ring
  have hu := N.secondMoment_integrable.const_mul ‖W‖
  have hi : Integrable (fun z : E d => ⟪z, W z⟫) N.law :=
    hu.mono' (by fun_prop) (Filter.Eventually.of_forall hb)
  calc
    _ ≤ ∫ z : E d, ‖W‖ * ‖z‖ ^ 2 ∂N.law :=
      integral_mono hi hu (fun z => (le_abs_self _).trans (hb z))
    _ = _ := by rw [integral_const_mul]; rfl

theorem secondMoment_eq_sum_directional :
    N.secondMoment = ∑ i : Fin d,
      N.directionalSecondMoment (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  unfold secondMoment directionalSecondMoment
  rw [← integral_finsetSum _ (fun i _ =>
    N.directional_integrable (EuclideanSpace.basisFun (Fin d) ℝ i))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change ‖z‖ ^ 2 = ∑ i : Fin d,
      ⟪z, EuclideanSpace.basisFun (Fin d) ℝ i⟫ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [EuclideanSpace.inner_basisFun_real]

/-! ## Translation and the fixed covariance interface -/

/-- Translate a centered noise law by a deterministic finite-dimensional signal. -/
def translatedLaw (a : E d) : Measure (E d) :=
  N.law.map (fun z => a + z)

instance translatedLaw_probability (a : E d) :
    IsProbabilityMeasure (N.translatedLaw a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem translatedLaw_apply (a : E d) :
    N.translatedLaw a = N.law.map (fun z => a + z) := rfl

theorem translatedLaw_centered (a : E d) :
    (∫ z : E d, z - a ∂N.translatedLaw a) = 0 := by
  rw [translatedLaw, integral_map (by fun_prop) (by fun_prop)]
  have hfun : (fun z : E d => (a + z) - a) = fun z => z := by
    funext z
    simp [add_sub_cancel_left]
  rw [hfun, N.integral_id]

theorem translatedLaw_directionalSecondMoment (a u : E d) :
    (∫ z : E d, ⟪z - a, u⟫ ^ 2 ∂N.translatedLaw a) =
      N.directionalSecondMoment u := by
  rw [translatedLaw, integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [add_sub_cancel_left]

theorem translatedLaw_secondMoment (a : E d) :
    (∫ z : E d, ‖z - a‖ ^ 2 ∂N.translatedLaw a) = N.secondMoment := by
  rw [translatedLaw, integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [add_sub_cancel_left]

/-! ## Scaling -/

/-- Scale a finite-dimensional centered noise law by a real factor. -/
def scaledLaw (c : ℝ) : Measure (E d) :=
  N.law.map (fun z => c • z)

instance scaledLaw_probability (c : ℝ) : IsProbabilityMeasure (N.scaledLaw c) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem scaledLaw_centered (c : ℝ) :
    (∫ z : E d, z ∂N.scaledLaw c) = 0 := by
  rw [scaledLaw, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_smul, N.integral_id, smul_zero]

/- A scaled law is again a finite-dimensional centered noise object.  Keeping
   this packaging explicit lets release and risk interfaces use the actual
   scale appearing in a finite-sample mechanism. -/
def scaledNoise (c : ℝ) : FiniteDimensionalCenteredNoise d where
  law := N.scaledLaw c
  probability := inferInstance
  memLp_two := by
    refine ⟨by fun_prop, ?_⟩
    rw [scaledLaw, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
    have hfun : (fun z : E d => z) ∘ (fun z => c • z) =
        c • (fun z : E d => z) := by
      funext z
      simp
    rw [hfun, eLpNorm_const_smul]
    exact ENNReal.mul_lt_top (by simp) N.memLp_two.2
  centered := N.scaledLaw_centered c

@[simp] theorem scaledNoise_law (c : ℝ) :
    (N.scaledNoise c).law = N.scaledLaw c := rfl

/- A continuous linear image of a finite-dimensional centered noise law is
   again a finite-dimensional centered noise law.  The `MemLp` proof uses the
   operator map on the identity and keeps the finite second-moment assumption
   explicit in the structure. -/
def mapLinearNoise {e : ℕ} (L : E d →L[ℝ] E e) :
    FiniteDimensionalCenteredNoise e where
  law := N.law.map L
  probability := Measure.isProbabilityMeasure_map (by fun_prop)
  memLp_two := by
    refine ⟨by fun_prop, ?_⟩
    rw [eLpNorm_map_measure (by fun_prop) (by fun_prop)]
    have hfun : (fun z : E e => z) ∘ L = fun z : E d => L z := by
      funext z
      rfl
    rw [hfun]
    exact (N.memLp_two.continuousLinearMap_comp L).2
  centered := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    rw [L.integral_comp_comm N.integrable_id]
    rw [N.integral_id, map_zero]

@[simp] theorem mapLinearNoise_law {e : ℕ} (L : E d →L[ℝ] E e) :
    (N.mapLinearNoise L).law = N.law.map L := rfl

/- The directional covariance of the image is the original covariance
   evaluated at the adjoint direction. -/
theorem mapLinearNoise_directionalSecondMoment {e : ℕ}
    (L : E d →L[ℝ] E e) (u : E e) :
    (N.mapLinearNoise L).directionalSecondMoment u =
      N.directionalSecondMoment (L.adjoint u) := by
  unfold mapLinearNoise directionalSecondMoment
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hinner : ⟪L z, u⟫ = ⟪z, L.adjoint u⟫ := by
    calc
      ⟪L z, u⟫ = ⟪u, L z⟫ := real_inner_comm _ _
      _ = ⟪L.adjoint u, z⟫ := (L.adjoint_inner_left z u).symm
      _ = ⟪z, L.adjoint u⟫ := real_inner_comm _ _
  rw [hinner]

theorem scaledLaw_directionalSecondMoment (c : ℝ) (u : E d) :
    (∫ z : E d, ⟪z, u⟫ ^ 2 ∂N.scaledLaw c) =
      c ^ 2 * N.directionalSecondMoment u := by
  rw [scaledLaw, integral_map (by fun_prop) (by fun_prop)]
  have he : (fun z : E d => ⟪c • z, u⟫ ^ 2) =
      fun z => c ^ 2 * ⟪z, u⟫ ^ 2 := by
    funext z
    simp only [inner_smul_left_eq_smul]
    ring
  rw [he, integral_const_mul]
  rfl

theorem scaledLaw_secondMoment (c : ℝ) :
    (∫ z : E d, ‖z‖ ^ 2 ∂N.scaledLaw c) = c ^ 2 * N.secondMoment := by
  rw [scaledLaw, integral_map (by fun_prop) (by fun_prop)]
  have he : (fun z : E d => ‖c • z‖ ^ 2) =
      fun z => c ^ 2 * ‖z‖ ^ 2 := by
    funext z
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (|c| * ‖z‖) ^ 2 = |c| ^ 2 * ‖z‖ ^ 2 := by ring
      _ = c ^ 2 * ‖z‖ ^ 2 := by rw [sq_abs]
  rw [he, integral_const_mul]
  rfl

/- A continuous linear weight sees the same quadratic scaling as the total
   second moment. -/
theorem weightedSecondMoment_scaledLaw
    (W : E d →L[ℝ] E d) (c : ℝ) :
    (N.scaledNoise c).weightedSecondMoment W =
      c ^ 2 * N.weightedSecondMoment W := by
  unfold FiniteDimensionalCenteredNoise.weightedSecondMoment
    FiniteDimensionalCenteredNoise.scaledNoise
    FiniteDimensionalCenteredNoise.scaledLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he : (fun z : E d => ⟪c • z, W (c • z)⟫) =
      fun z => c ^ 2 * ⟪z, W z⟫ := by
    funext z
    rw [map_smul, inner_smul_left_eq_smul, inner_smul_right_eq_smul]
    ring
  rw [he, integral_const_mul]

@[simp] theorem scaledNoise_secondMoment (c : ℝ) :
    (N.scaledNoise c).secondMoment = c ^ 2 * N.secondMoment := by
  change (∫ z : E d, ‖z‖ ^ 2 ∂N.scaledLaw c) = c ^ 2 * N.secondMoment
  exact N.scaledLaw_secondMoment c

theorem scaledLaw_covariance (c : ℝ) (u v : E d) :
    (∫ z : E d, ⟪z, u⟫ * ⟪z, v⟫ ∂N.scaledLaw c) =
      c ^ 2 * N.covariance u v := by
  rw [scaledLaw, integral_map (by fun_prop) (by fun_prop)]
  have he : (fun z : E d => ⟪c • z, u⟫ * ⟪c • z, v⟫) =
      fun z => c ^ 2 * (⟪z, u⟫ * ⟪z, v⟫) := by
    funext z
    simp only [inner_smul_left_eq_smul]
    ring
  rw [he, integral_const_mul]
  rfl

/-! ## The additive-noise Markov kernel -/

/-- The kernel which adds the centered noise law to its finite-dimensional
input.  Privacy properties of this kernel are intentionally left to the
profile layer; this definition only packages the probabilistic experiment. -/
def noiseKernel : Kernel (E d) (E d) :=
  (Kernel.id ×ₖ Kernel.const (E d) N.law).map
    (fun p : E d × E d => p.1 + p.2)

theorem noiseKernel_isMarkov : IsMarkovKernel N.noiseKernel := by
  unfold noiseKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

attribute [instance] noiseKernel_isMarkov

@[simp] theorem noiseKernel_apply (x : E d) :
    N.noiseKernel x = N.translatedLaw x := by
  rw [noiseKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change N.law.map (fun z : E d => x + z) = N.law.map (fun z : E d => x + z)
  rfl

/- Applying the image noise kernel at `x` is the pushforward of the original
   noise law by `z ↦ x + L z`.  This is the concrete release identity used by
   finite-dimensional influence and target maps. -/
theorem mapLinearNoise_noiseKernel_apply {e : ℕ}
    (L : E d →L[ℝ] E e) (x : E e) :
    (N.mapLinearNoise L).noiseKernel x =
      N.law.map (fun z : E d => x + L z) := by
  rw [noiseKernel_apply, translatedLaw, mapLinearNoise_law]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end FiniteDimensionalCenteredNoise

/-! ## The standard Gaussian candidate -/

/-- The standard isotropic Gaussian candidate in every finite-dimensional output.

The law is the standard Gaussian on `E d`.  The identity-map moment field is
transported through the coordinate representation so that it uses the same
`MemLp` topology as the noise interface. -/
def standardGaussianProfileNoise (d : ℕ) : FiniteDimensionalCenteredNoise d where
  law := stdGaussian (E d)
  probability := inferInstance
  memLp_two := by
    rw [stdGaussian_eq_coordinateGaussian]
    exact coordinateGaussian_memLp (0 : E d) 1 2 (by norm_num)
  centered := integral_id_stdGaussian

@[simp]
theorem standardGaussianProfileNoise_apply (d : ℕ) :
    (standardGaussianProfileNoise d).law = stdGaussian (E d) := rfl

theorem standardGaussianProfileNoise_centered (d : ℕ) :
    (∫ z : E d, z ∂(standardGaussianProfileNoise d).law) = 0 :=
  (standardGaussianProfileNoise d).centered

/-- Every scalar direction of the standard Gaussian has variance `‖u‖²`. -/
theorem standardGaussianProfileNoise_directionalSecondMoment (d : ℕ) (u : E d) :
    (standardGaussianProfileNoise d).directionalSecondMoment u = ‖u‖ ^ 2 := by
  unfold FiniteDimensionalCenteredNoise.directionalSecondMoment
  change (∫ z : E d, ⟪z, u⟫ ^ 2 ∂stdGaussian (E d)) = ‖u‖ ^ 2
  have hmean' := integral_strongDual_stdGaussian (E := E d) (innerSL ℝ u)
  have hmean : (∫ z : E d, ⟪z, u⟫ ∂stdGaussian (E d)) = 0 := by
    rw [← hmean']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      simp only [innerSL_apply_apply, real_inner_comm]
  have hvar := variance_of_integral_eq_zero
    (X := fun z : E d => ⟪z, u⟫) (μ := stdGaussian (E d))
    (by fun_prop) hmean
  rw [← hvar]
  convert variance_dual_stdGaussian (innerSL ℝ u) using 1
  · congr 1
    funext z
    simp [innerSL_apply_apply, real_inner_comm]
  · simp [innerSL_apply_norm]

/- The trace of the isotropic covariance is exactly the output dimension. -/
theorem standardGaussianProfileNoise_secondMoment (d : ℕ) :
    (standardGaussianProfileNoise d).secondMoment = d := by
  rw [(standardGaussianProfileNoise d).secondMoment_eq_sum_directional]
  simp_rw [standardGaussianProfileNoise_directionalSecondMoment]
  have hnorm (i : Fin d) :
      ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 := by
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i
  simp_rw [hnorm]
  simp

/-! ## The κ=0 scalar uniform candidate -/

/- The normalized κ=0 scalar candidate, represented on `E 1` by one coordinate. -/
def uniformProfileNoise : FiniteDimensionalCenteredNoise 1 where
  law := uniformHalfLaw.map (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
  probability := Measure.isProbabilityMeasure_map (by fun_prop)
  memLp_two := by
    let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
    have hf : Measurable f := by fun_prop
    have hbound : ∀ᵐ x ∂uniformHalfLaw, ‖f x‖ ≤ 1 / 2 := by
      filter_upwards [uniformHalfLaw_ae_mem_Icc] with x hx
      rw [show f x = x • euclideanCoordinateEquiv 1 (fun _ => 1) by
        apply PiLp.ext
        intro i
        fin_cases i
        simp [f, euclideanCoordinateEquiv]]
      rw [norm_smul]
      have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
        simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
      rw [hunit, Real.norm_eq_abs]
      have hx' : |x| ≤ (1 / 2 : ℝ) :=
        abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa using hx'
    exact (memLp_map_measure_iff (by fun_prop) hf.aemeasurable).2
      (MemLp.of_bound (hf.aestronglyMeasurable) (1 / 2) hbound)
  centered := by
    let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
    have hf : Measurable f := by fun_prop
    rw [integral_map hf.aemeasurable (by fun_prop)]
    have heq : f = fun x : ℝ => x • euclideanCoordinateEquiv 1 (fun _ => 1) := by
      funext x
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [heq]
    change (∫ x : ℝ, x • euclideanCoordinateEquiv 1 (fun _ => 1) ∂uniformHalfLaw) = 0
    rw [integral_smul_const, uniformHalfLaw_integral_id, zero_smul]

theorem uniformProfileNoise_secondMoment :
    uniformProfileNoise.secondMoment = 1 / 12 := by
  unfold uniformProfileNoise FiniteDimensionalCenteredNoise.secondMoment
  let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
  rw [integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ => ‖f x‖ ^ 2) = fun x => x ^ 2 := by
    funext x
    have hf : f x = x • euclideanCoordinateEquiv 1 (fun _ => 1) := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [hf, norm_smul]
    have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
      simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
    simp only [hunit, Real.norm_eq_abs, mul_one, sq_abs]
  rw [heq, uniformHalfLaw_integral_sq]

theorem uniformProfileNoise_centered :
    (∫ z : E 1, z ∂uniformProfileNoise.law) = 0 :=
  uniformProfileNoise.centered

theorem uniformProfileNoise_memLp_two :
    MemLp (fun z : E 1 => z) 2 uniformProfileNoise.law :=
  uniformProfileNoise.memLp_two

theorem uniformProfileNoise_ae_norm_le :
    ∀ᵐ z ∂uniformProfileNoise.law, ‖z‖ ≤ (1 / 2 : ℝ) := by
  let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
  have hf : Measurable f := by fun_prop
  have hbound : ∀ᵐ x ∂uniformHalfLaw, ‖f x‖ ≤ (1 / 2 : ℝ) := by
    filter_upwards [uniformHalfLaw_ae_mem_Icc] with x hx
    have heq : f x = x • euclideanCoordinateEquiv 1 (fun _ => 1) := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [heq, norm_smul]
    have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
      simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
    rw [hunit, Real.norm_eq_abs]
    have hx' : |x| ≤ (1 / 2 : ℝ) :=
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa using hx'
  rw [show uniformProfileNoise.law = uniformHalfLaw.map f by rfl]
  exact (ae_map_iff hf.aemeasurable
    (measurableSet_le continuous_norm.measurable measurable_const)).mpr hbound

/-! ## The finite-radius interior profile candidate -/

/-- The centered truncated-Laplace law represented on the one-dimensional
Euclidean space.  The profile certificate is kept separate in
`Privacy.ProfileTruncatedLaplace`; this definition records only the
probability and moment interface needed by finite-dimensional risk arguments. -/
def truncatedLaplaceProfileNoise (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    FiniteDimensionalCenteredNoise 1 where
  law := truncatedLaplaceLaw κ L |>.map
    (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
  probability := by
    letI : IsProbabilityMeasure (truncatedLaplaceLaw κ L) :=
      truncatedLaplaceLaw_isProbability κ L hκ hL
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  memLp_two := by
    letI : IsProbabilityMeasure (truncatedLaplaceLaw κ L) :=
      truncatedLaplaceLaw_isProbability κ L hκ hL
    let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
    have hf : Measurable f := by fun_prop
    have hbound : ∀ᵐ x ∂truncatedLaplaceLaw κ L, ‖f x‖ ≤ L := by
      filter_upwards [truncatedLaplaceLaw_ae_mem_Icc κ L] with x hx
      have heq : f x = x • euclideanCoordinateEquiv 1 (fun _ => 1) := by
        apply PiLp.ext
        intro i
        fin_cases i
        simp [f, euclideanCoordinateEquiv]
      rw [heq, norm_smul]
      have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
        simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
      rw [hunit, Real.norm_eq_abs]
      simpa using (abs_le.mpr hx)
    exact (memLp_map_measure_iff (by fun_prop) hf.aemeasurable).2
      (MemLp.of_bound hf.aestronglyMeasurable L hbound)
  centered := by
    let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
    have hf : Measurable f := by fun_prop
    rw [integral_map hf.aemeasurable (by fun_prop)]
    have heq : f = fun x : ℝ => x • euclideanCoordinateEquiv 1 (fun _ => 1) := by
      funext x
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [heq]
    change (∫ x : ℝ, x • euclideanCoordinateEquiv 1 (fun _ => 1)
      ∂truncatedLaplaceLaw κ L) = 0
    rw [integral_smul_const, truncatedLaplaceLaw_integral_id κ L hκ hL,
      zero_smul]

theorem truncatedLaplaceProfileNoise_centered
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    (∫ z : E 1, z ∂(truncatedLaplaceProfileNoise κ L hκ hL).law) = 0 :=
  (truncatedLaplaceProfileNoise κ L hκ hL).centered

theorem truncatedLaplaceProfileNoise_memLp_two
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    MemLp (fun z : E 1 => z) 2
      (truncatedLaplaceProfileNoise κ L hκ hL).law :=
  (truncatedLaplaceProfileNoise κ L hκ hL).memLp_two

theorem truncatedLaplaceProfileNoise_ae_norm_le
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    ∀ᵐ z ∂(truncatedLaplaceProfileNoise κ L hκ hL).law, ‖z‖ ≤ L := by
  let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
  have hf : Measurable f := by fun_prop
  have hbound : ∀ᵐ x ∂truncatedLaplaceLaw κ L, ‖f x‖ ≤ L := by
    filter_upwards [truncatedLaplaceLaw_ae_mem_Icc κ L] with x hx
    have heq : f x = x • euclideanCoordinateEquiv 1 (fun _ => 1) := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [heq, norm_smul]
    have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
      simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
    rw [hunit, Real.norm_eq_abs]
    simpa using (abs_le.mpr hx)
  rw [show (truncatedLaplaceProfileNoise κ L hκ hL).law =
    (truncatedLaplaceLaw κ L).map f by rfl]
  exact (ae_map_iff hf.aemeasurable
    (measurableSet_le continuous_norm.measurable measurable_const)).mpr hbound

theorem truncatedLaplaceProfileNoise_secondMoment
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    (truncatedLaplaceProfileNoise κ L hκ hL).secondMoment =
      ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L := by
  letI : IsProbabilityMeasure (truncatedLaplaceLaw κ L) :=
    truncatedLaplaceLaw_isProbability κ L hκ hL
  unfold truncatedLaplaceProfileNoise FiniteDimensionalCenteredNoise.secondMoment
  let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
  rw [integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ => ‖f x‖ ^ 2) = fun x => x ^ 2 := by
    funext x
    have hx : f x = x • euclideanCoordinateEquiv 1 (fun _ => 1) := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [hx, norm_smul]
    have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
      simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
    simp only [hunit, Real.norm_eq_abs, mul_one, sq_abs]
  rw [heq, truncatedLaplaceLaw_integral_sq κ L hκ hL]

/-- A bounded noise law has every fourth norm moment finite. -/
theorem FiniteDimensionalCenteredNoise.memLp_four_of_ae_norm_le
    (N : FiniteDimensionalCenteredNoise d) (R : ℝ)
    (hR : ∀ᵐ z ∂N.law, ‖z‖ ≤ R) : MemLp id 4 N.law :=
  MemLp.of_bound (by fun_prop) R hR

/-- A support radius supplies an explicit extended fourth-moment bound. -/
theorem FiniteDimensionalCenteredNoise.lintegral_norm_four_le_of_ae_norm_le
    (N : FiniteDimensionalCenteredNoise d) (R : ℝ)
    (hR : ∀ᵐ z ∂N.law, ‖z‖ ≤ R) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂N.law) ≤ ENNReal.ofReal (R ^ 4) := by
  calc
    _ ≤ ∫⁻ _ : E d, ENNReal.ofReal (R ^ 4) ∂N.law := by
      apply lintegral_mono_ae
      filter_upwards [hR] with z hz
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hz 4)
    _ = _ := by simp

/-- Finite fourth moment for the uniform endpoint candidate. -/
theorem uniformProfileNoise_memLp_four : MemLp id 4 uniformProfileNoise.law :=
  uniformProfileNoise.memLp_four_of_ae_norm_le (1 / 2) uniformProfileNoise_ae_norm_le

/-- A uniform fourth-moment bound for the bounded endpoint noise. -/
theorem uniformProfileNoise_lintegral_norm_four_le :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂uniformProfileNoise.law) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 4) :=
  uniformProfileNoise.lintegral_norm_four_le_of_ae_norm_le (1 / 2)
    uniformProfileNoise_ae_norm_le

theorem uniformProfileNoise_lintegral_norm_four_ne_top :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂uniformProfileNoise.law) ≠ ∞ := by
  exact ne_of_lt (uniformProfileNoise_lintegral_norm_four_le.trans_lt
    ENNReal.ofReal_lt_top)

/-- Finite fourth moment for each finite-radius profile candidate. -/
theorem truncatedLaplaceProfileNoise_memLp_four
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    MemLp id 4 (truncatedLaplaceProfileNoise κ L hκ hL).law :=
  (truncatedLaplaceProfileNoise κ L hκ hL).memLp_four_of_ae_norm_le L
    (truncatedLaplaceProfileNoise_ae_norm_le hκ hL)

/-- The bound depends on the support radius, without inverse-rate factors. -/
theorem truncatedLaplaceProfileNoise_lintegral_norm_four_le
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(truncatedLaplaceProfileNoise κ L hκ hL).law) ≤
      ENNReal.ofReal (L ^ 4) :=
  (truncatedLaplaceProfileNoise κ L hκ hL).lintegral_norm_four_le_of_ae_norm_le L
    (truncatedLaplaceProfileNoise_ae_norm_le hκ hL)

theorem truncatedLaplaceProfileNoise_lintegral_norm_four_ne_top
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
      (truncatedLaplaceProfileNoise κ L hκ hL).law) ≠ ∞ := by
  exact ne_of_lt ((truncatedLaplaceProfileNoise_lintegral_norm_four_le hκ hL).trans_lt
    ENNReal.ofReal_lt_top)

/-! ## The untruncated centered Laplace profile candidate -/

/-- The positive-rate centered Laplace law represented on the one-dimensional
Euclidean space. -/
def laplaceRateProfileNoise (κ : ℝ) (hκ : 0 < κ) :
    FiniteDimensionalCenteredNoise 1 where
  law := (laplaceLocationLaw 0 κ⁻¹).map
    (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
  probability := Measure.isProbabilityMeasure_map (by fun_prop)
  memLp_two := by
    let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
    have hf : Measurable f := by fun_prop
    have hcomp : AEStronglyMeasurable (fun z : E 1 => z)
        ((laplaceLocationLaw 0 κ⁻¹).map f) := by
      exact measurable_id.aestronglyMeasurable
    apply (memLp_map_measure_iff hcomp hf.aemeasurable).2
    have hcomp_src : AEStronglyMeasurable ((fun z : E 1 => z) ∘ f)
        (laplaceLocationLaw 0 κ⁻¹) := by
      exact (measurable_id.comp hf).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hcomp_src).2
    change Integrable (fun x : ℝ => ‖f x‖ ^ 2)
      (laplaceLocationLaw 0 κ⁻¹)
    have hsq : Integrable (fun x : ℝ => x ^ 2)
        (laplaceLocationLaw 0 κ⁻¹) := by
      rw [laplaceLocationLaw]
      apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
      have hscaled : Integrable (fun x : ℝ => (κ⁻¹) ^ 2 * x ^ 2)
          standardLaplaceLaw := standardLaplaceLaw_integrable_sq.const_mul _
      convert hscaled using 1
      funext x
      simp [Function.comp_apply]
      ring
    have hnorm (x : ℝ) : ‖f x‖ ^ 2 = x ^ 2 := by
      have hf' : f x = x • euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ)) := by
        apply PiLp.ext
        intro i
        fin_cases i
        simp [f, euclideanCoordinateEquiv]
      rw [hf', norm_smul]
      have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
        simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
      simp only [hunit, Real.norm_eq_abs, mul_one, sq_abs]
    simpa [hnorm] using hsq
  centered := by
    let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
    have hf : Measurable f := by fun_prop
    change (∫ z : E 1, z ∂(laplaceLocationLaw 0 κ⁻¹).map f) = 0
    rw [integral_map hf.aemeasurable (by fun_prop)]
    have heq : f = fun x : ℝ => x • euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ)) := by
      funext x
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [heq]
    change (∫ x : ℝ, x • euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))
      ∂laplaceLocationLaw 0 κ⁻¹) = 0
    rw [integral_smul_const]
    have hcenter : (∫ x : ℝ, x ∂laplaceLocationLaw 0 κ⁻¹) = 0 := by
      simpa only [sub_zero] using laplaceLocationLaw_centered_integral 0 κ⁻¹
    rw [hcenter, zero_smul]

theorem laplaceRateProfileNoise_lintegral_norm_four_ne_top
    (κ : ℝ) (hκ : 0 < κ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(laplaceRateProfileNoise κ hκ).law) ≠ ∞ := by
  change (∫⁻ z : E 1, ENNReal.ofReal (‖z‖ ^ 4) ∂
      (laplaceLocationLaw 0 κ⁻¹).map
        (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))) ≠ ∞
  let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
  have hfour : Integrable (fun z : E 1 => ‖z‖ ^ 4)
      ((laplaceLocationLaw 0 κ⁻¹).map f) := by
    apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    have hscalar : Integrable (fun x : ℝ => x ^ 4)
        (laplaceLocationLaw 0 κ⁻¹) := by
      simpa only [sub_zero] using laplaceLocationLaw_integrable_centered_fourth 0 κ⁻¹
    convert hscalar using 1
    funext x
    simp only [Function.comp_apply]
    have hf : f x = x • euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ)) := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [hf, norm_smul]
    have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
      simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
    rw [hunit, Real.norm_eq_abs, mul_one]
    calc
      |x| ^ 4 = |x ^ 4| := (abs_pow x 4).symm
      _ = x ^ 4 := abs_of_nonneg (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hfour
    (Filter.Eventually.of_forall (fun z => by positivity))]
  exact ENNReal.ofReal_ne_top

/-- The Gaussian candidate also has a finite fourth norm moment. -/
theorem standardGaussianProfileNoise_memLp_four (d : ℕ) :
    MemLp id 4 (standardGaussianProfileNoise d).law := by
  change MemLp id 4 (stdGaussian (E d))
  rw [stdGaussian_eq_coordinateGaussian]
  exact coordinateGaussian_memLp (0 : E d) 1 4 (by norm_num)

/-- Linear images retain the fourth moment, including singular maps. -/
theorem gaussianLinearImage_integrable_norm_four {e : ℕ} (A : E d →L[ℝ] E e) :
    Integrable (fun z : E e => ‖z‖ ^ 4) ((stdGaussian (E d)).map A) := by
  have h : MemLp id 4 (stdGaussian (E d)) := standardGaussianProfileNoise_memLp_four d
  have hi : MemLp id 4 ((stdGaussian (E d)).map A) :=
    (memLp_map_measure_iff (by fun_prop) A.measurable.aemeasurable).mpr
      (h.continuousLinearMap_comp A)
  exact hi.integrable_norm_pow'

/-- The extended fourth moment is finite before any real-valued risk conversion. -/
theorem gaussianLinearImage_lintegral_norm_four_ne_top {e : ℕ}
    (A : E d →L[ℝ] E e) :
    (∫⁻ z : E e, ENNReal.ofReal (‖z‖ ^ 4) ∂(stdGaussian (E d)).map A) ≠ ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (gaussianLinearImage_integrable_norm_four A)
    (Filter.Eventually.of_forall (fun z => by positivity))]
  exact ENNReal.ofReal_ne_top

/-- Fourth moments scale exactly, including zero and negative scales. -/
theorem FiniteDimensionalCenteredNoise.scaledLaw_lintegral_norm_four
    (N : FiniteDimensionalCenteredNoise d) (c : ℝ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂N.scaledLaw c) =
      ENNReal.ofReal (c ^ 4) * ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂N.law := by
  rw [FiniteDimensionalCenteredNoise.scaledLaw, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs,
    show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x => by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul],
    ENNReal.ofReal_mul (by positivity : 0 ≤ c ^ 4)]
  rw [lintegral_const_mul _ (by fun_prop)]

/-- A scaled support bound controls fourth moments through the scaled radius. -/
theorem FiniteDimensionalCenteredNoise.scaledLaw_lintegral_norm_four_le
    (N : FiniteDimensionalCenteredNoise d) (c R : ℝ)
    (hR : ∀ᵐ z ∂N.law, ‖z‖ ≤ R) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂N.scaledLaw c) ≤
      ENNReal.ofReal ((c * R) ^ 4) := by
  rw [N.scaledLaw_lintegral_norm_four c, mul_pow,
    ENNReal.ofReal_mul (by positivity : 0 ≤ c ^ 4)]
  exact mul_le_mul' le_rfl (N.lintegral_norm_four_le_of_ae_norm_le R hR)

/-! ## Fourth-moment propagation through the additive kernel -/

private lemma real_fourth_add_le (a b : ℝ) :
    (a+b)^4 ≤ 8*(a^4+b^4) := by
  nlinarith [sq_nonneg (a^2 - b^2), sq_nonneg (a - b), sq_nonneg (a+b)]
private lemma ennreal_fourth_add_norm {d : ℕ} (x z : E d) :
    ENNReal.ofReal (‖x+z‖^4) ≤
      8 * (ENNReal.ofReal (‖x‖^4) + ENNReal.ofReal (‖z‖^4)) := by
  rw [show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) by norm_num]
  rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 4)
      (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 4),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8)]
  apply ENNReal.ofReal_le_ofReal
  have hnorm : ‖x + z‖ ≤ ‖x‖ + ‖z‖ := norm_add_le x z
  have hpow : ‖x + z‖ ^ 4 ≤ (‖x‖ + ‖z‖) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 4
  exact hpow.trans (real_fourth_add_le _ _)
namespace FiniteDimensionalCenteredNoise
variable {d : ℕ} (N : FiniteDimensionalCenteredNoise d)
/-- Extended fourth norm moment; finite second moments do not force this to be finite. -/
def fourthMoment : ℝ≥0∞ := ∫⁻ z : E d, ENNReal.ofReal (‖z‖ ^ 4) ∂N.law
@[simp] theorem fourthMoment_def : N.fourthMoment = ∫⁻ z : E d, ENNReal.ofReal (‖z‖ ^ 4) ∂N.law := rfl
/-- Fourth error moment of one translated noise fiber. -/
theorem noiseKernel_sub_fourthMoment_le (x θ : E d) :
    (∫⁻ y : E d, ENNReal.ofReal (‖y - θ‖ ^ 4) ∂N.noiseKernel x) ≤
      8 * (ENNReal.ofReal (‖x - θ‖ ^ 4) + N.fourthMoment) := by
  rw [N.noiseKernel_apply, translatedLaw,
    lintegral_map (by fun_prop) (by fun_prop)]
  calc
    (∫⁻ z : E d, ENNReal.ofReal (‖x + z - θ‖ ^ 4) ∂N.law) ≤
        ∫⁻ z : E d, 8 * (ENNReal.ofReal (‖x - θ‖ ^ 4) +
          ENNReal.ofReal (‖z‖ ^ 4)) ∂N.law := by
      apply lintegral_mono
      intro z
      have he : x + z - θ = (x - θ) + z := by abel
      change ENNReal.ofReal (‖x + z - θ‖ ^ 4) ≤
        8 * (ENNReal.ofReal (‖x - θ‖ ^ 4) + ENNReal.ofReal (‖z‖ ^ 4))
      rw [he]
      exact ennreal_fourth_add_norm (x - θ) z
    _ = 8 * (ENNReal.ofReal (‖x - θ‖ ^ 4) + N.fourthMoment) := by
      rw [lintegral_const_mul _ (by fun_prop)]
      have he : (fun z : E d => ENNReal.ofReal (‖x - θ‖ ^ 4) + ENNReal.ofReal (‖z‖ ^ 4)) =
          (fun z => ENNReal.ofReal (‖x - θ‖ ^ 4) +
            (fun z : E d => ENNReal.ofReal (‖z‖ ^ 4)) z) := by rfl
      rw [he, lintegral_add_left (by fun_prop)]
      rw [lintegral_const]
      simp [fourthMoment]

/-- Fourth error moment after averaging additive noise over an input law. -/
theorem bind_noiseKernel_sub_fourthMoment_le
    (P : ProbabilityMeasure (E d)) (θ : E d) (Cx : ℝ≥0∞)
    (hCx : (∫⁻ x : E d, ENNReal.ofReal (‖x - θ‖ ^ 4)
      ∂(P : Measure (E d))) ≤ Cx) :
    (∫⁻ y : E d, ENNReal.ofReal (‖y - θ‖ ^ 4) ∂
      ((P : Measure (E d)).bind N.noiseKernel)) ≤
      8 * (Cx + N.fourthMoment) := by
  rw [Measure.lintegral_bind N.noiseKernel.aemeasurable]
  · calc
      (∫⁻ x : E d, ∫⁻ y : E d, ENNReal.ofReal (‖y - θ‖ ^ 4) ∂N.noiseKernel x ∂(P : Measure (E d))) ≤
          ∫⁻ x : E d, 8 * (ENNReal.ofReal (‖x - θ‖ ^ 4) + N.fourthMoment) ∂(P : Measure (E d)) := by
        apply lintegral_mono
        intro x
        exact N.noiseKernel_sub_fourthMoment_le x θ
      _ ≤ 8 * (Cx + N.fourthMoment) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        have he : (fun x : E d => ENNReal.ofReal (‖x - θ‖ ^ 4) + N.fourthMoment) =
            (fun x => ENNReal.ofReal (‖x - θ‖ ^ 4) +
              (fun _ : E d => N.fourthMoment) x) := by rfl
        rw [he, lintegral_add_left (by fun_prop)]
        rw [lintegral_const]
        simp only [IsProbabilityMeasure.measure_univ, mul_one]
        simpa [add_comm, add_left_comm, add_assoc] using
          (mul_le_mul' le_rfl (add_le_add_right hCx N.fourthMoment))
  · exact (by fun_prop)
/-- Fourth output moment controlled by input and noise fourth moments. -/
theorem bind_noiseKernel_fourthMoment_le
    (P : ProbabilityMeasure (E d)) (Cx : ℝ≥0∞)
    (hCx : (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4) ∂(P : Measure (E d))) ≤ Cx) :
    (∫⁻ y : E d, ENNReal.ofReal (‖y‖ ^ 4) ∂
      ((P : Measure (E d)).bind N.noiseKernel)) ≤
      8 * (Cx + N.fourthMoment) := by
   have h := N.bind_noiseKernel_sub_fourthMoment_le P 0 Cx
     (by simpa [sub_zero] using hCx)
   simpa [sub_zero] using h
end FiniteDimensionalCenteredNoise

/-- A deterministic target shift preserves a fourth-moment bound. -/
theorem input_sub_fourthMoment_le_of_fourthMoment_le
    {d : ℕ} (P : ProbabilityMeasure (E d)) (θ : E d) (Cx : ℝ≥0∞)
    (hCx : (∫⁻ x : E d, ENNReal.ofReal (‖x‖ ^ 4)
      ∂(P : Measure (E d))) ≤ Cx) :
    (∫⁻ x : E d, ENNReal.ofReal (‖x - θ‖ ^ 4)
      ∂(P : Measure (E d))) ≤
      8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) := by
  calc
    (∫⁻ x : E d, ENNReal.ofReal (‖x - θ‖ ^ 4) ∂(P : Measure (E d))) ≤
        ∫⁻ x : E d, 8 * (ENNReal.ofReal (‖x‖ ^ 4) +
          ENNReal.ofReal (‖θ‖ ^ 4)) ∂(P : Measure (E d)) := by
      apply lintegral_mono
      intro x
      have he : x - θ = x + (-θ) := by abel
      change ENNReal.ofReal (‖x - θ‖ ^ 4) ≤
        8 * (ENNReal.ofReal (‖x‖ ^ 4) + ENNReal.ofReal (‖θ‖ ^ 4))
      rw [he]
      simpa only [norm_neg] using ennreal_fourth_add_norm x (-θ)
    _ ≤ 8 * (Cx + ENNReal.ofReal (‖θ‖ ^ 4)) := by
      rw [lintegral_const_mul _ (by fun_prop)]
      have he : (fun x : E d => ENNReal.ofReal (‖x‖ ^ 4) + ENNReal.ofReal (‖θ‖ ^ 4)) =
          (fun x => ENNReal.ofReal (‖x‖ ^ 4) +
            (fun _ : E d => ENNReal.ofReal (‖θ‖ ^ 4)) x) := by rfl
      rw [he, lintegral_add_left (by fun_prop)]
      rw [lintegral_const]
      simp only [IsProbabilityMeasure.measure_univ, mul_one]
      simpa only [add_comm] using
        (mul_le_mul_left' (add_le_add_right hCx (ENNReal.ofReal (‖θ‖ ^ 4))) 8)


theorem laplaceRateProfileNoise_secondMoment
    (κ : ℝ) (hκ : 0 < κ) :
    (laplaceRateProfileNoise κ hκ).secondMoment = 2 * κ⁻¹ ^ 2 := by
  unfold laplaceRateProfileNoise FiniteDimensionalCenteredNoise.secondMoment
  let f : ℝ → E 1 := fun x => euclideanCoordinateEquiv 1 (fun _ => x)
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he : (fun x : ℝ => ‖f x‖ ^ 2) = fun x => (x - 0) ^ 2 := by
    funext x
    have hx : f x = x • euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ)) := by
      apply PiLp.ext
      intro i
      fin_cases i
      simp [f, euclideanCoordinateEquiv]
    rw [hx, norm_smul]
    have hunit : ‖euclideanCoordinateEquiv 1 (fun _ => (1 : ℝ))‖ = 1 := by
      simp [euclideanCoordinateEquiv, EuclideanSpace.norm_eq]
    simp only [hunit, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  rw [he, laplaceLocationLaw_centered_secondMoment]


end FormalDP
