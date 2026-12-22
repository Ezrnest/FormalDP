import FormalDP.PrivateStatistics.Risk.ScalarProfileTranslation
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Reflection of scalar profile kernels

The scalar profile problem is invariant under the simultaneous reflection
`x ↦ -x`, `z ↦ -z`.  This module records that involution and its exact effect
on the centred quadratic moment.  It is the finite, directly checkable
reflection component needed before a later finite symmetrisation argument.
No averaging or minimax assertion is made here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace FormalDP

namespace ProfileKernel

/- The input and output are reflected together.  The profile distance is
   unchanged because reflection is an isometry of the real line. -/
def reflected (K : ProfileKernel κ ℝ ℝ) : ProfileKernel κ ℝ ℝ where
  kernel := (K.kernel.comap (fun x : ℝ => -x) (by fun_prop)).map
    (fun z : ℝ => -z)
  markov := Kernel.IsMarkovKernel.map _ (by fun_prop)
  profile := by
    intro x y A hA
    have hneg : Measurable (fun z : ℝ => -z) := by fun_prop
    rw [Kernel.map_apply' _ hneg x hA, Kernel.map_apply' _ hneg y hA,
      Kernel.comap_apply, Kernel.comap_apply]
    have h := K.profile (-x) (-y)
      ((fun z : ℝ => -z) ⁻¹' A) (hneg hA)
    simpa [Real.dist_eq] using h

@[simp] theorem reflected_kernel_apply
    (K : ProfileKernel κ ℝ ℝ) (x : ℝ) :
    (K.reflected).kernel x = (K.kernel (-x)).map (fun z : ℝ => -z) := by
  rw [reflected, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]

theorem reflected_profile_event
    (K : ProfileKernel κ ℝ ℝ) (x y : ℝ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    (K.reflected).kernel x A ≤
      profileFactor κ (dist x y) * (K.reflected).kernel y A +
        profileDefect κ (dist x y) :=
  K.reflected.profile x y A hA

/- Reflection is an involution at the kernel level.  Stating the equality
   pointwise avoids relying on proof-irrelevance for the profile witnesses. -/
theorem reflected_reflected_kernel_apply
    (K : ProfileKernel κ ℝ ℝ) (x : ℝ) :
    (K.reflected.reflected).kernel x = K.kernel x := by
  rw [reflected_kernel_apply, reflected_kernel_apply]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : (fun z : ℝ => -z) ∘ (fun z : ℝ => -z) = id := by
    funext z
    simp
  rw [hfun]
  simp only [neg_neg]
  exact Measure.map_id

/- The reflected centred loss at `x` is exactly the original centred loss at
   `-x`, after changing variables through the output reflection. -/
theorem reflected_centered_secondMoment
    (K : ProfileKernel κ ℝ ℝ) (x : ℝ) :
    (∫ z : ℝ, (z - x) ^ 2 ∂(K.reflected).kernel x) =
      ∫ z : ℝ, (z - (-x)) ^ 2 ∂K.kernel (-x) := by
  rw [reflected_kernel_apply]
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with z
  ring

/- The worst-case centred second moment is invariant under reflection. -/
theorem reflected_centered_secondMoment_iSup_eq
    (K : ProfileKernel κ ℝ ℝ) :
    (⨆ x : ℝ, ENNReal.ofReal
      (∫ z : ℝ, (z - x) ^ 2 ∂(K.reflected).kernel x)) =
      ⨆ x : ℝ, ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂K.kernel x) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (∫ z : ℝ, (z - x) ^ 2 ∂K.kernel x)
  calc
    (⨆ x : ℝ, ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂(K.reflected).kernel x)) =
        ⨆ x : ℝ, f (-x) := by
      apply iSup_congr
      intro x
      exact congrArg ENNReal.ofReal (K.reflected_centered_secondMoment x)
    _ = ⨆ x : ℝ, f x := by
      apply le_antisymm
      · refine iSup_le ?_
        intro x
        exact le_iSup f (-x)
      · refine iSup_le ?_
        intro x
        have hx := le_iSup (fun y : ℝ => f (-y)) (-x)
        simpa using hx
    _ = ⨆ x : ℝ, ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂K.kernel x) := by
      rfl

end ProfileKernel

/-! ### The finite reflection mixture

The following construction is the finite, genuinely measurable average of a
kernel with its reflected copy.  Keeping the Boolean mixing variable
explicit makes the measurability obligation visible and lets the generic
`commonMixture` theorem discharge the profile inequality. -/

def scalarReflectionParameter : unitInterval :=
  ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩

def scalarReflectionMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false scalarReflectionParameter

instance scalarReflectionMeasure_probability :
    IsProbabilityMeasure scalarReflectionMeasure where
  measure_univ := by
    rw [scalarReflectionMeasure, ProbabilityTheory.bernoulliMeasure_def]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp only [measure_univ]
    have hp : unitInterval.toNNReal scalarReflectionParameter =
        (1 / 2 : ℝ≥0) := by
      apply NNReal.eq
      rfl
    have hps : unitInterval.toNNReal (unitInterval.symm scalarReflectionParameter) =
        (1 / 2 : ℝ≥0) := by
      apply NNReal.eq
      change 1 - (1 / 2 : ℝ) = 1 / 2
      norm_num
    rw [ENNReal.smul_one, ENNReal.smul_one]
    rw [hp, hps]
    rw [show (1 / 2 : ℝ≥0) = (2 : ℝ≥0)⁻¹ by norm_num,
      ENNReal.coe_inv_two]
    exact ENNReal.inv_two_add_inv_two

noncomputable def reflectionFamily (K : ProfileKernel κ ℝ ℝ) : Kernel (Bool × ℝ) ℝ := by
  classical
  exact Kernel.piecewise
    (MeasurableSet.preimage
      (measurableSet_singleton true : MeasurableSet ({true} : Set Bool)) measurable_fst)
    (Kernel.prodMkLeft Bool K.kernel)
    (Kernel.prodMkLeft Bool K.reflected.kernel)

instance reflectionFamily_markov (K : ProfileKernel κ ℝ ℝ) :
    IsMarkovKernel (reflectionFamily K) := by
  classical
  unfold reflectionFamily
  infer_instance

@[simp] theorem reflectionFamily_apply
    (K : ProfileKernel κ ℝ ℝ) (b : Bool) (x : ℝ) :
    reflectionFamily K (b, x) =
      if b then K.kernel x else K.reflected.kernel x := by
  classical
  unfold reflectionFamily
  rw [Kernel.piecewise_apply]
  cases b <;> simp

theorem reflectionFamily_profile
    (K : ProfileKernel κ ℝ ℝ)
    (b : Bool) (x y : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    reflectionFamily K (b, x) A ≤
      profileFactor κ (dist x y) * reflectionFamily K (b, y) A +
        profileDefect κ (dist x y) := by
  classical
  cases b with
  | false =>
      simpa [reflectionFamily_apply] using
        K.reflected.profile x y A hA
  | true =>
      simpa [reflectionFamily_apply] using
        K.profile x y A hA

/- A finite Boolean mixture of a scalar profile kernel and its reflected copy. -/
def reflectionAverage
    (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel κ ℝ ℝ :=
  ProfileKernel.commonMixture (reflectionFamily K) scalarReflectionMeasure
    hκ hκ1 (reflectionFamily_profile K)

theorem reflectionAverage_kernel_apply
    (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    (reflectionAverage K hκ hκ1).kernel x A =
      (1 / 2 : ℝ≥0∞) * K.kernel x A +
        (1 / 2 : ℝ≥0∞) * K.reflected.kernel x A := by
  rw [reflectionAverage]
  rw [ProfileKernel.commonMixture_apply (reflectionFamily K)
    scalarReflectionMeasure hκ hκ1 (reflectionFamily_profile K) x hA]
  rw [MeasureTheory.lintegral_fintype]
  simp only [reflectionFamily_apply]
  have hp : scalarReflectionMeasure {true} = (1 / 2 : ℝ≥0∞) := by
    rw [scalarReflectionMeasure,
      ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞)
    rw [show (1 / 2 : ℝ≥0) = (2 : ℝ≥0)⁻¹ by norm_num,
      ENNReal.coe_inv_two]
    rw [div_eq_mul_inv]
    simp
  have hps : scalarReflectionMeasure {false} = (1 / 2 : ℝ≥0∞) := by
    rw [scalarReflectionMeasure,
      ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton false)]
    simp [Set.mem_singleton_iff]
    have hpsNN : unitInterval.toNNReal (unitInterval.symm scalarReflectionParameter) =
        (1 / 2 : ℝ≥0) := by
      apply NNReal.eq
      change 1 - (1 / 2 : ℝ) = 1 / 2
      norm_num
    rw [hpsNN]
    rw [show (1 / 2 : ℝ≥0) = (2 : ℝ≥0)⁻¹ by norm_num,
      ENNReal.coe_inv_two]
  simp [hp, hps]
  ring

end FormalDP
