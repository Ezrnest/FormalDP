import FormalDP.Privacy.Profile

/-!
# Simultaneous translations of scalar profile kernels

The Følner reduction in the scalar profile problem averages simultaneous
translations of the input and action.  This file records the elementary
translation action before any averaging or tightness argument: it preserves
the profile exactly and transports the centered quadratic moment by the same
translation.  No limiting or minimax conclusion is used here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

namespace ProfileKernel

/- The output is shifted back by `a` after the input is shifted by `a`, as in
   `K_{u+a}(B+a)` in the manuscript's simultaneous-translation formula. -/
def translated (K : ProfileKernel κ ℝ ℝ) (a : ℝ) : ProfileKernel κ ℝ ℝ where
  kernel := (K.kernel.comap (fun x : ℝ => x + a) (by fun_prop)).map
    (fun z : ℝ => z - a)
  markov := Kernel.IsMarkovKernel.map _ (by fun_prop)
  profile := by
    intro x y A hA
    have hsub : Measurable (fun z : ℝ => z - a) := by fun_prop
    rw [Kernel.map_apply' _ hsub x hA, Kernel.map_apply' _ hsub y hA,
      Kernel.comap_apply, Kernel.comap_apply]
    have h := K.profile (x + a) (y + a)
      ((fun z : ℝ => z - a) ⁻¹' A) (hsub hA)
    simpa [Real.dist_eq] using h

@[simp] theorem translated_kernel_apply
    (K : ProfileKernel κ ℝ ℝ) (a x : ℝ) :
    (K.translated a).kernel x =
      (K.kernel (x + a)).map (fun z : ℝ => z - a) := by
  rw [translated, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]

theorem translated_profile_event
    (K : ProfileKernel κ ℝ ℝ) (a x y : ℝ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    (K.translated a).kernel x A ≤
      profileFactor κ (dist x y) * (K.translated a).kernel y A +
        profileDefect κ (dist x y) :=
  K.translated a |>.profile x y A hA

/- The simultaneous translation does not change centered squared error; only
   the parameter at which the original kernel is evaluated is shifted. -/
theorem translated_centered_secondMoment
    (K : ProfileKernel κ ℝ ℝ) (a x : ℝ) :
    (∫ z : ℝ, (z - x) ^ 2 ∂(K.translated a).kernel x) =
      ∫ z : ℝ, (z - (x + a)) ^ 2 ∂K.kernel (x + a) := by
  rw [translated_kernel_apply]
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with z
  ring

/- Consequently, the worst-case centered second moment is invariant under
   this simultaneous translation.  The equality is stated in extended-real
   form so it remains valid when an ordinary integral is nonintegrable. -/
theorem translated_centered_secondMoment_iSup_eq
    (K : ProfileKernel κ ℝ ℝ) (a : ℝ) :
    (⨆ x : ℝ, ENNReal.ofReal
      (∫ z : ℝ, (z - x) ^ 2 ∂(K.translated a).kernel x)) =
      ⨆ x : ℝ, ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂K.kernel x) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (∫ z : ℝ, (z - x) ^ 2 ∂K.kernel x)
  calc
    (⨆ x : ℝ, ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂(K.translated a).kernel x)) =
        ⨆ x : ℝ, f (x + a) := by
      apply iSup_congr
      intro x
      exact congrArg ENNReal.ofReal (K.translated_centered_secondMoment a x)
    _ = ⨆ x : ℝ, f x := by
      apply le_antisymm
      · refine iSup_le ?_
        intro x
        exact le_iSup f (x + a)
      · refine iSup_le ?_
        intro x
        have hx := le_iSup (fun y : ℝ => f (y + a)) (x - a)
        simpa using hx
    _ = ⨆ x : ℝ, ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂K.kernel x) := by
      rfl

end ProfileKernel

end FormalDP
