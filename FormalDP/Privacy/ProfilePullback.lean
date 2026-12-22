import FormalDP.Privacy.Profile

/-!
# Pullback of profile kernels along contractive queries

The profile space is often represented through a statistic or a finite
partition.  This file records the elementary interface needed to transport a
profile kernel through a measurable map whose metric displacement is at most
that of the source space.  The proof keeps the factor and defect monotonicity
explicit, so zero-sensitivity endpoints remain available without division.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {F E Z : Type*} [MeasurableSpace F] [MeasurableSpace E]
  [MeasurableSpace Z] [PseudoMetricSpace F] [PseudoMetricSpace E]

namespace ProfileKernel

/-- Pull a profile kernel back along a measurable map that is nonexpansive.

The output law at `u : F` is the law of the source kernel at `f u`.  The
nonexpansiveness inequality is used only to enlarge the source distance in the
two profile terms; the stated profile range `0 ≤ κ ≤ 1` makes both monotonicity
steps explicit.
-/
def pullback (K : ProfileKernel κ E Z) (f : F → E) (hf : Measurable f)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hLip : ∀ u v : F, dist (f u) (f v) ≤ dist u v) :
    ProfileKernel κ F Z where
  kernel := K.kernel.comap f hf
  markov := inferInstance
  profile := by
    intro u v A hA
    rw [Kernel.comap_apply, Kernel.comap_apply]
    exact (K.profile (f u) (f v) A hA).trans <| add_le_add
      (mul_le_mul_of_nonneg_right
        (profileFactor_mono_of_le hκ (hLip u v)) (by exact bot_le))
      (profileDefect_mono_of_le hκ hκ1 dist_nonneg (hLip u v))

@[simp] theorem pullback_kernel_apply (K : ProfileKernel κ E Z) (f : F → E)
    (hf : Measurable f) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hLip : ∀ u v : F, dist (f u) (f v) ≤ dist u v) (u : F) :
    (K.pullback f hf hκ hκ1 hLip).kernel u = K.kernel (f u) := by
  rw [pullback, Kernel.comap_apply]

end ProfileKernel
end FormalDP
