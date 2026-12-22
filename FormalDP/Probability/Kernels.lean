import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp
import FormalDP.Probability.Datasets
import FormalDP.LinearAlgebra.Euclidean
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Probability / Kernels

Markov kernels represent randomized mechanisms, postprocessing and averaging over inputs.
-/

section

/-! Parameter-independent randomized mechanisms and measurable output processing.
No privacy guarantee is built into the kernel representation. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

structure Mechanism (X Z : Type*) [MeasurableSpace X] [MeasurableSpace Z] (n : ℕ) where
  kernel : Kernel (Dataset X n) Z
  markov : IsMarkovKernel kernel

namespace Mechanism
variable {X Z W V : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace W] [MeasurableSpace V] {n : ℕ}

instance isMarkov (M : Mechanism X Z n) : IsMarkovKernel M.kernel := M.markov

/-- Transport a mechanism across an exact equality of its sample sizes. -/
def castSize {m n : ℕ} (Q : Mechanism X Z m) (h : m = n) : Mechanism X Z n := h ▸ Q

def postprocess (M : Mechanism X Z n) (f : Z → W) (hf : Measurable f) : Mechanism X W n where
  kernel := M.kernel.map f
  markov := Kernel.IsMarkovKernel.map M.kernel hf

theorem postprocess_apply (M : Mechanism X Z n) (f : Z → W) (hf : Measurable f)
    (S : Dataset X n) : (M.postprocess f hf).kernel S = (M.kernel S).map f :=
  Kernel.map_apply M.kernel hf S

theorem postprocess_event (M : Mechanism X Z n) (f : Z → W) (hf : Measurable f)
    (S : Dataset X n) {A : Set W} (hA : MeasurableSet A) :
    (M.postprocess f hf).kernel S A = M.kernel S (f ⁻¹' A) :=
  Kernel.map_apply' M.kernel hf S hA

theorem postprocess_id (M : Mechanism X Z n) :
    (M.postprocess id measurable_id).kernel = M.kernel := Kernel.map_id _

theorem postprocess_comp (M : Mechanism X Z n) (f : Z → W) (hf : Measurable f)
    (g : W → V) (hg : Measurable g) :
    ((M.postprocess f hf).postprocess g hg).kernel = (M.postprocess (g ∘ f) (hg.comp hf)).kernel :=
  (Kernel.map_comp_right M.kernel hf hg).symm

def deterministic (f : Dataset X n → Z) (hf : Measurable f) : Mechanism X Z n where
  kernel := Kernel.deterministic f hf
  markov := inferInstance

theorem deterministic_apply (f : Dataset X n → Z) (hf : Measurable f) (S : Dataset X n) :
    (deterministic f hf).kernel S = Measure.dirac (f S) := Kernel.deterministic_apply hf S
/-- Additional randomized output processing, independent of the dataset and unknown parameter. -/
def postprocessKernel (M : Mechanism X Z n) (K : Kernel Z W) [IsMarkovKernel K] : Mechanism X W n where
  kernel := K ∘ₖ M.kernel
  markov := inferInstance

theorem postprocessKernel_event (M : Mechanism X Z n) (K : Kernel Z W) [IsMarkovKernel K]
    (S : Dataset X n) {A : Set W} (hA : MeasurableSet A) :
    (M.postprocessKernel K).kernel S A = ∫⁻ z, K z A ∂M.kernel S :=
  Kernel.comp_apply' K M.kernel S hA
end Mechanism

abbrev EstimatorKernel (X : Type*) [MeasurableSpace X] (n p : ℕ) := Mechanism X (E p) n

/-- A mechanism is determined by its actual output kernel. -/
@[ext] theorem Mechanism.ext {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {n : ℕ} {M N : Mechanism A B n} (h : M.kernel = N.kernel) : M = N := by
  cases M
  cases N
  cases h
  rfl

/-- A measurable countable selection of kernels on a common input space.
The selected kernel may also depend on the same input through its history. -/
def selectedKernel {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (K : I → Kernel A B) (j : A → I) (hj : Measurable j) : Kernel A B where
  toFun a := K (j a) a
  measurable' := by
    have h : Measurable (fun z : I × A => K z.1 z.2) :=
      measurable_from_prod_countable_right (fun i => (K i).measurable)
    exact h.comp (hj.prodMk measurable_id)

instance selectedKernel_isMarkov {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (K : I → Kernel A B) [∀ i, IsMarkovKernel (K i)] (j : A → I) (hj : Measurable j) :
    IsMarkovKernel (selectedKernel K j hj) where
  isProbabilityMeasure a := (inferInstance : IsMarkovKernel (K (j a))).isProbabilityMeasure a

@[simp] theorem selectedKernel_apply {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (K : I → Kernel A B) (j : A → I) (hj : Measurable j) (a : A) :
    selectedKernel K j hj a = K (j a) a := rfl

end FormalDP
end

end

namespace FormalDP
open MeasureTheory ProbabilityTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A kernel whose fibers all have the same null sets preserves absolute
continuity under arbitrary input mixing, even for mutually singular input laws.
Only the reference input measure must be nonzero. -/
theorem kernel_comp_absolutelyContinuous_of_all (K : Kernel X Y)
    (hK : ∀ x y, K x ≪ K y) (μ ν : Measure X) [NeZero ν] :
    K ∘ₘ μ ≪ K ∘ₘ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  rw [Measure.bind_apply hs K.aemeasurable,
    lintegral_eq_zero_iff (K.measurable_coe hs)] at hz ⊢
  obtain ⟨y, hy⟩ := hz.exists
  exact Filter.Eventually.of_forall fun x => hK x y hy
end FormalDP

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

/-- Realize a kernel on a measurably embedded state space as an ambient
Markov kernel, preserving every fiber on that space and every mixed law.
In particular, this permits exact count-lattice input laws without assuming
any regularity of the extension away from the lattice. -/
theorem exists_kernel_extension_of_measurableEmbedding
    {A X Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Z]
    [Nonempty A] (f : A → X) (hf : MeasurableEmbedding f)
    (K : Kernel A Z) [IsMarkovKernel K] :
    ∃ L : Kernel X Z, IsMarkovKernel L ∧
      (∀ a, L (f a) = K a) ∧
      (∀ μ : Measure A, L ∘ₘ μ.map f = K ∘ₘ μ) := by
  obtain ⟨g, hg, hgf⟩ := hf.exists_measurable_extend measurable_id (fun _ => inferInstance)
  let L : Kernel X Z := K.comap g hg
  have heq (a : A) : L (f a) = K a := by
    change K (g (f a)) = K a
    rw [show g (f a) = a from congrFun hgf a]
  refine ⟨L, inferInstance, heq, ?_⟩
  intro μ
  ext s hs
  rw [Measure.bind_apply hs L.aemeasurable, Measure.bind_apply hs K.aemeasurable]
  rw [lintegral_map (L.measurable_coe hs) hf.measurable]
  exact lintegral_congr (fun a => congrArg (fun ν : Measure Z => ν s) (heq a))

end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {A T Y : Type*} [MeasurableSpace A] [MeasurableSpace T] [MeasurableSpace Y]

/-- Average the context coordinate of a jointly measurable kernel family. -/
def averagedKernel (K : Kernel (A × T) Y) (π : Measure T) : Kernel A Y :=
  (Kernel.const A π ⊗ₖ K).map Prod.snd

instance averagedKernel_isMarkov (K : Kernel (A × T) Y) [IsMarkovKernel K]
    (π : Measure T) [IsProbabilityMeasure π] : IsMarkovKernel (averagedKernel K π) :=
  Kernel.IsMarkovKernel.map _ measurable_snd

/-- The averaged kernel is the actual mixture obtained by fixing the first coordinate. -/
theorem averagedKernel_apply (K : Kernel (A × T) Y) [IsMarkovKernel K]
    (π : Measure T) [IsProbabilityMeasure π] (a : A) :
    averagedKernel K π a = K.comap (fun t => (a, t)) (by fun_prop) ∘ₘ π := by
  have he : (Kernel.const A π ⊗ₖ K) a =
      π ⊗ₘ K.comap (fun t => (a, t)) (by fun_prop) := by
    apply Measure.ext
    intro B hB
    rw [Kernel.compProd_apply hB, Measure.compProd_apply hB]
    rfl
  rw [averagedKernel, Kernel.map_apply _ measurable_snd, he]
  exact Measure.snd_compProd _ _

/-- Averaging a jointly measurable kernel and then integrating the context
law is the same as integrating the original kernel over the product law. -/
theorem averagedKernel_measure_comp
    (K : Kernel (A × T) Y) [IsMarkovKernel K]
    (π : Measure T) [IsProbabilityMeasure π]
    (ν : Measure A) [IsProbabilityMeasure ν] :
    averagedKernel K π ∘ₘ ν = K ∘ₘ (ν.prod π) := by
  ext B hB
  rw [Measure.bind_apply hB (averagedKernel K π).aemeasurable,
    Measure.bind_apply hB K.aemeasurable,
    lintegral_prod _ (K.measurable_coe hB).aemeasurable]
  apply lintegral_congr
  intro a
  rw [averagedKernel_apply, Measure.bind_apply hB (Kernel.aemeasurable _)]
  rfl

/-- Averaging the two coordinates in succession is the product-background output law. -/
theorem averagedKernel_comp (K : Kernel (A × T) Y) [IsMarkovKernel K]
    (π : Measure T) [IsProbabilityMeasure π] (ν : Measure A) [IsProbabilityMeasure ν] :
    averagedKernel K π ∘ₘ ν = K ∘ₘ (ν.prod π) :=
  averagedKernel_measure_comp K π ν

end FormalDP
end
