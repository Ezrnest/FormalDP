import FormalDP.Probability.IndependentKernels

/-!
# Disintegrating simultaneous local updates

Given the previous history, each pair of a message and a new private
variable has its own law. Observing the full message tuple updates
each private variable by its own conditional kernel. The conditional
kernel is measurable jointly in the previous history and the message.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
namespace LocalKernels

variable {ι W : Type*} [Fintype ι] [MeasurableSpace W]
    {D X M Y : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, MeasurableSpace (Y i)]

/-- Integrate local pairs as independent pairs, or first draw a tuple
of inputs and then a tuple of outputs. -/
theorem lintegral_compProd_pi (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Q : ∀ i, Kernel (D i) (X i)) [∀ i, IsMarkovKernel (Q i)]
    (f : (∀ i, D i × X i) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂Measure.pi (fun i => ν i ⊗ₘ Q i)) =
      ∫⁻ x, ∫⁻ y, f (fun i => (x i, y i)) ∂Measure.pi (fun i => Q i (x i)) ∂Measure.pi ν := by
  let g := fun z : (∀ i, D i) × (∀ i, X i) => fun i => (z.1 i,z.2 i)
  have hg : Measurable g := by unfold g; fun_prop
  rw [← compProd_pi ν Q, lintegral_map hf hg]
  exact Measure.lintegral_compProd (κ := localKernels Q) (μ := Measure.pi ν) (hf.comp hg)

/-- Pair the new message with the private state to be retained. The
readout may keep parts of the old private input, such as the raw data. -/
def update (Q : ∀ i, Kernel W (D i)) [∀ i, IsMarkovKernel (Q i)]
    (L : ∀ i, Kernel (W × D i) (X i)) [∀ i, IsMarkovKernel (L i)]
    (r : ∀ i, (D i × X i) → M i × Y i) (i : ι) :=
  (Q i ⊗ₖ L i).map (r i)

omit [Fintype ι] in
theorem update_markov (Q : ∀ i, Kernel W (D i)) [∀ i, IsMarkovKernel (Q i)]
    (L : ∀ i, Kernel (W × D i) (X i)) [∀ i, IsMarkovKernel (L i)]
    {r : ∀ i, (D i × X i) → M i × Y i} (hr : ∀ i, Measurable (r i)) (i : ι) :
    IsMarkovKernel (update Q L r i) :=
  Kernel.IsMarkovKernel.map _ (hr i)

theorem update_integral (Q : ∀ i, Kernel W (D i)) [∀ i, IsMarkovKernel (Q i)]
    (L : ∀ i, Kernel (W × D i) (X i)) [∀ i, IsMarkovKernel (L i)]
    {r : ∀ i, (D i × X i) → M i × Y i} (hr : ∀ i, Measurable (r i)) (w : W)
    (f : (∀ i, M i × Y i) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (fun i => r i (x i, y i)) ∂Measure.pi (fun i => L i (w,x i))
        ∂Measure.pi (fun i => Q i w)) =
      ∫⁻ z, f z ∂Measure.pi (fun i => update Q L r i w) := by
  let K (i : ι) := (L i).sectR w
  let μ (i : ι) := Q i w ⊗ₘ K i
  have he (i) : update Q L r i w = (μ i).map (r i) := by
    rw [update, Kernel.map_apply _ (hr i), Kernel.compProd_apply_eq_compProd_sectR]
  letI prob (i : ι) : IsProbabilityMeasure ((μ i).map (r i)) :=
    Measure.isProbabilityMeasure_map (hr i).aemeasurable
  let R (z : ∀ i, D i × X i) (i : ι) := r i (z i)
  have hR : Measurable R := measurable_pi_lambda _ fun i => (hr i).comp (measurable_pi_apply i)
  rw [show (fun i => update Q L r i w) = _ from funext he,
    ← Measure.pi_map_pi (μ := μ) (f := r) (fun i => (hr i).aemeasurable), lintegral_map hf hR]
  exact (lintegral_compProd_pi (fun i => Q i w) K (f ∘ R) (hf.comp hR)).symm

variable [∀ i, StandardBorelSpace (Y i)] [∀ i, Nonempty (Y i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated W (M i)]

/-- Conditional on the entire message tuple, each private coordinate
can be sampled from the conditional law given its own message. -/
theorem disintegrate_messages (R : ∀ i, Kernel W (M i × Y i)) [∀ i, IsMarkovKernel (R i)]
    (w : W) (f : (∀ i, M i) → (∀ i, Y i) → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ z, f (fun i => (z i).1) (fun i => (z i).2) ∂Measure.pi (fun i => R i w)) =
      ∫⁻ m, ∫⁻ y, f m y ∂Measure.pi (fun i => (R i).condKernel (w,m i))
        ∂Measure.pi (fun i => (R i).fst w) := by
  let K (i : ι) := (R i).condKernel.sectR w
  have he (i) : R i w = (R i).fst w ⊗ₘ K i := by
    rw [show K i = _ from rfl, ← Kernel.compProd_apply_eq_compProd_sectR, Kernel.disintegrate]
  let g (z : ∀ i, M i × Y i) := (fun i => (z i).1,fun i => (z i).2)
  have hg : Measurable g := by unfold g; fun_prop
  rw [show (fun i => R i w) = _ from funext he]
  exact lintegral_compProd_pi (fun i => (R i).fst w) K (Function.uncurry f ∘ g) (hf.comp hg)

/-- Appending a public response that reads only the messages and
the past does not change these conditional kernels. -/
theorem disintegrate_public {A : Type*} [MeasurableSpace A]
    (R : ∀ i, Kernel W (M i × Y i)) [∀ i, IsMarkovKernel (R i)] (w : W)
    (K : Kernel (∀ i, M i) A) [IsMarkovKernel K]
    (f : ((∀ i, M i) × A) → (∀ i, Y i) → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    (∫⁻ z, ∫⁻ a, f ((fun i => (z i).1),a) (fun i => (z i).2)
        ∂K (fun i => (z i).1) ∂Measure.pi (fun i => R i w)) =
      ∫⁻ m, ∫⁻ a, ∫⁻ y, f (m,a) y ∂Measure.pi (fun i => (R i).condKernel (w,m i))
        ∂K m ∂Measure.pi (fun i => (R i).fst w) := by
  let g (m : ∀ i, M i) (y : ∀ i, Y i) := ∫⁻ a, f (m,a) y ∂K m
  have hg : Measurable (Function.uncurry g) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := K.comap (Prod.fst : (∀ i, M i) × (∀ i, Y i) → _) measurable_fst)
      (f := fun z => f (z.1.1,z.2) z.1.2)
      (hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
  refine (disintegrate_messages R w g hg).trans ?_
  apply lintegral_congr
  intro m
  exact lintegral_lintegral_swap (f := fun y a => f (m,a) y)
    (hf.comp (((measurable_const (a := m)).prodMk measurable_snd).prodMk measurable_fst)).aemeasurable

end LocalKernels
end FormalDP
end
