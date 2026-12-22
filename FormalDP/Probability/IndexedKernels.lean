import FormalDP.Probability.IndexedProtocol

/-!
# Measurability of the original finite protocol laws

The direct recursion defines kernels on the given data spaces without
choosing any encodings. In particular these kernels make sense before
any standard Borel structure or privacy assumption is imposed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

/-- Compose a measurable family of probability laws with a kernel
that can read the original input as well as the random draw. -/
theorem measurable_bind_with_input {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : X → Measure Y} [∀ x, IsProbabilityMeasure (μ x)]
    (hμ : Measurable μ) (k : X → Y → Measure Z) (hk : Measurable (Function.uncurry k)) :
    Measurable (fun x => (μ x).bind (k x)) := by
  let K : Kernel X Y := ⟨μ,hμ⟩
  letI : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (μ x))⟩
  let L : Kernel (X × Y) Z := ⟨Function.uncurry k,hk⟩
  have he : (fun x => (μ x).bind (k x)) = ⇑(L ∘ₖ (Kernel.id ×ₖ K)) := by
    funext x
    rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      bind_map_input _ _ measurable_prodMk_left _ L.measurable]
    rfl
  rw [he]
  exact Kernel.measurable _

namespace IndexedProtocol
variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A
variable [Fintype ι]

theorem measurable_startLaw : Measurable (Function.uncurry P.startLaw) := by
  let K : Kernel (Data × G) (Family (H 0)) :=
    ⟨fun z => Measure.pi fun i => P.initial i (z.2,z.1 i),
      measurable_pi_probability (fun (z : Data × G) i => P.initial i (z.2,z.1 i))
        fun i => (P.initial i).measurable.comp
          (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))⟩
  letI : IsMarkovKernel K := ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩
  exact (kernelWithInput K (fun z => start (M := M) (A := A) z.2)
    (by unfold start Function.uncurry; fun_prop)).measurable

theorem measurable_drawLaw (t : ℕ) :
    Measurable (fun z : Data × Stage t => P.drawLaw z.1 z.2) :=
  measurable_pi_probability
    (fun (z : Data × Stage t) i => P.localStep t i (z.2.1,z.1 i,z.2.2 i))
    fun i => (P.localStep t i).measurable.comp (by fun_prop)

theorem measurable_stepLaw (t : ℕ) :
    Measurable (fun z : Data × Stage t => P.stepLaw z.1 t z.2) := by
  letI p (z : Data × Stage t) : IsProbabilityMeasure (P.drawLaw z.1 z.2) :=
    Measure.pi.instIsProbabilityMeasure _
  exact measurable_bind_with_input (P.measurable_drawLaw t)
    (fun z r => P.finishKernel t (z.2,r))
    ((P.finishKernel t).measurable.comp (measurable_fst.snd.prodMk measurable_snd))

theorem measurable_stateLaw (t : ℕ) : Measurable (fun x => P.stateLaw x t) := by
  induction t with
  | zero =>
    exact measurable_bind_with_input (μ := fun _ => (P.publicLaw : Measure G))
      measurable_const P.startLaw P.measurable_startLaw
  | succ t ih =>
    exact measurable_bind_with_input ih (fun x => P.stepLaw x t) (P.measurable_stepLaw t)

/-- The state holds the public history and the current private tuple. -/
def stateKernel (t : ℕ) : Kernel Data (Stage t) :=
  ⟨fun x => P.stateLaw x t,P.measurable_stateLaw t⟩

instance (t : ℕ) : IsMarkovKernel (P.stateKernel t) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (P.stateLaw x t))⟩

theorem stateKernel_apply (t : ℕ) (x : Data) : P.stateKernel t x = P.stateLaw x t := rfl

theorem measurable_publicAt (t : ℕ) : Measurable (fun x => P.publicAt x t) :=
  (Measure.measurable_map Prod.fst measurable_fst).comp (P.measurable_stateLaw t)

/-- The original public kernel, with the recursive law as definitional equality. -/
def publicKernel (t : ℕ) : Kernel Data (Hist t) :=
  ⟨fun x => P.publicAt x t,P.measurable_publicAt t⟩

instance (t : ℕ) : IsMarkovKernel (P.publicKernel t) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (P.publicAt x t))⟩

theorem publicKernel_apply (t : ℕ) (x : Data) : P.publicKernel t x = P.publicAt x t := rfl

theorem stateKernel_map (t : ℕ) : (P.stateKernel t).map Prod.fst = P.publicKernel t := by
  ext1 x
  rw [Kernel.map_apply _ measurable_fst]
  rfl

include P

/-- The probability laws, evaluated on one possible data tuple, ensure
that none of the private state or message types is empty. -/
theorem state_nonempty (x : Data) (t : ℕ) (i : ι) : Nonempty (H t i) :=
  (nonempty_of_isProbabilityMeasure (P.stateLaw x t)).map fun z => z.2 i

theorem message_nonempty (x : Data) (t : ℕ) (i : ι) : Nonempty (M t i) :=
  (nonempty_of_isProbabilityMeasure (P.publicAt x (t+1))).map fun z =>
    (z.2 (Fin.last t)).1 i

theorem response_nonempty (x : Data) (t : ℕ) : Nonempty (A t) :=
  (nonempty_of_isProbabilityMeasure (P.publicAt x (t+1))).map fun z =>
    (z.2 (Fin.last t)).2

end IndexedProtocol
end FormalDP
end
