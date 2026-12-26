import FormalDP.Probability.HiddenExecution

/-!
# Simultaneous local messages and the public response

Each site draws a joint message and new private state using the same
pre-round public history. The public response kernel sees the messages
and the preceding public history only. It can broadcast an adaptive
query, select participants, or indicate stopping.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

section
variable {U V W : Type*} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]

/-- Attach a random draw to its input, with a prescribed measurable
readout. The applied kernel reduces to a pushforward. -/
def kernelWithInput (K : Kernel U V) [IsMarkovKernel K] (f : U → V → W)
    (hf : Measurable (Function.uncurry f)) : Kernel U W where
  toFun u := (K u).map (f u)
  measurable' := by
    have h (u : U) : (K u).map (f u) = ((Kernel.id ×ₖ K).map (Function.uncurry f)) u := by
      rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hf measurable_prodMk_left]
      rfl
    simp_rw [h]
    exact Kernel.measurable _

instance (K : Kernel U V) [IsMarkovKernel K] (f : U → V → W)
    (hf : Measurable (Function.uncurry f)) : IsMarkovKernel (kernelWithInput K f hf) :=
  ⟨fun u => inferInstanceAs (IsProbabilityMeasure ((K u).map (f u)))⟩

theorem bind_map_input (μ : Measure U) (f : U → V) (hf : Measurable f)
    (K : V → Measure W) (hK : Measurable K) :
    (μ.map f).bind K = μ.bind (fun x => K (f x)) := by
  rw [← Measure.bind_dirac_eq_map μ hf, Measure.bind_bind
    (show Measurable (fun x => Measure.dirac (f x)) from Measure.measurable_dirac.comp hf).aemeasurable hK.aemeasurable]
  simp only [Measure.dirac_bind hK]

theorem map_bind_output (μ : Measure U) (K : U → Measure V) (hK : Measurable K)
    (f : V → W) (hf : Measurable f) :
    (μ.bind K).map f = μ.bind (fun x => (K x).map f) := by
  rw [← Measure.bind_dirac_eq_map _ hf, Measure.bind_bind hK.aemeasurable
    (show Measurable (fun x => Measure.dirac (f x)) from Measure.measurable_dirac.comp hf).aemeasurable]
  simp only [Measure.bind_dirac_eq_map _ hf]

end

variable {ι : Type*} {G M A : Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    {D H : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)]

/-- The public information released in one round. -/
abbrev Batch (ι M A : Type*) := (ι → M) × A

/-- All the local draws, including the private updates. -/
abbrev Draws (M : Type*) {ι : Type*} (H : ι → Type*) := (i : ι) → M × H i

/-- The probability kernels of the simultaneous model in
`def:full-transcript-zcdp`. The two null values are used to pad the
sequential representation. -/
structure RoundProtocol (G : Type*) (D H : ι → Type*) (M A : Type*)
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)] where
  publicLaw : ProbabilityMeasure G
  null : M
  blank : A
  initial : (i : ι) → Kernel (G × D i) (H i)
  initial_markov : ∀ i, IsMarkovKernel (initial i)
  localStep : (t : ℕ) → (i : ι) →
    Kernel (History G (Batch ι M A) t × D i × H i) (M × H i)
  local_markov : ∀ t i, IsMarkovKernel (localStep t i)
  server : (t : ℕ) → Kernel (History G (Batch ι M A) t × (ι → M)) A
  server_markov : ∀ t, IsMarkovKernel (server t)

namespace RoundProtocol
variable (P : RoundProtocol G D H M A)
local notation "Data" => Family D
local notation "States" => Family H
local notation "Pick" => Draws M H
local notation "Msg" => Batch ι M A
local notation "Hist" => History G (Batch ι M A)
local notation "Stage" => Configuration G (Batch ι M A) H

attribute [instance] initial_markov local_markov server_markov

/-- Finish a round using the new public information and private updates. -/
def finish {t : ℕ} (s : Stage t) (r : Pick) (a : A) : Stage (t+1) :=
  (extend s.1 ((fun i => (r i).1),a), fun i => (r i).2)

def response {t : ℕ} (s : Stage t) (r : Pick) : Measure A :=
  P.server t (s.1,fun i => (r i).1)

instance {t : ℕ} (s : Stage t) (r : Pick) : IsProbabilityMeasure (P.response s r) :=
  inferInstanceAs (IsProbabilityMeasure (P.server t _))

theorem measurable_finish {t : ℕ} :
    Measurable (fun z : ((Stage t) × Pick) × A => finish z.1.1 z.1.2 z.2) := by
  exact (measurable_extend.comp (show Measurable (fun z : ((Stage t) × Pick) × A =>
    (z.1.1.1, (fun i => (z.1.2 i).1), z.2)) by fun_prop)).prodMk (by fun_prop)

def finishKernel (t : ℕ) : Kernel (Stage t × Pick) (Stage (t+1)) :=
  kernelWithInput ((P.server t).comap
    (fun z : Stage t × Pick => (z.1.1,fun i => (z.2 i).1)) (by fun_prop))
    (fun z => finish z.1 z.2) measurable_finish

instance (t : ℕ) : IsMarkovKernel (P.finishKernel t) :=
  ⟨fun z => inferInstanceAs (IsProbabilityMeasure ((P.response z.1 z.2).map (finish z.1 z.2)))⟩

theorem finishKernel_apply {t : ℕ} (s : Stage t) (r : Pick) :
    P.finishKernel t (s,r) = (P.response s r).map (finish s r) := rfl

variable [Fintype ι]

def startKernel (x : Data) : Kernel G (Stage 0) :=
  let K : Kernel G States := ⟨fun g => Measure.pi fun i => P.initial i (g,x i),
    measurable_pi_probability (fun g i => P.initial i (g,x i))
      fun i => (P.initial i).measurable.comp (measurable_id.prodMk measurable_const)⟩
  letI : IsMarkovKernel K := ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩
  kernelWithInput K start (by unfold start Function.uncurry; fun_prop)

instance (x : Data) : IsMarkovKernel (P.startKernel x) := by
  unfold startKernel
  infer_instance

/-- Conditional independence at fixed data and old state is built into
the draw kernel as a product, including any inactive sites. -/
def drawKernel (x : Data) (t : ℕ) : Kernel (Stage t) Pick where
  toFun s := Measure.pi fun i => P.localStep t i (s.1,x i,s.2 i)
  measurable' := measurable_pi_probability
    (fun (s : Stage t) i => P.localStep t i (s.1,x i,s.2 i)) fun i =>
      (P.localStep t i).measurable.comp (by fun_prop)

instance (x : Data) (t : ℕ) : IsMarkovKernel (P.drawKernel x t) :=
  ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩

def step (x : Data) (t : ℕ) : Kernel (Stage t) (Stage (t+1)) :=
  P.finishKernel t ∘ₖ (Kernel.id ×ₖ P.drawKernel x t)

instance (x : Data) (t : ℕ) : IsMarkovKernel (P.step x t) := by unfold step; infer_instance

theorem step_apply (x : Data) (t : ℕ) (s : Stage t) :
    P.step x t s = (P.drawKernel x t s).bind
      (fun r => (P.response s r).map (finish s r)) := by
  rw [step, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    bind_map_input _ _ measurable_prodMk_left _ (Kernel.measurable _)]
  rfl

def stateLaw (x : Data) : (t : ℕ) → Measure (Stage t)
  | 0 => (P.publicLaw : Measure G).bind (P.startKernel x)
  | t+1 => (stateLaw x t).bind (P.step x t)

instance (x : Data) (t : ℕ) : IsProbabilityMeasure (P.stateLaw x t) := by
  induction t with
  | zero => rw [stateLaw]; infer_instance
  | succ t ih => rw [stateLaw]; infer_instance

/-- The full observed record, with all private states integrated out. -/
def publicAt (x : Data) (t : ℕ) : Measure (Hist t) := (P.stateLaw x t).map Prod.fst

instance (x : Data) (t : ℕ) : IsProbabilityMeasure (P.publicAt x t) := by
  unfold publicAt
  infer_instance

end RoundProtocol
end FormalDP
end
