import FormalDP.Probability.IndexedHistory

/-!
# Protocols with round-specific and site-specific spaces

Both the message and the private state of a site can change their
types at every round. The public response can also have a different
type in each round. The original state law is defined directly by the
product of local distributions followed by the public response.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

abbrev IndexedBatch {ι : Type*} (M : ℕ → ι → Type*) (A : ℕ → Type*) (t : ℕ) :=
  Family (M t) × A t

abbrev IndexedDraws {ι : Type*} (M H : ℕ → ι → Type*) (t : ℕ) :=
  (i : ι) → M t i × H (t+1) i

abbrev IndexedState {ι : Type*} (G : Type*) (H M : ℕ → ι → Type*) (A : ℕ → Type*) (t : ℕ) :=
  IndexedHistory G (IndexedBatch M A) t × Family (H t)

structure IndexedProtocol {ι : Type*} (G : Type*) (D : ι → Type*)
    (H M : ℕ → ι → Type*) (A : ℕ → Type*)
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)] where
  publicLaw : ProbabilityMeasure G
  initial : (i : ι) → Kernel (G × D i) (H 0 i)
  initial_markov : ∀ i, IsMarkovKernel (initial i)
  localStep : (t : ℕ) → (i : ι) →
    Kernel (IndexedHistory G (IndexedBatch M A) t × D i × H t i) (M t i × H (t+1) i)
  local_markov : ∀ t i, IsMarkovKernel (localStep t i)
  server : (t : ℕ) → Kernel (IndexedHistory G (IndexedBatch M A) t × Family (M t)) (A t)
  server_markov : ∀ t, IsMarkovKernel (server t)

namespace IndexedProtocol
attribute [instance] initial_markov local_markov server_markov

variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A

def start (g : G) (s : Family (H 0)) : Stage 0 := ((g,fun i => Fin.elim0 i),s)

def finish {t : ℕ} (s : Stage t) (r : Pick t) (a : A t) : Stage (t+1) :=
  (IndexedHistory.extend s.1 ((fun i => (r i).1),a),fun i => (r i).2)

def response {t : ℕ} (s : Stage t) (r : Pick t) : Measure (A t) :=
  P.server t (s.1,fun i => (r i).1)

theorem measurable_start (g : G) :
    Measurable (start (H := H) (M := M) (A := A) g) := measurable_const.prodMk measurable_id

theorem measurable_finish {t : ℕ} (s : Stage t) (r : Pick t) : Measurable (finish s r) :=
  (IndexedHistory.measurable_extend.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_const

variable [Fintype ι]

def startLaw (x : Data) (g : G) : Measure (Stage 0) :=
  (Measure.pi (fun i => P.initial i (g,x i))).map (start g)

def drawLaw (x : Data) {t : ℕ} (s : Stage t) : Measure (Pick t) :=
  Measure.pi fun i => P.localStep t i (s.1,x i,s.2 i)

def stepLaw (x : Data) (t : ℕ) (s : Stage t) : Measure (Stage (t+1)) :=
  (P.drawLaw x s).bind fun r => (P.response s r).map (finish s r)

def stateLaw (x : Data) : (t : ℕ) → Measure (Stage t)
  | 0 => (P.publicLaw : Measure G).bind (P.startLaw x)
  | t+1 => (stateLaw x t).bind (P.stepLaw x t)

def publicAt (x : Data) (t : ℕ) : Measure (Hist t) := (P.stateLaw x t).map Prod.fst

theorem start_measurable (x : Data) : Measurable (P.startLaw x) := by
  let K : Kernel G (Family (H 0)) := ⟨fun g => Measure.pi fun i => P.initial i (g,x i),
    measurable_pi_probability (fun g i => P.initial i (g,x i))
      fun i => (P.initial i).measurable.comp (measurable_id.prodMk measurable_const)⟩
  letI : IsMarkovKernel K := ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩
  exact (kernelWithInput K (start (M := M) (A := A)) (by
    unfold start Function.uncurry
    fun_prop)).measurable

def finishKernel (t : ℕ) : Kernel (Stage t × Pick t) (Stage (t+1)) :=
  kernelWithInput ((P.server t).comap
    (fun z : Stage t × Pick t => (z.1.1,fun i => (z.2 i).1)) (by fun_prop))
    (fun z => finish z.1 z.2)
    ((IndexedHistory.measurable_extend.comp
      (show Measurable (fun z : (Stage t × Pick t) × A t =>
        (z.1.1.1, (fun i => (z.1.2 i).1), z.2)) by fun_prop)).prodMk (by fun_prop))

instance (t : ℕ) : IsMarkovKernel (P.finishKernel t) := by
  refine ⟨fun z => ?_⟩
  change IsProbabilityMeasure ((P.response z.1 z.2).map (finish z.1 z.2))
  unfold response
  infer_instance

omit [Fintype ι] in
theorem finishKernel_apply {t : ℕ} (s : Stage t) (r : Pick t) :
    P.finishKernel t (s,r) = (P.response s r).map (finish s r) := rfl

def drawKernel (x : Data) (t : ℕ) : Kernel (Stage t) (Pick t) where
  toFun := P.drawLaw x
  measurable' := measurable_pi_probability
    (fun (s : Stage t) i => P.localStep t i (s.1,x i,s.2 i)) fun i =>
      (P.localStep t i).measurable.comp (by fun_prop)

instance (x : Data) (t : ℕ) : IsMarkovKernel (P.drawKernel x t) :=
  ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩

def stepKernel (x : Data) (t : ℕ) : Kernel (Stage t) (Stage (t+1)) :=
  P.finishKernel t ∘ₖ (Kernel.id ×ₖ P.drawKernel x t)

instance (x : Data) (t : ℕ) : IsMarkovKernel (P.stepKernel x t) := by unfold stepKernel; infer_instance

theorem stepKernel_apply (x : Data) (t : ℕ) (s : Stage t) :
    P.stepKernel x t s = P.stepLaw x t s := by
  rw [stepKernel, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    bind_map_input _ _ measurable_prodMk_left _ (Kernel.measurable _)]
  rfl

theorem step_measurable (x : Data) (t : ℕ) : Measurable (P.stepLaw x t) := by
  rw [← funext (P.stepKernel_apply x t)]
  exact (P.stepKernel x t).measurable

instance (x : Data) (t : ℕ) : IsProbabilityMeasure (P.stateLaw x t) := by
  induction t with
  | zero =>
    haveI prob (g : G) : IsProbabilityMeasure (P.startLaw x g) := by
      unfold startLaw
      infer_instance
    constructor
    rw [stateLaw, Measure.bind_apply MeasurableSet.univ (P.start_measurable x).aemeasurable]
    simp
  | succ t ih =>
    rw [stateLaw, ← funext (P.stepKernel_apply x t)]
    infer_instance

instance (x : Data) (t : ℕ) : IsProbabilityMeasure (P.publicAt x t) := by
  unfold publicAt
  infer_instance

/-- Recover exactly the new messages, updated private states and
public response from a completed round. -/
def roundOutput {t : ℕ} (u : Stage (t+1)) : Pick t × A t :=
  (fun i => ((u.1.2 (Fin.last t)).1 i, u.2 i), (u.1.2 (Fin.last t)).2)

omit [Fintype ι] in
theorem roundOutput_measurable (t : ℕ) :
    Measurable (roundOutput (G := G) (H := H) (M := M) (A := A) (t := t)) := by
  unfold roundOutput
  fun_prop

omit [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)] [Fintype ι] in
theorem roundOutput_finish {t : ℕ} (s : Stage t) (r : Pick t) (a : A t) :
    roundOutput (finish s r a) = (r,a) := by
  simp [roundOutput,finish,IndexedHistory.extend]

/-- At fixed public history the server sees precisely the new public
messages. The kernel ignores every updated private state. -/
def replyKernel {t : ℕ} (g : Hist t) : Kernel (Pick t) (A t) :=
  (P.server t).comap (fun r : Pick t => (g,fun i => (r i).1)) (by fun_prop)

instance {t : ℕ} (g : Hist t) : IsMarkovKernel (P.replyKernel g) := by
  unfold replyKernel
  infer_instance

omit [Fintype ι] in
/-- Formula (2). The response recovered from the appended public record
has exactly the prescribed server distribution at any fixed local draw. -/
theorem roundOutput_server {t : ℕ} (s : Stage t) (r : Pick t) :
    (P.finishKernel t (s,r)).map (fun u => (roundOutput u).2) =
      P.server t (s.1,fun i => (r i).1) := by
  have hm : Measurable (fun u : Stage (t+1) => (roundOutput u).2) :=
    measurable_snd.comp (roundOutput_measurable _)
  rw [P.finishKernel_apply, Measure.map_map hm (measurable_finish s r)]
  simp only [Function.comp_def,roundOutput_finish, Measure.map_id',response]

/-- Formulas (1) and (2) as a single joint law, conditional on the raw
data, the public history and the previous private states. -/
theorem roundOutput_joint (x : Data) {t : ℕ} (s : Stage t) :
    (P.stepKernel x t s).map roundOutput =
      (Measure.pi (fun i => P.localStep t i (s.1,x i,s.2 i))) ⊗ₘ P.replyKernel s.1 := by
  have hm : Measurable (fun r : Pick t => (P.response s r).map (finish s r)) :=
    (P.finishKernel t).measurable.comp measurable_prodMk_left
  ext S hS
  rw [Measure.map_apply (roundOutput_measurable _) hS, P.stepKernel_apply,stepLaw,
    Measure.bind_apply (hS.preimage (roundOutput_measurable _))
      hm.aemeasurable, Measure.compProd_apply hS]
  refine lintegral_congr fun r => ?_
  rw [Measure.map_apply (measurable_finish _ _) (hS.preimage (roundOutput_measurable _))]
  have he : finish s r ⁻¹' (roundOutput ⁻¹' S) = Prod.mk r ⁻¹' S := by
    ext a
    simp only [Set.mem_preimage,roundOutput_finish]
  rw [he]
  rfl

theorem roundOutput_product (x : Data) {t : ℕ} (s : Stage t) :
    (P.stepKernel x t s).map (fun u => (roundOutput u).1) =
      Measure.pi (fun i => P.localStep t i (s.1,x i,s.2 i)) := by
  rw [show (fun u : Stage (t+1) => (roundOutput u).1) = Prod.fst ∘ roundOutput from rfl,
    ← Measure.map_map measurable_fst (roundOutput_measurable _), roundOutput_joint]
  exact Measure.fst_compProd _ _

/-- Formula (1). The public message and the private update of any one
client have the prescribed joint law, even after the server responds. -/
theorem roundOutput_client (x : Data) {t : ℕ} (s : Stage t) (i : ι) :
    (P.stepKernel x t s).map (fun u => (roundOutput u).1 i) =
      P.localStep t i (s.1,x i,s.2 i) := by
  have hm : Measurable (fun u : Stage (t+1) => (roundOutput u).1) :=
    measurable_fst.comp (roundOutput_measurable _)
  rw [show (fun u : Stage (t+1) => (roundOutput u).1 i) =
      (fun z : Pick t => z i) ∘ (fun u => (roundOutput u).1) from rfl,
    ← Measure.map_map (measurable_pi_apply i) hm,
    roundOutput_product]
  exact (measurePreserving_eval _ i).map_eq

end IndexedProtocol

namespace RoundProtocol
variable {ι : Type*} {G M A : Type*} {D H : ι → Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)]
    (P : RoundProtocol G D H M A)

def asIndexed : IndexedProtocol G D (fun _ => H) (fun _ _ => M) (fun _ => A) where
  publicLaw := P.publicLaw
  initial := P.initial
  initial_markov := P.initial_markov
  localStep := P.localStep
  local_markov := P.local_markov
  server := P.server
  server_markov := P.server_markov

variable [Fintype ι]

theorem asIndexed_stepLaw (x : Family D) (t : ℕ) (s : Configuration G (Batch ι M A) H t) :
    P.asIndexed.stepLaw x t s = P.step x t s := (P.step_apply x t s).symm

theorem asIndexed_stateLaw (x : Family D) (t : ℕ) :
    P.asIndexed.stateLaw x t = P.stateLaw x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [IndexedProtocol.stateLaw,stateLaw,ih]
    exact congrArg (Measure.bind _) (funext (P.asIndexed_stepLaw x t))

theorem asIndexed_publicAt (x : Family D) (t : ℕ) :
    P.asIndexed.publicAt x t = P.publicAt x t := by
  rw [IndexedProtocol.publicAt,publicAt,asIndexed_stateLaw]

end RoundProtocol
end FormalDP
end
