import FormalDP.Probability.IndexedProtocol

/-!
# Real encodings of round protocols

The initial record, every local state, every message and every server
response use separate encodings. Each transmitted value occupies a
single real slot. The encodings are fixed independently of the data.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

structure IndexedEncoding {ι : Type*} (G : Type*) (H M : ℕ → ι → Type*) (A : ℕ → Type*)
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)] where
  initial : MeasurableEncoding G ℝ
  state : ∀ t i, MeasurableEncoding (H t i) ℝ
  message : ∀ t i, MeasurableEncoding (M t i) ℝ
  answer : ∀ t, MeasurableEncoding (A t) ℝ

variable {ι : Type*} {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
namespace IndexedEncoding
variable (E : IndexedEncoding G H M A)
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A

def states (t : ℕ) := MeasurableEncoding.pi (E.state t)
def messages (t : ℕ) := MeasurableEncoding.pi (E.message t)
def batch (t : ℕ) : MeasurableEncoding (IndexedBatch M A t) (Batch ι ℝ ℝ) :=
  (E.messages t).prod (E.answer t)

def history (t : ℕ) := IndexedHistory.encoding E.initial E.batch t
def path := IndexedHistory.path E.initial E.batch
def stage (t : ℕ) := (E.history t).prod (E.states t)
def pick (t : ℕ) := MeasurableEncoding.pi fun i => (E.message t i).prod (E.state (t+1) i)

def localInput (D : ι → Type*) [∀ i, MeasurableSpace (D i)] (t : ℕ) (i : ι) :=
  (E.history t).prod ((MeasurableEncoding.refl (D i)).prod (E.state t i))

def protocol : RoundProtocol ℝ D (fun _ => ℝ) ℝ ℝ where
  publicLaw := P.publicLaw.map E.initial.measurable_encode.aemeasurable
  null := 0
  blank := 0
  initial i := (E.initial.prod (MeasurableEncoding.refl _)).transfer (E.state 0 i) (P.initial i)
  initial_markov := by intros; infer_instance
  localStep t i := (E.localInput D t i).transfer
    ((E.message t i).prod (E.state (t+1) i)) (P.localStep t i)
  local_markov := by intros; infer_instance
  server t := ((E.history t).prod (E.messages t)).transfer (E.answer t) (P.server t)
  server_markov := by intros; infer_instance

theorem publicLaw :
    ((E.protocol P).publicLaw : Measure ℝ) = (P.publicLaw : Measure G).map E.initial.encode := rfl

theorem initial_law (x : Data) (g : G) (i : ι) :
    (E.protocol P).initial i (E.initial.encode g,x i) =
      (P.initial i (g,x i)).map (E.state 0 i).encode :=
  (E.initial.prod (MeasurableEncoding.refl _)).transfer_apply (E.state 0 i) _ (g,x i)

theorem local_law (x : Data) {t : ℕ} (s : Stage t) (i : ι) :
    (E.protocol P).localStep t i (((E.stage t).encode s).1,x i,((E.stage t).encode s).2 i) =
      (P.localStep t i (s.1,x i,s.2 i)).map ((E.message t i).prod (E.state (t+1) i)).encode :=
  (E.localInput D t i).transfer_apply _ _ (s.1,x i,s.2 i)

theorem response_law {t : ℕ} (s : Stage t) (r : Pick t) :
    (E.protocol P).response ((E.stage t).encode s) ((E.pick t).encode r) =
      (P.response s r).map (E.answer t).encode :=
  ((E.history t).prod (E.messages t)).transfer_apply (E.answer t) _ (s.1,fun i => (r i).1)

theorem encode_start (g : G) (s : Family (H 0)) :
    (E.stage 0).encode (IndexedProtocol.start g s) =
      HiddenProtocol.start (E.initial.encode g) ((E.states 0).encode s) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => Fin.elim0 i)) rfl

theorem encode_finish {t : ℕ} (s : Stage t) (r : Pick t) (a : A t) :
    (E.stage (t+1)).encode (IndexedProtocol.finish s r a) =
      RoundProtocol.finish ((E.stage t).encode s) ((E.pick t).encode r) ((E.answer t).encode a) :=
  Prod.ext (IndexedHistory.encode_extend E.initial E.batch s.1 ((fun i => (r i).1),a)) rfl

variable [Fintype ι]

theorem startKernel (x : Data) (g : G) :
    (E.protocol P).startKernel x (E.initial.encode g) =
      (P.startLaw x g).map (E.stage 0).encode := by
  let μ := fun i => P.initial i (g,x i)
  have he : (Measure.pi μ).map (E.states 0).encode =
      Measure.pi fun i => (E.protocol P).initial i (E.initial.encode g,x i) := by
    rw [states, MeasurableEncoding.pi_map]
    exact congrArg Measure.pi (funext fun i => (E.initial_law P x g i).symm)
  change (Measure.pi (fun i => (E.protocol P).initial i (E.initial.encode g,x i))).map
    (HiddenProtocol.start (Y := Batch ι ℝ ℝ) (E.initial.encode g)) = _
  have hm : Measurable (HiddenProtocol.start (H := fun _ : ι => ℝ)
      (Y := Batch ι ℝ ℝ) (E.initial.encode g)) := measurable_const.prodMk measurable_id
  rw [← he,Measure.map_map hm (E.states 0).measurable_encode,IndexedProtocol.startLaw,
    Measure.map_map (E.stage 0).measurable_encode (IndexedProtocol.measurable_start g)]
  exact congrArg (fun f => (Measure.pi μ).map f) (funext fun s => (E.encode_start g s).symm)

theorem drawKernel (x : Data) {t : ℕ} (s : Stage t) :
    (E.protocol P).drawKernel x t ((E.stage t).encode s) =
      (P.drawLaw x s).map (E.pick t).encode := by
  rw [IndexedProtocol.drawLaw,pick,MeasurableEncoding.pi_map]
  exact congrArg Measure.pi (funext fun i => E.local_law P x s i)

omit [Fintype ι] in
theorem finishKernel {t : ℕ} (s : Stage t) (r : Pick t) :
    (E.protocol P).finishKernel t ((E.stage t).encode s,(E.pick t).encode r) =
      (P.finishKernel t (s,r)).map (E.stage (t+1)).encode := by
  have hm : Measurable (RoundProtocol.finish ((E.stage t).encode s) ((E.pick t).encode r)) :=
    RoundProtocol.measurable_finish.comp
      (show Measurable (fun a : ℝ => (((E.stage t).encode s,(E.pick t).encode r),a))
        from measurable_prodMk_left)
  rw [RoundProtocol.finishKernel_apply, E.response_law, IndexedProtocol.finishKernel_apply,
    Measure.map_map hm (E.answer t).measurable_encode,
    Measure.map_map (E.stage (t+1)).measurable_encode (IndexedProtocol.measurable_finish s r)]
  exact congrArg (fun f => (P.response s r).map f) (funext fun a => (E.encode_finish s r a).symm)

theorem step (x : Data) (t : ℕ) (s : Stage t) :
    (E.protocol P).step x t ((E.stage t).encode s) =
      (P.stepLaw x t s).map (E.stage (t+1)).encode := by
  rw [RoundProtocol.step_apply,E.drawKernel,IndexedProtocol.stepLaw]
  let K := (P.finishKernel t).comap (fun r => (s,r)) measurable_prodMk_left
  let L := ((E.protocol P).finishKernel t).comap
    (fun r => ((E.stage t).encode s,r)) measurable_prodMk_left
  exact (E.pick t).bind_map (E.stage (t+1)) K L (E.finishKernel P s) _

/-- Equality of the joint public and private law at each round, at
each fixed dataset, before averaging over any sampling model. -/
theorem stateLaw (x : Data) (t : ℕ) :
    (E.protocol P).stateLaw x t = (P.stateLaw x t).map (E.stage t).encode := by
  induction t with
  | zero =>
    rw [RoundProtocol.stateLaw,IndexedProtocol.stateLaw,publicLaw]
    let K : Kernel G (Stage 0) := ⟨P.startLaw x, P.start_measurable x⟩
    exact E.initial.bind_map (E.stage 0) K _ (E.startKernel P x) _
  | succ t ih =>
    rw [RoundProtocol.stateLaw,IndexedProtocol.stateLaw,ih]
    let K : Kernel (Stage t) (Stage (t+1)) := ⟨P.stepLaw x t, P.step_measurable x t⟩
    exact (E.stage t).bind_map (E.stage (t+1)) K _ (E.step P x t) _

theorem publicAt (x : Data) (t : ℕ) :
    (E.protocol P).publicAt x t = (P.publicAt x t).map (E.history t).encode := by
  rw [RoundProtocol.publicAt,E.stateLaw,IndexedProtocol.publicAt,
    Measure.map_map measurable_fst (E.stage t).measurable_encode,
    Measure.map_map (E.history t).measurable_encode measurable_fst]
  rfl

theorem decode_publicAt (x : Data) (t : ℕ) :
    ((E.protocol P).publicAt x t).map (E.history t).decode = P.publicAt x t := by
  rw [E.publicAt,MeasurableEncoding.map_decode]

end IndexedEncoding
namespace IndexedProtocol
variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t i, StandardBorelSpace (H t i)] [∀ t, StandardBorelSpace (A t)]
    [∀ t i, Nonempty (M t i)] [∀ t i, Nonempty (H t i)] [∀ t, Nonempty (A t)]
variable {D : ι → Type*} [∀ i, MeasurableSpace (D i)] (P : IndexedProtocol G D H M A)

def realEncoding : IndexedEncoding G H M A := by
  letI : Nonempty G := MeasureTheory.nonempty_of_isProbabilityMeasure (P.publicLaw : Measure G)
  exact ⟨MeasurableEncoding.real _,fun _ _ => MeasurableEncoding.real _,
    fun _ _ => MeasurableEncoding.real _,fun _ => MeasurableEncoding.real _⟩

def realProtocol : RoundProtocol ℝ D (fun _ => ℝ) ℝ ℝ := P.realEncoding.protocol P

end IndexedProtocol
end FormalDP
end
