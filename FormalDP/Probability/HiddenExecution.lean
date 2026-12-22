import FormalDP.Probability.HiddenProtocol

/-!
# Distribution of the compiled protocol

At each finite horizon the compiled experiment has exactly the law of
the original iterated kernels. We include all private states in this
induction, then forget them before applying any privacy condition.
-/

noncomputable section
open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
namespace FormalDP
variable {ι : Type*} [MeasurableSpace ι] {G Y : Type*}
    [MeasurableSpace G] [MeasurableSpace Y]
    {D H : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)]

namespace HiddenProtocol
variable (P : HiddenProtocol G D H Y)
local notation "Hist" => History G Y
local notation "Data" => Family D
local notation "States" => Family H
local notation "Stage" => Configuration G Y H

/-- Auxiliary record for the initial product kernel. -/
def start (g : G) (s : States) : Stage 0 := ((g, Fin.elim0),s)

variable [Fintype ι]

/-- Initial private states are independent conditional on data and the
public initial record. The local kernels may depend on both. -/
def startLaw (x : Data) (g : G) : Measure (Stage 0) :=
  (Measure.pi (fun i => P.initial i (g,x i))).map (start g)

variable [DecidableEq ι]

/-- Apply the selected site's joint public-message and private-state
kernel, preserving every other state. -/
def nextLaw (x : Data) (t : ℕ) (s : Stage t) : Measure (Stage (t+1)) :=
  let i := P.sender t s.1
  (P.transition t i (s.1, x i, s.2 i)).map (accept s i)

/-- The iterated probability kernel specification, independently of any
choice of implementing seeds. -/
def stateLaw (x : Data) : (t : ℕ) → Measure (Stage t)
  | 0 => (P.publicLaw : Measure G).bind (P.startLaw x)
  | t+1 => (stateLaw x t).bind (P.nextLaw x t)

variable [StandardBorelSpace Y] [Nonempty Y]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] [MeasurableSingletonClass ι]

/-- The probability space of the implementing program. -/
def randomness (T : ℕ) : Measure (G × (ι → Tape T)) :=
  (P.publicLaw : Measure G).prod (RandomTape.law ι (Fin (T+1)))

instance (T : ℕ) : IsProbabilityMeasure (P.randomness T) := by unfold randomness; infer_instance

omit [StandardBorelSpace Y] [Nonempty Y] [DecidableEq ι] [MeasurableSingletonClass ι] in
private theorem initial_draw (T : ℕ) (x : Data) (g : G) :
    (RandomTape.law ι (Fin (T+1))).map
      (fun z => start (Y := Y) g (fun i => RandomTape.draw (P.initial i) (g,x i) (z i 0))) =
      P.startLaw x g := by
  let f := fun (i : ι) (u : Tape T) => RandomTape.draw (P.initial i) (g,x i) (u 0)
  have he (i : ι) : MeasurePreserving (f i) (Measure.pi (fun _ => volume)) (P.initial i (g,x i)) :=
    (RandomTape.draw_law (P.initial i) (g,x i)).comp (measurePreserving_eval _ 0)
  have hp := measurePreserving_pi _ _ he
  have hm : Measurable (start (H := H) (Y := Y) g) := measurable_const.prodMk measurable_id
  rw [startLaw, ← hp.map_eq, Measure.map_map hm hp.measurable]
  rfl

omit [MeasurableSingletonClass ι] in
theorem evolve_law (x : Data) (t : ℕ) (s : Stage t) :
    (RandomTape.fresh ι).map (P.evolve x t s) = P.nextLaw x t s := by
  let i := P.sender t s.1
  let a := (s.1, x i, s.2 i)
  have hp := (RandomTape.draw_law (P.transition t i) a).comp
    (measurePreserving_eval (fun _ : ι => (volume : Measure I)) i)
  have hm : Measurable (accept s i) :=
    (measurable_accept i).comp (measurable_const.prodMk measurable_id)
  change _ = (P.transition t i a).map (accept s i)
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  rfl

/-- Exact execution law at every prefix, including initialization and the
zero-transmission endpoint. All conditioning on the database is pointwise. -/
theorem live_law (T : ℕ) (x : Data) (t : ℕ) (ht : t ≤ T) :
    (P.randomness T).map (P.live T x t) = P.stateLaw x t := by
  induction t with
  | zero =>
    have h := RandomTape.map_randomized_step (P.publicLaw : Measure G)
      (RandomTape.law ι (Fin (T+1))) id measurable_id
      (fun g z => P.live T x 0 (g,z)) (P.measurable_live T x 0)
      (P.startLaw x) (P.initial_draw T x)
    rw [Measure.map_id] at h
    exact h
  | succ t ih =>
    rw [stateLaw, ← ih (Nat.le_of_succ_le ht)]
    have he := RandomTape.map_unused_column (P.publicLaw : Measure G) (slot T t)
      (P.live T x t) (P.measurable_live T x t) (P.live_unused_column T x t ht)
      (P.evolve x t) (P.measurable_evolve x t) (P.nextLaw x t) (P.evolve_law x t)
    exact (congrArg (Measure.map · (P.randomness T)) (funext (P.live_succ T x t ht))).trans he

instance (x : Data) (t : ℕ) : IsProbabilityMeasure (P.stateLaw x t) := by
  rw [← P.live_law t x t le_rfl]
  exact Measure.isProbabilityMeasure_map (P.measurable_live t x t).aemeasurable

/-- The actual public history of a finite run, forgetting all private states. -/
def publicAt (x : Data) (T : ℕ) : Measure (Hist T) := (P.stateLaw x T).map Prod.fst

instance (x : Data) (T : ℕ) : IsProbabilityMeasure (P.publicAt x T) :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

end HiddenProtocol

namespace HiddenProtocol
variable (P : HiddenProtocol G D H Y)
local notation "Hist" => History G Y
local notation "Data" => Family D
local notation "States" => Family H
local notation "Stage" => Configuration G Y H

/-- Deterministic extension of a finite message sequence by nulls. -/
def messageAt (T : ℕ) (g : Hist T) (t : ℕ) : Y :=
  if h : t < T then g.2 ⟨t,h⟩ else P.null

/-- Only deterministic sender identities and null padding are added to
the stored history. -/
def record (T : ℕ) (g : Hist T) : G × (ℕ → ι × Y) :=
  (g.1, fun t => (P.sender t (g.1, fun j => P.messageAt T g j.val), P.messageAt T g t))

/-- Remove sender identities and padding. -/
def truncate (T : ℕ) (g : G × (ℕ → ι × Y)) : Hist T :=
  (g.1, fun j => (g.2 j.val).2)

theorem measurable_record (T : ℕ) : Measurable (P.record T) := by
  have hm (t : ℕ) : Measurable (fun g : Hist T => P.messageAt T g t) := by
    unfold messageAt
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact measurable_const
  exact measurable_fst.prodMk (measurable_pi_lambda _ fun t =>
    ((P.measurable_sender t).comp
      (measurable_fst.prodMk (measurable_pi_lambda _ fun j => hm j.val))).prodMk (hm t))

theorem measurable_truncate (T : ℕ) :
    Measurable (truncate (G := G) (Y := Y) (ι := ι) T) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    measurable_snd.comp ((measurable_pi_apply j.val).comp measurable_snd))

theorem truncate_record (T : ℕ) (g : Hist T) : truncate T (P.record T g) = g := by
  ext j <;> simp [record, truncate, messageAt]

variable [StandardBorelSpace Y] [Nonempty Y]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    [DecidableEq ι] [MeasurableSingletonClass ι]

variable [Fintype ι]

theorem publicAt_map (T : ℕ) (x : Data) :
    P.publicAt x T = (P.randomness T).map (fun z => (P.live T x T z).1) := by
  rw [publicAt, ← P.live_law T x T le_rfl, Measure.map_map measurable_fst (P.measurable_live T x T)]
  rfl

omit [Fintype ι] in
theorem record_live (T : ℕ) (x : Data) (z : G × (ι → Tape T)) :
    P.record T (P.live T x T z).1 =
      (P.compiled T).completeWithSenders Prod.fst
        (fun i (z : G × (ι → Tape T)) => (x i,z.2 i)) z := by
  let Q := P.compiled T
  let seed : G × (ι → Tape T) → G := Prod.fst
  let state := fun i (z : G × (ι → Tape T)) => (x i,z.2 i)
  have he (n : ℕ) (j : Fin n) : Q.pastMessages seed state n z j =
      Q.nextMessage seed state j.val z := by
    induction n with
    | zero => exact Fin.elim0 j
    | succ n ih =>
      rw [Q.pastMessages_succ seed state]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc]; exact ih k
  let g := (P.live T x T z).1
  have hm (t : ℕ) : P.messageAt T g t = Q.nextMessage seed state t z := by
    unfold messageAt
    split
    next ht => exact he T ⟨t,ht⟩
    next ht => simp only [Q, PublicTranscript.Protocol.nextMessage, compiled, if_neg ht]
  refine Prod.ext rfl (funext fun t => ?_)
  have hg : (g.1,fun j : Fin t => P.messageAt T g j.val) = Q.history seed state t z :=
    Prod.ext rfl (funext fun j => (hm j.val).trans (he t j).symm)
  exact Prod.ext (congrArg (P.sender t) hg) (hm t)

/-- The compiled complete law is precisely the deterministic encoding of
the original public law. In particular it does not reveal the private tapes. -/
theorem complete_law (T : ℕ) (x : Data) :
    (P.randomness T).map ((P.compiled T).completeWithSenders Prod.fst
      (fun i (z : G × (ι → Tape T)) => (x i,z.2 i))) =
      (P.publicAt x T).map (P.record T) := by
  rw [P.publicAt_map, Measure.map_map (P.measurable_record T)
    (show Measurable (fun z => (P.live T x T z).1) from (P.measurable_live T x T).fst)]
  exact congrArg (Measure.map · (P.randomness T)) (funext (fun z => (P.record_live T x z).symm))

end HiddenProtocol
end FormalDP
end
