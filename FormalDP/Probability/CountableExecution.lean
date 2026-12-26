import FormalDP.Probability.HiddenExecution
import Mathlib.Probability.Independence.InfinitePi

/-!
# Countable ordered executions with private history

A single independent sequence of private uniforms per site realizes
every finite prefix of the kernel specification simultaneously. This
gives a joint public path for protocols with no fixed upper bound on
the number of transmissions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
namespace FormalDP
namespace HiddenProtocol

abbrev StreamTape := ℕ → I

def streamLaw : Measure StreamTape := Measure.infinitePi fun _ => volume

instance : IsProbabilityMeasure streamLaw := by unfold streamLaw; infer_instance

def tapePrefix (T : ℕ) (u : StreamTape) : Tape T := fun j => u j.val

theorem tapePrefix_preserving (T : ℕ) :
    MeasurePreserving (tapePrefix T) streamLaw (Measure.pi fun _ => volume) := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
  have hi : iIndepFun (fun n (u : StreamTape) => u n) streamLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I)) (X := fun _ => id)
      (fun _ => measurable_id)
  have he := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j : Fin (T+1) => (measurable_pi_apply j.val).aemeasurable)).mp
    (hi.precomp Fin.val_injective)
  simp only [streamLaw, Measure.infinitePi_map_eval] at he
  exact he

variable {ι : Type*} [MeasurableSpace ι] {G Y : Type*}
    [MeasurableSpace G] [MeasurableSpace Y]
    {D H : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)]
    [StandardBorelSpace Y] [Nonempty Y]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    [DecidableEq ι] [MeasurableSingletonClass ι]
    (P : HiddenProtocol G D H Y)
local notation "Hist" => History G Y
local notation "Data" => Family D
local notation "Seeds" => G × (ι → StreamTape)

/-- At step t only the first t+2 draws can be used, counting initialization. -/
def streamProtocol : PublicTranscript.Protocol G (fun i => D i × StreamTape) Y where
  sender := P.sender
  measurable_sender := P.measurable_sender
  send t i z := (P.compiled (t+1)).send t i (z.1,z.2.1,tapePrefix (t+1) z.2.2)
  measurable_send t i := ((P.compiled (t+1)).measurable_send t i).comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((tapePrefix_preserving (t+1)).measurable.comp (measurable_snd.comp measurable_snd))))

private theorem slot_prefix {t T : ℕ} (ht : t < T) (u : StreamTape) :
    tapePrefix T u (slot T t) = u (t+1) := by
  simp [tapePrefix, slot, min_eq_left (show t+1 ≤ T from ht)]

omit [MeasurableSingletonClass ι] in
theorem replay_prefix {T U : ℕ} (i : ι) (t : ℕ) (ht : t ≤ T) (hu : t ≤ U)
    (g : Hist t) (x : D i) (u : StreamTape) :
    P.replay T i t (g,x,tapePrefix T u) = P.replay U i t (g,x,tapePrefix U u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [replay, ih (Nat.le_of_succ_le ht) (Nat.le_of_succ_le hu),
      slot_prefix (show t < T from ht), slot_prefix (show t < U from hu)]

theorem send_prefix {t T : ℕ} (ht : t < T) (i : ι) (g : Hist t) (x : D i) (u : StreamTape) :
    P.streamProtocol.send t i (g,x,u) = (P.compiled T).send t i (g,x,tapePrefix T u) := by
  simp only [streamProtocol, compiled, ite_eq_left ht, ite_eq_left (Nat.lt_succ_self t),
    P.replay_prefix i t (Nat.le_succ t) ht.le, slot_prefix ht, slot_prefix (Nat.lt_succ_self t)]

def seedPrefix (T : ℕ) (z : Seeds) : G × (ι → Tape T) :=
  (z.1,fun i => tapePrefix T (z.2 i))

def runStream (x : Data) : Seeds → G × (ℕ → ι × Y) :=
  P.streamProtocol.completeWithSenders Prod.fst (fun i z => (x i,z.2 i))

theorem truncate_runStream (x : Data) (T : ℕ) (z : Seeds) :
    truncate T (P.runStream x z) = (P.live T x T (seedPrefix T z)).1 := by
  let Q := P.streamProtocol
  let state := fun i (z : Seeds) => (x i,z.2 i)
  let state' := fun i (z : G × (ι → Tape T)) => (x i,z.2 i)
  have he (t : ℕ) (j : Fin t) :
      Q.pastMessages Prod.fst state t z j = Q.nextMessage Prod.fst state j.val z := by
    induction t with
    | zero => exact Fin.elim0 j
    | succ t ih =>
      rw [Q.pastMessages_succ]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Fin.snoc_last]; rfl
      · rw [Fin.snoc_castSucc]; exact ih k
  have hh (t : ℕ) (ht : t ≤ T) : Q.pastMessages Prod.fst state t z =
      (P.compiled T).pastMessages Prod.fst state' t (seedPrefix T z) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Q.pastMessages_succ, PublicTranscript.Protocol.pastMessages_succ]
      unfold PublicTranscript.Protocol.nextMessage PublicTranscript.Protocol.history
      rw [ih (Nat.le_of_succ_le ht)]
      congr 1
      exact P.send_prefix ht _ _ _ _
  refine Prod.ext rfl (funext fun j => ?_)
  exact (he T j).symm.trans (congrFun (hh T le_rfl) j)

variable [Fintype ι]

def streamRandomness : Measure Seeds :=
  (P.publicLaw : Measure G).prod (Measure.pi fun _ => streamLaw)

instance : IsProbabilityMeasure P.streamRandomness := by unfold streamRandomness; infer_instance

omit [StandardBorelSpace Y] [Nonempty Y] [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    [DecidableEq ι] [MeasurableSingletonClass ι] in
theorem seedPrefix_preserving (T : ℕ) :
    MeasurePreserving (seedPrefix T) P.streamRandomness (P.randomness T) :=
  (MeasurePreserving.id (P.publicLaw : Measure G)).prod
    (measurePreserving_pi _ _ (fun _ => tapePrefix_preserving T))

theorem stream_prefix_law (x : Data) (T : ℕ) :
    P.streamRandomness.map (truncate T ∘ P.runStream x) = P.publicAt x T := by
  rw [P.publicAt_map, ← (P.seedPrefix_preserving T).map_eq,
    Measure.map_map (P.measurable_live T x T).fst (P.seedPrefix_preserving T).measurable]
  exact congrArg (Measure.map · P.streamRandomness) (funext (P.truncate_runStream x T))

end HiddenProtocol
end FormalDP
end
