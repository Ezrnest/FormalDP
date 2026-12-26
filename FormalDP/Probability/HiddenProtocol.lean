import FormalDP.Probability.RandomTapes
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import FormalDP.Probability.PublicTranscript

/-!
# Ordered protocols with unobserved, randomized local history

The data of a site can be an entire database. Each step releases the
public component of the local draw and keeps the new state private.
The sender is a measurable function of public history. A public response
can be included in the released component.
-/

noncomputable section
open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
namespace FormalDP
variable {ι : Type*} [MeasurableSpace ι] {G Y : Type*}
    [MeasurableSpace G] [MeasurableSpace Y]
    {D H : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)]

/-- Ordered kernel formulation of `def:full-transcript-zcdp`. The time
argument is the number of messages already sent, starting at zero. -/
structure HiddenProtocol (G : Type*) (D H : ι → Type*) (Y : Type*)
    [MeasurableSpace G] [MeasurableSpace Y]
    [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)] where
  publicLaw : ProbabilityMeasure G
  null : Y
  sender : (t : ℕ) → G × (Fin t → Y) → ι
  measurable_sender : ∀ t, Measurable (sender t)
  initial : (i : ι) → Kernel (G × D i) (H i)
  initial_markov : ∀ i, IsMarkovKernel (initial i)
  transition : (t : ℕ) → (i : ι) → Kernel ((G × (Fin t → Y)) × D i × H i) (Y × H i)
  transition_markov : ∀ t i, IsMarkovKernel (transition t i)

namespace HiddenProtocol
abbrev History (G Y : Type*) (t : ℕ) := G × (Fin t → Y)
abbrev Family {α : Type*} (D : α → Type*) := (i : α) → D i
abbrev Configuration (G Y : Type*) {α : Type*} (H : α → Type*) (t : ℕ) :=
  History G Y t × Family H

variable (P : HiddenProtocol G D H Y)
local notation "Hist" => History G Y
local notation "Data" => Family D
local notation "States" => Family H
local notation "Stage" => Configuration G Y H

attribute [instance] initial_markov transition_markov

/-- Prefix without the last message. -/
def previous {t : ℕ} (h : G × (Fin (t + 1) → Y)) : Hist t :=
  (h.1, fun j => h.2 j.castSucc)

/-- Append exactly one message to a public history. -/
def extend {t : ℕ} (h : Hist t) (y : Y) : G × (Fin (t+1) → Y) :=
  (h.1, Fin.snoc h.2 y)

omit [MeasurableSpace G] [MeasurableSpace Y] in
theorem previous_extend {t : ℕ} (h : Hist t) (y : Y) : previous (extend h y) = h := by
  simp [previous, extend]

theorem measurable_previous {t : ℕ} :
    Measurable (previous (G := G) (Y := Y) (t := t)) :=
  measurable_fst.prodMk (Measurable.of_eval fun j =>
    (measurable_pi_apply j.castSucc).comp measurable_snd)

theorem measurable_extend {t : ℕ} :
    Measurable (Function.uncurry (extend (G := G) (Y := Y) (t := t))) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval ?_)
  refine Fin.lastCases ?_ (fun i => ?_)
  · simpa [extend, Function.uncurry] using
      (measurable_snd : Measurable (Prod.snd : (Hist t) × Y → Y))
  · simpa [extend, Function.uncurry, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_snd.comp
        (measurable_fst : Measurable (Prod.fst : (Hist t) × Y → Hist t)))

/-- Each row has an initialization draw and one slot per transmission. -/
abbrev Tape (T : ℕ) := Fin (T+1) → I

def slot (T t : ℕ) : Fin (T+1) := ⟨min (t+1) T, Nat.lt_succ_iff.mpr (min_le_right _ _)⟩

variable [StandardBorelSpace Y] [Nonempty Y]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    [DecidableEq ι] [MeasurableSingletonClass ι]

/-- Replay one site's hidden history using only its public input and
local data and tape. Other sites' states are never consulted. -/
def replay (T : ℕ) (i : ι) : (t : ℕ) → (Hist t) × D i × Tape T → H i
  | 0, z => RandomTape.draw (P.initial i) (z.1.1,z.2.1) (z.2.2 0)
  | t+1, z =>
    let g := previous z.1
    let h := replay T i t (g,z.2)
    if P.sender t g = i then
      (RandomTape.draw (P.transition t i) (g,z.2.1,h) (z.2.2 (slot T t))).2
    else h

omit [MeasurableSingletonClass ι] in
theorem replay_zero (T : ℕ) (i : ι) (z : (Hist 0) × D i × Tape T) :
    P.replay T i 0 z = RandomTape.draw (P.initial i) (z.1.1,z.2.1) (z.2.2 0) := rfl

theorem measurable_replay (T : ℕ) (i : ι) (t : ℕ) : Measurable (P.replay T i t) := by
  induction t with
  | zero =>
    exact (RandomTape.measurable_draw (P.initial i)).comp
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
  | succ t ih =>
    let A := (G × (Fin (t+1) → Y)) × D i × Tape T
    have hg : Measurable (fun z : A => previous z.1) := measurable_previous.comp measurable_fst
    have hh := ih.comp (hg.prodMk measurable_snd)
    have hc : MeasurableSet {z : A | P.sender t (previous z.1) = i} :=
      (P.measurable_sender t |>.comp hg) (measurableSet_singleton i)
    simp only [replay]
    apply Measurable.ite hc _ hh
    exact measurable_snd.comp ((RandomTape.measurable_draw (P.transition t i)).comp
      ((hg.prodMk ((measurable_fst.comp measurable_snd).prodMk hh)).prodMk
        ((measurable_pi_apply (slot T t)).comp (measurable_snd.comp measurable_snd))))

/-- A finite protocol is padded by deterministic nulls. The simulated
public seed is precisely the original initial public record. -/
def compiled (T : ℕ) : PublicTranscript.Protocol G (fun i => D i × Tape T) Y where
  sender := P.sender
  measurable_sender := P.measurable_sender
  send t i z :=
    if t < T then
      (RandomTape.draw (P.transition t i) (z.1,z.2.1,P.replay T i t z) (z.2.2 (slot T t))).1
    else P.null
  measurable_send t i := by
    split_ifs
    · exact measurable_fst.comp ((RandomTape.measurable_draw (P.transition t i)).comp
        ((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (P.measurable_replay T i t))).prodMk
            ((measurable_pi_apply (slot T t)).comp (measurable_snd.comp measurable_snd))))
    · exact measurable_const


/-- The state before transmission t in the replay implementation. -/
def live (T : ℕ) (x : Data) (t : ℕ) (z : G × (ι → Tape T)) : Stage t :=
  let g := (P.compiled T).history (Prod.fst : G × (ι → Tape T) → G) (fun i z => (x i, z.2 i)) t z
  (g,fun i => P.replay T i t (g,x i,z.2 i))

/-- Publish the first component and replace only the chosen local state. -/
def accept {t : ℕ} (s : Stage t) (i : ι) (v : Y × H i) : Stage (t + 1) :=
  (extend s.1 v.1, Function.update s.2 i v.2)

def evolve (x : Data) (t : ℕ) (s : Stage t) (r : ι → I) : Stage (t+1) :=
  let i := P.sender t s.1
  accept s i (RandomTape.draw (P.transition t i) (s.1, x i, s.2 i) (r i))

variable [Fintype ι]

theorem measurable_live (T : ℕ) (x : Data) (t : ℕ) :
    Measurable (P.live T x t) := by
  have hh := (P.compiled T).measurable_history (Prod.fst : G × (ι → Tape T) → G)
    (fun i z => (x i,z.2 i)) measurable_fst
    (fun i => measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)) t
  exact hh.prodMk (Measurable.of_eval fun i =>
    (P.measurable_replay T i t).comp
      (hh.prodMk (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd))))

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [StandardBorelSpace Y] [Nonempty Y] [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] in
theorem measurable_accept {t : ℕ} (i : ι) :
    Measurable (fun z : (Stage t) × (Y × H i) => accept z.1 i z.2) :=
  (measurable_extend.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_dependent_update i).comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)))

theorem measurable_evolve (x : Data) (t : ℕ) :
    Measurable (Function.uncurry (P.evolve x t)) := by
  let A := (Stage t) × (ι → I)
  have he : Measurable (fun z : A × ι => accept z.1.1 z.2 (RandomTape.draw
      (P.transition t z.2) (z.1.1.1,x z.2,z.1.1.2 z.2) (z.1.2 z.2))) := by
    apply measurable_from_prod_countable_left
    intro i
    have hi : Measurable (fun z : A => ((z.1.1, x i, z.1.2 i),z.2 i)) := by
      unfold A Configuration History Family
      fun_prop
    exact (measurable_accept i).comp (measurable_fst.prodMk
      ((RandomTape.measurable_draw (P.transition t i)).comp hi))
  exact he.comp (measurable_id.prodMk ((P.measurable_sender t).comp
    (measurable_fst.comp measurable_fst)))

omit [Fintype ι] in
theorem live_succ (T : ℕ) (x : Data) (t : ℕ) (ht : t < T) (z : G × (ι → Tape T)) :
    P.live T x (t+1) z = P.evolve x t (P.live T x t z) (RandomTape.column (slot T t) z.2) := by
  let s := P.live T x t z
  let i := P.sender t s.1
  let v := RandomTape.draw (P.transition t i) (s.1,x i,s.2 i) (z.2 i (slot T t))
  have hg : (P.live T x (t+1) z).1 = extend s.1 v.1 := by
    change extend s.1 (if t < T then v.1 else P.null) = _
    rw [ite_eq_left ht]
  change P.live T x (t+1) z = accept s i v
  apply Prod.ext hg
  funext j
  change P.replay T j (t+1) ((P.live T x (t+1) z).1,x j,z.2 j) =
    Function.update s.2 i v.2 j
  rw [hg, replay, previous_extend]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left (show P.sender t s.1 = i from rfl), Function.update_self]
    rfl
  · rw [ite_eq_right (show P.sender t s.1 ≠ j from Ne.symm hj), Function.update_of_ne hj]
    rfl

omit [Fintype ι] in
theorem live_depends_on_prefix (T : ℕ) (x : Data) (t : ℕ) (ht : t ≤ T) (g : G)
    (u v : ι → Tape T) (he : ∀ i j, j.val ≤ t → u i j = v i j) :
    P.live T x t (g,u) = P.live T x t (g,v) := by
  induction t with
  | zero =>
    refine Prod.ext rfl ?_
    funext i
    change RandomTape.draw (P.initial i) (g,x i) (u i 0) =
      RandomTape.draw (P.initial i) (g,x i) (v i 0)
    rw [he i 0 (Nat.zero_le _)]
  | succ t ih =>
    rw [P.live_succ T x t ht, P.live_succ T x t ht,
      ih (Nat.le_of_succ_le ht) (fun i j hj => he i j (Nat.le_succ_of_le hj))]
    congr 1
    funext i
    exact he i (slot T t) (min_le_left _ _)

omit [Fintype ι] in
theorem live_unused_column (T : ℕ) (x : Data) (t : ℕ) (ht : t < T) (g : G)
    (u : ι → Tape T) (r : ι → I) :
    P.live T x t (g,RandomTape.replace (slot T t) u r) = P.live T x t (g,u) := by
  apply P.live_depends_on_prefix T x t ht.le g
  intro i j hj
  apply Function.update_of_ne
  intro h
  subst j
  simp [slot, min_eq_left (show t+1 ≤ T from ht)] at hj

end HiddenProtocol
end FormalDP
end
