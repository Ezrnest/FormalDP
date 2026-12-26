import FormalDP.Probability.RoundLayout

/-!
# Serial implementation of a synchronous round

A site receives only the completed blocks. Its input state is still the
one it held at the beginning of the round. The extra response slot uses
no local data or hidden history to draw a message and leaves every hidden
state unchanged.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

variable {ι : Type*} {G M A : Type*}
    [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    {D H : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (H i)]

namespace RoundProtocol
variable (P : RoundProtocol G D H M A)
local notation "Data" => Family D
local notation "States" => Family H
local notation "Pick" => Draws M H
local notation "Msg" => Batch ι M A
local notation "Hist" => History G (Batch ι M A)
local notation "Stage" => Configuration G (Batch ι M A) H
variable (L : RoundLayout ι M A)
local notation "Flat" => History G (M × A)
local notation "Serial" => Configuration G (M × A) H

/-- A canonical order for any nonempty finite federation. -/
def layout [Fintype ι] [Nonempty ι] : RoundLayout ι M A where
  size := Fintype.card ι
  index := Fintype.equivFin ι
  delegate := Classical.arbitrary ι
  null := P.null
  blank := P.blank

/-- Only the pre-round transcript is supplied to the local draw. -/
def localEmission (t u : ℕ) (i : ι) : Kernel (Flat u × D i × H i) ((M × A) × H i) :=
  ((P.localStep t i).comap (fun z : Flat u × D i × H i => (L.decode t z.1,z.2))
    (((L.measurable_decode t u).comp measurable_fst).prodMk measurable_snd)).map
    (fun z => ((z.1,L.blank),z.2))

instance (t u : ℕ) (i : ι) : IsMarkovKernel (P.localEmission L t u i) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Public processing has a separate slot. The delegated site does not
use its data and the private state is copied unchanged. -/
def publicEmission (t u : ℕ) (i : ι) : Kernel (Flat u × D i × H i) ((M × A) × H i) :=
  kernelWithInput ((P.server t).comap
    (fun z : Flat u × D i × H i => (L.decode t z.1,(L.unpack z.1 t).1))
    (((L.measurable_decode t u).prodMk (L.measurable_unpack u t).fst).comp measurable_fst))
    (fun z a => ((L.null,a),z.2.2)) (by unfold Function.uncurry; fun_prop)

instance (t u : ℕ) (i : ι) : IsMarkovKernel (P.publicEmission L t u i) := by
  unfold publicEmission
  infer_instance

/-- Ordered protocol with one position per site and a public processing
position. Its horizon for `t` rounds is `L.offset t`. -/
def serial [MeasurableSpace ι] : HiddenProtocol G D H (M × A) where
  publicLaw := P.publicLaw
  null := (L.null,L.blank)
  initial := P.initial
  initial_markov := P.initial_markov
  sender := fun u _ => if h : u % L.width < L.size then L.index.symm ⟨_,h⟩ else L.delegate
  measurable_sender := fun _ => measurable_const
  transition := fun u i => if u % L.width < L.size then P.localEmission L (u / L.width) u i
    else P.publicEmission L (u / L.width) u i
  transition_markov := by intros; split <;> infer_instance

/-- State at the beginning of a block. -/
def pack {t : ℕ} (s : Stage t) : Serial (L.offset t) := (L.encode s.1, s.2)

theorem measurable_pack (t : ℕ) : Measurable (pack (G := G) (H := H) L (t := t)) :=
  ((L.measurable_encode t).comp measurable_fst).prodMk measurable_snd

/-- Partial state after the first `k` local messages. A later draw may be
changed arbitrarily without affecting this state. -/
def during {t : ℕ} (s : Stage t) (k : ℕ) (r : Pick) : Serial (L.offset t + k) :=
  (L.blockPrefix s.1 ((fun i => (r i).1),L.blank) k,
    fun i => if (L.index i).val < k then (r i).2 else s.2 i)

theorem measurable_during (t k : ℕ) :
    Measurable (fun z : Stage t × Pick => during L z.1 k z.2) := by
  refine ((L.measurable_blockPrefix t k).comp (show Measurable (fun z : Stage t × Pick =>
    (z.1.1,(fun i => (z.2 i).1),L.blank)) by fun_prop)).prodMk
    (Measurable.of_eval fun i => ?_)
  split_ifs <;> fun_prop

section
omit [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A] [∀ i, MeasurableSpace (H i)]

theorem during_zero {t : ℕ} (s : Stage t) (r : Pick) : during L s 0 r = pack L s := by
  simp [during, pack, L.blockPrefix_zero]

variable [DecidableEq ι]

theorem during_update {t : ℕ} (s : Stage t) (i : ι) (r : Pick) (y : M × H i) :
    during L s (L.index i).val (Function.update r i y) = during L s (L.index i).val r := by
  refine Prod.ext (L.blockPrefix_congr _ _ _ _ (L.index i).isLt.le ?_)
    (funext fun j => ?_)
  · intro j hj
    have hji : j ≠ i := fun e => (ne_of_lt hj) (congrArg (fun a => (L.index a).val) e)
    simp [Function.update_of_ne hji]
  · by_cases h : j = i
    · subst j; simp [during]
    · simp [during, Function.update_of_ne h]

theorem accept_local {t : ℕ} (s : Stage t) (i : ι) (r : Pick) :
    accept (during L s (L.index i).val r) i (((r i).1,L.blank),(r i).2) =
      during L s ((L.index i).val+1) r := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · dsimp only [accept, during]
    rw [L.blockPrefix_succ _ _ _ (Nat.lt_succ_of_lt (L.index i).isLt), L.stamp_index]
  · by_cases h : j = i
    · subst j; simp [accept, during]
    · have hne : (L.index j).val ≠ (L.index i).val :=
        fun e => h (L.index.injective (Fin.ext e))
      simp only [accept, during, Function.update_of_ne h,
        show (L.index j).val < (L.index i).val + 1 ↔ (L.index j).val < (L.index i).val by omega]

theorem accept_public {t : ℕ} (s : Stage t) (r : Pick) (a : A) (i : ι) :
    accept (during L s L.size r) i ((L.null,a),(during L s L.size r).2 i) =
      pack L (finish s r a) := by
  refine Prod.ext ?_ ?_
  · dsimp only [accept, during, pack, finish]
    rw [L.encode_extend]
    change _ = L.blockPrefix s.1 ((fun i => (r i).1),a) (L.size+1)
    rw [L.blockPrefix_succ _ _ _ (Nat.lt_succ_self _), L.stamp_last]
    exact congrArg (fun g => HiddenProtocol.extend g (L.null,a))
      (L.blockPrefix_congr _ _ _ _ le_rfl (fun _ _ => rfl))
  · simp [accept, during, Function.update_eq_self, pack, finish]


end

variable [MeasurableSpace ι]

theorem sender_local (t : ℕ) (i : ι) (g : Flat (L.offset t + (L.index i).val)) :
    (P.serial L).sender _ g = i := by
  simp [serial, L.mod_slot _ _ (Nat.lt_succ_of_lt (L.index i).isLt)]

theorem sender_public (t : ℕ) (g : Flat (L.offset t + L.size)) :
    (P.serial L).sender _ g = L.delegate := by
  simp [serial, L.mod_slot _ _ (Nat.lt_succ_self _)]

variable [DecidableEq ι]

/-- At a local slot the data, previous history and state seen by the
actor agree with the simultaneous model. -/
theorem local_law (x : Data) {t : ℕ} (s : Stage t) (i : ι) (r : Pick) :
    (P.serial L).nextLaw x _ (during L s (L.index i).val r) =
      (P.localStep t i (s.1,x i,s.2 i)).map
        (fun y => during L s ((L.index i).val+1) (Function.update r i y)) := by
  let k := (L.index i).val
  have hk : k < L.size := (L.index i).isLt
  have ht : (P.serial L).transition (L.offset t + k) i =
      P.localEmission L t (L.offset t + k) i := by
    change (if (L.offset t + k) % L.width < L.size then
      P.localEmission L ((L.offset t + k) / L.width) _ i else P.publicEmission L _ _ i) = _
    rw [L.mod_slot _ _ (Nat.lt_succ_of_lt hk), ite_eq_left hk, L.div_slot _ _ (Nat.lt_succ_of_lt hk)]
  let emit := fun y : M × H i => ((y.1,L.blank),y.2)
  have he : Measurable emit := by unfold emit; fun_prop
  have ha : Measurable (accept (during L s k r) i) :=
    (measurable_accept i).comp (measurable_const.prodMk measurable_id)
  unfold HiddenProtocol.nextLaw
  rw [P.sender_local L t i]
  dsimp only
  rw [ht, localEmission, Kernel.map_apply _ he, Kernel.comap_apply,
    Measure.map_map ha he]
  have hg : L.decode t (during L s k r).1 = s.1 := L.decode_blockPrefix _ _ _
  have hs : (during L s k r).2 i = s.2 i := by simp [during,k]
  rw [hg, hs]
  apply congrArg (Measure.map · _)
  funext y
  have h := accept_local L s i (Function.update r i y)
  rw [during_update, Function.update_self] at h
  exact h

/-- The extra slot has exactly the conditional server law and completes
the block without another local update. -/
theorem public_law (x : Data) {t : ℕ} (s : Stage t) (r : Pick) :
    (P.serial L).nextLaw x _ (during L s L.size r) =
      (P.response s r).map (fun a => pack L (finish s r a)) := by
  let i := L.delegate
  have ht : (P.serial L).transition (L.offset t + L.size) i =
      P.publicEmission L t (L.offset t + L.size) i := by
    change (if (L.offset t + L.size) % L.width < L.size then P.localEmission L _ _ i
      else P.publicEmission L ((L.offset t + L.size) / L.width) _ i) = _
    rw [L.mod_slot _ _ (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _), L.div_slot _ _ (Nat.lt_succ_self _)]
  let z := during L s L.size r
  let emit := fun a : A => ((L.null,a),z.2 i)
  have he : Measurable emit := by unfold emit; fun_prop
  have ha : Measurable (accept z i) :=
    (measurable_accept i).comp (measurable_const.prodMk measurable_id)
  unfold HiddenProtocol.nextLaw
  rw [P.sender_public L t]
  dsimp only
  rw [ht]
  change ((P.server t (L.decode t z.1,(L.unpack z.1 t).1)).map emit).map (accept z i) = _
  have hg : L.decode t z.1 = s.1 := L.decode_blockPrefix _ _ _
  have hu : (L.unpack z.1 t).1 = fun i => (r i).1 :=
    L.unpack_messages s.1 ((fun i => (r i).1),L.blank)
  rw [Measure.map_map ha he, hg, hu]
  exact congrArg (Measure.map · (P.response s r)) (funext fun a => accept_public L s r a i)


/-- The selected sender of this implementation is fixed by the slot. -/
theorem measurable_nextLaw (x : Data) (u : ℕ) :
    Measurable ((P.serial L).nextLaw x u) := by
  let i := if h : u % L.width < L.size then L.index.symm ⟨_,h⟩ else L.delegate
  let K := ((P.serial L).transition u i).comap
    (fun s : Serial u => (s.1,x i,s.2 i)) (by fun_prop)
  exact (kernelWithInput K (fun s => accept s i) (measurable_accept i)).measurable


end RoundProtocol
end FormalDP
end
