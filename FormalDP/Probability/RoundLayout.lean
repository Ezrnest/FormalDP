import FormalDP.Probability.RoundProtocol

/-!
# Reversible public encoding of simultaneous rounds

A block has one position for each site and a final position for the
public response. The extra position has a fixed sender and contains no
private information beyond what the server kernel produces.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
open HiddenProtocol

/-- A fixed order for serializing a batch, and fixed padding values. -/
structure RoundLayout (ι M A : Type*) where
  size : ℕ
  index : ι ≃ Fin size
  delegate : ι
  null : M
  blank : A

namespace RoundLayout
variable {ι G M A : Type*}
    (L : RoundLayout ι M A)
local notation "Msg" => Batch ι M A
local notation "Hist" => History G (Batch ι M A)
local notation "Flat" => History G (M × A)

def width : ℕ := L.size + 1
def offset (t : ℕ) : ℕ := L.width * t

theorem width_pos : 0 < L.width := Nat.succ_pos _

theorem offset_succ (t : ℕ) : L.offset (t+1) = L.offset t + L.width := rfl

theorem div_slot (t k : ℕ) (hk : k < L.width) : (L.offset t + k) / L.width = t := by
  rw [offset, Nat.add_comm, Nat.add_mul_div_left _ _ L.width_pos, Nat.div_eq_of_lt hk, zero_add]

theorem mod_slot (t k : ℕ) (hk : k < L.width) : (L.offset t + k) % L.width = k := by
  rw [offset, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem div_lt {t p : ℕ} : p / L.width < t ↔ p < L.offset t := by
  rw [Nat.div_lt_iff_lt_mul L.width_pos, offset, Nat.mul_comm]

theorem slot_before {t j k : ℕ} (hj : j < t) (hk : k < L.width) :
    L.offset j + k < L.offset t :=
  L.div_lt.mp (by rw [L.div_slot j k hk]; exact hj)

/-- Encode one local emission or the public response. -/
def stamp (w : Msg) (k : ℕ) : M × A :=
  if h : k < L.size then (w.1 (L.index.symm ⟨k,h⟩), L.blank) else (L.null,w.2)

theorem stamp_index (w : Msg) (i : ι) : L.stamp w (L.index i).val = (w.1 i,L.blank) := by
  simp [stamp]

theorem stamp_last (w : Msg) : L.stamp w L.size = (L.null,w.2) := by simp [stamp]

theorem measurable_stamp [MeasurableSpace M] [MeasurableSpace A]
    (k : ℕ) : Measurable (fun w : Msg => L.stamp w k) := by
  unfold stamp
  split_ifs <;> fun_prop

/-- Encode the completed blocks and the first `k` slots of the current
batch. Only positions past the completed blocks refer to the current batch. -/
def blockPrefix {t : ℕ} (g : Hist t) (w : Msg) (k : ℕ) : Flat (L.offset t + k) :=
  (g.1,fun j => L.stamp
    (if h : j.val / L.width < t then g.2 ⟨_,h⟩ else w) (j.val % L.width))

theorem measurable_blockPrefix [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    (t k : ℕ) :
    Measurable (fun z : Hist t × Msg => L.blockPrefix z.1 z.2 k) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun j => ?_)
  apply (L.measurable_stamp (j.val % L.width)).comp
  split_ifs <;> fun_prop

def encode {t : ℕ} (g : Hist t) : Flat (L.offset t) :=
  L.blockPrefix g ((fun _ => L.null),L.blank) 0

theorem measurable_encode [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    (t : ℕ) : Measurable (L.encode (G := G) (t := t)) :=
  (L.measurable_blockPrefix t 0).comp (measurable_id.prodMk measurable_const)

theorem blockPrefix_zero {t : ℕ} (g : Hist t) (w : Msg) : L.blockPrefix g w 0 = L.encode g := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [blockPrefix, encode, dite_eq_left (L.div_lt.mpr j.isLt)]

theorem blockPrefix_succ {t : ℕ} (g : Hist t) (w : Msg) (k : ℕ) (hk : k < L.width) :
    L.blockPrefix g w (k+1) = HiddenProtocol.extend (L.blockPrefix g w k) (L.stamp w k) := by
  refine Prod.ext rfl (funext ?_)
  refine Fin.lastCases ?_ (fun j => ?_)
  · simp [blockPrefix, HiddenProtocol.extend, L.div_slot t k hk, L.mod_slot t k hk]
  · simp [blockPrefix, HiddenProtocol.extend]

/-- The incomplete block depends only on the local messages that have
already been sent. The server response is still unobserved. -/
theorem blockPrefix_congr {t : ℕ} (g : Hist t) (w v : Msg) (k : ℕ) (hk : k ≤ L.size)
    (h : ∀ i, (L.index i).val < k → w.1 i = v.1 i) :
    L.blockPrefix g w k = L.blockPrefix g v k := by
  induction k with
  | zero => rw [L.blockPrefix_zero, L.blockPrefix_zero]
  | succ k ih =>
    have hlt : k < L.size := hk
    have hh : k < L.width := Nat.lt_succ_of_lt hlt
    rw [L.blockPrefix_succ _ _ _ hh, L.blockPrefix_succ _ _ _ hh,
      ih hlt.le (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    have hi := h (L.index.symm ⟨k,hlt⟩) (by simp)
    simp only [stamp, dite_eq_left hlt, hi]


/-- At the end of a block, appending the whole round or all individual
positions gives exactly the same public history. -/
theorem encode_extend {t : ℕ} (g : Hist t) (w : Msg) :
    L.encode (HiddenProtocol.extend g w) = L.blockPrefix g w L.width := by
  refine Prod.ext rfl (funext fun j => ?_)
  have hj : j.val / L.width < t + 1 := L.div_lt.mpr j.isLt
  simp only [encode, blockPrefix, HiddenProtocol.extend, dite_eq_left hj]
  by_cases h : j.val / L.width < t
  · rw [dite_eq_left h, show (⟨j.val / L.width,hj⟩ : Fin (t+1)) =
      (⟨_,h⟩ : Fin t).castSucc from rfl, Fin.snoc_castSucc]
  · rw [dite_eq_right h, show (⟨j.val / L.width,hj⟩ : Fin (t+1)) =
      Fin.last t from Fin.ext (by simp; omega), Fin.snoc_last]

/-- Obtain a slot with fixed padding outside the available history. -/
def atSlot {u : ℕ} (g : Flat u) (p : ℕ) : M × A :=
  if h : p < u then g.2 ⟨p,h⟩ else (L.null,L.blank)

theorem measurable_atSlot [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    (u p : ℕ) :
    Measurable (fun g : Flat u => L.atSlot g p) := by
  unfold atSlot
  split_ifs <;> fun_prop

def unpack {u : ℕ} (g : Flat u) (t : ℕ) : Msg :=
  (fun i => (L.atSlot g (L.offset t + (L.index i).val)).1,
    (L.atSlot g (L.offset t + L.size)).2)

theorem measurable_unpack [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    (u t : ℕ) : Measurable (fun g : Flat u => L.unpack g t) :=
  (Measurable.of_eval (fun _ => (L.measurable_atSlot u _).fst)).prodMk
    (L.measurable_atSlot u _).snd

def decode (t : ℕ) {u : ℕ} (g : Flat u) : Hist t :=
  (g.1,fun j => L.unpack g j.val)

theorem measurable_decode [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    (t u : ℕ) : Measurable (L.decode (G := G) t (u := u)) :=
  measurable_fst.prodMk (Measurable.of_eval fun j => L.measurable_unpack _ j.val)

theorem atSlot_blockPrefix {t : ℕ} (g : Hist t) (w : Msg) (k : ℕ) (j : Fin t)
    (l : ℕ) (hl : l < L.width) :
    L.atSlot (L.blockPrefix g w k) (L.offset j.val + l) = L.stamp (g.2 j) l := by
  have hh : L.offset j.val + l < L.offset t + k :=
    lt_of_lt_of_le (L.slot_before j.isLt hl) (Nat.le_add_right _ _)
  simp [atSlot, hh, blockPrefix, L.div_slot j.val l hl, L.mod_slot j.val l hl]

theorem decode_blockPrefix {t : ℕ} (g : Hist t) (w : Msg) (k : ℕ) :
    L.decode t (L.blockPrefix g w k) = g := by
  refine Prod.ext rfl (funext fun j => Prod.ext (funext fun i => ?_) ?_)
  · dsimp only [decode, unpack]
    rw [L.atSlot_blockPrefix g w k j _ (Nat.lt_succ_of_lt (L.index i).isLt), L.stamp_index]
  · dsimp only [decode, unpack]
    rw [L.atSlot_blockPrefix g w k j _ (Nat.lt_succ_self _), L.stamp_last]

theorem decode_encode {t : ℕ} (g : Hist t) : L.decode t (L.encode g) = g :=
  L.decode_blockPrefix g _ 0

theorem unpack_messages {t : ℕ} (g : Hist t) (w : Msg) :
    (L.unpack (L.blockPrefix g w L.size) t).1 = w.1 := by
  funext i
  have h := (L.index i).isLt
  have h' := Nat.lt_succ_of_lt h
  simp [unpack, atSlot, h, blockPrefix, L.div_slot t _ h', L.mod_slot t _ h', stamp]

end RoundLayout
end FormalDP
end
