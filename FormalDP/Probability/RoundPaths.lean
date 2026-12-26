import FormalDP.Probability.PublicPath
import FormalDP.Probability.RoundLayout

/-!
# Reversibly encode countably many simultaneous rounds

Only the fixed layout, including its predetermined sender at each
position, is added to the original public records. Encoding commutes
with taking any whole number of rounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

namespace RoundLayout
variable {ι G M A : Type*} (L : RoundLayout ι M A)
local notation "Msg" => Batch ι M A
local notation "Hist" => History G (Batch ι M A)
local notation "Flat" => History G (M × A)
local notation "Full" => PublicPath G (ι × M × A)
local notation "Path" => PublicPath G (Batch ι M A)

def client (u : ℕ) : ι :=
  if h : u % L.width < L.size then L.index.symm ⟨_,h⟩ else L.delegate

def label {u : ℕ} (g : Flat u) : History G (ι × M × A) u :=
  (g.1,fun j => (L.client j.val,g.2 j))

def encodePath (g : Path) : Full :=
  (g.1,fun u => (L.client u,L.stamp (g.2 (u / L.width)) (u % L.width)))

def decodePath (g : Full) : Path :=
  (g.1,fun t => (fun i => (g.2 (L.offset t + (L.index i).val)).2.1,
    (g.2 (L.offset t + L.size)).2.2))

theorem take_encodePath (g : Path) (t : ℕ) :
    PublicPath.take (L.offset t) (L.encodePath g) = L.label (L.encode (PublicPath.take t g)) := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [PublicPath.take, encodePath, label, encode, blockPrefix, dite_eq_left (L.div_lt.mpr j.isLt)]

theorem take_decodePath (g : Full) (t : ℕ) :
    PublicPath.take t (L.decodePath g) = L.decode t (truncate (L.offset t) g) := by
  refine Prod.ext rfl (funext fun j => Prod.ext (funext fun i => ?_) ?_)
  · simp only [PublicPath.take, decodePath, decode, unpack, atSlot, truncate,
      dite_eq_left (L.slot_before j.isLt (Nat.lt_succ_of_lt (L.index i).isLt))]
  · simp only [PublicPath.take, decodePath, decode, unpack, atSlot, truncate,
      dite_eq_left (L.slot_before j.isLt (Nat.lt_succ_self _))]

theorem decodePath_encodePath (g : Path) : L.decodePath (L.encodePath g) = g := by
  refine Prod.ext rfl (funext fun t => Prod.ext (funext fun i => ?_) ?_)
  · have hi : (L.index i).val < L.width := Nat.lt_succ_of_lt (L.index i).isLt
    simp only [decodePath, encodePath, L.div_slot t _ hi, L.mod_slot t _ hi, stamp_index]
  · have hh : L.size < L.width := Nat.lt_succ_self _
    simp only [decodePath, encodePath, L.div_slot t _ hh, L.mod_slot t _ hh, stamp_last]

variable [MeasurableSpace ι] [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]

theorem measurable_label (u : ℕ) : Measurable (L.label (G := G) (u := u)) :=
  measurable_fst.prodMk (Measurable.of_eval fun j =>
    measurable_const.prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_encodePath : Measurable (L.encodePath (G := G)) :=
  measurable_fst.prodMk (Measurable.of_eval fun _ =>
    measurable_const.prodMk ((L.measurable_stamp _).comp
      ((measurable_pi_apply _).comp measurable_snd)))

theorem measurable_decodePath : Measurable (L.decodePath (G := G)) := by
  unfold decodePath
  fun_prop

end RoundLayout
end FormalDP
end
