import FormalDP.Probability.StoppedPosterior
import FormalDP.Probability.StoppedRounds

/-!
# A public stopping time that may be infinite

The observation consists of the finite record at the first public
signal or the whole public path if no signal ever arrives. The two
cases have different tags. No finite time is assigned to an infinite
record, even on an input where both cases have positive probability.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

namespace PublicStopping
variable {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    (S : PublicStopping G Y)

theorem maskPath_of_never (y : Y) {g : PublicPath G Y} (hg : ¬S.terminates g) :
    S.maskPath y g = g :=
  Prod.ext rfl (funext fun t => ite_eq_right (fun ht => hg ⟨t,ht⟩))

end PublicStopping

namespace MeasurableEncoding
variable {U V X Y : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace X] [MeasurableSpace Y]

def sum (e : MeasurableEncoding U V) (c : MeasurableEncoding X Y) :
    MeasurableEncoding (U ⊕ X) (V ⊕ Y) where
  encode := Sum.map e.encode c.encode
  decode := Sum.map e.decode c.decode
  measurable_encode := e.measurable_encode.sumMap c.measurable_encode
  measurable_decode := e.measurable_decode.sumMap c.measurable_decode
  leftInverse := by
    rintro (z | z) <;> simp

end MeasurableEncoding

namespace IndexedStopping
open IndexedHistory
open scoped Classical

abbrev Terminal (G : Type*) (Y : ℕ → Type*) := Record G Y ⊕ IndexedPath G Y

variable {G : Type*} {Y : ℕ → Type*} [MeasurableSpace G] [∀ t, MeasurableSpace (Y t)]
    (S : IndexedStopping G Y)
local notation "Path" => IndexedPath G Y
local notation "Full" => Terminal G Y

def terminal (g : Path) : Full :=
  if S.terminates g then .inl (S.record g) else .inr g

theorem terminal_of_stop {g : Path} (hg : S.terminates g) :
    S.terminal g = .inl (S.record g) := ite_eq_left hg

theorem terminal_of_never {g : Path} (hg : ¬ S.terminates g) :
    S.terminal g = .inr g := ite_eq_right hg

theorem measurable_terminal : Measurable S.terminal :=
  Measurable.ite S.measurable_terminates (measurable_inl.comp S.measurable_record) measurable_inr

def terminalKernel {U : Type*} [MeasurableSpace U] (K : Kernel U Path) := K.map S.terminal

instance {U : Type*} [MeasurableSpace U] (K : Kernel U Path) [IsMarkovKernel K] :
    IsMarkovKernel (S.terminalKernel K) :=
  Kernel.IsMarkovKernel.map _ S.measurable_terminal

theorem terminalKernel_apply {U : Type*} [MeasurableSpace U] (K : Kernel U Path) (x : U) :
    S.terminalKernel K x = (K x).map S.terminal := Kernel.map_apply _ S.measurable_terminal x

theorem terminalKernel_of_stop {U : Type*} [MeasurableSpace U] (K : Kernel U Path) (x : U)
    (ht : ∀ᵐ g ∂K x, S.terminates g) :
    S.terminalKernel K x = (S.release K x).map Sum.inl := by
  rw [terminalKernel_apply,release_apply,Measure.map_map measurable_inl S.measurable_record]
  exact Measure.map_congr (ht.mono fun _ h => S.terminal_of_stop h)

theorem terminalKernel_of_never {U : Type*} [MeasurableSpace U] (K : Kernel U Path) (x : U)
    (ht : ∀ᵐ g ∂K x, ¬S.terminates g) :
    S.terminalKernel K x = (K x).map Sum.inr := by
  rw [terminalKernel_apply]
  exact Measure.map_congr (ht.mono fun _ h => S.terminal_of_never h)

variable {G' Z : Type*} [MeasurableSpace G'] [MeasurableSpace Z]
    (e : MeasurableEncoding G G') (c : ∀ t, MeasurableEncoding (Y t) Z)

/-- Fill only the slots strictly after a finite stop. -/
def padTerminal (z : Z) : Full → PublicPath G' Z :=
  Sum.elim (PublicStopping.pad z ∘ (records e c).encode) (path e c).encode

theorem measurable_padTerminal (z : Z) : Measurable (padTerminal e c z) :=
  ((PublicStopping.measurable_pad z).comp (records e c).measurable_encode).sumElim
    (path e c).measurable_encode

def readTerminal (g : PublicPath G' Z) : Full :=
  if (S.encoded e c).terminates g then .inl ((records e c).decode ((S.encoded e c).record g))
  else .inr ((path e c).decode g)

theorem measurable_readTerminal : Measurable (S.readTerminal e c) :=
  Measurable.ite (S.encoded e c).measurable_terminates
    (measurable_inl.comp ((records e c).measurable_decode.comp (S.encoded e c).measurable_record))
    (measurable_inr.comp (path e c).measurable_decode)

theorem padTerminal_terminal (z : Z) (g : Path) :
    padTerminal e c z (S.terminal g) = (S.encoded e c).maskPath z ((path e c).encode g) := by
  by_cases hg : S.terminates g
  · rw [S.terminal_of_stop hg, padTerminal, Sum.elim_inl, Function.comp_apply,
      ← S.record_encode, (S.encoded e c).pad_record z ((S.terminates_iff e c g).mpr hg)]
  · rw [S.terminal_of_never hg, (S.encoded e c).maskPath_of_never z
      (mt (S.terminates_iff e c g).mp hg)]
    rfl

theorem readTerminal_pad (z : Z) (g : Path) :
    S.readTerminal e c (padTerminal e c z (S.terminal g)) = S.terminal g := by
  rw [padTerminal_terminal,readTerminal]
  have he := ((S.encoded e c).terminates_maskPath z ((path e c).encode g)).trans
    (S.terminates_iff e c g)
  by_cases hg : S.terminates g
  · rw [ite_eq_left (he.mpr hg),PublicStopping.record_maskPath,S.record_encode,
      MeasurableEncoding.decode_encode,S.terminal_of_stop hg]
  · rw [ite_eq_right (mt he.mp hg), (S.encoded e c).maskPath_of_never z
      (mt (S.terminates_iff e c g).mp hg),MeasurableEncoding.decode_encode,S.terminal_of_never hg]

end IndexedStopping
end FormalDP
end
