import FormalDP.Probability.IndexedHistory
import FormalDP.Probability.PublicStopping

/-!
# First public signals with changing alphabets

The stopping rule is given directly on the original histories. Encoding
a path records exactly the same stop time and all public slots up to it.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

structure IndexedStopping (G : Type*) (Y : ℕ → Type*) [MeasurableSpace G]
    [∀ t, MeasurableSpace (Y t)] where
  signal : (t : ℕ) → Set (IndexedHistory G Y t)
  measurable : ∀ t, MeasurableSet (signal t)

namespace IndexedStopping
open IndexedHistory
variable {G : Type*} {Y : ℕ → Type*} [MeasurableSpace G] [∀ t, MeasurableSpace (Y t)]
    (S : IndexedStopping G Y)
local notation "Path" => IndexedPath G Y

def terminates (g : Path) := ∃ t, take t g ∈ S.signal t

def time (g : Path) := sInf {t | take t g ∈ S.signal t}

theorem measurable_terminates : MeasurableSet {g | S.terminates g} := by
  simp only [terminates,Set.setOf_exists]
  exact MeasurableSet.iUnion fun t => measurable_take t (S.measurable t)

theorem first_signal {g : Path} (hg : S.terminates g) :
    take (S.time g) g ∈ S.signal (S.time g) ∧ ∀ t < S.time g, take t g ∉ S.signal t :=
  ⟨Nat.sInf_mem (show {t | take t g ∈ S.signal t}.Nonempty from hg),
    fun _ ht h => ht.not_ge (Nat.sInf_le h)⟩

theorem time_le {g : Path} (hg : S.terminates g) (t : ℕ) :
    S.time g ≤ t ↔ ∃ s ≤ t, take s g ∈ S.signal s :=
  ⟨fun h => ⟨_,h,(S.first_signal hg).1⟩,fun ⟨_,hs,h⟩ => (Nat.sInf_le h).trans hs⟩

theorem time_of_nontermination {g : Path} (hg : ¬S.terminates g) : S.time g = 0 := by
  have he : {t | take t g ∈ S.signal t} = ∅ :=
    Set.eq_empty_of_forall_notMem fun t h => hg ⟨t,h⟩
  rw [time, he, Nat.sInf_empty]

theorem measurable_time : Measurable S.time := by
  apply measurable_of_Iic
  intro t
  have he : S.time ⁻¹' Set.Iic t =
      {g | S.terminates g}ᶜ ∪ ⋃ s ≤ t, (take s ⁻¹' S.signal s) := by
    ext g
    simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_union,Set.mem_compl_iff,Set.mem_setOf,Set.mem_iUnion]
    by_cases h : S.terminates g
    · simp [h, S.time_le h]
    · simp [h, S.time_of_nontermination h]
  rw [he]
  exact S.measurable_terminates.compl.union (MeasurableSet.iUnion fun s =>
    MeasurableSet.iUnion fun _ => measurable_take s (S.measurable s))

abbrev Record (G : Type*) (Y : ℕ → Type*) := Σ t, IndexedHistory G Y t

def record (g : Path) : Record G Y := ⟨S.time g, take (S.time g) g⟩

theorem measurable_mk (t : ℕ) :
    Measurable (Sigma.mk t : IndexedHistory G Y t → Record G Y) :=
  Measurable.of_le_map (iInf_le _ t)

theorem measurable_record : Measurable S.record := by
  have he : Measurable (fun z : Path × ℕ => (⟨z.2,take z.2 z.1⟩ : Record G Y)) :=
    measurable_from_prod_countable_left fun t => (measurable_mk t).comp (measurable_take t)
  exact he.comp (measurable_id.prodMk S.measurable_time)

variable {G' Z : Type*} [MeasurableSpace G'] [MeasurableSpace Z]
    (e : MeasurableEncoding G G') (c : ∀ t, MeasurableEncoding (Y t) Z)

def encoded : PublicStopping G' Z where
  signal t := (encoding e c t).decode ⁻¹' S.signal t
  measurable t := (encoding e c t).measurable_decode (S.measurable t)

theorem signal_iff (g : Path) (t : ℕ) :
    PublicPath.take t ((path e c).encode g) ∈ (S.encoded e c).signal t ↔ take t g ∈ S.signal t := by
  rw [← encode_take]
  exact Set.mem_preimage.trans (by rw [MeasurableEncoding.decode_encode])

theorem terminates_iff (g : Path) :
    (S.encoded e c).terminates ((path e c).encode g) ↔ S.terminates g := by
  constructor
  · rintro ⟨_,s,_,hs⟩
    exact ⟨s,(S.signal_iff e c g s).mp hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,s,le_rfl,(S.signal_iff e c g s).mpr hs⟩

theorem time_encode (g : Path) : (S.encoded e c).time ((path e c).encode g) = S.time g := by
  by_cases hg : S.terminates g
  · have hh := (S.terminates_iff e c g).mpr hg
    apply le_antisymm
    · exact ((S.encoded e c).time_le hh _).mpr ⟨_,le_rfl,
        (S.signal_iff e c g _).mpr (S.first_signal hg).1⟩
    · exact (S.time_le hg _).mpr ⟨_,le_rfl,
        (S.signal_iff e c g _).mp ((S.encoded e c).first_signal hh).1⟩
  rw [S.time_of_nontermination hg, (S.encoded e c).time_eq_zero_of_not_terminates
    (mt (S.terminates_iff e c g).mp hg)]

def records : MeasurableEncoding (Record G Y) (PublicStopping.Record G' Z) where
  encode r := ⟨r.1,(encoding e c r.1).encode r.2⟩
  decode r := ⟨r.1,(encoding e c r.1).decode r.2⟩
  measurable_encode := fun _ h => MeasurableSpace.measurableSet_iInf.mpr fun t =>
    ((PublicStopping.measurable_mk t).comp (encoding e c t).measurable_encode) h
  measurable_decode := fun _ h => MeasurableSpace.measurableSet_iInf.mpr fun t => ((measurable_mk t).comp (encoding e c t).measurable_decode) h
  leftInverse := by
    rintro ⟨t,r⟩
    simp

theorem record_encode (g : Path) :
    (S.encoded e c).record ((path e c).encode g) = (records e c).encode (S.record g) := by
  rw [PublicStopping.record,S.time_encode]
  rfl

end IndexedStopping
end FormalDP
end
