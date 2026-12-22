import FormalDP.Probability.PublicPath

/-!
# Public stopping decisions

A signal can depend on the complete record available at its time. All
messages up to and including the first signal are retained. The initial
record can itself request a stop, before the first round has begun.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

/-- No consistency condition on later signals is needed. -/
structure PublicStopping (G Y : Type*) [MeasurableSpace G] [MeasurableSpace Y] where
  signal : (t : ℕ) → Set (History G Y t)
  measurable : ∀ t, MeasurableSet (signal t)

namespace PublicStopping
variable {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    (S : PublicStopping G Y) {s t : ℕ}
local notation "Hist" => History G Y
local notation "Path" => PublicPath G Y
open PublicPath
open scoped Classical

/-- A stop has been requested by time t, possibly strictly earlier. -/
def byTime (t : ℕ) : Set (Hist t) := {g | ∃ s, ∃ h : s ≤ t, cut h g ∈ S.signal s}

theorem measurable_byTime (t : ℕ) : MeasurableSet (S.byTime t) := by
  rw [byTime, Set.setOf_exists]
  exact MeasurableSet.iUnion fun s => by
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun h => measurable_cut h (S.measurable s)

theorem byTime_mono (h : s ≤ t) {g : Hist t} (hg : cut h g ∈ S.byTime s) :
    g ∈ S.byTime t := by
  obtain ⟨k,hk,hg⟩ := hg
  exact ⟨k,hk.trans h,hg⟩

theorem byTime_extend {g : Hist t} (hg : g ∈ S.byTime t) (y : Y) :
    HiddenProtocol.extend g y ∈ S.byTime (t+1) := by
  apply S.byTime_mono (Nat.le_succ t)
  rwa [cut_extend le_rfl, cut_self]

theorem byTime_iff (g : Hist (t+1)) :
    g ∈ S.byTime (t+1) ↔ previous g ∈ S.byTime t ∨ g ∈ S.signal (t+1) := by
  constructor
  · rintro ⟨s,h,hs⟩
    rcases h.eq_or_lt with he | hl
    · subst s; exact Or.inr hs
    · exact Or.inl ⟨s,Nat.le_of_lt_succ hl,hs⟩
  · rintro (h|h)
    · exact S.byTime_mono (Nat.le_succ t) h
    · exact ⟨_,le_rfl,h⟩

def mask (y : Y) (t : ℕ) (g : Hist t) : Hist t := by
  classical
  exact (g.1,fun j => if cut j.isLt.le g ∈ S.byTime j.val then y else g.2 j)

theorem measurable_mask (y : Y) (t : ℕ) : Measurable (S.mask y t) := by
  exact measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    Measurable.ite ((measurable_cut j.isLt.le) (S.measurable_byTime j.val)) measurable_const
      ((measurable_pi_apply j).comp measurable_snd))

theorem mask_active (y : Y) {g : Hist t} (h : g ∉ S.byTime t) : S.mask y t g = g := by
  classical
  refine Prod.ext rfl (funext fun j => ?_)
  exact if_neg (fun hj => h (S.byTime_mono j.isLt.le hj))

theorem mask_extend (y : Y) (g : Hist t) (w : Y) :
    S.mask y (t+1) (HiddenProtocol.extend g w) =
      HiddenProtocol.extend (S.mask y t g) (if g ∈ S.byTime t then y else w) := by
  classical
  refine Prod.ext rfl (funext ?_)
  refine Fin.lastCases ?_ (fun j => ?_)
  · simp only [mask, HiddenProtocol.extend, Fin.snoc_last, Fin.val_last]
    have he : cut (Nat.le_succ t) (HiddenProtocol.extend g w) = g := cut_extend le_rfl g w
    unfold HiddenProtocol.extend at he
    rw [he]
    rfl
  · have he := cut_extend j.isLt.le g w
    unfold HiddenProtocol.extend at he
    simp only [mask, HiddenProtocol.extend, Fin.snoc_castSucc, Fin.val_castSucc]
    rw [he]
    rfl

theorem mask_byTime (y : Y) (t : ℕ) (g : Hist t) :
    S.mask y t g ∈ S.byTime t ↔ g ∈ S.byTime t := by
  classical
  by_cases hg : g ∈ S.byTime t
  · refine iff_of_true ?_ hg
    induction t with
    | zero =>
      have he : S.mask y 0 g = g := Prod.ext rfl (funext fun i => Fin.elim0 i)
      rwa [he]
    | succ t ih =>
      have he : g = HiddenProtocol.extend (previous g) (g.2 (Fin.last t)) := by
        refine Prod.ext rfl (funext ?_)
        refine Fin.lastCases ?_ (fun j => ?_) <;> simp [HiddenProtocol.extend, previous]
      rw [he, mask_extend]
      by_cases h : previous g ∈ S.byTime t
      · exact S.byTime_extend (ih _ h) _
      · rw [S.mask_active y h, if_neg h, ← he]
        exact hg
  · rw [S.mask_active y hg]

def maskPath (y : Y) (g : Path) : Path :=
  (g.1,fun t => if take t g ∈ S.byTime t then y else g.2 t)

theorem measurable_maskPath (y : Y) : Measurable (S.maskPath y) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun t =>
    Measurable.ite (measurable_take _ (S.measurable_byTime t)) measurable_const
      ((measurable_pi_apply _).comp measurable_snd))

theorem take_maskPath (y : Y) (t : ℕ) (g : Path) :
    take t (S.maskPath y g) = S.mask y t (take t g) := rfl

def terminates (g : Path) : Prop := ∃ t, take t g ∈ S.byTime t

theorem measurable_terminates : MeasurableSet {g | S.terminates g} := by
  unfold terminates
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun t => measurable_take _ (S.measurable_byTime t)

/-- The first public stop. Its fallback on a nonterminating path will
only be used on a null set when interpreting a stopped protocol. -/
def time (g : Path) : ℕ := sInf {t | take t g ∈ S.byTime t}

theorem time_le {g : Path} (hg : S.terminates g) (t : ℕ) :
    S.time g ≤ t ↔ take t g ∈ S.byTime t := by
  have he : take (S.time g) g ∈ S.byTime (S.time g) := Nat.sInf_mem
    (show {t | take t g ∈ S.byTime t}.Nonempty from hg)
  exact ⟨fun h => S.byTime_mono h he, fun h => Nat.sInf_le h⟩

theorem time_eq_zero_of_not_terminates {g : Path} (hg : ¬S.terminates g) :
    S.time g = 0 := by
  have he : {t | take t g ∈ S.byTime t} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun t h => hg ⟨t,h⟩)
  rw [time, he, Nat.sInf_empty]

theorem measurable_time : Measurable S.time := by
  apply measurable_of_Iic
  intro t
  have he : S.time ⁻¹' Set.Iic t =
      {g | S.terminates g}ᶜ ∪ (take t ⁻¹' S.byTime t) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff, Set.mem_setOf]
    by_cases h : S.terminates g
    · simp [h, S.time_le h]
    · simp [h, S.time_eq_zero_of_not_terminates h]
  rw [he]
  exact S.measurable_terminates.compl.union (measurable_take t (S.measurable_byTime _))

theorem time_maskPath (y : Y) (g : Path) : S.time (S.maskPath y g) = S.time g := by
  simp only [time, take_maskPath, S.mask_byTime]

abbrev Record (G Y : Type*) := Σ t, History G Y t

def record (g : Path) : Record G Y := ⟨S.time g, take (S.time g) g⟩

theorem measurable_mk (t : ℕ) :
    Measurable (Sigma.mk t : Hist t → Record G Y) :=
  Measurable.of_le_map (iInf_le _ t)

theorem measurable_record : Measurable S.record := by
  have he : Measurable (fun z : Path × ℕ => (⟨z.2,take z.2 z.1⟩ : Record G Y)) :=
    measurable_from_prod_countable_left fun t => (measurable_mk t).comp (measurable_take t)
  exact he.comp (measurable_id.prodMk S.measurable_time)

def pad (y : Y) (r : Record G Y) : Path :=
  (r.2.1,fun t => if h : t < r.1 then r.2.2 ⟨t,h⟩ else y)

theorem measurable_pad (y : Y) : Measurable (pad (G := G) y) := by
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.mpr fun t => ?_
  have h : Measurable (fun g : Hist t => pad y ⟨t,g⟩) := by
    refine measurable_fst.prodMk (measurable_pi_lambda _ fun j => ?_)
    change Measurable (fun c : Hist t => if h : j < t then c.2 ⟨j,h⟩ else y)
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact measurable_const
  exact h hs

theorem record_maskPath (y : Y) (g : Path) : S.record (S.maskPath y g) = S.record g := by
  rw [record, record, time_maskPath]
  apply congrArg (Sigma.mk (S.time g))
  refine Prod.ext rfl (funext fun j => ?_)
  have he : take j.val g ∉ S.byTime j.val :=
    fun h => (Nat.not_le_of_lt j.isLt) (Nat.sInf_le h)
  exact if_neg he

theorem pad_record (y : Y) {g : Path} (hg : S.terminates g) :
    pad y (S.record g) = S.maskPath y g := by
  refine Prod.ext rfl (funext fun t => ?_)
  simp only [pad, record, maskPath]
  by_cases h : t < S.time g
  · rw [dif_pos h, if_neg (mt (S.time_le hg t).mpr h.not_ge)]
    rfl
  · rw [dif_neg h, if_pos ((S.time_le hg t).mp (le_of_not_gt h))]

/-- The selected history contains the first signal, including its
public control information. No later message is part of the record. -/
theorem first_signal {g : Path} (hg : S.terminates g) :
    take (S.time g) g ∈ S.signal (S.time g) ∧
      ∀ t < S.time g, take t g ∉ S.signal t := by
  obtain ⟨s,h,hs⟩ := (S.time_le hg (S.time g)).mp le_rfl
  have he : S.time g ≤ s := (S.time_le hg s).mpr ⟨s, le_rfl, hs⟩
  have hsg : take s g ∈ S.signal s := hs
  rw [h.antisymm he] at hsg
  exact ⟨hsg, fun t ht h₀ => ht.not_ge ((S.time_le hg t).mpr ⟨t,le_rfl,h₀⟩)⟩

theorem terminates_maskPath (y : Y) (g : Path) :
    S.terminates (S.maskPath y g) ↔ S.terminates g := by
  simp only [terminates, take_maskPath, S.mask_byTime]

end PublicStopping
end FormalDP
end
