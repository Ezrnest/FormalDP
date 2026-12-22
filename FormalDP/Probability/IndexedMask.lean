import FormalDP.Probability.TerminalHistory
import FormalDP.Probability.IndexedPrefixes

/-!
# Masking after the first signal with round-specific alphabets

A stopped path carries exactly the information of its terminal
record. The filler at round t belongs to that round's own alphabet.
A path without a stop is unchanged.
-/

noncomputable section
namespace FormalDP
open IndexedHistory
namespace IndexedHistory

theorem cut_extend {G : Type*} {Y : ℕ → Type*} {s t : ℕ} (h : s ≤ t)
    (g : IndexedHistory G Y t) (w : Y t) :
    cut (h.trans t.le_succ) (extend g w) = cut h g := by
  change cut h (previous (extend g w)) = _
  rw [previous_extend]

end IndexedHistory

namespace IndexedStopping
open scoped Classical
variable {G : Type*} {Y : ℕ → Type*} [MeasurableSpace G] [∀ t, MeasurableSpace (Y t)]
    (S : IndexedStopping G Y) {s t : ℕ}
local notation "Hist" => IndexedHistory G Y
local notation "Path" => IndexedPath G Y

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

theorem byTime_extend {g : Hist t} (hg : g ∈ S.byTime t) (w : Y t) :
    extend g w ∈ S.byTime (t+1) := by
  apply S.byTime_mono (Nat.le_succ t)
  change previous (extend g w) ∈ S.byTime t
  rwa [previous_extend]

theorem byTime_take (g : Path) (t : ℕ) :
    take t g ∈ S.byTime t ↔ S.terminates g ∧ S.time g ≤ t := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨⟨k,h⟩,(S.time_le ⟨k,h⟩ t).mpr ⟨k,hk,h⟩⟩
  · rintro ⟨hg,ht⟩
    obtain ⟨k,hk,h⟩ := (S.time_le hg t).mp ht
    exact ⟨k,hk,h⟩

def mask (y : ∀ t, Y t) (t : ℕ) (g : Hist t) : Hist t := by
  classical
  exact (g.1,fun j => if cut j.isLt.le g ∈ S.byTime j.val then y j.val else g.2 j)

theorem measurable_mask (y : ∀ t, Y t) (t : ℕ) : Measurable (S.mask y t) := by
  exact measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    Measurable.ite ((measurable_cut j.isLt.le) (S.measurable_byTime j.val)) measurable_const
      ((measurable_pi_apply j).comp measurable_snd))

theorem mask_active (y : ∀ t, Y t) {g : Hist t} (h : g ∉ S.byTime t) : S.mask y t g = g := by
  classical
  refine Prod.ext rfl (funext fun j => ?_)
  exact if_neg (fun hj => h (S.byTime_mono j.isLt.le hj))

theorem mask_extend (y : ∀ t, Y t) (g : Hist t) (w : Y t) :
    S.mask y (t+1) (extend g w) =
      extend (S.mask y t g) (if g ∈ S.byTime t then y t else w) := by
  classical
  refine Prod.ext rfl (funext ?_)
  refine Fin.lastCases ?_ (fun j => ?_)
  · simp only [mask, extend, Fin.snoc_last, Fin.val_last]
    have he : cut (Nat.le_succ t) (extend g w) = g := cut_extend le_rfl g w
    unfold extend at he
    rw [he]
    rfl
  · have he := cut_extend j.isLt.le g w
    unfold extend at he
    simp only [mask, extend, Fin.snoc_castSucc, Fin.val_castSucc]
    rw [he]
    rfl

theorem mask_byTime (y : ∀ t, Y t) (t : ℕ) (g : Hist t) :
    S.mask y t g ∈ S.byTime t ↔ g ∈ S.byTime t := by
  classical
  by_cases hg : g ∈ S.byTime t
  · refine iff_of_true ?_ hg
    induction t with
    | zero =>
      have he : S.mask y 0 g = g := Prod.ext rfl (funext fun i => Fin.elim0 i)
      rwa [he]
    | succ t ih =>
      have he : g = extend (previous g) (latest g) := (extend_previous_latest g).symm
      rw [he, mask_extend]
      by_cases h : previous g ∈ S.byTime t
      · exact S.byTime_extend (ih _ h) _
      · rw [S.mask_active y h, if_neg h, ← he]
        exact hg
  · rw [S.mask_active y hg]

def maskPath (y : ∀ t, Y t) (g : Path) : Path :=
  (g.1,fun t => if take t g ∈ S.byTime t then y t else g.2 t)

theorem measurable_maskPath (y : ∀ t, Y t) : Measurable (S.maskPath y) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun t =>
    Measurable.ite (measurable_take _ (S.measurable_byTime t)) measurable_const
      ((measurable_pi_apply _).comp measurable_snd))

theorem take_maskPath (y : ∀ t, Y t) (t : ℕ) (g : Path) :
    take t (S.maskPath y g) = S.mask y t (take t g) := rfl

theorem byTime_maskPath (y : ∀ t, Y t) (g : Path) (t : ℕ) :
    take t (S.maskPath y g) ∈ S.byTime t ↔ take t g ∈ S.byTime t :=
  S.mask_byTime y t (take t g)

theorem terminates_maskPath (y : ∀ t, Y t) (g : Path) :
    S.terminates (S.maskPath y g) ↔ S.terminates g := by
  have h (f : Path) : S.terminates f ↔ ∃ t, take t f ∈ S.byTime t := by
    simp only [byTime_take]
    exact ⟨fun h => ⟨_,h,le_rfl⟩,fun ⟨_,h,_⟩ => h⟩
  exact (h _).trans ((exists_congr (S.byTime_maskPath y g)).trans (h g).symm)

theorem time_maskPath (y : ∀ t, Y t) (g : Path) :
    S.time (S.maskPath y g) = S.time g := by
  by_cases hg : S.terminates g
  · have h (t) := S.byTime_maskPath y g t
    simp only [byTime_take, terminates_maskPath, hg, true_and] at h
    exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  · rw [S.time_of_nontermination hg, S.time_of_nontermination (mt (S.terminates_maskPath y g).mp hg)]

theorem maskPath_of_never (y : ∀ t, Y t) {g : Path} (hg : ¬S.terminates g) :
    S.maskPath y g = g :=
  Prod.ext rfl (funext fun t => if_neg (fun ht => hg ((S.byTime_take g t).mp ht).1))

theorem record_maskPath (y : ∀ t, Y t) (g : Path) : S.record (S.maskPath y g) = S.record g := by
  rw [record, record, time_maskPath]
  apply congrArg (Sigma.mk (S.time g))
  refine Prod.ext rfl (funext fun j => ?_)
  exact if_neg (fun h => j.isLt.not_ge ((S.byTime_take g j.val).mp h).2)

theorem terminal_maskPath (y : ∀ t, Y t) (g : Path) :
    S.terminal (S.maskPath y g) = S.terminal g := by
  by_cases hg : S.terminates g
  · rw [S.terminal_of_stop hg, S.terminal_of_stop ((S.terminates_maskPath y g).mpr hg),
      S.record_maskPath]
  · rw [S.maskPath_of_never _ hg]

def pad (y : ∀ t, Y t) (r : Record G Y) : Path :=
  (r.2.1,fun t => if h : t < r.1 then r.2.2 ⟨t,h⟩ else y t)

theorem measurable_pad (y : ∀ t, Y t) : Measurable (pad (G := G) y) := by
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.mpr fun t => ?_
  have h : Measurable (fun g : Hist t => pad y ⟨t,g⟩) := by
    refine measurable_fst.prodMk (measurable_pi_lambda _ fun j => ?_)
    change Measurable (fun c : Hist t => if h : j < t then c.2 ⟨j,h⟩ else y j)
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact measurable_const
  exact h hs

def fill (y : ∀ t, Y t) : Terminal G Y → Path := Sum.elim (pad y) id

theorem measurable_fill (y : ∀ t, Y t) : Measurable (fill (G := G) y) :=
  (measurable_pad y).sumElim measurable_id

theorem fill_terminal (y : ∀ t, Y t) (g : Path) :
    fill y (S.terminal g) = S.maskPath y g := by
  by_cases hg : S.terminates g
  · rw [S.terminal_of_stop hg,fill,Sum.elim_inl]
    refine Prod.ext rfl (funext fun t => ?_)
    simp only [pad, record, maskPath, byTime_take, hg, true_and]
    by_cases h : t < S.time g
    · rw [dif_pos h, if_neg h.not_ge]
      rfl
    · rw [dif_neg h, if_pos (le_of_not_gt h)]
  · rw [S.terminal_of_never hg,fill,Sum.elim_inr,S.maskPath_of_never _ hg]
    rfl

open MeasureTheory ProbabilityTheory

/-- On prefixes awaiting another message the original and masked laws
agree as measures. In particular the comparison predicate for a pair of
mechanisms need not itself be measurable. -/
theorem mask_active_law (y : ∀ t, Y t) (μ : Measure (Hist t)) :
    (μ.map (S.mask y t)).restrict (S.byTime t)ᶜ = μ.restrict (S.byTime t)ᶜ := by
  have he : S.mask y t ⁻¹' (S.byTime t)ᶜ = (S.byTime t)ᶜ := by
    ext g
    simp [S.mask_byTime]
  rw [Measure.restrict_map (S.measurable_mask _ _) (S.measurable_byTime _).compl, he]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  filter_upwards [ae_restrict_mem (S.measurable_byTime _).compl] with g hg
  exact S.mask_active _ hg

theorem mask_active_ae (y : ∀ t, Y t) (μ : Measure (Hist t)) (p : Hist t → Prop) :
    (∀ᵐ g ∂μ.map (S.mask y t), g ∉ S.byTime t → p g) ↔
      ∀ᵐ g ∂μ, g ∉ S.byTime t → p g := by
  simpa only [ae_restrict_iff' (S.measurable_byTime _).compl, Set.mem_compl_iff] using
    (show (∀ᵐ g ∂(μ.map (S.mask y t)).restrict (S.byTime t)ᶜ, p g) ↔
      ∀ᵐ g ∂μ.restrict (S.byTime t)ᶜ, p g by rw [S.mask_active_law])

theorem maskPath_take_law (y : ∀ t, Y t) (μ : Measure Path) (t : ℕ) :
    (μ.map (S.maskPath y)).map (take t) = (μ.map (take t)).map (S.mask y t) := by
  rw [Measure.map_map (measurable_take _) (S.measurable_maskPath _),
    Measure.map_map (S.measurable_mask _ _) (measurable_take _)]
  rfl

theorem terminal_mask_law (y : ∀ t, Y t) (μ : Measure Path) :
    (μ.map (S.maskPath y)).map S.terminal = μ.map S.terminal := by
  rw [Measure.map_map S.measurable_terminal (S.measurable_maskPath _)]
  exact congrArg (Measure.map · μ) (funext fun g => S.terminal_maskPath y g)

theorem fill_terminal_law (y : ∀ t, Y t) (μ : Measure Path) :
    (μ.map S.terminal).map (fill y) = μ.map (S.maskPath y) := by
  rw [Measure.map_map (measurable_fill _) S.measurable_terminal]
  exact congrArg (Measure.map · μ) (funext fun g => S.fill_terminal y g)

end IndexedStopping
end FormalDP
end
