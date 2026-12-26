import FormalDP.Papers.FederatedVanTrees.Protocol.IndexedSchedule
import FormalDP.PrivateStatistics.TerminalPrivacy

/-!
# Adaptive spending up to a public stop

Every input may have both finite and infinite runs. On a finite
record the only charge is through the first signal. On an infinite
one all partial sums must respect the same cap. No regularity or
privacy is needed from the mechanisms on unpublished continuations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
open IndexedHistory
open scoped Classical

namespace IndexedStopping
variable {ι G : Type*} {Y : ℕ → Type*} [MeasurableSpace G] [∀ t, MeasurableSpace (Y t)]
    (S : IndexedStopping G Y) (cost : (t : ℕ) → ι → IndexedHistory G Y t → ℝ)
local notation "Hist" => IndexedHistory G Y
local notation "Path" => IndexedPath G Y

def charged (t : ℕ) (i : ι) (g : Hist t) :=
  if g ∈ S.byTime t then 0 else cost t i g

theorem measurable_charged (hm : ∀ t i, Measurable (cost t i)) (t : ℕ) (i : ι) :
    Measurable (S.charged cost t i) :=
  Measurable.ite (S.measurable_byTime t) measurable_const (hm t i)

/-- A bound on the actual charges of the released record. -/
def WithinBudget (i : ι) (b : ℝ) : Terminal G Y → Prop :=
  Sum.elim (fun r => spent cost i r.1 r.2 ≤ b) (fun g => ∀ t, spent cost i t (take t g) ≤ b)

theorem measurable_withinBudget (hm : ∀ t i, Measurable (cost t i)) (i : ι) (b : ℝ) :
    MeasurableSet {r | WithinBudget cost i b r} := by
  refine measurableSet_sum_iff.mpr ⟨?_,?_⟩
  · change MeasurableSet {r : Record G Y |
      spent cost i r.1 r.2 ≤ b}
    exact MeasurableSpace.measurableSet_iInf.mpr fun t =>
      measurableSet_le (measurable_spent cost hm i t) measurable_const
  · change MeasurableSet {g | ∀ t, spent cost i t (take t g) ≤ b}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun t =>
      measurableSet_le ((measurable_spent cost hm i t).comp (measurable_take t)) measurable_const

theorem spent_mask (w : ∀ t, Y t) (i : ι) (t : ℕ) (g : Path) :
    spent (S.charged cost) i t (take t (S.maskPath w g)) =
      ∑ r ∈ Finset.range t, S.charged cost r i (take r g) := by
  rw [spent_take]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [charged, charged, S.take_maskPath]
  by_cases h : take r g ∈ S.byTime r
  · rw [ite_eq_left ((S.mask_byTime _ _ _).mpr h), ite_eq_left h]
  · rw [S.mask_active _ h]

theorem spent_stop (w : ∀ t, Y t) (i : ι) (t : ℕ) {g : Path} (hg : S.terminates g) :
    spent (S.charged cost) i t (take t (S.maskPath w g)) =
      spent cost i (min t (S.time g)) (take (min t (S.time g)) g) := by
  rw [S.spent_mask, spent_take]
  have he : Finset.range (min t (S.time g)) =
      (Finset.range t).filter (fun r => r < S.time g) := by
    ext r
    simp
  rw [he,Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [charged, S.byTime_take, hg, true_and, ← not_lt, ite_not]

theorem spent_never (w : ∀ t, Y t) (i : ι) (t : ℕ) {g : Path} (hg : ¬S.terminates g) :
    spent (S.charged cost) i t (take t (S.maskPath w g)) =
      spent cost i t (take t g) := by
  rw [S.spent_mask,spent_take]
  exact Finset.sum_congr rfl fun r _ =>
    ite_eq_right (fun h => hg ((S.byTime_take g r).mp h).1)

theorem prefix_budget (w : ∀ t, Y t) (i : ι) (t : ℕ) {b : ℝ}
    (hn : ∀ t i g, g ∉ S.byTime t → 0 ≤ cost t i g) {g : Path}
    (h : WithinBudget cost i b (S.terminal g)) :
    spent (S.charged cost) i t (take t (S.maskPath w g)) ≤ b := by
  by_cases hg : S.terminates g
  · rw [S.terminal_of_stop hg, WithinBudget, Sum.elim_inl] at h
    change spent cost i (S.time g) (take (S.time g) g) ≤ b at h
    rw [S.spent_stop _ _ _ _ hg,spent_take]
    rw [spent_take] at h
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (min_le_right t (S.time g))) ?_) h
    intro r hr _
    exact hn _ _ _ (fun h' => (Finset.mem_range.mp hr).not_ge ((S.byTime_take g r).mp h').2)
  · rw [S.terminal_of_never hg, WithinBudget, Sum.elim_inr] at h
    rw [S.spent_never _ _ _ _ hg]
    exact h t

end IndexedStopping

open IndexedStopping
namespace IndexedProtocol

variable {ι : Type*} {n : ι → ℕ}
    {X : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (X i j)]
    {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G (fun i => ∀ j, X i j) H M A)
local notation "Data" => RecordData X
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A

variable [∀ t i, Unique (H t i)] (S : IndexedStopping G (IndexedBatch M A))
    (cost : (t : ℕ) → ι → IndexedHistory G (IndexedBatch M A) t → ℝ)
    (w : ∀ t, IndexedBatch M A t)

theorem stopped_message (t : ℕ) (i : ι) (g : Hist t) (d : ∀ j, X i j) :
    (P.stopped S w default).message t i g d =
      if g ∈ S.byTime t then Measure.dirac ((w t).1 i) else P.message t i g d := by
  simp only [message, stopped, Kernel.map_apply _ measurable_fst,
    Kernel.comap_apply, Kernel.piecewise_apply, Kernel.const_apply, Set.mem_preimage]
  split
  · exact Measure.map_dirac' measurable_fst _
  · rfl

variable [Fintype ι]

theorem stopped_local_budget (t : ℕ) (i : ι) (x : Data)
    (h : ∀ᵐ g ∂P.publicAt x t, g ∉ S.byTime t → IsSampleZCDP (P.message t i g) (cost t i g)) :
    ∀ᵐ g ∂(P.stopped S w default).publicAt x t,
      IsSampleZCDP ((P.stopped S w default).message t i g) (S.charged cost t i g) := by
  rw [P.stopped_publicAt]
  filter_upwards [(S.mask_active_ae w (P.publicAt x t) _).mpr h] with g hg
  intro d e hd a
  rw [P.stopped_message, P.stopped_message, charged]
  by_cases h' : g ∈ S.byTime t
  · simp [h', renyiDivergence_self]
  · simp only [ite_eq_right h']
    exact hg h' d e hd a

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem stopped_prefix_budget (hm : ∀ t i, Measurable (cost t i))
    (hn : ∀ t i g, g ∉ S.byTime t → 0 ≤ cost t i g) (i : ι) (x : Data) (t : ℕ) {b : ℝ}
    (h : ∀ᵐ r ∂S.terminalKernel P.publicPath x, WithinBudget cost i b r) :
    ∀ᵐ g ∂(P.stopped S w default).publicAt x t, spent (S.charged cost) i t g ≤ b := by
  rw [terminalKernel_apply] at h
  rw [← publicPath_take, stopped_publicPath,
    Measure.map_map (measurable_take _) (S.measurable_maskPath _)]
  apply (ae_map_iff ((measurable_take t).comp
    (S.measurable_maskPath w)).aemeasurable (measurableSet_le
      (measurable_spent _ (S.measurable_charged cost hm) _ _) measurable_const)).mpr
  filter_upwards [ae_of_ae_map S.measurable_terminal.aemeasurable h] with g hg
  exact S.prefix_budget cost w i t hn hg

/-- Local privacy on the active histories and a common cap on each
released record imply terminal privacy. A finite stop is optional. -/
theorem terminal_adaptive_zcdp (hm : ∀ t i, Measurable (cost t i))
    (hn : ∀ t i g, g ∉ S.byTime t → 0 ≤ cost t i g) (ρ : ι → ℝ)
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t,
      g ∉ S.byTime t → IsSampleZCDP (P.message t i g) (cost t i g))
    (hcap : ∀ i (x : Data), ∀ᵐ r ∂S.terminalKernel P.publicPath x, WithinBudget cost i (ρ i) r) :
    IsRecordPrivate (S.terminalKernel P.publicPath) ρ := by
  intro i x y hi hxy a
  obtain ⟨g⟩ := nonempty_of_isProbabilityMeasure (P.publicPath x)
  have he : IsRecordPrivate (P.stopped S g.2 default).publicPath ρ :=
    (P.stopped S g.2 default).path_adaptive_zcdp (S.charged cost) ρ
      (fun t j z => P.stopped_local_budget S cost g.2 t j z (h t j z))
      (fun j z t => P.stopped_prefix_budget S cost g.2 hm hn j z t (hcap j z))
  exact (P.terminal_private_iff_stopped_path S g.2 default).mpr he i x y hi hxy a

/-- At an almost surely finite stop, it suffices to bound the sum
read off from the actual variable-length record. -/
theorem stopped_adaptive_zcdp (hs : ∀ x, ∀ᵐ g ∂P.publicPath x, S.terminates g)
    (hm : ∀ t i, Measurable (cost t i)) (hn : ∀ t i g, g ∉ S.byTime t → 0 ≤ cost t i g)
    (ρ : ι → ℝ) (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t,
      g ∉ S.byTime t → IsSampleZCDP (P.message t i g) (cost t i g))
    (hcap : ∀ i (x : Data), ∀ᵐ r ∂S.release P.publicPath x, spent cost i r.1 r.2 ≤ ρ i) :
    IsRecordPrivate (S.release P.publicPath) ρ := by
  apply (P.terminal_private_iff_stopped S hs).mp
  refine P.terminal_adaptive_zcdp S cost hm hn ρ h ?_
  intro i x
  rw [S.terminalKernel_of_stop _ x (hs x)]
  exact (ae_map_iff measurable_inl.aemeasurable (measurable_withinBudget cost hm i (ρ i))).mpr
    (hcap i x)

/-- Roundwise example with a random horizon and deterministic per-round costs. -/
theorem stopped_roundwise_zcdp (hs : ∀ x, ∀ᵐ g ∂P.publicPath x, S.terminates g)
    (b : ℕ → ι → ℝ) (hb : ∀ t i, 0 ≤ b t i) (ρ : ι → ℝ)
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t,
      g ∉ S.byTime t → IsSampleZCDP (P.message t i g) (b t i))
    (hcap : ∀ i (x : Data), ∀ᵐ r ∂S.release P.publicPath x,
      ∑ t : Fin r.1, b t i ≤ ρ i) :
    IsRecordPrivate (S.release P.publicPath) ρ := by
  refine P.stopped_adaptive_zcdp S (fun t i _ => b t i) hs
    (fun _ _ => measurable_const) (fun t i _ _ => hb t i) ρ h ?_
  intro i x
  filter_upwards [hcap i x] with r hr
  rw [spent_history]
  exact hr

section Ordered
variable [DecidableEq ι] (who : (t : ℕ) → IndexedHistory G (IndexedBatch M A) t → ι)
    (b : (t : ℕ) → IndexedHistory G (IndexedBatch M A) t → ℝ)
    (hw : ∀ t i, MeasurableSet {g | who t g = i}) (hm : ∀ t, Measurable (b t))
    (hn : ∀ t g, g ∉ S.byTime t → 0 ≤ b t g)
    (ρ : ι → ℝ) (h : ∀ t (x : RecordData X), ∀ᵐ g ∂P.publicAt x t,
      g ∉ S.byTime t → P.SenderAt t g (who t g) (b t g))
include hw hm hn h

/-- History-dependent speakers with finite or infinite terminal records.
An inactive site's output law need only be independent of its sample. -/
theorem terminal_ordered_zcdp
    (hcap : ∀ i (x : Data), ∀ᵐ r ∂S.terminalKernel P.publicPath x,
      WithinBudget (senderCost who b) i (ρ i) r) :
    IsRecordPrivate (S.terminalKernel P.publicPath) ρ := by
  refine P.terminal_adaptive_zcdp S (senderCost who b) ?_ ?_ ρ ?_ hcap
  · exact fun t i => Measurable.ite (hw t i) (hm t) measurable_const
  · intro t i g hg
    unfold senderCost
    split
    · exact hn t g hg
    · exact le_rfl
  · intro t i x
    exact (h t x).mono fun _ hg h' => SenderAt.budget P (hg h') i

/-- Ordered example with a random finite number of transmissions.
Only the active sender at each realized history pays. -/
theorem stopped_ordered_zcdp (hs : ∀ x, ∀ᵐ g ∂P.publicPath x, S.terminates g)
    (hcap : ∀ i (x : Data), ∀ᵐ r ∂S.release P.publicPath x,
      spent (senderCost who b) i r.1 r.2 ≤ ρ i) :
    IsRecordPrivate (S.release P.publicPath) ρ := by
  refine P.stopped_adaptive_zcdp S (senderCost who b) hs ?_ ?_ ρ ?_ hcap
  · exact fun t i => Measurable.ite (hw t i) (hm t) measurable_const
  · intro t i g hg
    unfold senderCost
    split
    · exact hn t g hg
    · exact le_rfl
  · intro t i x
    exact (h t x).mono fun _ hg h' => SenderAt.budget P (hg h') i

end Ordered

end IndexedProtocol
end FormalDP
end
