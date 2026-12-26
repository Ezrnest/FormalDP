import FormalDP.Papers.FederatedVanTrees.Protocol.CountableSchedule

/-!
# Composition charged only up to the actual public stopping time

Stopping and participation can depend on the messages just released.
Local privacy is checked only while active, and only the realized cost
at the stopping time needs to be bounded, for each fixed input.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

namespace RoundProtocol
variable {ι G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
local notation "Hist" => History G (Batch ι M A)
local notation "Path" => PublicPath G (Batch ι M A)
open scoped Classical
variable (S : PublicStopping G (Batch ι M A))
    (cost : (t : ℕ) → ι → History G (Batch ι M A) t → ℝ)

def charged (t : ℕ) (i : ι) (g : Hist t) := if g ∈ S.byTime t then 0 else cost t i g

theorem measurable_charged (hm : ∀ t i, Measurable (cost t i)) (t : ℕ) (i : ι) :
    Measurable (charged S cost t i) :=
  Measurable.ite (S.measurable_byTime t) measurable_const (hm t i)

theorem measurable_spent (hm : ∀ t i, Measurable (cost t i)) (i : ι) (t : ℕ) :
    Measurable (spent cost i t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (ih.comp measurable_previous).add ((hm t i).comp measurable_previous)

omit [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A] in
open PublicPath in
theorem spent_take (i : ι) (t : ℕ) (g : Path) :
    spent cost i t (take t g) = ∑ r ∈ Finset.range t, cost r i (take r g) := by
  induction t with
  | zero => simp [spent]
  | succ t ih =>
    rw [take_succ, spent, previous_extend, ih, Finset.sum_range_succ]

omit [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A] in
theorem spent_history (i : ι) (T : ℕ) (g : Hist T) :
    spent cost i T g = ∑ t : Fin T, cost t i (PublicPath.cut t.isLt.le g) := by
  induction T with
  | zero => simp [spent]
  | succ T ih =>
    rw [spent, ih, Fin.sum_univ_castSucc]
    rfl

open PublicPath in
theorem spent_mask (y : Batch ι M A) (i : ι) (t : ℕ) {g : Path} (hg : S.terminates g) :
    spent (charged S cost) i t (take t (S.maskPath y g)) =
      spent cost i (min t (S.time g)) (take (min t (S.time g)) g) := by
  induction t with
  | zero => rw [min_eq_left (Nat.zero_le (S.time g))]; rfl
  | succ t ih =>
    rw [take_succ, spent, previous_extend, ih, charged, S.take_maskPath]
    split
    next ht =>
      have h := (S.time_le hg t).mpr ((S.mask_byTime _ _ _).mp ht)
      rw [add_zero, min_eq_right h, min_eq_right (h.trans t.le_succ)]
    next ht =>
      have h := mt (S.mask_byTime _ _ _).mpr ht
      have hl := Nat.lt_of_not_ge (mt (S.time_le hg t).mp h)
      rw [S.mask_active _ h, min_eq_left hl.le, min_eq_left hl, take_succ, spent, previous_extend]

variable {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, Unique (H i)] {n : ι → ℕ}
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Data" => Family (fun i => Dataset (X i) (n i))

/-- Equality of the two laws on histories where the next round is
still active. The event defining a privacy guarantee can be arbitrary. -/
theorem stopped_active_law [Fintype ι] (x : Data) (t : ℕ) :
    ((P.stopped S default).publicAt x t).restrict (S.byTime t)ᶜ =
      (P.publicAt x t).restrict (S.byTime t)ᶜ := by
  have he : S.mask P.emptyRound t ⁻¹' (S.byTime t)ᶜ = (S.byTime t)ᶜ := by
    ext g
    simp [S.mask_byTime]
  rw [P.stopped_publicAt, Measure.restrict_map (S.measurable_mask _ _)
    (S.measurable_byTime _).compl, he]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  filter_upwards [ae_restrict_mem (S.measurable_byTime _).compl] with g hg
  exact S.mask_active _ hg

theorem stopped_message [StandardBorelSpace M] [∀ i, StandardBorelSpace (H i)]
    (t : ℕ) (i : ι) (g : Hist t) (d : Dataset (X i) (n i)) :
    ((P.stopped S default).message t i g).kernel d =
      if g ∈ S.byTime t then Measure.dirac P.null else (P.message t i g).kernel d := by
  simp only [message, stopped, Kernel.map_apply _ measurable_fst,
    Kernel.comap_apply, Kernel.piecewise_apply, Kernel.const_apply, Set.mem_preimage]
  split <;> simp

variable [Fintype ι] [∀ i, StandardBorelSpace (H i)] [StandardBorelSpace M]

theorem stopped_local_budget (t : ℕ) (i : ι) (x : Data)
    (h : ∀ᵐ g ∂P.publicAt x t, g ∉ S.byTime t →
      FormalDP.IsZCDP (P.message t i g) (cost t i g)) :
    ∀ᵐ g ∂(P.stopped S default).publicAt x t,
      FormalDP.IsZCDP ((P.stopped S default).message t i g) (charged S cost t i g) := by
  have he : ∀ᵐ g ∂(P.stopped S default).publicAt x t, g ∈ (S.byTime t)ᶜ →
      FormalDP.IsZCDP (P.message t i g) (cost t i g) := by
    rw [← ae_restrict_iff' (S.measurable_byTime t).compl, P.stopped_active_law,
      ae_restrict_iff' (S.measurable_byTime t).compl]
    exact h
  filter_upwards [he] with g hg
  intro d e hd a
  rw [P.stopped_message, P.stopped_message, charged]
  by_cases h' : g ∈ S.byTime t
  · simp [h', renyiDivergence_self]
  · simp only [ite_eq_right h']
    exact hg h' d e hd a

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι] [Nonempty ι]
    [Nonempty M] [StandardBorelSpace A] [Nonempty A]

/-- Every prefix of the padded execution is charged at most the sum
seen on its actual stopping record. -/
theorem stopped_spent_le (hs : P.Stops S) (hm : ∀ t i, Measurable (cost t i))
    (hn : ∀ t i (g : Hist t), g ∉ S.byTime t → 0 ≤ cost t i g)
    (ρ : ι → ℝ) (i : ι) (T : ℕ) (x : Data)
    (hcap : ∀ᵐ r ∂P.stoppedKernel S x, spent cost i r.1 r.2 ≤ ρ i) :
    ∀ᵐ g ∂(P.stopped S default).publicAt x T, spent (charged S cost) i T g ≤ ρ i := by
  rw [← (P.stopped S default).pathKernel_take, P.masked_path,
    Measure.map_map (PublicPath.measurable_take _) (S.measurable_maskPath _)]
  rw [ae_map_iff ((PublicPath.measurable_take T).comp
    (S.measurable_maskPath P.emptyRound)).aemeasurable
    (measurableSet_le (measurable_spent _ (measurable_charged S cost hm) i T) measurable_const)]
  rw [P.stoppedKernel_apply] at hcap
  filter_upwards [hs x, ae_of_ae_map S.measurable_record.aemeasurable hcap] with g hg h
  change spent (charged S cost) i T (PublicPath.take T (S.maskPath P.emptyRound g)) ≤ ρ i
  rw [spent_mask S cost _ _ _ hg]
  have hh : spent cost i (S.time g) (PublicPath.take (S.time g) g) ≤ ρ i := h
  refine le_trans ?_ hh
  rw [spent_take, spent_take]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (min_le_right T (S.time g))) ?_
  intro t ht _
  exact hn t i _ (mt (S.time_le hg t).mpr (Finset.mem_range.mp ht).not_ge)

variable [StandardBorelSpace G]

/-- Example II.2 with public stopping and costs chosen from the past.
Only active rounds enter the hypotheses and the terminal cost. -/
theorem stopped_adaptive_zcdp (hs : P.Stops S) (hm : ∀ t i, Measurable (cost t i))
    (hn : ∀ t i (g : Hist t), g ∉ S.byTime t → 0 ≤ cost t i g)
    (ρ : ι → ℝ)
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t, g ∉ S.byTime t →
      FormalDP.IsZCDP (P.message t i g) (cost t i g))
    (hcap : ∀ i (x : Data), ∀ᵐ r ∂P.stoppedKernel S x, spent cost i r.1 r.2 ≤ ρ i) :
    P.IsStoppedZCDP S ρ := by
  apply (P.stopped_zcdp_iff S default hs ρ).mp
  exact (P.stopped S default).path_adaptive_zcdp (charged S cost) ρ
    (fun t i x => P.stopped_local_budget S cost t i x (h t i x))
    (fun i T x => P.stopped_spent_le S cost hs hm hn ρ i T x (hcap i x))

/-- Example II.3 for a data-dependent public schedule, with no bound
on the number of transmissions and no charges after termination. -/
theorem stopped_ordered_zcdp (hs : P.Stops S)
    (who : (t : ℕ) → Hist t → ι) (fee : (t : ℕ) → Hist t → ℝ)
    (hw : ∀ t, Measurable (who t)) (hf : ∀ t, Measurable (fee t))
    (hn : ∀ t (g : Hist t), g ∉ S.byTime t → 0 ≤ fee t g) (ρ : ι → ℝ)
    (h : ∀ t (x : Data), ∀ᵐ g ∂P.publicAt x t, g ∉ S.byTime t →
      FormalDP.IsZCDP (P.message t (who t g) g) (fee t g) ∧
        ∀ j, j ≠ who t g → ∀ d, (P.message t j g).kernel d = Measure.dirac P.null)
    (hcap : ∀ i (x : Data), ∀ᵐ r ∂P.stoppedKernel S x,
      spent (fun t j z => if who t z = j then fee t z else 0) i r.1 r.2 ≤ ρ i) :
    P.IsStoppedZCDP S ρ := by
  refine P.stopped_adaptive_zcdp S (fun t j z => if who t z = j then fee t z else 0)
    hs ?_ ?_ ρ ?_ hcap
  · intro t j
    exact Measurable.ite (hw t (measurableSet_singleton j)) (hf t) measurable_const
  · intro t j g hg
    split
    · exact hn t g hg
    · exact le_rfl
  · intro t i x
    filter_upwards [h t x] with g hg hg'
    split
    next hi => subst i; exact (hg hg').1
    next hi =>
      intro d e _ a
      rw [(hg hg').2 i (Ne.symm hi) d, (hg hg').2 i (Ne.symm hi) e, renyiDivergence_self]
      simp

/-- The roundwise sum in the paper with a random number of rounds.
A deterministic cap on this sum suffices for transcript privacy. -/
theorem stopped_roundwise_zcdp (hs : P.Stops S) (b : ℕ → ι → ℝ)
    (hb : ∀ t i, 0 ≤ b t i) (ρ : ι → ℝ)
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t, g ∉ S.byTime t →
      FormalDP.IsZCDP (P.message t i g) (b t i))
    (hcap : ∀ i (x : Data), ∀ᵐ r ∂P.stoppedKernel S x,
      ∑ t : Fin r.1, b t i ≤ ρ i) : P.IsStoppedZCDP S ρ := by
  refine P.stopped_adaptive_zcdp S (fun t i _ => b t i) hs
    (fun _ _ => measurable_const) (fun t i _ _ => hb t i) ρ h ?_
  intro i x
  filter_upwards [hcap i x] with r hr
  rw [spent_history]
  exact hr

end RoundProtocol
end FormalDP
end
