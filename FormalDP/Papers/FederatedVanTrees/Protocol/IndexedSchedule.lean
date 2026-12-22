import FormalDP.Papers.FederatedVanTrees.Protocol.IndexedExamples
import FormalDP.PrivateStatistics.DirectTranscript

/-!
# Realized costs of public schedules

The current charge and the identity of the next speaker may depend on
the entire public history. The privacy guarantee is a fixed cap for
each site, independent of the dataset and all public randomization.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
namespace IndexedHistory
variable {ι G : Type*} {Y : ℕ → Type*} (cost : (t : ℕ) → ι → IndexedHistory G Y t → ℝ)

def spent (i : ι) : (t : ℕ) → IndexedHistory G Y t → ℝ
  | 0, _ => 0
  | t+1, g => spent i t (previous g) + cost t i (previous g)

theorem spent_take (i : ι) (t : ℕ) (g : IndexedPath G Y) :
    spent cost i t (take t g) = ∑ r ∈ Finset.range t, cost r i (take r g) := by
  induction t with
  | zero => simp [spent]
  | succ t ih =>
    rw [take_succ, spent, previous_extend, ih, Finset.sum_range_succ]

theorem spent_history (i : ι) (T : ℕ) (g : IndexedHistory G Y T) :
    spent cost i T g = ∑ t : Fin T, cost t i (cut t.isLt.le g) := by
  induction T with
  | zero => simp [spent]
  | succ T ih =>
    rw [spent, ih, Fin.sum_univ_castSucc]
    rfl

theorem measurable_spent [MeasurableSpace G] [∀ t, MeasurableSpace (Y t)]
    (hm : ∀ t i, Measurable (cost t i)) (i : ι) (t : ℕ) :
    Measurable (spent cost i t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (ih.comp measurable_previous).add ((hm t i).comp measurable_previous)

end IndexedHistory

open IndexedHistory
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

variable [∀ t i, Unique (H t i)]

/-- A public choice of sender. For every other site it is enough that
its message law at this history be independent of that site's sample. -/
def SenderAt (t : ℕ) (g : Hist t) (j : ι) (b : ℝ) : Prop :=
  IsSampleZCDP (P.message t j g) b ∧
  ∀ i, i ≠ j → ∀ d e, P.message t i g d = P.message t i g e

theorem SenderAt.budget [DecidableEq ι] {t : ℕ} {g : Hist t} {j : ι} {b : ℝ}
    (h : P.SenderAt t g j b) (i : ι) :
    IsSampleZCDP (P.message t i g) (if j = i then b else 0) := by
  split
  next he => subst i; exact h.1
  next he =>
    intro d e _ a
    rw [h.2 i (Ne.symm he) d e, renyiDivergence_self]
    simp

variable [Fintype ι]

/-- Every finite prefix of a countable schedule is private at the
same vector of caps. Equivalently, so is the entire ordered record. -/
theorem path_roundwise_zcdp [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]
    (b : ℕ → ι → ℝ) (ρ : ι → ℝ)
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t, IsSampleZCDP (P.message t i g) (b t i))
    (hcap : ∀ i T, ∑ t ∈ Finset.range T, b t i ≤ ρ i) :
    IsRecordPrivate P.publicPath ρ :=
  P.publicPath_private_iff.mpr fun T =>
    (P.roundwise_zcdp T b (fun t _ => h t)).mono (fun i => hcap i T)

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem summable_roundwise_zcdp (b : ℕ → ι → ℝ)
    (hb : ∀ t i, 0 ≤ b t i) (hs : ∀ i, Summable (fun t => b t i))
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t, IsSampleZCDP (P.message t i g) (b t i)) :
    IsRecordPrivate P.publicPath (fun i => ∑' t, b t i) :=
  P.path_roundwise_zcdp b _ h fun i T =>
    (hs i).sum_le_tsum (Finset.range T) (fun t _ => hb t i)

/-- Any adaptive site costs, capped on the actual histories of every input.
The local guarantee is needed only for histories reached under that input. -/
theorem adaptive_zcdp (T : ℕ)
    (cost : (t : ℕ) → ι → Hist t → ℝ) (ρ : ι → ℝ)
    (h : ∀ t, t < T → ∀ i (x : Data), ∀ᵐ g ∂P.publicAt x t,
      IsSampleZCDP (P.message t i g) (cost t i g))
    (hcap : ∀ i (x : Data), ∀ᵐ g ∂P.publicAt x T, spent cost i T g ≤ ρ i) :
    IsRecordPrivate (P.publicKernel T) ρ := by
  intro i x y hi hxy a
  have he := P.initial_eq x y
  have hbase : renyiDivergence a (P.stateLaw x 0) (P.stateLaw y 0) ≤ ((0 : ℝ) : EReal) := by
    simp [he,renyiDivergence_self]
  have hrev : P.stateLaw y 0 ≪ P.stateLaw x 0 := by rw [he]
  have hl (d : Data) (t : ℕ) (_ : t < T) :
      P.stateLaw d (t+1) = (P.stateLaw d t).bind (P.stepKernel d t) := by
    rw [stateLaw, funext (P.stepKernel_apply d t)]
  refine (renyiDivergence_map_le a (P.stateLaw x T) (P.stateLaw y T) _ measurable_fst).trans ?_
  have hb := renyiDivergence_pathwise_le a T (P.stateLaw x) (P.stateLaw y)
    (P.stepKernel x) (P.stepKernel y) (hl x) (hl y) 0 ((a : ℝ) * ρ i) hbase hrev
    (fun t s => (a : ℝ) * spent cost i t s.1)
    (fun t s => (a : ℝ) * cost t i s.1) (fun s => by simp [spent])
  rw [zero_add] at hb
  refine hb ?_ ?_
  · intro t ht
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h t ht i x)] with s hs
    have hback := P.step_divergence_le t i y x s _ hi.symm (fun j hj => (hxy j hj).symm) hs a
    refine ⟨((renyiDivergence_le_iff_ac_integral a _ _ _).mp hback).1,
      P.step_divergence_le t i x y s _ hi hxy hs a, ?_⟩
    rw [P.stepKernel_apply]
    filter_upwards [P.previous_step x t s] with z hz
    rw [spent, hz, mul_add]
  · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hcap i x)] with s hs
    exact mul_le_mul_of_nonneg_left hs (zero_le_one.trans a.property.le)

theorem path_adaptive_zcdp (cost : (t : ℕ) → ι → Hist t → ℝ) (ρ : ι → ℝ)
    (h : ∀ t i (x : Data), ∀ᵐ g ∂P.publicAt x t, IsSampleZCDP (P.message t i g) (cost t i g))
    (hcap : ∀ i (x : Data) T, ∀ᵐ g ∂P.publicAt x T, spent cost i T g ≤ ρ i) :
    IsRecordPrivate P.publicPath ρ :=
  P.publicPath_private_iff.mpr fun T =>
    P.adaptive_zcdp T cost ρ (fun t _ => h t) (fun i x => hcap i x T)

variable [DecidableEq ι] (who : (t : ℕ) → IndexedHistory G (IndexedBatch M A) t → ι)
    (cost : (t : ℕ) → IndexedHistory G (IndexedBatch M A) t → ℝ)

def senderCost (t : ℕ) (i : ι) (g : Hist t) := if who t g = i then cost t g else 0

/-- Only the sender selected at the current history incurs cost.
The choice of the next sender may use all previously released data. -/
theorem adaptive_ordered_zcdp (T : ℕ) (ρ : ι → ℝ)
    (h : ∀ t, t < T → ∀ x : Data, ∀ᵐ g ∂P.publicAt x t,
      P.SenderAt t g (who t g) (cost t g))
    (hcap : ∀ i (x : Data), ∀ᵐ g ∂P.publicAt x T, spent (senderCost who cost) i T g ≤ ρ i) :
    IsRecordPrivate (P.publicKernel T) ρ := by
  refine P.adaptive_zcdp T _ ρ ?_ hcap
  intro t ht i x
  exact (h t ht x).mono fun _ hg => SenderAt.budget P hg i

theorem path_adaptive_ordered_zcdp (ρ : ι → ℝ)
    (h : ∀ t (x : Data), ∀ᵐ g ∂P.publicAt x t, P.SenderAt t g (who t g) (cost t g))
    (hcap : ∀ i (x : Data) T, ∀ᵐ g ∂P.publicAt x T, spent (senderCost who cost) i T g ≤ ρ i) :
    IsRecordPrivate P.publicPath ρ :=
  P.publicPath_private_iff.mpr fun T =>
    P.adaptive_ordered_zcdp who cost T ρ (fun t _ => h t) (fun i x => hcap i x T)

end IndexedProtocol
end FormalDP
end
