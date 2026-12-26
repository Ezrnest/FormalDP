import FormalDP.PrivateStatistics.RecordTranscript

/-!
# Indexed public protocols on arbitrary local data spaces

Extend the public-history kernel to general local inputs by storing each
input in one slot. This slot is used solely to construct the law. Privacy
is always tested using the original record indices. Every finite marginal
is proved equal to the protocol's direct recursive definition.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol
variable {ι : Type*} {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]

namespace IndexedProtocol
variable {D Y : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (Y i)]
    (P : IndexedProtocol G D H M A)

/-- A site can preprocess its own data before initializing or updating
its state. The public kernels remain unchanged. -/
def preprocess (f : ∀ i, Y i → D i) (hf : ∀ i, Measurable (f i)) :
    IndexedProtocol G Y H M A where
  publicLaw := P.publicLaw
  initial i := (P.initial i).comap _ (measurable_id.prodMap (hf i))
  initial_markov _ := inferInstance
  localStep t i := (P.localStep t i).comap _ (measurable_id.prodMap ((hf i).prodMap measurable_id))
  local_markov _ _ := inferInstance
  server := P.server
  server_markov := P.server_markov

variable [Fintype ι]

theorem stateLaw_preprocess (f : ∀ i, Y i → D i) (hf : ∀ i, Measurable (f i))
    (x : ∀ i, Y i) (t : ℕ) :
    (P.preprocess f hf).stateLaw x t = P.stateLaw (fun i => f i (x i)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stateLaw, stateLaw, ih]; rfl

theorem publicAt_preprocess (f : ∀ i, Y i → D i) (hf : ∀ i, Measurable (f i))
    (x : ∀ i, Y i) (t : ℕ) :
    (P.preprocess f hf).publicAt x t = P.publicAt (fun i => f i (x i)) t := by
  rw [publicAt, stateLaw_preprocess, publicAt]

private def packed : IndexedProtocol G (fun i => Dataset (D i) 1) H M A :=
  P.preprocess (fun _ x => x 0) (fun _ => measurable_pi_apply 0)

private def slot (x : Family D) (i : ι) : Dataset (D i) 1 := fun _ => x i

omit [Fintype ι] in
private theorem slot_measurable : Measurable (slot (D := D)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun _ => measurable_pi_apply i

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t i, StandardBorelSpace (H t i)] [∀ t, StandardBorelSpace (A t)]
    [∀ t i, Nonempty (M t i)] [∀ t i, Nonempty (H t i)] [∀ t, Nonempty (A t)]
variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

local notation "Out" => IndexedOutput G (IndexedBatch M A)
local notation "Record" => IndexedStopping.Record G (IndexedBatch M A)

def historyKernel (T : RoundHorizon) : Kernel (Family D) (Out T) :=
  (P.packed.releaseKernel T).comap slot slot_measurable

instance (T : RoundHorizon) : IsMarkovKernel (P.historyKernel T) := by
  unfold historyKernel
  infer_instance

theorem history_finite (x : Family D) (t : ℕ) :
    P.historyKernel (.finite t) x = P.publicAt x t := by
  rw [historyKernel, Kernel.comap_apply, finite_law, packed, publicAt_preprocess]
  rfl

theorem history_take (x : Family D) (t : ℕ) :
    (P.historyKernel .all x : Measure (IndexedPath G (IndexedBatch M A))).map (IndexedHistory.take (Y := IndexedBatch M A) t) = P.publicAt x t := by
  change (P.packed.pathKernel (slot x)).map (IndexedHistory.take t) = _
  rw [path_take, packed, publicAt_preprocess]
  rfl

/-- Dependence on the local inputs is fully determined by the public laws. -/
theorem history_preprocess (f : ∀ i, Y i → D i) (hf : ∀ i, Measurable (f i))
    (T : RoundHorizon) (x : ∀ i, Y i) :
    (P.preprocess f hf).historyKernel T x = P.historyKernel T (fun i => f i (x i)) := by
  cases T with
  | finite t => rw [history_finite, history_finite, publicAt_preprocess]
  | all =>
    refine (P.preprocess f hf).packed.path_unique (slot x) _ fun t => ?_
    refine (P.history_take (fun i => f i (x i)) t).trans ?_
    rw [packed, publicAt_preprocess, publicAt_preprocess]
    rfl

variable (S : IndexedStopping G (IndexedBatch M A))

def HistoryStops := ∀ x, ∀ᵐ g ∂P.historyKernel .all x, S.terminates g

def stoppedHistoryKernel : Kernel (Family D) Record := (P.historyKernel .all).map S.record

instance : IsMarkovKernel (P.stoppedHistoryKernel S) :=
  Kernel.IsMarkovKernel.map _ S.measurable_record

theorem stoppedHistory_apply (x : Family D) :
    P.stoppedHistoryKernel S x = (P.historyKernel .all x).map S.record :=
  Kernel.map_apply _ S.measurable_record x

theorem stoppedHistory_preprocess (f : ∀ i, Y i → D i) (hf : ∀ i, Measurable (f i))
    (x : ∀ i, Y i) :
    (P.preprocess f hf).stoppedHistoryKernel S x =
      P.stoppedHistoryKernel S (fun i => f i (x i)) := by
  rw [stoppedHistory_apply,stoppedHistory_apply,history_preprocess]

theorem history_divergence_eq_iSup (x y : Family D) (a : RenyiOrder) :
    renyiDivergence a (P.historyKernel .all x) (P.historyKernel .all y) =
      ⨆ t, renyiDivergence a (P.publicAt x t) (P.publicAt y t) := by
  refine (P.packed.divergence_eq_iSup (slot x) (slot y) a).trans ?_
  refine iSup_congr fun t => ?_
  rw [packed, publicAt_preprocess, publicAt_preprocess]
  rfl

section
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ}
    (Q : IndexedProtocol G (fun i => Dataset (X i) (n i)) H M A)

theorem history_eq_release (T : RoundHorizon) : Q.historyKernel T = Q.releaseKernel T := by
  ext1 x
  cases T with
  | finite t => exact (Q.history_finite x t).trans (Q.finite_law x t).symm
  | all => exact (Q.path_unique x _ (Q.history_take x)).symm

theorem stoppedHistory_eq_stopped :
    Q.stoppedHistoryKernel S = Q.stoppedKernel S := by
  rw [stoppedHistoryKernel, Q.history_eq_release]
  rfl

end

variable [∀ i, StandardBorelSpace (D i)]
    (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]

theorem history_posterior (T : RoundHorizon) :
    HasProductPosterior ν (P.historyKernel T) :=
  HasProductPosterior.preprocess (fun μ _ => P.packed.product_posterior μ T)
    (fun _ x _ => x) (fun _ => Measurable.of_eval fun _ => measurable_id) ν

theorem stoppedHistory_posterior (hs : P.HistoryStops S) :
    HasProductPosterior ν (P.stoppedHistoryKernel S) := by
  have hh : P.packed.Stops S := by
    intro x
    have he : slot (D := D) (fun i => x i 0) = x := by
      funext i j
      exact congrArg (x i) (Subsingleton.elim (0 : Fin 1) j)
    have hu := hs (fun i => x i 0)
    change ∀ᵐ g ∂P.packed.pathKernel (slot (fun i => x i 0)), S.terminates g at hu
    rwa [he] at hu
  have hp := HasProductPosterior.preprocess (fun μ _ => P.packed.stopped_product_posterior μ S hh)
    (fun _ x _ => x) (fun _ => Measurable.of_eval fun _ => measurable_id) ν
  have he : (P.packed.stoppedKernel S).comap slot slot_measurable = P.stoppedHistoryKernel S := by
    ext1 x
    rw [Kernel.comap_apply, stoppedKernel_apply, stoppedHistory_apply]
    rfl
  simpa only [slot, show (P.packed.stoppedKernel S).comap (fun x i _ => x i)
      (slot_measurable (D := D)) = P.stoppedHistoryKernel S from he] using hp

section Records
variable {n : ι → ℕ} {X : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (X i j)]
    (Q : IndexedProtocol G (fun i => ∀ j, X i j) H M A) {ρ : ι → ℝ}

/-- The all-orders privacy condition for a countable path is equivalent
to the same condition on every deterministic finite prefix. -/
theorem record_private_iff_prefixes :
    IsRecordPrivate (Q.historyKernel .all) ρ ↔
      ∀ t, IsRecordPrivate (Q.historyKernel (.finite t)) ρ := by
  constructor
  · intro h t i x y hxy hrest a
    have hu := h i x y hxy hrest a
    rw [Q.history_divergence_eq_iSup] at hu
    rw [Q.history_finite, Q.history_finite]
    exact (le_iSup _ t).trans hu
  · intro h i x y hxy hrest a
    rw [Q.history_divergence_eq_iSup]
    apply iSup_le
    intro t
    have hu := h t i x y hxy hrest a
    rw [Q.history_finite, Q.history_finite] at hu
    exact hu

variable [∀ i j, StandardBorelSpace (X i j)]

theorem record_transcript {T : RoundHorizon} (h : IsRecordPrivate (Q.historyKernel T) ρ) :
    IsRecordTranscript (Q.historyKernel T) ρ :=
  ⟨h,fun μ _ => Q.history_posterior μ T⟩

theorem stopped_record_transcript (hs : Q.HistoryStops S)
    (h : IsRecordPrivate (Q.stoppedHistoryKernel S) ρ) :
    IsRecordTranscript (Q.stoppedHistoryKernel S) ρ :=
  ⟨h,fun μ _ => Q.stoppedHistory_posterior S μ hs⟩

end Records

end IndexedProtocol
end FormalDP
end
