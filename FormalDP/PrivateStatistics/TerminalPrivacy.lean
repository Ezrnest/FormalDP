import FormalDP.Probability.IndexedStop
import FormalDP.Probability.TerminalPosterior
import FormalDP.PrivateStatistics.DirectTranscript
import FormalDP.PrivateStatistics.RecordDomination

/-!
# Privacy of a public stop with a possible infinite branch

The only released information is the signalled prefix or, on a run
without a signal, the infinite path. Its exact privacy cost can be
computed from the prefixes of a protocol that fills all later slots
with fixed values.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol (Family)
open IndexedHistory IndexedStopping

variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A
variable (S : IndexedStopping G (IndexedBatch M A))
    (C : IndexedEncoding G H M A) [Fintype ι]
local notation "Full" => IndexedStopping.Terminal G (IndexedBatch M A)
local notation "CodePath" => PublicPath ℝ (Batch ι ℝ ℝ)

namespace IndexedEncoding
variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem terminalPath_divergence (a : RenyiOrder) (x y : Data) :
    renyiDivergence a ((C.terminalProtocol P S).publicPath x)
      ((C.terminalProtocol P S).publicPath y) =
      renyiDivergence a (S.terminalKernel P.publicPath x) (S.terminalKernel P.publicPath y) := by
  apply le_antisymm
  · rw [C.terminalPath,C.terminalPath]
    exact renyiDivergence_map_le a _ _ _ C.measurable_writeTerminal
  · rw [C.terminalPath_read P S x,C.terminalPath_read P S y]
    exact renyiDivergence_map_le a _ _ _ (S.measurable_readTerminal _ _)

end IndexedEncoding

namespace IndexedProtocol
variable {n : ι → ℕ} {X : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (X i j)]
    (Q : IndexedProtocol G (fun i => ∀ j, X i j) H M A) {ρ : ι → ℝ}

theorem terminal_private_of_path (h : IsRecordPrivate Q.publicPath ρ) :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ := by
  intro i x y hxy hrest a
  rw [terminalKernel_apply,terminalKernel_apply]
  exact (renyiDivergence_map_le _ _ _ _ S.measurable_terminal).trans (h i x y hxy hrest a)

/-- The finite-record readout is a function of the terminal observation
even without a termination assumption. -/
theorem stopped_private_of_terminal (h : IsRecordPrivate (S.terminalKernel Q.publicPath) ρ) :
    IsRecordPrivate (S.release Q.publicPath) ρ := by
  let r : Full → IndexedStopping.Record G (IndexedBatch M A) := Sum.elim id S.record
  have hm : Measurable r := measurable_id.sumElim S.measurable_record
  have he : r ∘ S.terminal = S.record := by
    funext g
    by_cases hg : S.terminates g
    · rw [Function.comp_apply,S.terminal_of_stop hg]; rfl
    · rw [Function.comp_apply,S.terminal_of_never hg]; rfl
  intro i x y hxy hrest a
  have hu := (renyiDivergence_map_le a _ _ _ hm).trans (h i x y hxy hrest a)
  rw [terminalKernel_apply,terminalKernel_apply,Measure.map_map hm S.measurable_terminal,
    Measure.map_map hm S.measurable_terminal,he,← release_apply,← release_apply] at hu
  exact hu

/-- The last recorded prefix contains its signal. A never-signalling
path also has index zero in the finite readout, but fails this test.
Sample privacy transfers both almost-sure events from a single input
law to every deterministic data set. -/
theorem uniform_stop_event (μ : Measure (RecordData X)) [NeZero μ]
    (hp : IsRecordPrivate (S.release Q.publicPath) ρ) {c : Prop}
    (ht : ∀ᵐ g ∂μ.bind Q.publicPath, S.terminates g ↔ c) :
    ∀ x, ∀ᵐ g ∂Q.publicPath x, S.terminates g ↔ c := by
  let p := fun r : IndexedStopping.Record G (IndexedBatch M A) => (r.2 ∈ S.signal r.1 ↔ c)
  have he (g) : p (S.record g) ↔ (S.terminates g ↔ c) :=
    iff_congr ⟨fun h => ⟨S.time g,h⟩,fun h => (S.first_signal h).1⟩ Iff.rfl
  have hm : MeasurableSet {r | p r} := by
    refine MeasurableSet.iff ?_ (measurableSet_setOf.mpr measurable_const)
    exact MeasurableSpace.measurableSet_iInf.mpr fun t => S.measurable t
  have hx (x) : (∀ᵐ r ∂S.release Q.publicPath x, p r) ↔
      (∀ᵐ g ∂Q.publicPath x, S.terminates g ↔ c) := by
    rw [release_apply,ae_map_iff S.measurable_record.aemeasurable hm]
    exact Filter.eventually_congr (Filter.Eventually.of_forall he)
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_bind Q.publicPath.measurable.aemeasurable ht).exists
  exact fun x => (hx x).mp ((hp.absolutelyContinuous x y).ae_le ((hx y).mpr hy))

theorem terminates_of_private (μ : Measure (RecordData X)) [NeZero μ]
    (hp : IsRecordPrivate (S.release Q.publicPath) ρ)
    (ht : ∀ᵐ g ∂μ.bind Q.publicPath, S.terminates g) :
    Q.Terminates (.stopped S) := by
  have hu := Q.uniform_stop_event S μ hp (c := True) (by simpa using ht)
  simpa [Terminates] using hu

theorem terminal_private_iff_stopped (hs : ∀ x, ∀ᵐ g ∂Q.publicPath x, S.terminates g) :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ ↔
      IsRecordPrivate (S.release Q.publicPath) ρ := by
  refine ⟨Q.stopped_private_of_terminal S,?_⟩
  intro h i x y hxy hrest a
  rw [S.terminalKernel_of_stop _ x (hs x),S.terminalKernel_of_stop _ y (hs y)]
  exact (renyiDivergence_map_le _ _ _ _ measurable_inl).trans (h i x y hxy hrest a)

theorem terminal_private_iff_path (hs : ∀ x, ∀ᵐ g ∂Q.publicPath x, ¬S.terminates g) :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ ↔ IsRecordPrivate Q.publicPath ρ := by
  refine ⟨?_, Q.terminal_private_of_path S⟩
  intro h i x y hxy hrest a
  have hu := h i x y hxy hrest a
  obtain ⟨g⟩ := nonempty_of_isProbabilityMeasure (Q.publicPath x)
  let r : Full → IndexedPath G (IndexedBatch M A) := Sum.elim (fun _ => g) id
  have hm : Measurable r := measurable_const.sumElim measurable_id
  have ha := (renyiDivergence_map_le a _ _ _ hm).trans hu
  rw [S.terminalKernel_of_never _ x (hs x),S.terminalKernel_of_never _ y (hs y),
    Measure.map_map hm measurable_inr, Measure.map_map hm measurable_inr,
    show r ∘ Sum.inr = id from rfl, Measure.map_id, Measure.map_id] at ha
  exact ha

/-- Finite and tagged observations have the same privacy criterion as
soon as there is almost-sure stopping under one sampling law. -/
theorem terminal_private_iff_stopped_of_ae (μ : Measure (RecordData X)) [NeZero μ]
    (ht : ∀ᵐ g ∂μ.bind Q.publicPath, S.terminates g) :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ ↔
      IsRecordPrivate (S.release Q.publicPath) ρ :=
  ⟨Q.stopped_private_of_terminal S, fun h =>
    (Q.terminal_private_iff_stopped S (Q.terminates_of_private S μ h ht)).mpr h⟩

/-- The never-stopping case only needs one sampling law as well. -/
theorem terminal_private_iff_path_of_ae (μ : Measure (RecordData X)) [NeZero μ]
    (ht : ∀ᵐ g ∂μ.bind Q.publicPath, ¬S.terminates g) :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ ↔ IsRecordPrivate Q.publicPath ρ := by
  refine ⟨fun h => ?_,Q.terminal_private_of_path S⟩
  have hu := Q.uniform_stop_event S μ (Q.stopped_private_of_terminal S h) (c := False)
    (by simpa using ht)
  exact (Q.terminal_private_iff_path S (by simpa using hu)).mp h

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem terminal_private_iff :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ ↔
      IsRecordPrivate (C.terminalProtocol Q S).publicPath ρ := by
  simp only [IsRecordPrivate,C.terminalPath_divergence]

theorem terminal_private_iff_prefixes :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ ↔
      ∀ t, IsRecordPrivate ((C.terminalProtocol Q S).publicKernel t) ρ :=
  (Q.terminal_private_iff S C).trans (C.terminalProtocol Q S).publicPath_private_iff

theorem terminal_direct_transcript [∀ t i, StandardBorelSpace (H t i)]
    [∀ i j, StandardBorelSpace (X i j)]
    (hp : IsRecordPrivate (S.terminalKernel Q.publicPath) ρ) :
    IsRecordTranscript (S.terminalKernel Q.publicPath) ρ :=
  ⟨hp, fun ν _ => Q.terminal_posterior S ν⟩

variable (w : ∀ t, IndexedBatch M A t) (u : ∀ t, Family (H t))

/-- The path of the stopped protocol has the same divergence as the
original terminal observation, including the branch of infinite length. -/
theorem stopped_path_divergence (a : RenyiOrder) (x y : Data) :
    renyiDivergence a ((P.stopped S w u).publicPath x) ((P.stopped S w u).publicPath y) =
      renyiDivergence a (S.terminalKernel P.publicPath x) (S.terminalKernel P.publicPath y) := by
  apply le_antisymm
  · rw [P.stopped_readout, P.stopped_readout]
    exact renyiDivergence_map_le a _ _ _ (measurable_fill _)
  · rw [← P.stopped_terminal S w u x, ← P.stopped_terminal S w u y,
      terminalKernel_apply, terminalKernel_apply]
    exact renyiDivergence_map_le a _ _ _ S.measurable_terminal

/-- Only the *visible* finite prefixes enter the supremum. The unmasked
protocol can even disclose the entire sample after a stop. -/
theorem terminal_divergence (a : RenyiOrder) (x y : Data) :
    renyiDivergence a (S.terminalKernel P.publicPath x) (S.terminalKernel P.publicPath y) =
      ⨆ t, renyiDivergence a ((P.publicAt x t).map (S.mask w t))
        ((P.publicAt y t).map (S.mask w t)) := by
  obtain ⟨u⟩ : Nonempty (∀ t, Family (H t)) :=
    ⟨fun t i => Classical.choice (P.state_nonempty x t i)⟩
  rw [← P.stopped_path_divergence S w u, publicPath_divergence]
  exact iSup_congr fun t => by rw [publicKernel_apply, publicKernel_apply, stopped_publicAt,
    stopped_publicAt]

theorem terminal_private_iff_masked :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ ↔
      ∀ t, IsRecordPrivate ((Q.publicKernel t).map (S.mask w t)) ρ := by
  constructor
  · intro h t i x y hxy hrest a
    have hu := h i x y hxy hrest a
    rw [Q.terminal_divergence S w] at hu
    rw [Kernel.map_apply _ (S.measurable_mask w t),Kernel.map_apply _ (S.measurable_mask w t)]
    exact (le_iSup _ t).trans hu
  · intro h i x y hxy hrest a
    rw [Q.terminal_divergence S w]
    refine iSup_le fun t => ?_
    have ht := h t i x y hxy hrest a
    rw [Kernel.map_apply _ (S.measurable_mask w t),Kernel.map_apply _ (S.measurable_mask w t)] at ht
    exact ht

theorem terminal_private_iff_stopped_path :
    IsRecordPrivate (S.terminalKernel Q.publicPath) ρ ↔
      IsRecordPrivate (Q.stopped S w u).publicPath ρ := by
  simp only [IsRecordPrivate,Q.stopped_path_divergence]

end IndexedProtocol
end FormalDP
end
