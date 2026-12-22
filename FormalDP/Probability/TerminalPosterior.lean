import FormalDP.Probability.TerminalHistory
import FormalDP.Probability.IndexedTrajectory
import FormalDP.Probability.IndexedEncoding

/-!
# Posterior factorization when the number of rounds can be infinite

Use deterministic public padding after the first signal. The padded
protocol and the terminal observation determine one another on every
realized history, including runs without a signal.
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

def terminalProtocol :=
  ((C.protocol P).stopped (S.encoded C.initial C.batch) (fun _ => 0)).asIndexed

def writeTerminal : Full → CodePath := padTerminal C.initial C.batch (fun _ => 0,0)

omit [Fintype ι] in
theorem measurable_writeTerminal : Measurable C.writeTerminal :=
  measurable_padTerminal _ _ _

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem terminalPath (x : Data) :
    (C.terminalProtocol P S).publicPath x =
      (S.terminalKernel P.publicPath x).map C.writeTerminal := by
  let T := S.encoded C.initial C.batch
  let z := (C.protocol P).emptyRound
  have he : C.writeTerminal ∘ S.terminal = T.maskPath z ∘ C.path.encode :=
    funext (S.padTerminal_terminal C.initial C.batch z)
  rw [terminalKernel_apply,Measure.map_map C.measurable_writeTerminal S.measurable_terminal,
    he,← Measure.map_map (T.measurable_maskPath z) C.path.measurable_encode]
  symm
  apply (C.terminalProtocol P S).publicPath_unique x
  intro t
  rw [terminalProtocol,RoundProtocol.asIndexed_publicAt,RoundProtocol.stopped_publicAt,C.publicAt,
    ← P.publicPath_take,Measure.map_map (measurable_take _) (T.measurable_maskPath _),
    Measure.map_map (C.history t).measurable_encode (measurable_take _)]
  rw [Measure.map_map ((measurable_take _).comp (T.measurable_maskPath _)) C.path.measurable_encode,
    Measure.map_map (PublicStopping.measurable_mask _ _ _) ((C.history t).measurable_encode.comp
      (measurable_take _))]
  rfl


theorem terminalPath_read (x : Data) :
    S.terminalKernel P.publicPath x =
      ((C.terminalProtocol P S).publicPath x).map (S.readTerminal C.initial C.batch) := by
  rw [C.terminalPath,terminalKernel_apply,Measure.map_map C.measurable_writeTerminal
    S.measurable_terminal,Measure.map_map (S.measurable_readTerminal C.initial C.batch)
    (C.measurable_writeTerminal.comp S.measurable_terminal)]
  exact congrArg (Measure.map · (P.publicPath x))
    (funext fun g => (S.readTerminal_pad C.initial C.batch (fun _ => 0,0) g).symm)

theorem bind_terminalPath (μ : Measure Data) :
    μ.bind (C.terminalProtocol P S).publicPath =
      (μ.bind P.publicPath).map (C.writeTerminal ∘ S.terminal) := by
  rw [map_bind_output _ _ P.publicPath.measurable _
    (C.measurable_writeTerminal.comp S.measurable_terminal)]
  apply congrArg μ.bind
  funext x
  rw [C.terminalPath,terminalKernel_apply,Measure.map_map C.measurable_writeTerminal
    S.measurable_terminal]

theorem bind_terminalPath_read (μ : Measure Data) :
    μ.bind (S.terminalKernel P.publicPath) =
      (μ.bind (C.terminalProtocol P S).publicPath).map (S.readTerminal C.initial C.batch) := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (S.measurable_readTerminal _ _)]
  exact congrArg μ.bind (funext (C.terminalPath_read P S))

theorem terminalPath_loss (μ : Measure Data) (l : Full → ℝ≥0∞) (hl : Measurable l) :
    (∫⁻ g, l (S.readTerminal C.initial C.batch g)
        ∂μ.bind (C.terminalProtocol P S).publicPath) =
      ∫⁻ g, l g ∂μ.bind (S.terminalKernel P.publicPath) := by
  rw [C.bind_terminalPath_read P S,lintegral_map hl (S.measurable_readTerminal _ _)]

theorem recover_terminalPath (μ : Measure Data) :
    ∀ᵐ g ∂μ.bind (C.terminalProtocol P S).publicPath,
      C.writeTerminal (S.readTerminal C.initial C.batch g) = g := by
  rw [C.bind_terminalPath]
  apply (ae_map_iff (C.measurable_writeTerminal.comp S.measurable_terminal).aemeasurable
    (measurableSet_eq_fun
      (C.measurable_writeTerminal.comp (S.measurable_readTerminal _ _)) measurable_id)).mpr
  exact Filter.Eventually.of_forall fun g => congrArg C.writeTerminal
    (S.readTerminal_pad C.initial C.batch (fun _ => 0,0) g)

end IndexedEncoding
namespace IndexedProtocol

variable [StandardBorelSpace G] [∀ t, StandardBorelSpace (A t)]
variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)]
variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]

/-- A.3 for a public time in the extended natural numbers. The event
of infinite communication is part of the observed record. -/
theorem terminal_posterior :
    HasProductPosterior ν (S.terminalKernel P.publicPath) := by
  let x := fun i => Classical.choice (nonempty_of_isProbabilityMeasure (ν i))
  letI := P.state_nonempty x
  letI := P.message_nonempty x
  letI := P.response_nonempty x
  let e := P.realEncoding
  let Q := e.terminalProtocol P S
  have hh := Q.posterior_of_prefixes ν Q.publicPath (fun t x => Q.publicPath_take x t)
  refine hh.readout _ _ (S.measurable_readTerminal e.initial e.batch) _
    e.measurable_writeTerminal ?_ (e.recover_terminalPath P S _)
  ext1 z
  rw [Kernel.map_apply _ (S.measurable_readTerminal _ _)]
  exact e.terminalPath_read P S z

end IndexedProtocol
end FormalDP
end
