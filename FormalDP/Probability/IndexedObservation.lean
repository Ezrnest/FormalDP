import FormalDP.Probability.CountableBorelSum
import FormalDP.Probability.IndexedTrajectory
import FormalDP.Probability.StoppedPosterior
import FormalDP.Probability.TerminalPosterior

/-!
# Public observations of a simultaneous-round protocol

The observation is the actual prefix, entire path or first public stop.
If no stop occurs, the terminal record retains the entire path.
The sample spaces can depend on both client and time.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

inductive PublicObservation (G : Type*) (Y : ℕ → Type*) [MeasurableSpace G]
    [∀ t, MeasurableSpace (Y t)] where
  | finite (t : ℕ)
  | all
  | stopped (S : IndexedStopping G Y)
  | terminal (S : IndexedStopping G Y)

namespace PublicObservation
universe u v
variable {G : Type u} {Y : ℕ → Type v} [MeasurableSpace G] [∀ t, MeasurableSpace (Y t)]

def Output : PublicObservation G Y → Type (max u v)
  | .finite t => IndexedHistory G Y t
  | .all => IndexedPath G Y
  | .stopped _ => IndexedStopping.Record G Y
  | .terminal _ => IndexedStopping.Terminal G Y

instance : (O : PublicObservation G Y) → MeasurableSpace O.Output
  | .finite t => inferInstanceAs (MeasurableSpace (IndexedHistory G Y t))
  | .all => inferInstanceAs (MeasurableSpace (IndexedPath G Y))
  | .stopped _ => inferInstanceAs (MeasurableSpace (IndexedStopping.Record G Y))
  | .terminal _ => inferInstanceAs (MeasurableSpace (IndexedStopping.Terminal G Y))

instance [StandardBorelSpace G] [∀ t, StandardBorelSpace (Y t)]
    (O : PublicObservation G Y) : StandardBorelSpace O.Output := by
  cases O with
  | finite t => exact inferInstanceAs (StandardBorelSpace (IndexedHistory G Y t))
  | all => exact inferInstanceAs (StandardBorelSpace (IndexedPath G Y))
  | stopped _ => exact inferInstanceAs (StandardBorelSpace (IndexedStopping.Record G Y))
  | terminal _ => exact inferInstanceAs (StandardBorelSpace (IndexedStopping.Terminal G Y))

/-- The record observed on a complete trajectory. -/
def read : (O : PublicObservation G Y) → IndexedPath G Y → O.Output
  | .finite t => IndexedHistory.take t
  | .all => id
  | .stopped S => S.record
  | .terminal S => S.terminal

theorem measurable_read (O : PublicObservation G Y) : Measurable O.read := by
  cases O with
  | finite t => exact IndexedHistory.measurable_take t
  | all => exact measurable_id
  | stopped S => exact S.measurable_record
  | terminal S => exact S.measurable_terminal

end PublicObservation

open HiddenProtocol (Family)
namespace IndexedProtocol

variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A
variable [Fintype ι]
local notation "View" => PublicObservation G (IndexedBatch M A)

def observe : (O : View) → Kernel Data O.Output
  | .finite t => P.publicKernel t
  | .all => P.publicPath
  | .stopped S => S.release P.publicPath
  | .terminal S => S.terminalKernel P.publicPath

instance (O : View) : IsMarkovKernel (P.observe O) := by
  cases O with
  | finite t => exact inferInstanceAs (IsMarkovKernel (P.publicKernel t))
  | all => exact inferInstanceAs (IsMarkovKernel P.publicPath)
  | stopped S => exact inferInstanceAs (IsMarkovKernel (S.release P.publicPath))
  | terminal S => exact inferInstanceAs (IsMarkovKernel (S.terminalKernel P.publicPath))

/-- Only an observation restricted to finite records requires almost sure termination. -/
def Terminates : View → Prop
  | .finite _ | .all | .terminal _ => True
  | .stopped S => ∀ x, ∀ᵐ g ∂P.publicPath x, S.terminates g

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem observe_apply (O : View) (x : Data) :
    P.observe O x = (P.publicPath x).map O.read := by
  cases O with
  | finite t => exact (P.publicPath_take x t).symm
  | all => exact Measure.map_id.symm
  | stopped S => exact S.release_apply P.publicPath x
  | terminal S => exact S.terminalKernel_apply P.publicPath x

/-- Agreement of all finite laws implies agreement of every observation. -/
theorem observe_ext {D' : ι → Type*} [∀ i, MeasurableSpace (D' i)]
    (Q : IndexedProtocol G D' H M A) (x : Data) (y : Family D')
    (he : ∀ t, P.publicAt x t = Q.publicAt y t) (O : View) :
    P.observe O x = Q.observe O y := by
  rw [P.observe_apply, Q.observe_apply,
    Q.publicPath_unique y _ (fun t => (P.publicPath_take x t).trans (he t))]

variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]

/-- Posterior factorization on the raw record, including both outcomes
of a possibly infinite stopping time. -/
theorem observe_posterior (O : View) (hs : P.Terminates O) :
    HasProductPosterior ν (P.observe O) := by
  cases O with
  | finite t => exact P.public_posterior ν t
  | all => exact P.posterior_of_prefixes ν P.publicPath (fun t x => P.publicPath_take x t)
  | stopped S =>
    exact P.stopped_posterior ν P.publicPath
      (fun t => Filter.Eventually.of_forall fun x => P.publicPath_take x t)
      S (Filter.Eventually.of_forall hs)
  | terminal S => exact P.terminal_posterior S ν

/-- A.3 stated as equality of regular conditional probabilities on
the actual output space of the mechanism. -/
theorem conditional_observation (O : View) (hs : P.Terminates O) :
    letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    ∀ᵐ g ∂(Measure.pi ν).bind (P.observe O),
      condDistrib Prod.fst Prod.snd (Measure.pi ν ⊗ₘ P.observe O) g =
        Measure.pi (fun i =>
          condDistrib (fun z => z.1 i) Prod.snd (Measure.pi ν ⊗ₘ P.observe O) g) :=
  (P.observe_posterior ν O hs).condDistrib_pi

end IndexedProtocol
end FormalDP
end
