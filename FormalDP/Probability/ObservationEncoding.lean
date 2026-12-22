import FormalDP.Probability.IndexedObservation
import FormalDP.Probability.IndexedEncoding

/-!
# Encoding public records on the direct protocol model

For a fixed original database, recoding all auxiliary variables
preserves the law of the whole path and commutes with the observation.
The same representation can therefore be used for every loss function.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol (Family)
open IndexedHistory

variable {G G' Z : Type*} {Y : ℕ → Type*} [MeasurableSpace G] [MeasurableSpace G']
    [MeasurableSpace Z] [∀ t, MeasurableSpace (Y t)]
    (e : MeasurableEncoding G G') (c : ∀ t, MeasurableEncoding (Y t) Z)

namespace IndexedStopping
variable (S : IndexedStopping G Y)

/-- Apply the same decision to the decoded history. -/
def recode : IndexedStopping G' (fun _ => Z) where
  signal := (S.encoded e c).signal
  measurable := (S.encoded e c).measurable

theorem recode_terminates (g : IndexedPath G Y) :
    (S.recode e c).terminates ((path e c).encode g) ↔ S.terminates g :=
  exists_congr fun t => S.signal_iff e c g t

theorem recode_time (g : IndexedPath G Y) :
    (S.recode e c).time ((path e c).encode g) = S.time g :=
  congrArg sInf (Set.ext fun t => S.signal_iff e c g t)

end IndexedStopping

namespace PublicObservation

def recode : PublicObservation G Y → PublicObservation G' (fun _ => Z)
  | .finite t => .finite t
  | .all => .all
  | .stopped S => .stopped (S.recode e c)
  | .terminal S => .terminal (S.recode e c)

def encoding : (O : PublicObservation G Y) → MeasurableEncoding O.Output (O.recode e c).Output
  | .finite t => IndexedHistory.encoding e c t
  | .all => path e c
  | .stopped _ => IndexedStopping.records e c
  | .terminal _ => (IndexedStopping.records e c).sum (path e c)

theorem read_encode (O : PublicObservation G Y) (g : IndexedPath G Y) :
    (O.recode e c).read ((path e c).encode g) = (O.encoding e c).encode (O.read g) := by
  cases O with
  | finite _ | all => rfl
  | stopped S =>
    change (S.recode e c).record ((path e c).encode g) = (IndexedStopping.records e c).encode (S.record g)
    rw [IndexedStopping.record,S.recode_time]
    rfl
  | terminal S =>
    change (S.recode e c).terminal ((path e c).encode g) =
      Sum.map (IndexedStopping.records e c).encode (path e c).encode (S.terminal g)
    by_cases hg : S.terminates g
    · rw [(S.recode e c).terminal_of_stop ((S.recode_terminates e c g).mpr hg),
        S.terminal_of_stop hg, IndexedStopping.record, S.recode_time]
      rfl
    · rw [(S.recode e c).terminal_of_never (mt (S.recode_terminates e c g).mp hg),
        S.terminal_of_never hg]
      rfl

end PublicObservation

namespace IndexedEncoding
variable {ι : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
variable (E : IndexedEncoding G H M A) [Fintype ι]
local notation "View" => PublicObservation G (IndexedBatch M A)

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

theorem publicPath (x : Data) :
    (E.protocol P).asIndexed.publicPath x = (P.publicPath x).map E.path.encode := by
  symm
  apply (E.protocol P).asIndexed.publicPath_unique x
  intro t
  rw [(E.protocol P).asIndexed_publicAt, E.publicAt, ← P.publicPath_take,
    Measure.map_map (measurable_take _) E.path.measurable_encode,
    Measure.map_map (E.history t).measurable_encode (measurable_take _)]
  rfl

theorem observe (O : View) (x : Data) :
    (E.protocol P).asIndexed.observe (O.recode E.initial E.batch) x =
      (P.observe O x).map (O.encoding E.initial E.batch).encode := by
  rw [(E.protocol P).asIndexed.observe_apply, P.observe_apply, E.publicPath, Measure.map_map
    (PublicObservation.measurable_read _) E.path.measurable_encode,
    Measure.map_map (O.encoding E.initial E.batch).measurable_encode O.measurable_read]
  exact congrArg (Measure.map · (P.publicPath x)) (funext (O.read_encode E.initial E.batch))

theorem terminates_iff (O : View) :
    (E.protocol P).asIndexed.Terminates (O.recode E.initial E.batch) ↔ P.Terminates O := by
  cases O with
  | finite _ | all | terminal _ => exact Iff.rfl
  | stopped S =>
    let T := S.recode E.initial E.batch
    change (∀ x, ∀ᵐ g ∂(E.protocol P).asIndexed.publicPath x, T.terminates g) ↔
      (∀ x, ∀ᵐ g ∂P.publicPath x, S.terminates g)
    refine forall_congr' fun x => ?_
    rw [E.publicPath,ae_map_iff E.path.measurable_encode.aemeasurable T.measurable_terminates]
    exact Filter.eventually_congr (Filter.Eventually.of_forall (S.recode_terminates E.initial E.batch))

theorem bind_observe (O : View) (μ : Measure Data) :
    μ.bind ((E.protocol P).asIndexed.observe (O.recode E.initial E.batch)) =
      (μ.bind (P.observe O)).map (O.encoding E.initial E.batch).encode := by
  rw [map_bind_output _ _ (Kernel.measurable _) _ (O.encoding E.initial E.batch).measurable_encode]
  exact congrArg μ.bind (funext (E.observe P O))

theorem loss_observe (O : View) (μ : Measure Data) (l : O.Output → ℝ≥0∞) (hl : Measurable l) :
    (∫⁻ g, l ((O.encoding E.initial E.batch).decode g)
      ∂μ.bind ((E.protocol P).asIndexed.observe (O.recode E.initial E.batch))) = ∫⁻ g, l g ∂μ.bind (P.observe O) := by
  let a := O.encoding E.initial E.batch
  rw [E.bind_observe]
  refine (lintegral_map (hl.comp a.measurable_decode) a.measurable_encode).trans ?_
  exact lintegral_congr fun g => congrArg l (a.leftInverse g)

end IndexedEncoding
end FormalDP
end
