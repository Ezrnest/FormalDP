import FormalDP.Probability.ConditionalTransport
import FormalDP.PrivateStatistics.StoppedFederation
import FormalDP.PrivateStatistics.ProtocolHorizon

/-!
# Posterior factorization at a public stopping time

The observed experiment contains the stopping time and exactly the
messages released up to that time. Conditional laws are identified
under the true marginal on finite records, including time zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [DecidableEq ι] {G : Type*} [MeasurableSpace G]
    {X H : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)]
    {n : ι → ℕ}
local notation "Data" => Family (fun i => Dataset (X i) (n i))

namespace RoundProtocol
variable [Nonempty ι] {M A : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
local notation "Hist" => History G (Batch ι M A)
local notation "Path" => PublicPath G (Batch ι M A)
local notation "Full" => PublicPath G (ι × M × A)

local notation "Record" => PublicStopping.Record G (Batch ι M A)
variable (S : PublicStopping G (Batch ι M A)) (c : Family H)

/-- Mixtures over arbitrary input laws preserve almost sure termination. -/
theorem stops_bind (h : P.Stops S) (μ : Measure Data) :
    ∀ᵐ g ∂μ.bind P.pathKernel, S.terminates g := by
  rw [ae_iff]
  change μ.bind P.pathKernel {g | S.terminates g}ᶜ = 0
  rw [Measure.bind_apply S.measurable_terminates.compl
    (Kernel.measurable _).aemeasurable]
  trans ∫⁻ _ : Data, (0 : ℝ≥0∞) ∂μ
  · exact lintegral_congr_ae (Filter.Eventually.of_forall fun x => ae_iff.mp (h x))
  · exact lintegral_zero

/-- The first coordinate is the original public seed. Comparing only
the message streams avoids any separation assumption on its space. -/
theorem pad_record_ae (h : P.Stops S) (μ : Measure Data) :
    ∀ᵐ g ∂μ.bind (P.stopped S c).pathKernel, PublicStopping.pad P.emptyRound (S.record g) = g := by
  have hm : μ.bind (P.stopped S c).pathKernel =
      (μ.bind P.pathKernel).map (S.maskPath P.emptyRound) := by
    rw [map_bind_output _ _ (Kernel.measurable _) _ (S.measurable_maskPath _)]
    exact congrArg (Measure.bind μ) (funext fun x => P.masked_path S c x)
  rw [hm]
  have hs : MeasurableSet {g : Path | PublicStopping.pad P.emptyRound (S.record g) = g} := by
    have he : {g : Path | PublicStopping.pad P.emptyRound (S.record g) = g} =
        {g : Path | (PublicStopping.pad P.emptyRound (S.record g)).2 = g.2} := by
      ext g
      exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
    rw [he]
    exact measurableSet_eq_fun
      (measurable_snd.comp ((PublicStopping.measurable_pad _).comp S.measurable_record))
      measurable_snd
  rw [ae_map_iff (S.measurable_maskPath _).aemeasurable hs]
  filter_upwards [P.stops_bind S h μ] with g hg
  rw [S.record_maskPath, S.pad_record _ hg]

local notation "Sample" =>
  FederatedProtocol.ExperimentSpace G (fun _ => RoundHorizon.Randomness
    (RoundLayout.offset (layout (P.stopped S c))) RoundHorizon.all) X n

def stoppedObserve : Sample → Record :=
  S.record ∘ (P.stopped S c).observeOutput .all

theorem measurable_stoppedObserve : Measurable (P.stoppedObserve S c) :=
  S.measurable_record.comp ((P.stopped S c).measurable_observeOutput .all)

variable (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]

theorem stoppedObserve_law :
    (Measure.pi ν).bind (P.stoppedKernel S) =
      ((Measure.pi ν).prod ((P.stopped S c).implementation .all).seedLaw).map
        (P.stoppedObserve S c) := by
  rw [P.stopped_bind S c]
  change ((Measure.pi ν).bind ((P.stopped S c).releaseKernel .all)).map S.record = _
  rw [(P.stopped S c).observeOutput_law ν .all]
  exact Measure.map_map S.measurable_record ((P.stopped S c).measurable_observeOutput .all)

theorem condExp_stoppedObserve (h : P.Stops S) {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] (f : Sample → B) :
    let R := (Measure.pi ν).prod ((P.stopped S c).implementation .all).seedLaw
    R[f | MeasurableSpace.comap (P.stoppedObserve S c) inferInstance] =ᵐ[R]
      R[f | MeasurableSpace.comap ((P.stopped S c).implementation .all).fullTranscript
        inferInstance] := by
  refine Filter.EventuallyEq.trans ?_ ((P.stopped S c).condExp_observeOutput ν .all f)
  refine condExp_of_recover_ae _ _ ((P.stopped S c).measurable_observeOutput .all)
    _ (PublicStopping.measurable_pad P.emptyRound) _ S.measurable_record ?_ f
  rw [← (P.stopped S c).observeOutput_law ν .all]
  exact P.pad_record_ae S c h (Measure.pi ν)

/-- A.3 on the sigma type of length-indexed public histories. -/
theorem stopped_posteriorLaw_pi [∀ i, StandardBorelSpace (X i)] (h : P.Stops S) :
    letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    let R := (Measure.pi ν).prod ((P.stopped S c).implementation .all).seedLaw
    ∀ᵐ g ∂(Measure.pi ν).bind (P.stoppedKernel S),
      condDistrib (fun z : Sample => z.1) (P.stoppedObserve S c) R g =
      Measure.pi (fun i => condDistrib (fun z : Sample => z.1 i) (P.stoppedObserve S c) R g) := by
  letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  rw [P.stoppedObserve_law S c ν]
  apply PublicTranscript.PosteriorFactors.condDistrib_pi (X := fun z : Sample => z.1)
    _ (P.measurable_stoppedObserve S c) measurable_fst
  intro E hE
  refine (P.condExp_stoppedObserve S c ν h _).trans
    (((((P.stopped S c).implementation .all).data_independence_and_posterior ν).2 E hE).trans ?_)
  filter_upwards [ae_all_iff.mpr (fun i => P.condExp_stoppedObserve S c ν h
    (PublicTranscript.eventIndicator (E i)))] with z hz
  exact Finset.prod_congr rfl fun i _ => (hz i).symm

end RoundProtocol
end FormalDP
end
