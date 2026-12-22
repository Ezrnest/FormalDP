import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RoundDerivatives
import FormalDP.Papers.FederatedVanTrees.Allocation.ScalarFunctional
import FormalDP.Statistics.VanTrees.TestChannel

/-!
# Independent record kernels with scores on bounded tests

A record kernel and a jointly measurable score field suffice to define
the allocation problem. The only differentiability assumption is local
to the positive set of the prior. No density is required for constructing
the joint experiment or its projected information.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol

structure ScoreSample (p : ℕ) {ι : Type*} (X : ι → Type*) [∀ i, MeasurableSpace (X i)]
    (n : ι → ℕ) where
  record : (i : ι) → Fin (n i) → Kernel (E p) (X i)
  [markov : ∀ i j, IsMarkovKernel (record i j)]
  score : ∀ θ i j, Score (record i j θ) p
  measurable : ∀ i j, Measurable (fun z : E p × X i => (score z.1 i j).toFun z.2)

attribute [instance] ScoreSample.markov

namespace ScoreSample
variable {p d : ℕ} {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} (F : ScoreSample p X n)

def law (θ : E p) (i : ι) : Measure (Dataset (X i) (n i)) :=
  Measure.pi (fun j => F.record i j θ)

instance (θ : E p) (i : ι) : IsProbabilityMeasure (F.law θ i) := by
  unfold law
  infer_instance

def siteScore (θ : E p) (i : ι) : Score (F.law θ i) p :=
  independentScore (fun j => F.record i j θ) (F.score θ i)

def input : Kernel (E p) ((i : ι) → Dataset (X i) (n i)) :=
  ⟨fun θ => Measure.pi (F.law θ),
    measurable_pi_probability F.law fun i => measurable_pi_probability
      (fun θ j => F.record i j θ) (fun j => (F.record i j).measurable)⟩

instance : IsMarkovKernel F.input :=
  ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (Measure.pi (F.law θ)))⟩

def inputScore (θ : E p) : Score (F.input θ) p :=
  independentScore (F.law θ) (F.siteScore θ)

theorem measurable_inputScore :
    Measurable (fun z : E p × ((i : ι) → Dataset (X i) (n i)) =>
      (F.inputScore z.1).toFun z.2) := by
  change Measurable (fun z : E p × ((i : ι) → Dataset (X i) (n i)) =>
    ∑ i, ∑ j : Fin (n i), (F.score z.1 i j).toFun (z.2 i j))
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (F.measurable i j).comp (measurable_fst.prodMk
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))

/-- The derivative hypothesis is imposed separately on every record. -/
def Regular (q : E p → ℝ≥0) : Prop :=
  ∀ θ, q θ ≠ 0 → ∀ i j, HasTestScoreAt (F.record i j) θ (F.score θ i j)

theorem input_derivative (q : E p → ℝ≥0) (h : F.Regular q) (θ) (hθ : q θ ≠ 0) :
    HasTestScoreAt F.input θ (F.inputScore θ) :=
  HasTestScoreAt.independent (fun i x => F.law x i) (F.siteScore θ) fun i =>
    HasTestScoreAt.independent (fun j => F.record i j) (F.score θ i) (h θ hθ i)

variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (hρ : ∀ i, 0 ≤ ρ i)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))
variable (hi : ∀ i, Integrable (fun θ => ‖fisherInformation (F.siteScore θ i)‖)
    (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))

def problem : AllocationData (E p) ι p :=
  FederatedProtocol.allocationProblem F.record F.score q hc hI F.measurable hρ hi

include hi in
omit [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))] in
theorem input_integrable :
    Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (F.inputScore θ)))) πq := by
  have he (θ) : operatorMatrix p (fisherInformation (F.inputScore θ)) =
      ∑ i, FederatedProtocol.clientFisher (fun i j => F.record i j θ) (F.score θ) i := by
    change operatorMatrix p (fisherInformation (independentScore (F.law θ) (F.siteScore θ))) = _
    rw [independentScore_fisher, map_sum]
    rfl
  simp_rw [he, Matrix.trace_sum]
  apply integrable_finsetSum
  intro i _
  have hm := FederatedProtocol.clientFisher_stronglyMeasurable F.record F.score F.measurable i
  exact (Matrix.traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap.integrable_comp
    ((integrable_norm_iff hm.aestronglyMeasurable).mp
      (FederatedProtocol.integrable_clientFisher F.record F.score F.measurable πq hi i))

end ScoreSample

section
variable {p : ℕ} {ι W : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace W]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    (K : Kernel (∀ i, Dataset (X i) (n i)) W) [IsMarkovKernel K]

namespace Transcript

/-- The actual public release selects the canonical allocation for every parameter. -/
def scoreAllocation (F : ScoreSample p X n) (θ : E p) :=
  siteAllocation K (fun i j => F.record i j θ) (F.score θ)

end Transcript

namespace IsPrivateTranscript

variable {K} [MeasurableSpace.CountablyGenerated W]
variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (hρ : ∀ i, 0 ≤ ρ i)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))
variable (hK : IsPrivateTranscript K ρ) (F : ScoreSample p X n)
variable (hi : ∀ i, Integrable (fun θ => ‖fisherInformation (F.siteScore θ i)‖)
    (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))

include hK in
/-- The public transcript gives a feasible allocation before using
any differentiability properties of the experiment. -/
theorem scoreAllocation_spec :
    let D := F.problem q hc hI hρ hi
    Transcript.scoreAllocation K F ∈ D.feasible ∧
      D.total (Transcript.scoreAllocation K F) = Jπ + averageFisherMatrix (K ∘ₖ F.input) πq
        (fun θ => kernelScore (F.inputScore θ) K) := by
  intro D
  have ha (θ : E p) := hK.matrix_allocation (fun i j => F.record i j θ) (F.score θ) hρ
  constructor
  · intro i
    exact ⟨Transcript.siteAllocation_stronglyMeasurable K F.record F.score F.measurable i,
      fun θ => (ha θ).2 i⟩
  · have he (θ : E p) : allocatedFisher D.J (Transcript.scoreAllocation K F) θ =
        operatorMatrix p (fisherInformation (kernelScore (F.inputScore θ) K)) :=
      (ha θ).1.symm
    unfold AllocationData.total allocationInformation
    simp_rw [he]
    rfl

end IsPrivateTranscript
end

namespace RoundProtocol
variable {p d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace G] [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A) {T : RoundHorizon}
local notation "Hist" => RoundHorizon.Output G (Batch ι M A) T
variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (hρ : ∀ i, 0 ≤ ρ i)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))
variable (hP : P.IsPrivate T ρ) (F : ScoreSample p X n)
variable (hi : ∀ i, Integrable (fun θ => ‖fisherInformation (F.siteScore θ i)‖)
    (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))

def scoreAllocation (T : RoundHorizon) (θ : E p) :=
  Transcript.scoreAllocation (P.releaseKernel T) F θ

include hP in
/-- The public transcript gives a feasible allocation before using
any differentiability properties of the experiment. -/
theorem scoreAllocation_spec :
    let D := F.problem q hc hI hρ hi
    P.scoreAllocation F T ∈ D.feasible ∧
      D.total (P.scoreAllocation F T) = Jπ + averageFisherMatrix (P.releaseKernel T ∘ₖ F.input) πq
        (fun θ => kernelScore (F.inputScore θ) (P.releaseKernel T)) :=
  (P.private_transcript hP).scoreAllocation_spec q hc hI hρ F hi

end RoundProtocol
end FormalDP
end
