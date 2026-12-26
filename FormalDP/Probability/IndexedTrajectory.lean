import FormalDP.Probability.MarkovTrajectory
import FormalDP.Probability.IndexedBayes

/-!
# Countably many original simultaneous rounds

Keep the raw input in each trajectory state. The public path is the
first public seed followed by the last batch of each successive
history. Almost surely all of its prefixes are the public components
of those very states.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol (Family)
open IndexedHistory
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

abbrev TrajectoryState {ι : Type*} (G : Type*) (D : ι → Type*)
    (H M : ℕ → ι → Type*) (A : ℕ → Type*) (t : ℕ) :=
  Family D × IndexedState G H M A t

local notation "Node" => TrajectoryState G D H M A

def startNode : Kernel Data (Node 0) := Kernel.id ×ₖ P.stateKernel 0

instance : IsMarkovKernel P.startNode := by unfold startNode; infer_instance

theorem startNode_apply (x : Data) :
    P.startNode x = (P.stateLaw x 0).map (Prod.mk x) := by
  rw [startNode, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, stateKernel_apply]

def advance (t : ℕ) : Kernel (Node t) (Stage (t+1)) :=
  ⟨fun z => P.stepLaw z.1 t z.2, P.measurable_stepLaw t⟩

instance (t : ℕ) : IsMarkovKernel (P.advance t) := by
  constructor
  intro z
  change IsProbabilityMeasure (P.stepLaw z.1 t z.2)
  rw [← P.stepKernel_apply]
  infer_instance

def nextNode (t : ℕ) : Kernel (Node t) (Node (t+1)) :=
  kernelWithInput (P.advance t) (fun z s => (z.1,s))
    (measurable_fst.fst.prodMk measurable_snd)

instance (t : ℕ) : IsMarkovKernel (P.nextNode t) := by
  exact ⟨fun z => inferInstanceAs (IsProbabilityMeasure ((P.advance t z).map (Prod.mk z.1)))⟩

theorem nextNode_apply (t : ℕ) (z : Node t) :
    P.nextNode t z = (P.stepLaw z.1 t z.2).map (Prod.mk z.1) := rfl

def trajectory := MarkovTrajectory.law P.startNode P.nextNode

instance : IsMarkovKernel P.trajectory := by unfold trajectory; infer_instance

theorem trajectory_state (x : Data) (t : ℕ) :
    (P.trajectory x).map (fun z => z t) = (P.stateLaw x t).map (Prod.mk x) := by
  induction t with
  | zero => exact (MarkovTrajectory.initial _ _ x).trans (P.startNode_apply x)
  | succ t ih =>
    rw [trajectory, MarkovTrajectory.next, ← trajectory, ih,
      bind_map_input _ _ measurable_prodMk_left _ (P.nextNode t).measurable,
      stateLaw, map_bind_output _ _ (P.step_measurable x t) _ measurable_prodMk_left]
    rfl

/-- Only the newest batch is read at each step. -/
def pathReadout (z : ∀ t, Node t) : IndexedPath G (IndexedBatch M A) :=
  ((z 0).2.1.1,fun t => latest (z (t+1)).2.1)

omit [Fintype ι] in
theorem measurable_pathReadout :
    Measurable (pathReadout (G := G) (D := D) (H := H) (M := M) (A := A)) :=
  (measurable_pi_apply 0).snd.fst.fst.prodMk (Measurable.of_eval fun t =>
    measurable_latest.comp (measurable_pi_apply (t+1)).snd.fst)

/-- Full path on the original public spaces. -/
def publicPath := P.trajectory.map pathReadout

instance : IsMarkovKernel P.publicPath :=
  Kernel.IsMarkovKernel.map _ measurable_pathReadout

theorem publicPath_apply (x : Data) :
    P.publicPath x = (P.trajectory x).map pathReadout :=
  Kernel.map_apply _ measurable_pathReadout x

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]

theorem previous_step (x : Data) (t : ℕ) (s : Stage t) :
    ∀ᵐ z ∂P.stepLaw x t s, previous z.1 = s.1 := by
  have hm : MeasurableSet {z : Stage (t+1) | previous z.1 = s.1} :=
    measurableSet_eq_fun (measurable_previous.comp measurable_fst) measurable_const
  have hu : Measurable (fun r => (P.response s r).map (finish s r)) :=
    (P.finishKernel t).measurable.comp measurable_prodMk_left
  rw [stepLaw,ae_iff,Measure.bind_apply (show MeasurableSet
    {z : Stage (t+1) | ¬ previous z.1 = s.1} from hm.compl) hu.aemeasurable]
  refine (lintegral_congr_ae (g := fun _ => 0)
    (Filter.Eventually.of_forall fun r => ae_iff.mp ?_)).trans lintegral_zero
  apply (ae_map_iff (measurable_finish s r).aemeasurable hm).mpr
  exact Filter.Eventually.of_forall fun a => previous_extend _ _

theorem trajectory_prefixes (x : Data) :
    ∀ᵐ z ∂P.trajectory x, ∀ t, take t (pathReadout z) = (z t).2.1 := by
  let C (t : ℕ) := {w : Node t × Node (t+1) | previous w.2.2.1 = w.1.2.1}
  have hm (t : ℕ) : MeasurableSet (C t) := measurableSet_eq_fun
    (measurable_previous.comp measurable_snd.snd.fst) measurable_fst.snd.fst
  have hc (t : ℕ) (y : Node t) : ∀ᵐ z ∂P.nextNode t y, (y,z) ∈ C t := by
    rw [nextNode_apply]
    apply (ae_map_iff measurable_prodMk_left.aemeasurable (measurable_prodMk_left (hm t))).mpr
    exact P.previous_step y.1 t y.2
  filter_upwards [MarkovTrajectory.transitions_ae P.startNode P.nextNode x C hm hc] with z hz
  intro t
  induction t with
  | zero => exact Prod.ext rfl (funext fun j => Fin.elim0 j)
  | succ t ih =>
    have he : previous (z (t+1)).2.1 = (z t).2.1 := hz t
    rw [take_succ, ih, ← he]
    exact extend_previous_latest _

theorem publicPath_take (x : Data) (t : ℕ) :
    (P.publicPath x).map (take t) = P.publicAt x t := by
  rw [publicPath_apply, Measure.map_map (measurable_take t) measurable_pathReadout]
  have he : (P.trajectory x).map (take t ∘ pathReadout) =
      (P.trajectory x).map (fun z => (z t).2.1) :=
    Measure.map_congr ((P.trajectory_prefixes x).mono fun _ hz => hz t)
  rw [he]
  have hh := congrArg (Measure.map (fun z : Node t => z.2.1)) (P.trajectory_state x t)
  rw [Measure.map_map measurable_snd.fst (measurable_pi_apply t),
    Measure.map_map measurable_snd.fst measurable_prodMk_left] at hh
  exact hh

/-- The probability law of the infinite record is determined by the
original recursive public kernels. -/
theorem publicPath_unique (x : Data) (μ : Measure (IndexedPath G (IndexedBatch M A)))
    [IsFiniteMeasure μ] (hμ : ∀ t, μ.map (take t) = P.publicAt x t) : μ = P.publicPath x := by
  letI : Nonempty G := nonempty_of_isProbabilityMeasure (P.publicLaw : Measure G)
  letI : ∀ t i, Nonempty (M t i) := P.message_nonempty x
  letI : ∀ t, Nonempty (A t) := P.response_nonempty x
  exact IndexedHistory.law_ext (MeasurableEncoding.real G)
    (fun t => MeasurableEncoding.real (IndexedBatch M A t))
    (fun t => (hμ t).trans (P.publicPath_take x t).symm)

end IndexedProtocol
end FormalDP
end
