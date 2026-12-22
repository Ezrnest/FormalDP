import FormalDP.Probability.IndexedTrajectory
import FormalDP.Probability.StoppedPosterior

/-!
# Private states on the same population trajectory

Realize the initial data, all private states and the whole public
record on a common probability space. At each deterministic time the
public prefix and the tagged private pairs have the joint distribution
from the local posterior recursion.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol (Family)
open IndexedHistory IndexedStopping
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
local notation "Loc" => IndexedPrivate D H
local notation "Node" => TrajectoryState G D H M A
local notation "Path" => IndexedPath G (IndexedBatch M A)
local notation "Run" => Family D × Family (TrajectoryState G D H M A)
variable [Fintype ι]
variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]

def trajectoryJoint := Measure.pi ν ⊗ₘ P.trajectory

instance : IsProbabilityMeasure (P.trajectoryJoint ν) := by
  unfold trajectoryJoint
  infer_instance

abbrev Tagged {ι : Type*} (D : ι → Type*) (H : ℕ → ι → Type*) (i : ι) :=
  Σ t, D i × H t i

local notation "Tuple" => Family (Tagged D H)

def trajectoryPublic (z : Run) : Path := pathReadout z.2
def trajectoryAt (t : ℕ) (z : Run) : Data × Stage t := (z.1,(z.2 t).2)
def tag (t : ℕ) (q : Loc t) : Tuple := fun i => ⟨t,q i⟩
def trajectoryPrivate (t : ℕ) (z : Run) : Tuple := tag t (privatePart (trajectoryAt t z))

omit [Fintype ι] in
theorem measurable_trajectoryPublic :
    Measurable (trajectoryPublic (D := D) (G := G) (H := H) (M := M) (A := A)) :=
  measurable_pathReadout.comp measurable_snd

omit [Fintype ι] in
theorem measurable_trajectoryAt (t : ℕ) :
    Measurable (trajectoryAt (D := D) (G := G) (H := H) (M := M) (A := A) t) :=
  measurable_fst.prodMk (((measurable_pi_apply t).comp measurable_snd).snd)

omit [Fintype ι] in
theorem measurable_tag (t : ℕ) :
    Measurable (tag (D := D) (H := H) t) :=
  measurable_pi_lambda _ fun i => (measurable_sigmaMk t).comp (measurable_pi_apply i)

omit [Fintype ι] in
theorem measurable_trajectoryPrivate (t : ℕ) :
    Measurable (trajectoryPrivate (D := D) (G := G) (H := H) (M := M) (A := A) t) :=
  (measurable_tag t).comp ((measurable_privatePart t).comp (measurable_trajectoryAt t))

theorem trajectoryJoint_at (t : ℕ) :
    (P.trajectoryJoint ν).map (trajectoryAt t) = P.stateJoint ν t := by
  let f (z : ∀ s, Node s) := (z t).2
  have hf : Measurable f := (measurable_pi_apply t).snd
  have he : P.trajectory.map f = P.stateKernel t := by
    ext1 x
    have hu := congrArg (Measure.map Prod.snd) (P.trajectory_state x t)
    rw [Measure.map_map measurable_snd (measurable_pi_apply t),
      Measure.map_map measurable_snd measurable_prodMk_left] at hu
    rw [Kernel.map_apply _ hf]
    exact hu.trans Measure.map_id
  exact (Measure.compProd_map (μ := Measure.pi ν) (κ := P.trajectory) hf).symm.trans
    (congrArg (Measure.compProd (Measure.pi ν)) he)

theorem trajectoryJoint_public :
    (P.trajectoryJoint ν).map trajectoryPublic = (Measure.pi ν).bind P.publicPath := by
  rw [trajectoryJoint, show trajectoryPublic (G := G) (H := H) (M := M) (A := A) (D := D) =
    pathReadout ∘ Prod.snd from rfl, ← Measure.map_map measurable_pathReadout measurable_snd,
    show (Measure.pi ν ⊗ₘ P.trajectory).map Prod.snd = (Measure.pi ν).bind P.trajectory
      from Measure.snd_compProd _ _,
    map_bind_output _ _ P.trajectory.measurable _ measurable_pathReadout]
  exact congrArg (Measure.pi ν).bind (funext fun x => (P.publicPath_apply x).symm)

variable [StandardBorelSpace G] [∀ t i, StandardBorelSpace (M t i)]
    [∀ t, StandardBorelSpace (A t)]

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem trajectoryJoint_prefix (t : ℕ) :
    take t ∘ trajectoryPublic =ᵐ[P.trajectoryJoint ν] publicPart ∘ trajectoryAt t := by
  refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
    ((measurable_take t).comp measurable_trajectoryPublic)
    (measurable_snd.fst.comp (measurable_trajectoryAt t))) ?_
  exact Filter.Eventually.of_forall fun x => (P.trajectory_prefixes x).mono fun _ hz => hz t

theorem trajectoryJoint_prefix_law (t : ℕ) :
    (P.trajectoryJoint ν).map (take t ∘ trajectoryPublic) =
      (Measure.pi ν).bind (P.publicKernel t) := by
  rw [Measure.map_congr (P.trajectoryJoint_prefix ν t),
    ← Measure.map_map (show Measurable (publicPart (D := D) (G := G) (H := H)
      (M := M) (A := A) (t := t)) from measurable_snd.fst)
      (measurable_trajectoryAt t),trajectoryJoint_at, stateJoint_public]


variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]

def taggedBeliefs (t : ℕ) (i : ι) : Kernel (Hist t) (Tagged D H i) :=
  ((P.beliefs ν t).localLaw i).map (@Sigma.mk ℕ (fun s => D i × H s i) t)

instance (t : ℕ) (i : ι) : IsMarkovKernel (P.taggedBeliefs ν t i) :=
  Kernel.IsMarkovKernel.map _ (measurable_sigmaMk t)

omit [StandardBorelSpace G] [∀ t, StandardBorelSpace (A t)] in
theorem taggedBeliefs_pi (t : ℕ) :
    independentKernel (P.taggedBeliefs ν t) =
      (independentKernel (P.beliefs ν t).localLaw).map (tag t) := by
  ext1 g
  rw [Kernel.map_apply _ (measurable_tag t), independentKernel_apply, independentKernel_apply]
  haveI prob (i : ι) : IsProbabilityMeasure
      (((P.beliefs ν t).localLaw i g).map (@Sigma.mk ℕ (fun s => D i × H s i) t)) :=
    Measure.isProbabilityMeasure_map (measurable_sigmaMk _).aemeasurable
  unfold tag
  rw [Measure.pi_map_pi (f := fun i => (@Sigma.mk ℕ (fun s => D i × H s i) t))
    (fun i => (measurable_sigmaMk (X := fun s => D i × H s i) t).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => Kernel.map_apply _ (measurable_sigmaMk t) g)

/-- A disintegration on the common trajectory space, with the original
records and local states tagged by the time at which they are read. -/
theorem trajectory_disintegration (t : ℕ) :
    (P.trajectoryJoint ν).map (fun z => (take t (trajectoryPublic z), trajectoryPrivate t z)) =
      (P.trajectoryJoint ν).map (take t ∘ trajectoryPublic) ⊗ₘ
        independentKernel (P.taggedBeliefs ν t) := by
  rw [P.trajectoryJoint_prefix_law, P.taggedBeliefs_pi, Measure.compProd_map (measurable_tag t),
    ← P.state_disintegration ν t,
    Measure.map_map (measurable_id.prodMap (measurable_tag t)) (measurable_assemble t)]
  change _ = ((P.stateJoint ν t).map _)
  rw [← P.trajectoryJoint_at,Measure.map_map
    ((measurable_id.prodMap (measurable_tag t)).comp (measurable_assemble t))
    (measurable_trajectoryAt t)]
  exact Measure.map_congr ((P.trajectoryJoint_prefix ν t).mono fun _ hz => Prod.ext hz rfl)

end IndexedProtocol
end FormalDP
end
