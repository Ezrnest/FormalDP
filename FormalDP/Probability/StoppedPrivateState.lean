import FormalDP.Probability.TrajectoryStateLaw

/-!
# Posterior factorization of local data and states at a public stop

Each local pair is tagged with the realized time so that its state
space can change at every step. The tag is already public. The result
only requires almost sure termination for the sampling law in question.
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
variable (S : IndexedStopping G (IndexedBatch M A))
local notation "Tuple" => Family (Tagged D H)
local notation "Out" => IndexedStopping.Record G (IndexedBatch M A)

def privateAtStop (z : Run) : Tuple :=
  trajectoryPrivate (S.time (trajectoryPublic z)) z

omit [Fintype ι] in
theorem measurable_privateAtStop :
    Measurable (privateAtStop (D := D) (H := H) S) := by
  have hm : Measurable (fun z : Run × ℕ => trajectoryPrivate z.2 z.1) :=
    measurable_from_prod_countable_left measurable_trajectoryPrivate
  exact hm.comp (measurable_id.prodMk (S.measurable_time.comp measurable_trajectoryPublic))

omit [Fintype ι] [∀ i, MeasurableSpace (D i)] [∀ t i, MeasurableSpace (H t i)] in
theorem privateAtStop_data (z : Run) (i : ι) : (privateAtStop S z i).2.1 = z.1 i := rfl

omit [Fintype ι] [∀ i, MeasurableSpace (D i)] [∀ t i, MeasurableSpace (H t i)] in
theorem privateAtStop_time (z : Run) (i : ι) :
    (privateAtStop S z i).1 = (S.record (trajectoryPublic z)).1 := rfl

theorem trajectoryJoint_stopped :
    (P.trajectoryJoint ν).map (S.record ∘ trajectoryPublic) =
      (Measure.pi ν).bind (S.release P.publicPath) := by
  rw [← Measure.map_map S.measurable_record measurable_trajectoryPublic, P.trajectoryJoint_public,
    map_bind_output _ _ P.publicPath.measurable _ S.measurable_record]
  exact congrArg (Measure.pi ν).bind (funext fun x => (S.release_apply _ x).symm)

include P ν in
theorem tagged_nonempty (i : ι) : Nonempty (Tagged D H i) :=
  (P.local_nonempty ν 0 i).map (fun q => ⟨0,q⟩)

variable [StandardBorelSpace G] [∀ t, StandardBorelSpace (A t)]
variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)]

omit [StandardBorelSpace G] [∀ t, StandardBorelSpace (A t)] in
/-- Marginalizing the stopped private block recovers the data posterior
used for the score decomposition, at every recorded history. -/
theorem taggedBeliefs_data (r : Out) (i : ι) :
    (P.taggedBeliefs ν r.1 i r.2).map (fun q => q.2.1) = P.dataBeliefs ν r.1 i r.2 := by
  have hm : Measurable (fun q : Tagged D H i => q.2.1) :=
    measurable_from_sigma fun _ => measurable_fst
  rw [taggedBeliefs,dataBeliefs,Kernel.map_apply _ (measurable_sigmaMk (X := fun t => D i × H t i) r.1),
    Measure.map_map hm (measurable_sigmaMk (X := fun t => D i × H t i) r.1), Kernel.map_apply _ measurable_fst]
  rfl

local instance taggedBeliefs_atRecord_markov (i : ι) :
    IsMarkovKernel (atRecord (fun t => P.taggedBeliefs ν t i)) :=
  ⟨fun r => inferInstanceAs (IsProbabilityMeasure (P.taggedBeliefs ν r.1 i r.2))⟩

variable (ht : ∀ᵐ g ∂(Measure.pi ν).bind P.publicPath, S.terminates g)
include ht

theorem stopped_private_disintegration :
    (P.trajectoryJoint ν).map (fun z => (S.record (trajectoryPublic z),privateAtStop S z)) =
      (Measure.pi ν).bind (S.release P.publicPath) ⊗ₘ
        independentKernel (fun i => atRecord (fun t => P.taggedBeliefs ν t i)) := by
  rw [← P.trajectoryJoint_stopped ν S]
  have ha : ∀ᵐ z ∂P.trajectoryJoint ν, S.terminates (trajectoryPublic z) := by
    apply ae_of_ae_map measurable_trajectoryPublic.aemeasurable
    rwa [P.trajectoryJoint_public]
  exact S.disintegrate_selected measurable_trajectoryPublic ha
    (fun t => independentKernel (P.taggedBeliefs ν t))
    (u := trajectoryPrivate) measurable_trajectoryPrivate (P.trajectory_disintegration ν)

/-- At the realized time the joint conditional law is exactly the product
of local posterior kernels obtained from the finite recursion. -/
theorem conditional_privateAtStop :
    letI : ∀ i, Nonempty (Tagged D H i) := P.tagged_nonempty ν
    ∀ᵐ r ∂(Measure.pi ν).bind (S.release P.publicPath),
      condDistrib (privateAtStop S) (S.record ∘ trajectoryPublic) (P.trajectoryJoint ν) r =
        Measure.pi (fun i => P.taggedBeliefs ν r.1 i r.2) := by
  letI : ∀ i, Nonempty (Tagged D H i) := P.tagged_nonempty ν
  rw [← P.trajectoryJoint_stopped ν S]
  apply condDistrib_ae_eq_of_measure_eq_compProd
    (κ := independentKernel (fun i => atRecord (fun t => P.taggedBeliefs ν t i)))
    (S.measurable_record.comp measurable_trajectoryPublic).aemeasurable (measurable_privateAtStop S).aemeasurable
  rw [P.trajectoryJoint_stopped ν S]
  exact P.stopped_private_disintegration ν S ht

/-- The induction invariant in A.3 at a random public horizon. -/
theorem stopped_private_posterior :
    letI : ∀ i, Nonempty (Tagged D H i) := P.tagged_nonempty ν
    ∀ᵐ r ∂(Measure.pi ν).bind (S.release P.publicPath),
      condDistrib (privateAtStop S) (S.record ∘ trajectoryPublic) (P.trajectoryJoint ν) r =
        Measure.pi (fun i => condDistrib (fun z => privateAtStop S z i)
          (S.record ∘ trajectoryPublic) (P.trajectoryJoint ν) r) := by
  letI : ∀ i, Nonempty (Tagged D H i) := P.tagged_nonempty ν
  have he (i : ι) := condDistrib_comp (μ := P.trajectoryJoint ν)
    (S.measurable_record.comp measurable_trajectoryPublic).aemeasurable
    (measurable_privateAtStop S).aemeasurable
    (show Measurable (fun x : Tuple => x i) from measurable_pi_apply i)
  have he' := ae_all_iff.mpr he
  rw [P.trajectoryJoint_stopped ν S] at he'
  filter_upwards [P.conditional_privateAtStop ν S ht, he'] with r hr h
  rw [hr]
  apply congrArg Measure.pi
  funext i
  have hi := h i
  rw [Kernel.map_apply _ (measurable_pi_apply i), hr] at hi
  exact (measurePreserving_eval _ i).map_eq.symm.trans hi.symm

end IndexedProtocol
end FormalDP
end
