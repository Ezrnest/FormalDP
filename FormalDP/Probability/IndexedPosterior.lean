import FormalDP.Probability.IndexedInduction
import FormalDP.Probability.LocalPosterior

/-!
# Posterior factorization of data and private histories

For every finite round the conditional distribution of all private
pairs given the actual transcript is the product of their conditional
marginals. Projecting each pair to the raw data gives A.3 directly
on the kernel defined by the original round recursion.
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
local notation "Loc" => IndexedPrivate D H
local notation "Bel" => Beliefs G D H M A
variable [Fintype ι] {t : ℕ}
variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]

def stateJoint (t : ℕ) := Measure.pi ν ⊗ₘ P.stateKernel t

instance (t : ℕ) : IsProbabilityMeasure (P.stateJoint ν t) := by
  unfold stateJoint
  infer_instance

def publicPart (z : Data × Stage t) : Hist t := z.2.1

def privatePart (z : Data × Stage t) : Loc t := fun i => (z.1 i,z.2.2 i)

omit [Fintype ι] in
theorem measurable_privatePart (t : ℕ) :
    Measurable (privatePart (D := D) (G := G) (H := H) (M := M) (A := A) (t := t)) :=
  (measurable_assemble _).snd

theorem stateJoint_public (t : ℕ) :
    (P.stateJoint ν t).map publicPart = (Measure.pi ν).bind (P.publicKernel t) := by
  have he : (P.stateJoint ν t).map (Prod.map id Prod.fst) =
      Measure.pi ν ⊗ₘ P.publicKernel t := by
    rw [stateJoint, ← Measure.compProd_map measurable_fst, stateKernel_map]
  have hu := congrArg (Measure.map Prod.snd) he
  rw [Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst)] at hu
  exact hu.trans (Measure.snd_compProd _ _)

variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)]

/-- The explicitly constructed conditional kernels give a version of
the conditional distribution on the generative probability space. -/
theorem conditional_privatePart (t : ℕ) :
    letI : ∀ i, Nonempty (D i × H t i) := P.local_nonempty ν t
    ∀ᵐ g ∂(Measure.pi ν).bind (P.publicKernel t),
      condDistrib privatePart publicPart (P.stateJoint ν t) g =
        Measure.pi (fun i => (P.beliefs ν t).localLaw i g) := by
  letI : ∀ i, Nonempty (D i × H t i) := P.local_nonempty ν t
  rw [← P.stateJoint_public ν t]
  apply condDistrib_ae_eq_of_measure_eq_compProd (κ := independentKernel (P.beliefs ν t).localLaw)
    publicPart (measurable_privatePart t).aemeasurable
  rw [P.stateJoint_public ν t]
  exact P.state_disintegration ν t

/-- The full induction invariant of A.3 as equality of regular
conditional probabilities, with a single exceptional set. -/
theorem private_posterior (t : ℕ) :
    letI : ∀ i, Nonempty (D i × H t i) := P.local_nonempty ν t
    ∀ᵐ g ∂(Measure.pi ν).bind (P.publicKernel t),
      condDistrib privatePart publicPart (P.stateJoint ν t) g =
        Measure.pi (fun i =>
          condDistrib (fun z => privatePart z i) publicPart (P.stateJoint ν t) g) := by
  letI : ∀ i, Nonempty (D i × H t i) := P.local_nonempty ν t
  have he (i : ι) := condDistrib_comp (μ := P.stateJoint ν t) (mβ := inferInstanceAs (MeasurableSpace (Hist t))) publicPart
    (measurable_privatePart t).aemeasurable
    (show Measurable (fun x : Loc t => x i) from measurable_pi_apply i)
  have he' := ae_all_iff.mpr he
  rw [P.stateJoint_public ν t] at he'
  filter_upwards [P.conditional_privatePart ν t,he'] with g hg hg'
  rw [hg]
  apply congrArg Measure.pi
  funext i
  have h := hg' i
  rw [Kernel.map_apply _ (measurable_pi_apply i), hg] at h
  exact ((measurePreserving_eval _ i).map_eq.symm.trans h.symm)

/-- Discard the private state in each local posterior. -/
def dataBeliefs (t : ℕ) (i : ι) := ((P.beliefs ν t).localLaw i).map Prod.fst

instance (t : ℕ) (i : ι) : IsMarkovKernel (P.dataBeliefs ν t i) :=
  Kernel.IsMarkovKernel.map _ measurable_fst

theorem data_disintegration (t : ℕ) :
    (Measure.pi ν ⊗ₘ P.publicKernel t).map Prod.swap =
      (Measure.pi ν).bind (P.publicKernel t) ⊗ₘ independentKernel (P.dataBeliefs ν t) := by
  let r (z : Loc t) : Data := fun i => (z i).1
  have hr : Measurable r := by unfold r; fun_prop
  have he : independentKernel (P.dataBeliefs ν t) =
      (independentKernel (P.beliefs ν t).localLaw).map r := by
    ext1 g
    rw [Kernel.map_apply _ hr, independentKernel_apply, independentKernel_apply]
    haveI prob (i : ι) : IsProbabilityMeasure
        (((P.beliefs ν t).localLaw i g).map Prod.fst) :=
      Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    rw [show r = (fun z : Loc t => fun i => (z i).1) from rfl, Measure.pi_map_pi
      (f := fun i => (Prod.fst : D i × H t i → D i)) (fun _ => measurable_fst.aemeasurable)]
    exact congrArg Measure.pi (funext fun i => Kernel.map_apply _ measurable_fst _)
  rw [he,Measure.compProd_map hr,← P.state_disintegration ν t,
    Measure.map_map (measurable_id.prodMap hr) (measurable_assemble t),
    ← P.stateKernel_map t,Measure.compProd_map measurable_fst,
    Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst)]
  rfl

/-- A.3 for every finite number of rounds, including round zero.
No nonemptiness or measurability assumptions on the site index are needed. -/
theorem public_posterior (t : ℕ) : HasProductPosterior ν (P.publicKernel t) :=
  HasProductPosterior.of_disintegration ν _ _ (P.dataBeliefs ν t) (P.data_disintegration ν t)

theorem data_posterior (t : ℕ) :
    letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    ∀ᵐ g ∂(Measure.pi ν).bind (P.publicKernel t),
      condDistrib Prod.fst Prod.snd (Measure.pi ν ⊗ₘ P.publicKernel t) g =
        Measure.pi (fun i =>
          condDistrib (fun z => z.1 i) Prod.snd (Measure.pi ν ⊗ₘ P.publicKernel t) g) :=
  (P.public_posterior ν t).condDistrib_pi

end IndexedProtocol
end FormalDP
end
