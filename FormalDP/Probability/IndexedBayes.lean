import FormalDP.Probability.IndexedKernels
import FormalDP.Probability.ParallelUpdate

/-!
# Local Bayes updates for indexed public protocols

Start with the product data law and initialize the hidden histories
conditional on the first public record. At each subsequent history the
new local posterior is a measurable function of the previous history
and that site's own latest message.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open HiddenProtocol

namespace IndexedHistory
variable {G : Type*} {Y : ℕ → Type*} {t : ℕ}

def previous (g : IndexedHistory G Y (t+1)) : IndexedHistory G Y t :=
  (g.1,fun j => g.2 j.castSucc)

def latest (g : IndexedHistory G Y (t+1)) : Y t := g.2 (Fin.last t)

@[simp] theorem previous_extend (g : IndexedHistory G Y t) (y : Y t) :
    previous (extend g y) = g := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp [previous, extend]

@[simp] theorem latest_extend (g : IndexedHistory G Y t) (y : Y t) :
    latest (extend g y) = y := by simp [latest,extend]

theorem extend_previous_latest (g : IndexedHistory G Y (t+1)) :
    extend (previous g) (latest g) = g := by
  refine Prod.ext rfl (funext ?_)
  refine Fin.lastCases ?_ (fun i => ?_) <;> simp [previous, latest, extend]

variable [MeasurableSpace G] [∀ j, MeasurableSpace (Y j)]

@[fun_prop] theorem measurable_previous :
    Measurable (previous (G := G) (Y := Y) (t := t)) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    (measurable_pi_apply j.castSucc).comp measurable_snd)

@[fun_prop] theorem measurable_latest :
    Measurable (latest (G := G) (Y := Y) (t := t)) :=
  (measurable_pi_apply (Fin.last t)).comp measurable_snd

end IndexedHistory

abbrev IndexedPrivate {ι : Type*} (D : ι → Type*) (H : ℕ → ι → Type*) (t : ℕ) :=
  (i : ι) → D i × H t i

namespace IndexedProtocol
open IndexedHistory

/-- A family of local conditional kernels, all reading the same history. -/
structure Beliefs {ι : Type*} (G : Type*) (D : ι → Type*)
    (H M : ℕ → ι → Type*) (A : ℕ → Type*) [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)] (t : ℕ) where
  localLaw : (i : ι) → Kernel (IndexedHistory G (IndexedBatch M A) t) (D i × H t i)
  markov : ∀ i, IsMarkovKernel (localLaw i)

attribute [instance] Beliefs.markov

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
variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]

def initialBeliefs : Bel 0 where
  localLaw i := ((Kernel.const G (ν i)) ⊗ₖ P.initial i).comap Prod.fst measurable_fst
  markov i := by infer_instance

theorem initialBeliefs_apply (i : ι) (g : Hist 0) :
    (P.initialBeliefs ν).localLaw i g = ν i ⊗ₘ (P.initial i).sectR g.1 := by
  rw [initialBeliefs]
  exact Kernel.compProd_apply_eq_compProd_sectR (Kernel.const G (ν i)) (P.initial i) g.1

variable {t : ℕ}

def retain (D : ι → Type*) (H M : ℕ → ι → Type*) (t : ℕ) (i : ι)
    (z : (D i × H t i) × M t i × H (t+1) i) : M t i × D i × H (t+1) i :=
  (z.2.1,z.1.1,z.2.2)

theorem measurable_retain (t : ℕ) (i : ι) : Measurable (retain D H M t i) :=
  measurable_snd.fst.prodMk (measurable_fst.fst.prodMk measurable_snd.snd)

/-- The joint message, data and updated hidden-state law given the past. -/
def jointReply (B : Bel t) (i : ι) : Kernel (Hist t) (M t i × D i × H (t+1) i) :=
  LocalKernels.update B.localLaw (P.localStep t) (retain D H M t) i

instance (B : Bel t) (i : ι) : IsMarkovKernel (P.jointReply B i) :=
  LocalKernels.update_markov B.localLaw (P.localStep t) (measurable_retain t) i

/-- Conditional integral with respect to the product of the proposed
local conditional distributions. -/
def Beliefs.average [Fintype ι] (B : Bel t) (f : Hist t × Loc t → ℝ≥0∞) (g : Hist t) :=
  ∫⁻ y, f (g,y) ∂Measure.pi (fun i => B.localLaw i g)

theorem Beliefs.measurable_average [Fintype ι] (B : Bel t) {f : Hist t × Loc t → ℝ≥0∞}
    (hf : Measurable f) : Measurable (B.average f) :=
  Measurable.lintegral_kernel_prod_right' (κ := independentKernel B.localLaw) hf

theorem Beliefs.average_public [Fintype ι] (B : Bel t) (u : Hist t → ℝ≥0∞) :
    B.average (u ∘ Prod.fst) = u := by
  funext g
  simp [average]

section
variable [Fintype ι]
include P ν in
theorem local_nonempty (t : ℕ) (i : ι) : Nonempty (D i × H t i) := by
  let x := fun i => Classical.choice (nonempty_of_isProbabilityMeasure (ν i))
  exact (P.state_nonempty x t i).map (Prod.mk (x i))

end

variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)]

section Update
variable [∀ i, Nonempty (D i × H (t+1) i)]

def nextBeliefs (B : Bel t) : Bel (t+1) where
  localLaw i := (P.jointReply B i).condKernel.comap
    (fun g => (previous g, (latest g).1 i))
    (measurable_previous.prodMk ((measurable_pi_apply i).comp measurable_latest.fst))
  markov i := by infer_instance

theorem nextBeliefs_apply (B : Bel t) (i : ι) (g : Hist t) (m : Family (M t)) (a : A t) :
    (P.nextBeliefs B).localLaw i (extend g (m,a)) = (P.jointReply B i).condKernel (g,m i) := by
  simp [nextBeliefs,Kernel.comap_apply]

end Update

variable [Fintype ι]

def beliefs : (t : ℕ) → Bel t
  | 0 => P.initialBeliefs ν
  | t+1 =>
    letI : ∀ i, Nonempty (D i × H (t+1) i) := P.local_nonempty ν (t+1)
    P.nextBeliefs (beliefs t)

theorem beliefs_zero : P.beliefs ν 0 = P.initialBeliefs ν := rfl

theorem beliefs_succ (t : ℕ) :
    letI : ∀ i, Nonempty (D i × H (t+1) i) := P.local_nonempty ν (t+1)
    P.beliefs ν (t+1) = P.nextBeliefs (P.beliefs ν t) := rfl

/-- At fixed past and fixed local message the chosen update does not
depend on the other messages or the new public response. -/
theorem beliefs_local (i : ι) (g : Hist t) (m m' : Family (M t)) (a a' : A t) (hm : m i = m' i) :
    (P.beliefs ν (t+1)).localLaw i (extend g (m,a)) =
      (P.beliefs ν (t+1)).localLaw i (extend g (m',a')) := by
  letI : ∀ i, Nonempty (D i × H (t+1) i) := P.local_nonempty ν (t+1)
  rw [P.beliefs_succ ν t, nextBeliefs_apply, nextBeliefs_apply, hm]

end IndexedProtocol
end FormalDP
end
