import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# The kernel of a Markov trajectory on varying state spaces

An initial kernel can read an input. Subsequent transitions read the
current state, whose type may depend on time. The trajectory kernel
has the prescribed initial and consecutive marginals.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open Finset Preorder

section
variable {U V X : Type*} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace X]

/-- Retain a measurable statistic of the first component when the
second component is sampled from that statistic alone. -/
theorem map_compProd_comap (μ : Measure U) [SFinite μ]
    {f : U → V} (hf : Measurable f) (K : Kernel V X) [IsMarkovKernel K] :
    (μ ⊗ₘ K.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ K := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs,
    Measure.compProd_apply ((hf.prodMap measurable_id) hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl
end

namespace MarkovTrajectory
variable {U : Type*} {S : ℕ → Type*} [MeasurableSpace U] [∀ t, MeasurableSpace (S t)]
    (μ : Kernel U (S 0)) [IsMarkovKernel μ]
    (Q : (t : ℕ) → Kernel (S t) (S (t+1))) [∀ t, IsMarkovKernel (Q t)]

def current (t : ℕ) (x : ∀ i : Finset.Iic t, S i.val) : S t :=
  x ⟨t,Finset.mem_Iic.mpr le_rfl⟩

@[fun_prop] theorem measurable_current (t : ℕ) : Measurable (current (S := S) t) :=
  measurable_pi_apply _

def transition (t : ℕ) := (Q t).comap _ (measurable_current (S := S) t)

instance (t : ℕ) : IsMarkovKernel (transition Q t) := by unfold transition; infer_instance

private def initialEquiv (S : ℕ → Type*) [∀ n, MeasurableSpace (S n)] :
    (∀ i : Finset.Iic 0, S i.val) ≃ᵐ S 0 :=
  MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => S i.val)

/-- The probability law of the whole infinite sequence, as a kernel in
the original input. -/
def law : Kernel U (∀ t, S t) :=
  Kernel.traj (transition Q) 0 ∘ₖ
    (μ.map (initialEquiv S).symm)

instance : IsMarkovKernel (law μ Q) := by
  haveI := Kernel.IsMarkovKernel.map μ
    (initialEquiv S).symm.measurable
  unfold law
  infer_instance

omit [IsMarkovKernel μ] in
theorem law_apply (x : U) : law μ Q x = Kernel.trajMeasure (μ x) (transition Q) := by
  rw [law, Kernel.comp_apply,Kernel.map_apply _
    (initialEquiv S).symm.measurable]
  rfl

omit [IsMarkovKernel μ] in
theorem initial (x : U) :
    (law μ Q x).map (fun z => z 0) = μ x := by
  let e := initialEquiv S
  have he : (law μ Q x).map (frestrictLe 0) = (μ x).map e.symm := by
    rw [law_apply,Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,Measure.id_comp]
    rfl
  have hh := congrArg (Measure.map e) he
  rw [Measure.map_map e.measurable (measurable_frestrictLe 0)] at hh
  exact hh.trans e.symm.map_symm_map

theorem consecutive (x : U) (t : ℕ) :
    (law μ Q x).map (fun z => (z t,z (t+1))) =
      (law μ Q x).map (fun z => z t) ⊗ₘ Q t := by
  have hu : (law μ Q x).map (frestrictLe t) ⊗ₘ transition Q t =
      (law μ Q x).map (fun z => (frestrictLe t z,z (t+1))) := by
    rw [law_apply]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hh := congrArg (Measure.map (Prod.map (current t) id)) hu
  rw [transition,map_compProd_comap _ (measurable_current t),
    Measure.map_map (measurable_current t) (measurable_frestrictLe t),
    Measure.map_map ((measurable_current t).prodMap measurable_id)
      ((measurable_frestrictLe t).prodMk (measurable_pi_apply (t+1)))] at hh
  exact hh.symm

theorem next (x : U) (t : ℕ) :
    (law μ Q x).map (fun z => z (t+1)) =
      ((law μ Q x).map (fun z => z t)).bind (Q t) := by
  have hh := congrArg (Measure.map Prod.snd) (consecutive μ Q x t)
  rw [Measure.map_map measurable_snd
    ((measurable_pi_apply t).prodMk (measurable_pi_apply (t+1)))] at hh
  exact hh.trans (Measure.snd_compProd _ _)

/-- Any transition property holding from every state holds at all
successive pairs simultaneously along almost every path. -/
theorem transitions_ae (x : U) (E : (t : ℕ) → Set (S t × S (t+1)))
    (hm : ∀ t, MeasurableSet (E t))
    (h : ∀ t y, ∀ᵐ z ∂Q t y, (y,z) ∈ E t) :
    ∀ᵐ z ∂law μ Q x, ∀ t, (z t,z (t+1)) ∈ E t := by
  refine ae_all_iff.mpr fun t => ?_
  apply (ae_map_iff (((measurable_pi_apply t).prodMk (measurable_pi_apply (t+1))).aemeasurable)
    (p := fun z => z ∈ E t) (hm t)).mp
  rw [consecutive μ Q x t]
  exact Measure.ae_compProd_of_ae_ae (hm t) (Filter.Eventually.of_forall (h t))

end MarkovTrajectory
end FormalDP
end
