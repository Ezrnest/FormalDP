import FormalDP.Probability.IndependentRecords
import Mathlib.Probability.Kernel.Representation

/-!
# Independent private random tapes

An unused column of the table of random seeds can be replaced by a fresh
product draw. This allows deterministic replay of a sequence of kernels
without adding random numbers to the public observations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set unitInterval
namespace FormalDP

section
open Set
variable {ι : Type*} [Fintype ι] {D S : ι → Type*}
  [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (S i)]

/-- When data and seeds are sampled independently across sites and separately
from each other, pairing them at each site gives an independent site-state law. -/
theorem independentPi_pair_map (P : (i : ι) → Measure (D i))
    (Q : (i : ι) → Measure (S i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    ((Measure.pi P).prod (Measure.pi Q)).map
        (fun x : ((i : ι) → D i) × ((i : ι) → S i) => fun i => (x.1 i, x.2 i)) =
      Measure.pi (fun i => (P i).prod (Q i)) := by
  let C (i : ι) : Set (Set (D i × S i)) :=
    Set.image2 Set.prod {s | MeasurableSet s} {t | MeasurableSet t}
  have hspan (i : ι) : ((P i).prod (Q i)).FiniteSpanningSetsIn (C i) := by
    refine ⟨fun _ => univ, fun _ => ?_, fun _ => measure_lt_top _ _, Set.iUnion_const _⟩
    exact ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, Set.univ_prod_univ⟩
  symm
  refine Measure.pi_eq_generateFrom (C := C) (fun _ => generateFrom_prod)
    (fun _ => isPiSystem_prod) hspan ?_
  intro U hU
  choose A hA B hB hab using hU
  have hmeas : Measurable (fun x : ((i : ι) → D i) × ((i : ι) → S i) =>
      fun i => (x.1 i, x.2 i)) := by fun_prop
  have he : (fun x : ((i : ι) → D i) × ((i : ι) → S i) => fun i => (x.1 i, x.2 i)) ⁻¹'
      (univ.pi U) = (univ.pi A) ×ˢ (univ.pi B) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, ← hab]
    exact forall_and
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi (fun i => by rw [← hab i]; exact (hA i).prod (hB i))),
    he, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hab i]
  exact (Measure.prod_prod (μ := P i) (ν := Q i) (A i) (B i)).symm

end

namespace RandomTape
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]

/-- Every site receives an independent row of independent uniforms. -/
def law (ι J : Type*) [Fintype ι] [Fintype J] : Measure (ι → J → I) :=
  Measure.pi (fun _ => Measure.pi (fun _ => volume))

def fresh (ι : Type*) [Fintype ι] : Measure (ι → I) :=
  Measure.pi (fun _ => volume)

instance : IsProbabilityMeasure (law ι J) := by unfold law; infer_instance
instance : IsProbabilityMeasure (fresh ι) := by unfold fresh; infer_instance

def column (j : J) (ω : ι → J → I) : ι → I := fun i => ω i j

def replace (j : J) (ω : ι → J → I) (r : ι → I) : ι → J → I :=
  fun i => Function.update (ω i) j (r i)

omit [DecidableEq J] in
theorem column_preserving (j : J) :
    MeasurePreserving (column j) (law ι J) (fresh ι) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_eval _ j)

theorem replace_preserving (j : J) :
    MeasurePreserving (Function.uncurry (replace j)) ((law ι J).prod (fresh ι)) (law ι J) := by
  let m := Measure.pi (fun _ : J => (volume : Measure I))
  let merge (z : (ι → I) × (ι → J → I)) := fun i => (z.1 i, z.2 i)
  have he : MeasurePreserving merge ((fresh ι).prod (law ι J))
      (Measure.pi (fun _ : ι => (volume : Measure I).prod m)) :=
    ⟨by unfold merge; fun_prop, independentPi_pair_map _ _⟩
  let upd (z : I × (J → I)) := Function.update z.2 j z.1
  have hu : MeasurePreserving upd ((volume : Measure I).prod m) m := by
    refine ⟨measurable_dependent_update (D := fun _ : J => I) j, ?_⟩
    simpa [m, upd] using pi_dependent_update_replace (D := fun _ : J => I)
      (fun _ => volume) j volume
  exact (measurePreserving_pi _ _ (fun _ => hu)).comp
    (he.comp Measure.measurePreserving_swap)

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- A deterministic implementation of a Markov step with an independent
draw has the usual bind law, for arbitrary measurable inputs. -/
theorem map_randomized_step {U : Type*} [MeasurableSpace U] (μ : Measure A)
    (ν : Measure U) [IsProbabilityMeasure ν] (f : A → B) (hf : Measurable f)
    (g : B → U → C) (hg : Measurable (Function.uncurry g))
    (K : B → Measure C) (hk : ∀ b, ν.map (g b) = K b) :
    (μ.prod ν).map (fun z => g (f z.1) z.2) = (μ.map f).bind K := by
  let L : Kernel B C := (Kernel.id ×ₖ Kernel.const B ν).map (Function.uncurry g)
  have he (b : B) : L b = K b := by
    rw [← hk b]
    unfold L
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
    rfl
  have hm : Measurable K := (funext he : (⇑L) = K) ▸ L.measurable
  have hx : Measurable (fun z : A × U => g (f z.1) z.2) :=
    hg.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  ext s hs
  have hm' : Measurable (fun b => K b s) := (Measure.measurable_coe hs).comp hm
  rw [Measure.map_apply hx hs, Measure.prod_apply (hx hs),
    Measure.bind_apply hs hm.aemeasurable, lintegral_map hm' hf]
  apply lintegral_congr
  intro a
  have ha : Measurable (g (f a)) := hg.comp (measurable_const.prodMk measurable_id)
  rw [← hk, Measure.map_apply ha hs]
  rfl

/-- A prefix insensitive to changes of column j is independent of the
fresh column. The base law can include the initial public draw. -/
theorem map_unused_column (μ : Measure A) [IsProbabilityMeasure μ] (j : J)
    (f : A × (ι → J → I) → B) (hf : Measurable f)
    (hfix : ∀ a ω r, f (a, replace j ω r) = f (a, ω))
    (g : B → (ι → I) → C) (hg : Measurable (Function.uncurry g))
    (K : B → Measure C) (hk : ∀ b, (fresh ι).map (g b) = K b) :
    (μ.prod (law ι J)).map (fun z => g (f z) (column j z.2)) =
      ((μ.prod (law ι J)).map f).bind K := by
  let refresh (z : (A × (ι → J → I)) × (ι → I)) := (z.1.1, replace j z.1.2 z.2)
  have hr : MeasurePreserving refresh ((μ.prod (law ι J)).prod (fresh ι)) (μ.prod (law ι J)) :=
    ((MeasurePreserving.id μ).prod (replace_preserving j)).comp
      (measurePreserving_prodAssoc μ (law ι J) (fresh ι))
  have hm : Measurable (fun z => g (f z) (column j z.2)) :=
    hg.comp (hf.prodMk ((column_preserving j).measurable.comp measurable_snd))
  rw [← map_randomized_step _ _ f hf g hg K hk]
  conv_lhs => rw [← hr.map_eq, Measure.map_map hm hr.measurable]
  congr 1
  funext z
  change g (f (z.1.1, replace j z.1.2 z.2)) (column j (replace j z.1.2 z.2)) = _
  rw [hfix, show column j (replace j z.1.2 z.2) = z.2 by ext i; simp [column, replace]]

variable [Nonempty B] [StandardBorelSpace B] (K : Kernel A B) [IsMarkovKernel K]

/-- Jointly measurable implementation using one uniform variable. -/
def draw : A → I → B :=
  Classical.choose K.exists_measurable_map_eq_unitInterval

theorem measurable_draw : Measurable (Function.uncurry (draw K)) :=
  (Classical.choose_spec K.exists_measurable_map_eq_unitInterval).1

theorem draw_law (a : A) : MeasurePreserving (draw K a) volume (K a) :=
  ⟨(measurable_draw K).comp (measurable_const.prodMk measurable_id),
    (Classical.choose_spec K.exists_measurable_map_eq_unitInterval).2 a⟩


end RandomTape
end FormalDP
end
