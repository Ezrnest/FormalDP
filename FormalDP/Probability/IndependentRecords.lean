import FormalDP.Probability.Kernels
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Coordinate replacement and release laws for independent records. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace FormalDP

/-- Measurable parameter dependence of a finite product of probability
measures, proved first on rectangles and then on the generated sigma-field. -/
theorem measurable_pi_probability {Θ I : Type*} [MeasurableSpace Θ] [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : Θ → (i : I) → Measure (X i)) [∀ θ i, IsProbabilityMeasure (μ θ i)]
    (hm : ∀ i, Measurable (fun θ => μ θ i)) :
    Measurable (fun θ => Measure.pi (μ θ)) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => Measurable (fun θ => Measure.pi (μ θ) t))
    (generateFrom_eq_pi (fun _ => MeasurableSpace.generateFrom_measurableSet)
      (fun _ => isCountablySpanning_measurableSet)).symm isPiSystem_pi ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨A, hA, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ =>
      (Measure.measurable_coe (hA i (Set.mem_univ _))).comp (hm i)
  · intro t ht h
    simp only [measure_compl ht (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub h
  · intro f hd hf h
    simp_rw [measure_iUnion hd hf]
    exact Measurable.tsum h

theorem measurable_dependent_update {I : Type*} [DecidableEq I] {D : I → Type*}
    [∀ i, MeasurableSpace (D i)] (i : I) :
    Measurable (fun z : D i × ((j : I) → D j) => Function.update z.2 i z.1) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j = i
  · subst j
    simpa using (measurable_fst : Measurable (Prod.fst : D i × ((j : I) → D j) → D i))
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_snd

theorem pi_dependent_update_replace {I : Type*} [Fintype I] [DecidableEq I] {D : I → Type*}
    [∀ i, MeasurableSpace (D i)] (ν : (i : I) → Measure (D i))
    [∀ i, IsProbabilityMeasure (ν i)] (i : I) (R : Measure (D i)) [IsProbabilityMeasure R] :
    (R.prod (Measure.pi ν)).map
      (fun z : D i × ((j : I) → D j) => Function.update z.2 i z.1) =
      Measure.pi (Function.update ν i R) := by
  letI : ∀ j : I, IsProbabilityMeasure (Function.update ν i R j) := by
    intro j
    by_cases hj : j = i
    · subst j; simpa
    · simp only [Function.update_of_ne hj]
      infer_instance
  apply (Measure.pi_eq (μ := Function.update ν i R) ?_).symm
  intro A hA
  rw [Measure.map_apply (measurable_dependent_update i) (MeasurableSet.univ_pi hA)]
  have he : (fun z : D i × ((j : I) → D j) => Function.update z.2 i z.1) ⁻¹'
      Set.univ.pi A =
      A i ×ˢ Set.univ.pi (Function.update A i Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa only [Function.update_of_ne hj] using h j
    · rintro ⟨hi, hctx⟩ j
      by_cases hj : j = i
      · subst j; simpa using hi
      · simpa only [Function.update_of_ne hj] using hctx j
  rw [he, Measure.prod_prod, Measure.pi_pi]
  have hprod : (fun j => (Function.update ν i R) j (A j)) =
      Function.update (fun j => ν j (A j)) i (R (A i)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp only [Function.update_of_ne hj]
  have hAprod : (fun j => ν j (Function.update A i Set.univ j)) =
      Function.update (fun j => ν j (A j)) i 1 := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp only [Function.update_of_ne hj]
  rw [hprod, hAprod, Finset.prod_update_of_mem (Finset.mem_univ i),
    Finset.prod_update_of_mem (Finset.mem_univ i), one_mul]

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (ν : (i : ι) → Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (K : Kernel ((i : ι) → D i) Y) [IsMarkovKernel K]

/-- Supply one record explicitly and overwrite the same coordinate
in a fresh sample of all records. -/
def recordContextKernel (i : ι) : Kernel (D i × ((j : ι) → D j)) Y :=
  K.comap (fun z => Function.update z.2 i z.1) (measurable_dependent_update i)

instance (i : ι) : IsMarkovKernel (recordContextKernel K i) := by
  unfold recordContextKernel
  infer_instance

/-- The averaged channel disintegrates the actual record/output pair,
even when the input spaces and their laws vary with the coordinate. -/
theorem measurePreserving_independentRecord (i : ι) :
    MeasurePreserving (fun z : ((j : ι) → D j) × Y => (z.1 i, z.2)) (Measure.pi ν ⊗ₘ K)
      (ν i ⊗ₘ averagedKernel (recordContextKernel K i) (Measure.pi ν)) := by
  let R := Measure.pi ν
  let u := fun z : D i × ((j : ι) → D j) => Function.update z.2 i z.1
  let t := fun z : ((j : ι) → D j) × Y => (z.1 i, z.2)
  have ht : Measurable t := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have hu : Measurable u := measurable_dependent_update i
  have he : ((ν i).prod R).map u = R := by
    simpa [R, u] using pi_dependent_update_replace ν i (ν i)
  refine ⟨ht, ?_⟩
  ext B hB
  let g (x : ∀ j, D j) := K x (Prod.mk (x i) ⁻¹' B)
  have hg : Measurable g := K.measurable_kernel_prodMk_left (ht hB)
  calc
    _ = ∫⁻ x, g x ∂R := by
      rw [Measure.map_apply ht hB, Measure.compProd_apply (ht hB)]
      rfl
    _ = ∫⁻ z, g (u z) ∂(ν i).prod R := by rw [← lintegral_map hg hu, he]
    _ = ∫⁻ d, ∫⁻ x, g (Function.update x i d) ∂R ∂ν i :=
      lintegral_prod _ (hg.comp hu).aemeasurable
    _ = _ := by
      rw [Measure.compProd_apply hB]
      apply lintegral_congr
      intro d
      rw [averagedKernel_apply, Measure.bind_apply (measurable_prodMk_left hB)
        (Kernel.aemeasurable _)]
      apply lintegral_congr
      intro x
      simp only [g, Function.update_self]
      rfl

theorem independentRecord_mixture (i : ι) :
    averagedKernel (recordContextKernel K i) (Measure.pi ν) ∘ₘ ν i = K ∘ₘ Measure.pi ν := by
  rw [← Measure.snd_compProd, ← (measurePreserving_independentRecord ν K i).map_eq]
  unfold Measure.snd
  rw [Measure.map_map measurable_snd (measurePreserving_independentRecord ν K i).measurable]
  exact Measure.snd_compProd _ _

/-- A finite sum of independent observables is in L² exactly when each
summand is. The forward implication assumes measurability only of the sum. -/
theorem memLp_two_independent_sum_iff
    {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    {B : Type*} [NormedAddCommGroup B]
    (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : ∀ i, D i → B) :
    MemLp (fun z : ∀ i, D i => ∑ i, s i (z i)) 2 (Measure.pi ν) ↔
      ∀ i, MemLp (s i) 2 (ν i) := by
  classical
  constructor
  · intro h i
    let u : D i × (∀ j, D j) → (∀ j, D j) := fun z => Function.update z.2 i z.1
    have hu : MeasurePreserving u ((ν i).prod (Measure.pi ν)) (Measure.pi ν) :=
      ⟨measurable_dependent_update i, by
        simpa only [Function.update_eq_self] using pi_dependent_update_replace ν i (ν i)⟩
    have ht := h.comp_measurePreserving hu
    have h₁ := (ht.integrable (by norm_num)).prod_left_ae
    have h₂ := ((memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht).prod_left_ae
    obtain ⟨x,hx,hx'⟩ := (h₁.and h₂).exists
    let c := ∑ j ∈ Finset.univ.erase i, s j (x j)
    have hslice : MemLp (fun y => ∑ j, s j (u (y,x) j)) 2 (ν i) :=
      (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mpr hx'
    have he : s i = (fun y => ∑ j, s j (u (y,x) j)) - (fun _ => c) := by
      funext y
      simp only [Pi.sub_apply, eq_sub_iff_add_eq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      refine congrArg₂ (· + ·) (by simp [u]) (Finset.sum_congr rfl fun j hj => ?_)
      rw [show u (y,x) j = x j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    rw [he]
    exact hslice.sub (memLp_const c)
  · intro hs
    exact memLp_finsetSum _ fun i _ =>
      (hs i).comp_measurePreserving (measurePreserving_eval ν i)

end FormalDP
end
