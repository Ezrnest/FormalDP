import FormalDP.Probability.IndependentRecords
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Independent kernels and conditional laws of local observations

A collection of separate local channels carries independent inputs to
independent input-output pairs. In particular disintegration of a finite
product along a product of local maps can be performed coordinatewise.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open Set
variable {ι W : Type*} [Fintype ι] [MeasurableSpace W] {D X : ι → Type*}
    [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (X i)]

/-- Product expectation of nonnegative measurable tests bounded by one. -/
theorem lintegral_pi_unit_prod (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : ∀ i, D i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (hu : ∀ i x, f i x ≤ 1) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν) = ∏ i, ∫⁻ y, f i y ∂ν i := by
  let g (i) (x : D i) := (f i x).toReal
  have hn (i) (x) : 0 ≤ g i x := ENNReal.toReal_nonneg
  have hi (i) : Integrable (g i) (ν i) := by
    refine Integrable.of_bound (hf i).ennreal_toReal.aestronglyMeasurable 1 ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn i x)]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hu i x)).trans_eq ENNReal.toReal_one
  have he (i) (x) : ENNReal.ofReal (g i x) = f i x :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hu i x))
  have hj : Integrable (fun x : ∀ i, D i => ∏ i, g i (x i)) (Measure.pi ν) :=
    Integrable.fintype_prod_dep hi
  calc
    _ = ∫⁻ x, ENNReal.ofReal (∏ i, g i (x i)) ∂Measure.pi ν := by
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i _)]
      simp_rw [he]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hj
          (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hn i _),
        integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
          (fun i _ => integral_nonneg (hn i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hi i) (Filter.Eventually.of_forall (hn i))]
      simp_rw [he]

/-- Independent outputs conditional on the same input. -/
def independentKernel (Q : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (Q i)] :
    Kernel W (∀ i, X i) :=
  ⟨fun w => Measure.pi (fun i => Q i w),
    measurable_pi_probability (fun w i => Q i w) (fun i => (Q i).measurable)⟩

instance (Q : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (Q i)] :
    IsMarkovKernel (independentKernel Q) :=
  ⟨fun w => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => Q i w)))⟩

theorem independentKernel_apply (Q : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (Q i)] (w : W) :
    independentKernel Q w = Measure.pi (fun i => Q i w) := rfl

/-- Each kernel reads only its own coordinate of the input. -/
def localKernels (Q : ∀ i, Kernel (D i) (X i)) [∀ i, IsMarkovKernel (Q i)] :
    Kernel (∀ i, D i) (∀ i, X i) :=
  independentKernel (fun i => (Q i).comap (fun x : ∀ j, D j => x i) (measurable_pi_apply i))

instance (Q : ∀ i, Kernel (D i) (X i)) [∀ i, IsMarkovKernel (Q i)] :
    IsMarkovKernel (localKernels Q) := by unfold localKernels; infer_instance

theorem localKernels_apply (Q : ∀ i, Kernel (D i) (X i)) [∀ i, IsMarkovKernel (Q i)] (x : ∀ i, D i) :
    localKernels Q x = Measure.pi (fun i => Q i (x i)) := rfl

namespace LocalKernels
variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Q : ∀ i, Kernel (D i) (X i)) [∀ i, IsMarkovKernel (Q i)]

/-- The output of a product of local channels still has a product law. -/
theorem bind_pi :
    (Measure.pi ν).bind (localKernels Q) = Measure.pi fun i => (ν i).bind (Q i) := by
  symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) (localKernels Q).measurable.aemeasurable]
  simp_rw [localKernels_apply, Measure.pi_pi]
  rw [lintegral_pi_unit_prod ν (fun i x => Q i x (A i))
    (fun i => (Q i).measurable_coe (hA i)) (fun _ _ => prob_le_one)]
  exact Finset.prod_congr rfl fun i _ =>
    (Measure.bind_apply (hA i) (Q i).measurable.aemeasurable).symm

/-- The input-output pairs are independent across coordinates. -/
theorem compProd_pi :
    (Measure.pi ν ⊗ₘ localKernels Q).map (fun z i => (z.1 i, z.2 i)) =
      Measure.pi (fun i => ν i ⊗ₘ Q i) := by
  symm
  apply Measure.pi_eq
  intro A hA
  have hm : Measurable (fun z : (∀ i, D i) × (∀ i, X i) => fun i => (z.1 i, z.2 i)) := by
    fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA),
    Measure.compProd_apply (hm (MeasurableSet.univ_pi hA))]
  have hh (x : ∀ i, D i) :
      Prod.mk x ⁻¹' ((fun z : (∀ i, D i) × (∀ i, X i) => fun i => (z.1 i,z.2 i)) ⁻¹' univ.pi A)
        = univ.pi (fun i => Prod.mk (x i) ⁻¹' A i) := by
    ext y
    simp [Set.mem_pi]
  simp_rw [hh, localKernels_apply, Measure.pi_pi]
  rw [lintegral_pi_unit_prod ν (fun i x => Q i x (Prod.mk x ⁻¹' A i))
    (fun i => Kernel.measurable_kernel_prodMk_left (hA i)) (fun _ _ => prob_le_one)]
  exact Finset.prod_congr rfl fun i _ => (Measure.compProd_apply (hA i)).symm

/-- A common posterior input with independent coordinates can be
followed by conditionally independent local randomizations. -/
theorem comp_independent (A : ∀ i, Kernel W (D i)) [∀ i, IsMarkovKernel (A i)] :
    localKernels Q ∘ₖ independentKernel A =
      independentKernel (fun i => Q i ∘ₖ A i) := by
  ext1 w
  exact bind_pi (fun i => A i w) Q

variable [∀ i, Nonempty (D i)] [∀ i, StandardBorelSpace (D i)]

/-- Disintegration along a product of local maps.
The joint distribution of the mapped and original tuples is obtained
by sampling from each of the local inverse conditional laws. -/
theorem disintegrate_pi (f : ∀ i, D i → X i) (hf : ∀ i, Measurable (f i)) :
    (Measure.pi ν).map (fun x => (fun i => f i (x i), x)) =
      Measure.pi (fun i => (ν i).map (f i)) ⊗ₘ
        localKernels (fun i => condDistrib id (f i) (ν i)) := by
  let R (i) := condDistrib id (f i) (ν i)
  let μ (i) := (ν i).map (f i)
  letI (i : ι) : IsProbabilityMeasure (μ i) :=
    Measure.isProbabilityMeasure_map (hf i).aemeasurable
  have he (i) : μ i ⊗ₘ R i = (ν i).map (fun x => (f i x,x)) :=
    compProd_map_condDistrib measurable_id.aemeasurable
  let φ := fun z : (∀ i, X i) × (∀ i, D i) => fun i => (z.1 i,z.2 i)
  let ψ := fun z : ∀ i, X i × D i => (fun i => (z i).1,fun i => (z i).2)
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  have hf' (i) : Measurable (fun x => (f i x,x)) := (hf i).prodMk measurable_id
  haveI hp (i : ι) : IsProbabilityMeasure ((ν i).map (fun x => (f i x,x))) :=
    Measure.isProbabilityMeasure_map (hf' i).aemeasurable
  have hh : (Measure.pi μ ⊗ₘ localKernels R).map φ =
      (Measure.pi ν).map (fun x i => (f i (x i), x i)) := by
    rw [show (Measure.pi μ ⊗ₘ localKernels R).map φ = _ from compProd_pi μ R,
      Measure.pi_map_pi (f := fun i x => (f i x,x)) (fun i => (hf' i).aemeasurable)]
    exact congrArg Measure.pi (funext he)
  have hx := congrArg (Measure.map ψ) hh
  rw [Measure.map_map hψ hφ, show ψ ∘ φ = id from rfl, Measure.map_id,
    Measure.map_map hψ (show Measurable (fun x : ∀ i, D i => fun i => (f i (x i), x i)) from
      measurable_pi_lambda _ fun i => (hf' i).comp (measurable_pi_apply i))] at hx
  exact hx.symm

end LocalKernels

end FormalDP
end
