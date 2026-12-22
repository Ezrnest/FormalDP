import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import FormalDP.Probability.WeakConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak convergence for actual additive-noise outputs

The output law below is the pushforward of the independent product law by
addition.  It is also exposed as the actual bind of the additive noise
kernel.  This keeps the weak-continuity theorem independent of centering,
privacy, or moment assumptions on the noise law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace FormalDP

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The independent sum of two probability laws, represented by the actual
pushforward of their product under addition. -/
noncomputable def additiveOutputProbabilityMeasure
    (P Q : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ProbabilityMeasure.map (P.prod Q) ((show Continuous (fun p : E × E => p.1 + p.2) by fun_prop).measurable.aemeasurable)

@[simp] theorem additiveOutputProbabilityMeasure_coe
    (P Q : ProbabilityMeasure E) :
    (additiveOutputProbabilityMeasure P Q : Measure E) =
      ((P.prod Q : ProbabilityMeasure (E × E)) : Measure (E × E)).map
        (fun p : E × E => p.1 + p.2) := rfl

/-- The law of a fixed input translated by an arbitrary noise law. -/
noncomputable def translatedProbabilityMeasure
    (x : E) (Q : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ProbabilityMeasure.map Q ((show Continuous (fun y : E => x + y) by fun_prop).measurable.aemeasurable)

omit [SecondCountableTopology E] in
@[simp] theorem translatedProbabilityMeasure_coe
    (x : E) (Q : ProbabilityMeasure E) :
    (translatedProbabilityMeasure x Q : Measure E) =
      (Q : Measure E).map (fun y : E => x + y) := rfl

noncomputable def additiveNoiseKernel (Q : ProbabilityMeasure E) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E (Q : Measure E)).map
    (fun p : E × E => p.1 + p.2)

instance additiveNoiseKernel_isMarkov (Q : ProbabilityMeasure E) :
    IsMarkovKernel (additiveNoiseKernel Q) := by
  unfold additiveNoiseKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The actual bind output of the additive noise kernel. -/
noncomputable def additiveNoiseBindProbabilityMeasure
    (P Q : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(P : Measure E).bind (additiveNoiseKernel Q),
    isProbabilityMeasure_bind (additiveNoiseKernel Q).aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)⟩

@[simp] theorem additiveNoiseBindProbabilityMeasure_coe
    (P Q : ProbabilityMeasure E) :
    (additiveNoiseBindProbabilityMeasure P Q : Measure E) =
      (P : Measure E).bind (additiveNoiseKernel Q) := rfl

theorem additiveNoiseBindProbabilityMeasure_eq_output_measure
    (P Q : ProbabilityMeasure E) :
    (additiveNoiseBindProbabilityMeasure P Q : Measure E) =
      (additiveOutputProbabilityMeasure P Q : Measure E) := by
  change (P : Measure E).bind (additiveNoiseKernel Q) =
    Measure.map (fun p : E × E => p.1 + p.2)
      ((P.prod Q : ProbabilityMeasure (E × E)) : Measure (E × E))
  unfold additiveNoiseKernel
  rw [← Measure.map_comp (P : Measure E)
    (Kernel.id ×ₖ Kernel.const E (Q : Measure E)) (by fun_prop)]
  rw [← Measure.compProd_eq_comp_prod (P : Measure E)
    (Kernel.const E (Q : Measure E))]
  rw [Measure.compProd_const]
  rfl

@[simp] theorem additiveNoiseBindProbabilityMeasure_eq_output
    (P Q : ProbabilityMeasure E) :
    additiveNoiseBindProbabilityMeasure P Q =
      additiveOutputProbabilityMeasure P Q := by
  apply Subtype.ext
  exact additiveNoiseBindProbabilityMeasure_eq_output_measure P Q

@[simp] theorem additiveNoiseKernel_apply (Q : ProbabilityMeasure E) (x : E) :
    additiveNoiseKernel Q x = (Q : Measure E).map (fun y : E => x + y) := by
  rw [additiveNoiseKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem additiveProbabilityMeasure_prod_tendsto
    (P : ℕ → ProbabilityMeasure E) (Q : ℕ → ProbabilityMeasure E)
    (P₀ Q₀ : ProbabilityMeasure E)
    (hP : Tendsto P atTop (𝓝 P₀)) (hQ : Tendsto Q atTop (𝓝 Q₀)) :
    Tendsto (fun n => (P n).prod (Q n)) atTop (𝓝 (P₀.prod Q₀)) := by
  have hpair : Tendsto (fun n => (P n, Q n)) atTop (𝓝 (P₀, Q₀)) := by
    rw [nhds_prod_eq]
    exact hP.prodMk hQ
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp hpair

theorem additiveNoiseOutputProbabilityMeasure_tendsto
    (P : ℕ → ProbabilityMeasure E) (Q : ℕ → ProbabilityMeasure E)
    (P₀ Q₀ : ProbabilityMeasure E)
    (hP : Tendsto P atTop (𝓝 P₀)) (hQ : Tendsto Q atTop (𝓝 Q₀)) :
    Tendsto (fun n => additiveOutputProbabilityMeasure (P n) (Q n)) atTop
      (𝓝 (additiveOutputProbabilityMeasure P₀ Q₀)) := by
  have hprod := additiveProbabilityMeasure_prod_tendsto P Q P₀ Q₀ hP hQ
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod (by fun_prop)

omit [SecondCountableTopology E] in
theorem translatedProbabilityMeasure_tendsto
    (x : E) (Q : ℕ → ProbabilityMeasure E) (Q₀ : ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) :
    Tendsto (fun n => translatedProbabilityMeasure x (Q n)) atTop
      (𝓝 (translatedProbabilityMeasure x Q₀)) := by
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ (by fun_prop)

theorem additiveNoiseBindProbabilityMeasure_tendsto
    (P : ℕ → ProbabilityMeasure E) (Q : ℕ → ProbabilityMeasure E)
    (P₀ Q₀ : ProbabilityMeasure E)
    (hP : Tendsto P atTop (𝓝 P₀)) (hQ : Tendsto Q atTop (𝓝 Q₀)) :
    Tendsto (fun n => additiveNoiseBindProbabilityMeasure (P n) (Q n)) atTop
      (𝓝 (additiveNoiseBindProbabilityMeasure P₀ Q₀)) := by
  simpa only [additiveNoiseBindProbabilityMeasure_eq_output] using
    additiveNoiseOutputProbabilityMeasure_tendsto P Q P₀ Q₀ hP hQ

/-- Adding the same independent noise cannot increase bounded-Lipschitz
distance. The noise may change with both the sample size and parameter. -/
theorem boundedLipschitzDist_additive_le
    (P Q N : ProbabilityMeasure E) :
    boundedLipschitzDist (additiveOutputProbabilityMeasure P N)
      (additiveOutputProbabilityMeasure Q N) ≤ boundedLipschitzDist P Q := by
  apply ciSup_le
  intro f
  let F : E × E →ᵇ ℝ := f.val.compContinuous ⟨fun z => z.1 + z.2, by fun_prop⟩
  have hi (R : ProbabilityMeasure E) : Integrable F ((R : Measure E).prod N) := F.integrable _
  have heq (R : ProbabilityMeasure E) :
      (∫ z, f.val z ∂(additiveOutputProbabilityMeasure R N : Measure E)) =
        ∫ y, ∫ x, f.val (x + y) ∂R ∂N := by
    rw [additiveOutputProbabilityMeasure_coe]
    change (∫ z, f.val z ∂(((R : Measure E).prod N).map (fun z => z.1 + z.2))) = _
    rw [integral_map (by fun_prop) f.val.continuous.aestronglyMeasurable]
    exact integral_prod_symm F (hi R)
  have hbound (y : E) :
      |(∫ x, f.val (x + y) ∂P) - ∫ x, f.val (x + y) ∂Q| ≤ boundedLipschitzDist P Q := by
    let g : E →ᵇ ℝ := f.val.compContinuous ⟨fun x => x + y, by fun_prop⟩
    have hg : LipschitzWith 1 g := by
      apply LipschitzWith.of_dist_le_mul
      intro x z
      change dist (f.val (x + y)) (f.val (z + y)) ≤ _
      simpa only [NNReal.coe_one, one_mul, dist_add_right] using f.property.2.dist_le_mul (x + y) (z + y)
    exact unitBoundedLipschitz_integral_le_dist P Q
      ⟨g, (BoundedContinuousFunction.norm_compContinuous_le _ _).trans f.property.1, hg⟩
  have hi' (R : ProbabilityMeasure E) :
      Integrable (fun y => ∫ x, f.val (x + y) ∂R) (N : Measure E) :=
    (hi R).integral_prod_right
  rw [heq P, heq Q, ← integral_sub (hi' P) (hi' Q)]
  have hnorm := norm_integral_le_of_norm_le_const (μ := (N : Measure E))
    (f := fun y => (∫ x, f.val (x + y) ∂P) - ∫ x, f.val (x + y) ∂Q)
    (C := boundedLipschitzDist P Q)
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hbound y)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm

/-- An additive continuous readout transports the actual independent sum
into the sum of the independently transported laws. -/
theorem additiveOutputProbabilityMeasure_map
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    (P Q : ProbabilityMeasure E) (g : E → F) (hg : Continuous g)
    (hadd : ∀ x y, g (x + y) = g x + g y) :
    (additiveOutputProbabilityMeasure P Q).map hg.measurable.aemeasurable =
      additiveOutputProbabilityMeasure (P.map hg.measurable.aemeasurable)
        (Q.map hg.measurable.aemeasurable) := by
  apply Subtype.ext
  change (((P : Measure E).prod Q).map (fun z => z.1 + z.2)).map g =
    (((P : Measure E).map g).prod ((Q : Measure E).map g)).map (fun z => z.1 + z.2)
  rw [Measure.map_prod_map _ _ hg.measurable hg.measurable,
    Measure.map_map hg.measurable (by fun_prop),
    Measure.map_map (by fun_prop) (hg.measurable.prodMap hg.measurable)]
  congr 1
  funext z
  exact hadd z.1 z.2

/-- A zero independent perturbation leaves the input law unchanged. -/
@[simp] theorem additiveOutputProbabilityMeasure_dirac_zero (P : ProbabilityMeasure E) :
    additiveOutputProbabilityMeasure P ⟨Measure.dirac 0, inferInstance⟩ = P := by
  apply Subtype.ext
  change ((P : Measure E).prod (Measure.dirac 0)).map (fun z => z.1 + z.2) = (P : Measure E)
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, add_zero]
  exact Measure.map_id

/-- The contraction holds uniformly even for a varying, parameter-dependent
noise family, without any regularity requirement on that family. -/
theorem boundedLipschitzDist_additive_tendstoUniformlyOn
    {α : Type*} {S : Set α}
    (P Q N : ℕ → α → ProbabilityMeasure E)
    (h : TendstoUniformlyOn (fun n x => boundedLipschitzDist (P n x) (Q n x))
      (fun _ => 0) atTop S) :
    TendstoUniformlyOn (fun n x => boundedLipschitzDist
      (additiveOutputProbabilityMeasure (P n x) (N n x))
      (additiveOutputProbabilityMeasure (Q n x) (N n x))) (fun _ => 0) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro e he
  filter_upwards [h e he] with n hn x hx
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (boundedLipschitzDist_nonneg _ _)]
    using (boundedLipschitzDist_additive_le (P n x) (Q n x) (N n x)).trans_lt
      (by simpa only [Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (boundedLipschitzDist_nonneg _ _)] using hn x hx)

end FormalDP
