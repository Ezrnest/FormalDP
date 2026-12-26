import FormalDP.Statistics.DensityModels.SamplingDensity
import FormalDP.Probability.PosteriorExpectation
import FormalDP.Statistics.DQM.Experiments.ProductKernel
import FormalDP.Probability.DominatedKernel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Likelihood and score after randomization

Disintegrate the probability reference once. Integrating a parameter
density against this fixed posterior gives the likelihood of an
arbitrary randomized statistic in Assumption 1(vii). The same formula
for a weighted vector gives its conditional expectation multiplied by
the output likelihood. No positivity is required of the input density.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
namespace SamplingDensity

variable {p : ℕ} {Θ : Set (E p)} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X]
    {P : E p → Measure X} {s : E p → X → E p}
    (A : SamplingDensity Θ P s) (K : Kernel X Y) [IsMarkovKernel K]

def outputDensity (θ : E p) (y : Y) : ℝ≥0 :=
  (∫ x, (A.density θ x : ℝ) ∂(K†A.ref) y).toNNReal

theorem outputDensity_coe (θ : E p) (y : Y) :
    (A.outputDensity K θ y : ℝ) = ∫ x, (A.density θ x : ℝ) ∂(K†A.ref) y :=
  Real.coe_toNNReal _ (integral_nonneg fun x => (A.density θ x).coe_nonneg)

theorem measurable_outputDensity :
    Measurable (fun z : E p × Y => A.outputDensity K z.1 z.2) := by
  let L : Kernel (E p × Y) X := (K†A.ref).comap Prod.snd measurable_snd
  have hm : StronglyMeasurable
      (fun z : (E p × Y) × X => (A.density z.1.1 z.2 : ℝ)) :=
    (A.measurable.coe_nnreal_real.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  exact (hm.integral_kernel_prod_right' (κ := L)).measurable.real_toNNReal

theorem measurable_outputDensity_at (θ) : Measurable (A.outputDensity K θ) := by
  simpa only [Function.comp_def] using
    (A.measurable_outputDensity K).comp (measurable_prodMk_left (x := θ) (β := Y))

variable {θ : E p} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

omit [StandardBorelSpace X] [Nonempty X] [CompleteSpace B] in
theorem weighted_integrable (hθ : θ ∈ Θ) {u : X → B} (hu : Integrable u (P θ)) :
    Integrable (fun x => (A.density θ x : ℝ) • u x) A.ref := by
  rw [← A.law θ hθ] at hu
  exact (integrable_withDensity_iff_integrable_coe_smul₀ (A.measurable_at θ).aemeasurable).mp hu

variable [IsProbabilityMeasure (P θ)]

theorem setIntegral_weighted_posterior (hθ : θ ∈ Θ) {u : X → B}
    (hu : Integrable u (P θ)) {U : Set Y} (hU : MeasurableSet U) :
    (∫ y in U, ∫ x, u x ∂(K†(P θ)) y ∂(P θ).bind K) =
      ∫ y in U, ∫ x, (A.density θ x : ℝ) • u x ∂(K†A.ref) y ∂A.ref.bind K := by
  rw [setIntegral_posterior _ _ hu hU,
    setIntegral_posterior _ _ (A.weighted_integrable hθ hu) hU,
    ← A.law θ hθ, withDensity_compProd_input _ _ (A.measurable_at θ)]
  exact setIntegral_withDensity_eq_setIntegral_smul (f := fun z : X × Y => A.density θ z.1)
    ((A.measurable_at θ).comp measurable_fst) (fun z => u z.1) (measurable_snd hU)

theorem integrable_outputDensity (hθ : θ ∈ Θ) :
    Integrable (fun y => (A.outputDensity K θ y : ℝ)) (A.ref.bind K) := by
  have hi := A.weighted_integrable hθ (integrable_const (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hi
  simp only [outputDensity_coe]
  exact integrable_posterior_integral _ _ hi

/-- All the output laws have this same probability reference. -/
theorem output_law (hθ : θ ∈ Θ) :
    (A.ref.bind K).withDensity (fun y => (A.outputDensity K θ y : ℝ≥0∞)) = (P θ).bind K := by
  ext U hU
  have hl := A.setIntegral_weighted_posterior K hθ (integrable_const (1 : ℝ)) hU
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at hl
  have hi := ofReal_integral_eq_lintegral_ofReal
    ((A.integrable_outputDensity K hθ).restrict (s := U))
    (Filter.Eventually.of_forall fun y => (A.outputDensity K θ y).coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at hi
  rw [withDensity_apply _ hU, ← hi]
  simp only [outputDensity_coe, ← hl]
  rw [ofReal_measureReal, Measure.restrict_apply_univ]

omit [StandardBorelSpace X] [Nonempty X] [IsMarkovKernel K] [IsProbabilityMeasure (P θ)] in
theorem output_ac (hθ : θ ∈ Θ) : (P θ).bind K ≪ A.ref.bind K :=
  bind_absolutelyContinuous K (A.ac hθ)

theorem outputDensity_pos (hθ : θ ∈ Θ) :
    ∀ᵐ y ∂(P θ).bind K, 0 < (A.outputDensity K θ y : ℝ) := by
  rw [← A.output_law K hθ, ae_withDensity_iff (A.measurable_outputDensity_at K θ).coe_nnreal_ennreal]
  refine Filter.Eventually.of_forall fun y hy => ?_
  exact NNReal.coe_pos.mpr (pos_of_ne_zero (by simpa using hy))

/-- Bayes' formula for an integrable vector. Multiplication by the
marginal density makes the formula valid also where it vanishes. -/
theorem weighted_posterior (hθ : θ ∈ Θ) {u : X → B} (hu : Integrable u (P θ)) :
    (fun y => (A.outputDensity K θ y : ℝ) • ∫ x, u x ∂(K†(P θ)) y) =ᵐ[A.ref.bind K]
      fun y => ∫ x, (A.density θ x : ℝ) • u x ∂(K†A.ref) y := by
  have hi := integrable_posterior_integral (P θ) K hu
  have hj : Integrable (fun y => ∫ x, u x ∂(K†(P θ)) y)
      ((A.ref.bind K).withDensity (fun y => (A.outputDensity K θ y : ℝ≥0∞))) := by
    rw [A.output_law K hθ]
    exact hi
  have hm := A.measurable_outputDensity_at K θ
  have ha := (integrable_withDensity_iff_integrable_coe_smul₀ hm.aemeasurable).mp hj
  have hb := integrable_posterior_integral A.ref K (A.weighted_integrable hθ hu)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => ha.integrableOn)
    (fun _ _ _ => hb.integrableOn)
  intro U hU _
  refine (setIntegral_withDensity_eq_setIntegral_smul hm
    (fun y => ∫ x, u x ∂(K†(P θ)) y) hU).symm.trans ?_
  rw [A.output_law K hθ]
  exact A.setIntegral_weighted_posterior K hθ hu hU

/-- At each interior parameter the posterior average of the density
gradient is the output likelihood times the posterior raw score. -/
theorem weighted_score (hθ : θ ∈ interior Θ) (hi : Integrable (s θ) (P θ)) :
    (fun y => (A.outputDensity K θ y : ℝ) • ∫ x, s θ x ∂(K†(P θ)) y) =ᵐ[A.ref.bind K]
      fun y => ∫ x, gradient (fun t => (A.density t x : ℝ)) θ ∂(K†A.ref) y := by
  refine (A.weighted_posterior K (interior_subset hθ) hi).trans ?_
  exact Filter.Eventually.of_forall fun y =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => (A.score θ hθ x).gradient.symm)

/-- Differentiation under the *fixed reference posterior*, at a
specified parameter and almost every observed value. -/
def OutputInterchange (θ : E p) : Prop :=
  ∀ᵐ y ∂(P θ).bind K,
    HasGradientAt (fun t => ∫ x, (A.density t x : ℝ) ∂(K†A.ref) y)
      (∫ x, gradient (fun t => (A.density t x : ℝ)) θ ∂(K†A.ref) y) θ

section Finite
variable [Finite X]

/-- With a finite input the reference posterior is a finite sum,
so its output density is continuously differentiable for *every*
output. The output alphabet and its reference can be continuous. -/
theorem finite_output_smooth (y : Y) :
    ContDiffOn ℝ 1 (fun t => (A.outputDensity K t y : ℝ)) Θ := by
  letI := Fintype.ofFinite X
  simp only [outputDensity_coe, integral_fintype Integrable.of_finite]
  exact ContDiffOn.sum fun x _ => (A.smooth x).const_smul _

omit [IsProbabilityMeasure (P θ)] in
/-- Pointwise differentiation under the posterior at any parameter
where the input mass functions are differentiable. -/
theorem finite_output_gradient
    (hd : ∀ x, DifferentiableAt ℝ (fun t => (A.density t x : ℝ)) θ) (y : Y) :
    HasGradientAt (fun t => (A.outputDensity K t y : ℝ))
      (∫ x, gradient (fun t => (A.density t x : ℝ)) θ ∂(K†A.ref) y) θ := by
  letI := Fintype.ofFinite X
  simp only [outputDensity_coe, integral_fintype Integrable.of_finite,
    hasGradientAt_iff_hasFDerivAt, map_sum, map_smulₛₗ, conj_trivial]
  exact HasFDerivAt.fun_sum fun x _ => (hd x).hasGradientAt.hasFDerivAt.const_smul
    (((K†A.ref) y).real {x})

omit [IsProbabilityMeasure (P θ)] in
theorem outputInterchange_of_finite (hθ : θ ∈ interior Θ) : A.OutputInterchange K θ := by
  apply Filter.Eventually.of_forall
  intro y
  simpa only [outputDensity_coe] using A.finite_output_gradient K
    (fun x => (A.score θ hθ x).hasFDerivAt.differentiableAt) y

end Finite

/-- Differentiation at a specified point, also at a boundary point
when the raw statistical model extends differentiably across it. -/
theorem hasGradientAt_log_output_of_score (hθ : θ ∈ Θ) (hi : Integrable (s θ) (P θ))
    (hs : ∀ x, HasGradientAt (fun t => (A.density t x : ℝ))
      ((A.density θ x : ℝ) • s θ x) θ) (hd : A.OutputInterchange K θ) :
    ∀ᵐ y ∂(P θ).bind K, HasGradientAt (fun t => Real.log (A.outputDensity K t y : ℝ))
      (∫ x, s θ x ∂(K†(P θ)) y) θ := by
  filter_upwards [hd, (A.output_ac K hθ).ae_le (A.weighted_posterior K hθ hi),
    A.outputDensity_pos K hθ] with y hy he hp
  have ha : HasGradientAt (fun t => (A.outputDensity K t y : ℝ))
      ((A.outputDensity K θ y : ℝ) • ∫ x, s θ x ∂(K†(P θ)) y) θ := by
    rw [he]
    simp only [outputDensity_coe]
    simpa only [fun x => (hs x).gradient] using hy
  have hz := ha.hasFDerivAt.log hp.ne'
  simp only [map_smulₛₗ, conj_trivial, inv_smul_smul₀ hp.ne'] at hz
  exact hz

/-- Sufficient conditions for the first equality of
`eq:transcript-score-projection` with the actual log likelihood. -/
theorem hasGradientAt_log_output (hθ : θ ∈ interior Θ) (hi : Integrable (s θ) (P θ))
    (hd : A.OutputInterchange K θ) :
    ∀ᵐ y ∂(P θ).bind K, HasGradientAt (fun t => Real.log (A.outputDensity K t y : ℝ))
      (∫ x, s θ x ∂(K†(P θ)) y) θ :=
  A.hasGradientAt_log_output_of_score K (interior_subset hθ) hi (A.score θ hθ) hd

/-- Finite data at a regular point need no domination or information
assumption to project the raw score onto an arbitrary output. -/
theorem finite_log_projection [Finite X] (hθ : θ ∈ Θ)
    (hs : ∀ x, HasGradientAt (fun t => (A.density t x : ℝ))
      ((A.density θ x : ℝ) • s θ x) θ) :
    (fun z : X × Y => gradient (fun t => Real.log (A.outputDensity K t z.2 : ℝ)) θ)
      =ᵐ[P θ ⊗ₘ K] (P θ ⊗ₘ K)[s θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd
        ‹MeasurableSpace Y›] := by
  have hi : Integrable (s θ) (P θ) := Integrable.of_finite
  have hd : A.OutputInterchange K θ := by
    apply Filter.Eventually.of_forall
    intro y
    simpa only [outputDensity_coe] using A.finite_output_gradient K
      (fun x => (hs x).hasFDerivAt.differentiableAt) y
  exact (eq_posterior_iff (P θ) K hi
    (fun y => gradient (fun t => Real.log (A.outputDensity K t y : ℝ)) θ)).mp
      ((A.hasGradientAt_log_output_of_score K hθ hi hs hd).mono fun _ hy => hy.gradient)

theorem log_output_projection (hθ : θ ∈ interior Θ) (hi : Integrable (s θ) (P θ))
    (hd : A.OutputInterchange K θ) :
    (fun z : X × Y => gradient (fun t => Real.log (A.outputDensity K t z.2 : ℝ)) θ)
      =ᵐ[P θ ⊗ₘ K] (P θ ⊗ₘ K)[s θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd
        ‹MeasurableSpace Y›] :=
  (eq_posterior_iff (P θ) K hi
    (fun y => gradient (fun t => Real.log (A.outputDensity K t y : ℝ)) θ)).mp
      ((A.hasGradientAt_log_output K hθ hi hd).mono fun _ hy => hy.gradient)

/-- Local integrable domination is checked before observing any
transcript. The envelope need not be common to different parameters. -/
def DominatedAt (θ : E p) : Prop :=
  ∃ V ∈ 𝓝 θ, ∃ g : X → ℝ, Integrable g A.ref ∧ ∀ᵐ x ∂A.ref, ∀ t ∈ V,
    ‖gradient (fun w => (A.density w x : ℝ)) t‖ ≤ g x

/-- A raw gradient envelope suffices for every randomized statistic.
No uniform bounds in the output variable are required. -/
theorem outputInterchange_of_dominated (hθ : θ ∈ interior Θ) (hd : A.DominatedAt θ) :
    A.OutputInterchange K θ := by
  obtain ⟨V,hV,g,hg,hb⟩ := hd
  let L : E p ≃L[ℝ] StrongDual ℝ (E p) := (InnerProductSpace.toDual ℝ (E p)).toContinuousLinearEquiv
  let G (t : E p) (x : X) := gradient (fun w => (A.density w x : ℝ)) t
  have hi := A.weighted_integrable (interior_subset hθ) (integrable_const (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hi
  have hm : Measurable (G θ) :=
    measurable_parameter_gradient (fun t x => (A.density t x : ℝ)) A.measurable.coe_nnreal_real
      (fun _ => θ) id measurable_const measurable_id
      (fun x => (A.score θ hθ x).differentiableAt)
  apply (A.output_ac K (interior_subset hθ)).ae_le
  filter_upwards [integrable_posterior_ae A.ref K hg, integrable_posterior_ae A.ref K hi,
    ae_posterior_of_ae A.ref K hb] with y hgy hiy hby
  change HasFDerivAt _ (L (∫ x, G θ x ∂(K†A.ref) y)) θ
  rw [← L.integral_comp_comm (μ := (K†A.ref) y) (G θ)]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun t x => L (G t x))
    (bound := g) (inter_mem hV (isOpen_interior.mem_nhds hθ))
  · exact Eventually.of_forall fun t => (A.measurable_at t).coe_nnreal_real.aestronglyMeasurable
  · exact hiy
  · exact (L.continuous.measurable.comp hm).aestronglyMeasurable
  · filter_upwards [hby] with x hx t ht
    change ‖InnerProductSpace.toDual ℝ (E p) (G t x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact hx t ht.1
  · exact hgy
  · refine Eventually.of_forall fun x t ht => ?_
    exact ((A.score t ht.2 x).differentiableAt.hasGradientAt).hasFDerivAt

end SamplingDensity
end FormalDP
end
