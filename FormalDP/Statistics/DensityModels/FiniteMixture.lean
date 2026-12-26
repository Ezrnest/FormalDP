import FormalDP.Statistics.DensityModels.ObservationDensity

/-!
# Finite mixtures of output laws

The reference measure is the unnormalized sum of the conditional output
laws. Use the posterior of the counting measure to write its density.
The output space is only assumed measurable.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP.FiniteMixture

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype X] [StandardBorelSpace X] [Nonempty X]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure X)

omit [Nonempty X] [IsMarkovKernel K] in
theorem mixture_law :
    μ.bind K = ∑ x, μ {x} • K x := by
  ext s hs
  rw [Measure.bind_apply hs K.aemeasurable, lintegral_countable', ← Measure.sum_fintype,
    Measure.sum_apply _ hs]
  exact tsum_congr fun x => mul_comm _ _

omit [Nonempty X] [IsMarkovKernel K] in
theorem reference :
    (Measure.count : Measure X).bind K = ∑ x, K x := by
  simp only [mixture_law, Measure.count_singleton, one_smul]

omit [Nonempty X] [IsMarkovKernel K] in
theorem dominated :
    μ.bind K ≪ ∑ x, K x := by
  rw [← reference]
  apply bind_absolutelyContinuous
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  have he : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
    have h := measure_mono (μ := Measure.count) (Set.singleton_subset_iff.mpr hx)
    rw [Measure.count_singleton, hs] at h
    exact one_ne_zero (nonpos_iff_eq_zero.mp h)
  rw [he, measure_empty]

/-- Output density against the sum of all component laws. -/
def density (y : Y) : ℝ≥0 :=
  (∫ x, μ.real {x} ∂(K†Measure.count) y).toNNReal

theorem density_coe (y : Y) :
    (density K μ y : ℝ) = ∫ x, μ.real {x} ∂(K†Measure.count) y :=
  Real.coe_toNNReal _ (integral_nonneg fun _ => measureReal_nonneg)

theorem density_sum (y : Y) :
    (density K μ y : ℝ) = ∑ x, ((K†Measure.count) y).real {x} * μ.real {x} := by
  rw [density_coe, integral_fintype Integrable.of_finite]
  rfl

theorem density_measurable : Measurable (density K μ) := by
  have hm : StronglyMeasurable (fun z : Y × X => μ.real {z.2}) :=
    ((measurable_of_countable (fun x => μ.real {x})).comp measurable_snd).stronglyMeasurable
  exact (hm.integral_kernel_prod_right' (κ := K†Measure.count)).measurable.real_toNNReal

variable [IsProbabilityMeasure μ]

omit [Nonempty X] in
private theorem joint_law :
    (Measure.count ⊗ₘ K).withDensity (fun z => μ {z.1}) = μ ⊗ₘ K := by
  have hw : Measure.count.withDensity (fun x => μ {x}) = μ := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
      Measure.count_singleton, mul_one]
  have h := withDensity_compProd_input (μ := Measure.count) K
    (fun x => (μ {x}).toNNReal) (measurable_of_countable _)
  simp only [ENNReal.coe_toNNReal (measure_ne_top μ _), hw] at h
  exact h.symm

private theorem posterior_set {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (u : X → B) {U : Set Y} (hU : MeasurableSet U) :
    (∫ y in U, ∫ x, u x ∂(K†μ) y ∂μ.bind K) =
      ∫ y in U, ∫ x, μ.real {x} • u x ∂(K†Measure.count) y ∂Measure.count.bind K := by
  rw [setIntegral_posterior _ _ Integrable.of_finite hU,
    setIntegral_posterior _ _ Integrable.of_finite hU, ← joint_law]
  exact setIntegral_withDensity_eq_setIntegral_toReal_smul
    ((measurable_of_countable (fun x => μ {x})).comp measurable_fst)
    (ae_of_all _ fun z => measure_lt_top μ {z.1}) (fun z => u z.1) (measurable_snd hU)

theorem density_law :
    (∑ x, K x : Measure Y).withDensity (fun y => (density K μ y : ℝ≥0∞)) = μ.bind K := by
  have hi : Integrable (fun y => (density K μ y : ℝ)) (Measure.count.bind K) := by
    simp only [density_coe]
    exact integrable_posterior_integral _ _ Integrable.of_finite
  rw [← reference]
  ext U hU
  have h := posterior_set K μ (fun _ => (1 : ℝ)) hU
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  have he := ofReal_integral_eq_lintegral_ofReal (hi.restrict (s := U))
    (Filter.Eventually.of_forall fun y => (density K μ y).coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at he
  rw [withDensity_apply _ hU, ← he]
  simp only [density_coe, ← h]
  rw [ofReal_measureReal, Measure.restrict_apply_univ]

/-- The conditional expectation identity only needs positivity almost
everywhere under the output law, even when some input masses vanish. -/
theorem density_ae_pos :
    ∀ᵐ y ∂μ.bind K, 0 < (density K μ y : ℝ) := by
  rw [← density_law K μ, ae_withDensity_iff (density_measurable K μ).coe_nnreal_ennreal]
  refine Filter.Eventually.of_forall fun y hy => ?_
  exact NNReal.coe_pos.mpr (pos_of_ne_zero (by simpa using hy))

omit [IsProbabilityMeasure μ] in
/-- Strictly positive input masses give a positive version at every output. -/
theorem density_pos (hp : ∀ x, 0 < μ.real {x}) (y : Y) :
    0 < (density K μ y : ℝ) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ (fun x => μ.real {x})
    Finset.univ_nonempty
  rw [density_coe]
  have h := integral_mono (μ := (K†Measure.count) y) (integrable_const (μ.real {x}))
    (show Integrable (fun z => μ.real {z}) _ from Integrable.of_finite)
    (fun z => hx z (Finset.mem_univ z))
  simp only [integral_const, probReal_univ, one_smul] at h
  exact (hp x).trans_le h

variable {p : ℕ}

private theorem weighted_score (u : X → E p) :
    (fun y => (density K μ y : ℝ) • ∫ x, u x ∂(K†μ) y) =ᵐ[μ.bind K]
      fun y => ∫ x, μ.real {x} • u x ∂(K†Measure.count) y := by
  have hm := density_measurable K μ
  have hw : (Measure.count.bind K).withDensity (fun y => (density K μ y : ℝ≥0∞)) =
      μ.bind K := by rw [reference, density_law]
  have hi : Integrable (fun y => ∫ x, u x ∂(K†μ) y)
      ((Measure.count.bind K).withDensity (fun y => (density K μ y : ℝ≥0∞))) := by
    rw [hw]
    exact integrable_posterior_integral μ K Integrable.of_finite
  have hleft := (integrable_withDensity_iff_integrable_coe_smul hm).mp hi
  have hright := integrable_posterior_integral (Measure.count : Measure X) K
    (show Integrable (fun x => μ.real {x} • u x) Measure.count from Integrable.of_finite)
  have hac := dominated K μ
  rw [← reference] at hac
  apply hac.ae_le
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hleft.integrableOn)
    (fun _ _ _ => hright.integrableOn)
  intro U hU _
  refine (setIntegral_withDensity_eq_setIntegral_smul hm
    (fun y => ∫ x, u x ∂(K†μ) y) hU).symm.trans ?_
  rw [hw]
  exact posterior_set K μ u hU

variable (P : E p → Measure X) {θ : E p} (u : X → E p)

/-- Differentiation of the finite mixture at a point, including boundary
points at which the component weights extend differentiably. -/
theorem density_gradient
    (hd : ∀ x, HasGradientAt (fun t => (P t).real {x}) ((P θ).real {x} • u x) θ)
    (y : Y) :
    HasGradientAt (fun t => (density K (P t) y : ℝ))
      (∫ x, (P θ).real {x} • u x ∂(K†Measure.count) y) θ := by
  simp only [density_coe, integral_fintype Integrable.of_finite,
    hasGradientAt_iff_hasFDerivAt, map_sum, map_smulₛₗ, conj_trivial]
  refine HasFDerivAt.fun_sum fun x _ => ?_
  have h := (hd x).hasFDerivAt.const_smul (((K†Measure.count) y).real {x})
  simp only [map_smulₛₗ, conj_trivial] at h
  exact h

theorem density_gradient_sum
    (hd : ∀ x, HasGradientAt (fun t => (P t).real {x}) ((P θ).real {x} • u x) θ)
    (y : Y) :
    HasGradientAt (fun t => (density K (P t) y : ℝ))
      (∑ x, ((K†Measure.count) y).real {x} • (P θ).real {x} • u x) θ := by
  rw [← integral_fintype (μ := (K†Measure.count) y)
    (f := fun x => (P θ).real {x} • u x) Integrable.of_finite]
  exact density_gradient K P u hd y

/-- The gradient identity is required at the parameter of interest,
including at zero masses. No extension of the output space is needed. -/
theorem score_projection [IsProbabilityMeasure (P θ)]
    (hd : ∀ x, HasGradientAt (fun t => (P t).real {x}) ((P θ).real {x} • u x) θ) :
    (fun z : X × Y => gradient (fun t => Real.log (density K (P t) z.2 : ℝ)) θ)
      =ᵐ[P θ ⊗ₘ K] (P θ ⊗ₘ K)[u ∘ Prod.fst | MeasurableSpace.comap Prod.snd
        ‹MeasurableSpace Y›] := by
  refine (eq_posterior_iff (P θ) K (show Integrable u (P θ) from Integrable.of_finite)
    (fun y => gradient (fun t => Real.log (density K (P t) y : ℝ)) θ)).mp ?_
  filter_upwards [weighted_score K (P θ) u, density_ae_pos K (P θ)] with y hy hpos
  have h := density_gradient K P u hd y
  rw [← hy] at h
  have hg : HasGradientAt (fun t => Real.log (density K (P t) y : ℝ))
      (∫ x, u x ∂(K†(P θ)) y) θ := by
    have hh := h.hasFDerivAt.log hpos.ne'
    simp only [map_smulₛₗ, conj_trivial, inv_smul_smul₀ hpos.ne'] at hh
    exact hh
  exact hg.gradient

end

end FormalDP.FiniteMixture
