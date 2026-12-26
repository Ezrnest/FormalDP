import FormalDP.Statistics.VanTrees.Integration
import FormalDP.Statistics.VanTrees.Projection
import FormalDP.Statistics.VanTrees.Moments
import FormalDP.Statistics.DQM.Experiments.ProductKernel

/-!
# Statistics / VanTrees / Inequality

Joint density differentiation yields matrix and weighted van Trees risk bounds.
-/

section

/-! Van Trees under an explicit differentiable joint-density interface.
The mixed-moment identity is proved. The passage from the manuscript's DQM and
interchange hypotheses to this analytic interface is not asserted here. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
namespace FormalDP
variable {p : ℕ} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
  {π : Measure (E p)} [IsProbabilityMeasure π]
  (K : Kernel (E p) Y) [IsMarkovKernel K]

/-- A prior density times conditional experiment densities reconstructs the actual joint law. -/
theorem bayes_product_density_law (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (f : E p → Y → ℝ≥0) (hf : Measurable (fun z : E p × Y => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ) :
    (volume.prod ν).withDensity (fun z : E p × Y => ((ρ z.1 * f z.1 z.2 : ℝ≥0) : ℝ≥0∞)) =
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ K := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  have hprod : Measurable (fun z : E p × Y => ((ρ z.1 * f z.1 z.2 : ℝ≥0) : ℝ≥0∞)) :=
    ((hρ.comp measurable_fst).mul hf).coe_nnreal_ennreal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hprod.aemeasurable hφ.aemeasurable]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (hprod.fun_mul hφ).aemeasurable, Measure.lintegral_compProd hφ,
    lintegral_withDensity_eq_lintegral_mul₀ hρ.coe_nnreal_ennreal.aemeasurable]
  · apply lintegral_congr
    intro θ
    simp only [Pi.mul_apply]
    have hfy : AEMeasurable (fun y => (f θ y : ℝ≥0∞)) ν :=
      (hf.comp measurable_prodMk_left).coe_nnreal_ennreal.aemeasurable
    have hφy : AEMeasurable (fun y => φ (θ, y)) ν :=
      (hφ.comp measurable_prodMk_left).aemeasurable
    rw [← hl θ, lintegral_withDensity_eq_lintegral_mul₀ hfy hφy]
    simp only [Pi.mul_apply, ENNReal.coe_mul, mul_assoc]
    exact lintegral_const_mul'' _ (by fun_prop)
  · exact hφ.lintegral_kernel_prod_right'.aemeasurable

/-- Product differentiation yields the sum of prior and experiment scores. -/
theorem bayes_product_density_hasLineDeriv (ρ : E p → ℝ≥0) (f : E p → ℝ≥0)
    (r s : E p → E p) (θ b : E p)
    (hρ : HasLineDerivAt ℝ (fun x => (ρ x : ℝ)) ((ρ θ : ℝ) * ⟪r θ, b⟫) θ b)
    (hf : HasLineDerivAt ℝ (fun x => (f x : ℝ)) ((f θ : ℝ) * ⟪s θ, b⟫) θ b) :
    HasLineDerivAt ℝ (fun x => ((ρ x * f x : ℝ≥0) : ℝ))
      (((ρ θ * f θ : ℝ≥0) : ℝ) * ⟪r θ + s θ, b⟫) θ b := by
  unfold HasLineDerivAt at *
  convert! hρ.mul hf using 1
  simp only [NNReal.coe_mul, inner_add_left, zero_smul, add_zero]
  ring

/-- Only the prior support needs experiment differentiability; the product is locally
zero elsewhere, so no regularity of an arbitrary extension is imposed there. -/
theorem bayes_product_density_hasLineDeriv_of_support (ρ : E p → ℝ≥0) (f : E p → ℝ≥0)
    (r s : E p → E p) (θ b : E p)
    (hρ : HasLineDerivAt ℝ (fun x => (ρ x : ℝ)) ((ρ θ : ℝ) * ⟪r θ, b⟫) θ b)
    (hf : θ ∈ tsupport ρ → HasLineDerivAt ℝ (fun x => (f x : ℝ))
      ((f θ : ℝ) * ⟪s θ, b⟫) θ b) :
    HasLineDerivAt ℝ (fun x => ((ρ x * f x : ℝ≥0) : ℝ))
      (((ρ θ * f θ : ℝ≥0) : ℝ) * ⟪r θ + s θ, b⟫) θ b := by
  by_cases hθ : θ ∈ tsupport ρ
  · exact bayes_product_density_hasLineDeriv ρ f r s θ b hρ (hf hθ)
  · have he : (fun x => ((ρ x * f x : ℝ≥0) : ℝ)) =ᶠ[nhds θ] (fun _ => (0 : ℝ)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hθ] with x hx
      simp [hx]
    have hz : HasLineDerivAt ℝ (fun x => ((ρ x * f x : ℝ≥0) : ℝ)) 0 θ b :=
      he.hasLineDerivAt_iff.mpr ((hasFDerivAt_const (0 : ℝ) θ).hasLineDerivAt b)
    simpa [image_eq_zero_of_notMem_tsupport hθ] using hz

/-- Transport the proved density integration-by-parts identity to the actual Bayes law. -/
theorem bayes_density_mixed_moment (r : Score π p) (s : ∀ θ, Score (K θ) p)
    (hs : MemLp (fun z : E p × Y => (s z.1).toFun z.2) 2 (π ⊗ₘ K))
    (q : E p × Y → ℝ≥0) (hq : AEMeasurable q (volume.prod ν))
    (hlaw : (volume.prod ν).withDensity (fun z => (q z : ℝ≥0∞)) = π ⊗ₘ K)
    (T : Y → E p) (a b : E p)
    (he : MemLp (fun z : E p × Y => ⟪T z.2 - z.1, a⟫) 2 (π ⊗ₘ K))
    (hd : ∀ᵐ y ∂ν, ∀ θ, HasLineDerivAt ℝ (fun x => (q (x, y) : ℝ))
      ((q (θ, y) : ℝ) * ⟪r.toFun θ + (s θ).toFun y, b⟫) θ b) :
    (∫ z, ⟪T z.2 - z.1, a⟫ * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(π ⊗ₘ K)) =
      ⟪a, b⟫ := by
  letI : IsProbabilityMeasure ((volume.prod ν).withDensity (fun z => (q z : ℝ≥0∞))) :=
    hlaw.symm ▸ inferInstance
  have hZ : MemLp (fun z : E p × Y => r.toFun z.1 + (s z.1).toFun z.2) 2
      ((volume.prod ν).withDensity (fun z => (q z : ℝ≥0∞))) := by
    rw [hlaw]
    exact (bayesScore K r _ hs (Filter.Eventually.of_forall fun θ => (s θ).centered)).memLp
  have he' : MemLp (fun z : E p × Y => ⟪T z.2 - z.1, a⟫) 2
      ((volume.prod ν).withDensity (fun z => (q z : ℝ≥0∞))) := by rwa [hlaw]
  have h := density_error_score_mixed_moment q hq _ hZ T a b he' hd
  simpa only [hlaw] using h

/-- Full finite-error matrix conclusion under actual joint-density derivative data. -/
theorem density_vanTrees_matrix (r : Score π p) (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : E p × Y => (s z.1).toFun z.2) (π ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) π)
    (q : E p × Y → ℝ≥0) (hq : AEMeasurable q (volume.prod ν))
    (hlaw : (volume.prod ν).withDensity (fun z => (q z : ℝ≥0∞)) = π ⊗ₘ K)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ, HasLineDerivAt ℝ (fun x => (q (x, y) : ℝ))
      ((q (θ, y) : ℝ) * ⟪r.toFun θ + (s θ).toFun y, b⟫) θ b)
    (T : Y → E p) (he : MemLp (fun z : E p × Y => T z.2 - z.1) 2 (π ⊗ₘ K))
    (hH : (operatorMatrix p (fisherInformation r) + averageFisherMatrix K π s).PosDef) :
    (operatorMatrix p (secondMoment (fun z : E p × Y => T z.2 - z.1) he) -
      (operatorMatrix p (fisherInformation r) + averageFisherMatrix K π s)⁻¹).PosSemidef := by
  apply bayes_matrix_lowerBound_of_integrable_trace K r s hm htrace he hH
  exact fun a b => bayes_density_mixed_moment K r s
    (experimentScore_memLp_of_integrable_trace K s hm htrace) q hq hlaw T a b
    (he.inner_const (𝕜 := ℝ) a) (hd b)

/-- Full extended weighted conclusion under the same density data, with no unweighted
second-moment assumption and no mixed-moment assumption on the public interface. -/
theorem density_vanTrees_weighted (r : Score π p) (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : E p × Y => (s z.1).toFun z.2) (π ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) π)
    (q : E p × Y → ℝ≥0) (hq : AEMeasurable q (volume.prod ν))
    (hlaw : (volume.prod ν).withDensity (fun z => (q z : ℝ≥0∞)) = π ⊗ₘ K)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ, HasLineDerivAt ℝ (fun x => (q (x, y) : ℝ))
      ((q (θ, y) : ℝ) * ⟪r.toFun θ + (s θ).toFun y, b⟫) θ b)
    (T : Y → E p) (hT : Measurable T)
    (hH : (operatorMatrix p (fisherInformation r) + averageFisherMatrix K π s).PosDef)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation r) + averageFisherMatrix K π s)⁻¹)) ≤
      ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T y) ∂K θ ∂π := by
  apply bayes_estimator_weighted_lowerBound_of_integrable_trace K r s hm htrace
    id measurable_id T hT hH _ W hW
  exact fun a ha b => bayes_density_mixed_moment K r s
    (experimentScore_memLp_of_integrable_trace K s hm htrace) q hq hlaw T a b ha (hd b)

/-- Concrete C1-prior realization: the joint law, total derivative and mixed moment are
all derived from the prior and conditional density data. The remaining experiment
hypothesis is a pointwise directional density derivative, not merely DQM. -/
theorem c1Prior_vanTrees_weighted (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (ρ x : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : E p × Y => (s z.1).toFun z.2)
      ((volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ))))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    (f : E p → Y → ℝ≥0) (hf : Measurable (fun z : E p × Y => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport ρ, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(s θ).toFun y, b⟫) θ b)
    (T : Y → E p) (hT : Measurable T)
    (hH : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      averageFisherMatrix K (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) s).PosDef)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
        averageFisherMatrix K (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) s)⁻¹)) ≤
      ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T y) ∂K θ
        ∂(volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) := by
  have hρ : Measurable ρ := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  apply density_vanTrees_weighted K (c1PriorScore ρ hc hI) s hm htrace
    (fun z => ρ z.1 * f z.1 z.2) ((hρ.comp measurable_fst).mul hf).aemeasurable
    (bayes_product_density_law K ρ hρ f hf hl) _ T hT hH W hW
  intro b
  filter_upwards [hd b] with y hy
  intro θ
  exact bayes_product_density_hasLineDeriv_of_support ρ (fun x => f x y)
    (priorLogScore ρ) (fun x => (s x).toFun y) θ b
    (prior_gradient_lineDeriv ρ _ (priorLogScore_hasGradient ρ hc) θ b) (hy θ)
end FormalDP
end

end

section

/-! Matrix and extended weighted van Trees under the open-domain DQM interface.
No pointwise sample-density derivative or mixed-moment assumption is used.
The global Markov experiment agrees with the DQM model on its open domain. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set (E p)}
    (M : DQMDensityModel μ U) (K : Kernel (E p) X) [IsMarkovKernel K]
    (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
local notation "πρ" => Measure.withDensity volume (fun θ => (ρ θ : ℝ≥0∞))
variable (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hsupport : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hK : ∀ θ : U, K θ.val = μ.withDensity (fun x => M.density θ.val x))
    (hS : ∀ θ : U, (s θ.val).toFun =ᵐ[K θ.val] (M.score θ).toFun)
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) ((volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
include M hρ hc hcompact hsupport hI hK hS hm htrace

/-- The exact error-score identity follows from DQM, compact-prior integration by parts,
and scalar truncation. Only this error direction needs a finite second moment. -/
theorem c1Prior_error_totalScore_moment (T : X → E p) (hT : Measurable T) (a b : E p)
    (he : MemLp (fun z : E p × X => ⟪T z.2 - z.1, a⟫) 2 (πρ ⊗ₘ K)) :
    (∫ z, ⟪T z.2 - z.1, a⟫ *
      ⟪(c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = ⟪a, b⟫ := by
  apply error_totalScore_moment_of_integrableTest_zero ρ hρ K hcompact (c1PriorScore ρ hc hI)
    (prior_gradient_lineDeriv ρ _ (priorLogScore_hasGradient ρ hc)) s
    (experimentScore_memLp_of_integrable_trace K s hm htrace) T hT a b he
  intro φ hφ hi
  exact M.integrableTest_c1TotalScore_zero K ρ hρ hc hcompact hsupport hI s hK hS hm htrace φ hφ b hi

/-- Matrix van Trees for a measurable estimator with finite vector error, using the
actual prior Fisher plus the prior-average experiment Fisher. -/
theorem c1Prior_vanTrees_matrix (T : X → E p) (hT : Measurable T)
    (he : MemLp (fun z : E p × X => T z.2 - z.1) 2 (πρ ⊗ₘ K))
    (hH : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      averageFisherMatrix K πρ s).PosDef) :
    (operatorMatrix p (secondMoment (fun z : E p × X => T z.2 - z.1) he) -
      (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
        averageFisherMatrix K πρ s)⁻¹).PosSemidef := by
  apply bayes_matrix_lowerBound_of_integrable_trace K (c1PriorScore ρ hc hI) s hm htrace he hH
  intro a b
  exact M.c1Prior_error_totalScore_moment K ρ hρ hc hcompact hsupport hI s hK hS hm htrace
    T hT a b (he.inner_const (𝕜 := ℝ) a)

/-- Extended weighted van Trees: arbitrary measurable estimators, PSD weights, and
possibly infinite risk. No finite unweighted error moment is assumed. -/
theorem c1Prior_vanTrees_weighted_dqm (T : X → E p) (hT : Measurable T)
    (hH : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      averageFisherMatrix K πρ s).PosDef)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
        averageFisherMatrix K πρ s)⁻¹)) ≤
      ∫⁻ θ, ∫⁻ x, quadraticLoss W θ (T x) ∂K θ ∂πρ := by
  apply bayes_estimator_weighted_lowerBound_of_integrable_trace K (c1PriorScore ρ hc hI)
    s hm htrace id measurable_id T hT hH ?_ W hW
  intro a he b
  exact M.c1Prior_error_totalScore_moment K ρ hρ hc hcompact hsupport hI s hK hS hm htrace
    T hT a b he
end FormalDP.DQMDensityModel
end

end

section

/-! Matrix and extended weighted van Trees with DQM only on the prior support.
Manuscript semantic label: `lem:matrix-van-trees`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (K : Kernel (E p) X) [IsMarkovKernel K] (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hD : ∀ θ ∈ tsupport (fun t => (ρ t : ℝ)), Nonempty (KernelDQMAt μ K (s θ).toFun θ))
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2)
      ((volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ))))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
local notation "πρ" => Measure.withDensity volume (fun θ => (ρ θ : ℝ≥0∞))
include hc hcompact hI hD hm htrace

/-- Exact mixed moment under support-only DQM, for each finite scalar error direction. -/
theorem supportedDQM_error_totalScore_moment (T : X → E p) (hT : Measurable T) (a b : E p)
    (he : MemLp (fun z : E p × X => ⟪T z.2 - z.1, a⟫) 2 (πρ ⊗ₘ K)) :
    (∫ z, ⟪T z.2 - z.1, a⟫ *
      ⟪(c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = ⟪a, b⟫ := by
  have hρ : Measurable ρ := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  apply error_totalScore_moment_of_integrableTest_zero ρ hρ K hcompact (c1PriorScore ρ hc hI)
    (prior_gradient_lineDeriv ρ _ (priorLogScore_hasGradient ρ hc)) s
    (experimentScore_memLp_of_integrable_trace K s hm htrace) T hT a b he
  intro φ hφ hi
  exact supportedDQM_integrableTest_totalScore_zero K ρ hc hcompact hI s hD hm htrace φ hφ b hi

/-- Matrix van Trees: actual finite-error second moments dominate the inverse of prior
plus average experiment Fisher. Only support points require DQM. -/
theorem supportedDQM_vanTrees_matrix (T : X → E p) (hT : Measurable T)
    (he : MemLp (fun z : E p × X => T z.2 - z.1) 2 (πρ ⊗ₘ K))
    (hH : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      averageFisherMatrix K πρ s).PosDef) :
    (operatorMatrix p (secondMoment (fun z : E p × X => T z.2 - z.1) he) -
      (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
        averageFisherMatrix K πρ s)⁻¹).PosSemidef := by
  apply bayes_matrix_lowerBound_of_integrable_trace K (c1PriorScore ρ hc hI) s hm htrace he hH
  intro a b
  exact supportedDQM_error_totalScore_moment K ρ hc hcompact hI s hD hm htrace T hT a b
    (he.inner_const (𝕜 := ℝ) a)

/-- Extended weighted van Trees under support-only DQM, with no finite unweighted-risk
assumption and no samplewise density derivative or mixed moment supplied as input. -/
theorem supportedDQM_vanTrees_weighted (T : X → E p) (hT : Measurable T)
    (hH : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      averageFisherMatrix K πρ s).PosDef)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
        averageFisherMatrix K πρ s)⁻¹)) ≤
      ∫⁻ θ, ∫⁻ x, quadraticLoss W θ (T x) ∂K θ ∂πρ := by
  apply bayes_estimator_weighted_lowerBound_of_integrable_trace K (c1PriorScore ρ hc hI)
    s hm htrace id measurable_id T hT hH ?_ W hW
  intro a he b
  exact supportedDQM_error_totalScore_moment K ρ hc hcompact hI s hD hm htrace T hT a b he
end FormalDP
end

end

section

/-! Van Trees directly from an open-domain DQM model. The Markov kernel,
conditional score family and their domain agreement are constructed automatically. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- A probability prior supported inside a domain supplies a valid anchor parameter. -/
theorem prior_domain_nonempty (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    {U : Set (E p)} (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U) : Nonempty U := by
  obtain ⟨θ, hθ⟩ := (prior_ae_mem_of_tsupport_subset ρ hρ hs).exists
  exact ⟨⟨θ, hθ⟩⟩

namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set (E p)}
    (M : DQMDensityModel μ U)

/-- Prior-average actual model Fisher matrix, using zero only outside the model domain. -/
def domainAverageFisherMatrix (π : Measure (E p)) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => ∫ θ, M.domainFisherMatrix θ i j ∂π

/-- Anchor-dependent extension of the score has the original Fisher matrix almost everywhere
under a supported prior, so prior averaging is independent of the anchor. -/
theorem extendedScore_fisher_ae (θ₀ : U) (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U) :
    (fun θ => operatorMatrix p (fisherInformation (M.extendedScore θ₀ θ))) =ᵐ[
      volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))] M.domainFisherMatrix := by
  filter_upwards [prior_ae_mem_of_tsupport_subset ρ hρ hs] with θ hθ
  exact M.extendedScore_fisher θ₀ ⟨θ, hθ⟩

/-- Prior integrability of the model Fisher trace transfers to the constructed score family. -/
theorem extendedScore_trace_integrable (θ₀ : U) (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (hi : Integrable (fun θ => Matrix.trace (M.domainFisherMatrix θ))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))) :
    Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (M.extendedScore θ₀ θ))))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) := by
  apply hi.congr
  filter_upwards [M.extendedScore_fisher_ae θ₀ ρ hρ hs] with θ hθ
  exact (congrArg Matrix.trace hθ).symm

theorem extendedScore_averageFisher (θ₀ : U) (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U) :
    averageFisherMatrix (M.extendedKernel θ₀) (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))
      (M.extendedScore θ₀) =
      M.domainAverageFisherMatrix (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) := by
  ext i j
  apply integral_congr_ae
  filter_upwards [M.extendedScore_fisher_ae θ₀ ρ hρ hs] with θ hθ
  exact congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i j) hθ

/-- The extended experiment has exactly the original nested risk for a supported prior. -/
theorem extendedKernel_risk (θ₀ : U) (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U) (W : E p →L[ℝ] E p) (T : X → E p) :
    (∫⁻ θ, ∫⁻ x, quadraticLoss W θ (T x) ∂M.extendedKernel θ₀ θ
      ∂volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) =
    ∫⁻ θ, ∫⁻ x, quadraticLoss W θ (T x) ∂μ.withDensity (fun x => M.density θ x)
      ∂volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)) := by
  apply lintegral_congr_ae
  filter_upwards [prior_ae_mem_of_tsupport_subset ρ hρ hs] with θ hθ
  rw [M.extendedKernel_law θ₀ ⟨θ, hθ⟩]

/-- All anchor choices give exactly the same prior-experiment joint law. -/
theorem extendedKernel_joint_eq (θ₀ θ₁ : U) (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U) :
    (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ M.extendedKernel θ₀ =
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ M.extendedKernel θ₁ := by
  apply Measure.compProd_congr
  filter_upwards [prior_ae_mem_of_tsupport_subset ρ hρ hs] with θ hθ
  rw [M.extendedKernel_law θ₀ ⟨θ, hθ⟩, M.extendedKernel_law θ₁ ⟨θ, hθ⟩]

/-- Matrix form with the automatically constructed joint experiment. The anchor is
arbitrary, its existence follows from the supported probability prior, and the joint
law and averaged Fisher matrix have already been proved independent of its choice. -/
theorem openDomain_vanTrees_matrix
    (θ₀ : U) (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hsupport : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (hscore : Measurable (fun z : U × X => (M.score z.1).toFun z.2))
    (htrace : Integrable (fun θ => Matrix.trace (M.domainFisherMatrix θ))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))
    (T : X → E p) (hT : Measurable T)
    (he : MemLp (fun z : E p × X => T z.2 - z.1) 2
      ((volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) ⊗ₘ M.extendedKernel θ₀))
    (hH : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      M.domainAverageFisherMatrix (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))).PosDef) :
    (operatorMatrix p (secondMoment (fun z : E p × X => T z.2 - z.1) he) -
      (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
        M.domainAverageFisherMatrix (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))))⁻¹).PosSemidef := by
  have hρ : Measurable ρ := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have htrace' := M.extendedScore_trace_integrable θ₀ ρ hρ hsupport htrace
  have hH' : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      averageFisherMatrix (M.extendedKernel θ₀) (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))
        (M.extendedScore θ₀)).PosDef := by
    rwa [M.extendedScore_averageFisher θ₀ ρ hρ hsupport]
  have h := M.c1Prior_vanTrees_matrix (M.extendedKernel θ₀) ρ hρ hc hcompact hsupport hI
    (M.extendedScore θ₀) (M.extendedKernel_law θ₀)
    (fun θ => Filter.Eventually.of_forall fun x => congrFun (M.extendedScore_eq θ₀ θ) x)
    (M.extendedScore_measurable θ₀ hscore).aestronglyMeasurable htrace' T hT he hH'
  rwa [M.extendedScore_averageFisher θ₀ ρ hρ hsupport] at h

/-- Open-domain DQM van Trees for every measurable estimator and PSD weight.
Only model/prior data are supplied: the global kernel, scores, anchor, measurability
and agreement obligations are all constructed inside the proof. -/
theorem openDomain_vanTrees_weighted
    (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hsupport : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (hscore : Measurable (fun z : U × X => (M.score z.1).toFun z.2))
    (htrace : Integrable (fun θ => Matrix.trace (M.domainFisherMatrix θ))
      (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)) ))
    (T : X → E p) (hT : Measurable T)
    (hH : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      M.domainAverageFisherMatrix (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))).PosDef)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
        M.domainAverageFisherMatrix (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)) ))⁻¹)) ≤
      ∫⁻ θ, ∫⁻ x, quadraticLoss W θ (T x) ∂μ.withDensity (fun x => M.density θ x)
        ∂volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)) := by
  have hρ : Measurable ρ := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  let θ₀ : U := Classical.choice (prior_domain_nonempty ρ hρ hsupport)
  have htrace' := M.extendedScore_trace_integrable θ₀ ρ hρ hsupport htrace
  have hH' : (operatorMatrix p (fisherInformation (c1PriorScore ρ hc hI)) +
      averageFisherMatrix (M.extendedKernel θ₀) (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))
        (M.extendedScore θ₀)).PosDef := by
    rwa [M.extendedScore_averageFisher θ₀ ρ hρ hsupport]
  have h := M.c1Prior_vanTrees_weighted_dqm (M.extendedKernel θ₀) ρ hρ hc hcompact hsupport hI
    (M.extendedScore θ₀) (M.extendedKernel_law θ₀)
    (fun θ => Filter.Eventually.of_forall fun x => congrFun (M.extendedScore_eq θ₀ θ) x)
    (M.extendedScore_measurable θ₀ hscore).aestronglyMeasurable htrace' T hT hH' W hW
  rwa [M.extendedScore_averageFisher θ₀ ρ hρ hsupport,
    M.extendedKernel_risk θ₀ ρ hρ hsupport] at h
end DQMDensityModel
end FormalDP
end

end
