import FormalDP.LinearAlgebra.InverseLoss
import FormalDP.Statistics.VanTrees.Inequality

/-!
# Matrix van Trees risk with an extended trace inverse

For the identity target, finite risk and the mixed moment force positive
definiteness of total information. This handles the singular case without
assuming the prior itself has positive definite information.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

private theorem mixed_moment_posDef {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : Score μ p) (e : Ω → E p)
    (he : ∀ a b, (∫ x, ⟪e x, a⟫ * ⟪Z.toFun x, b⟫ ∂μ) = ⟪a, b⟫) :
    (operatorMatrix p (fisherInformation Z)).PosDef := by
  apply (operatorMatrix_posDef_iff _).mpr
  refine ⟨fisherInformation_selfAdjoint _, fun a ha => ?_⟩
  apply lt_of_le_of_ne ((fisherInformation_positiveSemidefinite Z).2 a)
  intro hz
  have h := (fisherInformation_quadratic_eq_zero_iff Z a).mp hz.symm
  have h0 : ⟪a, a⟫ = 0 := by
    rw [← he]
    apply integral_eq_zero_of_ae
    filter_upwards [h] with x hx
    change ⟪Z.toFun x, a⟫ = 0 at hx
    simp only [hx, mul_zero, Pi.zero_apply]
  exact ha (inner_self_eq_zero.mp h0)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    (K : Kernel (E p) Y) [IsMarkovKernel K] (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "Jπ" => operatorMatrix p (fisherInformation (c1PriorScore q hc hI))

/-- The statistical step of `thm:matrix-fed-dp-vantrees` (III.4).
The extended inverse assigns infinite loss to a zero eigenvalue. -/
theorem vanTrees_extended_trace_inverse
    (hm : AEStronglyMeasurable (fun z : E p × Y => (s z.1).toFun z.2) (πq ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πq)
    (f : E p → Y → ℝ≥0) (hf : Measurable (fun z : E p × Y => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport q, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(s θ).toFun y, b⟫) θ b)
    (T : Y → E p) (hT : Measurable T) :
    extendedInverseLoss 1 (Jπ + averageFisherMatrix K πq s) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂K θ ∂πq := by
  let e : E p × Y → E p := fun z => T z.2 - z.1
  have hem : Measurable e := (hT.comp measurable_snd).sub measurable_fst
  have hloss : Measurable (fun z : E p × Y => ENNReal.ofReal (‖e z‖^2)) :=
    (hem.norm.pow_const _).ennreal_ofReal
  rw [← Measure.lintegral_compProd hloss]
  by_cases hi : MemLp e 2 (πq ⊗ₘ K)
  · have hs := experimentScore_memLp_of_integrable_trace K s hm htrace
    let r := c1PriorScore q hc hI
    let Z := bayesScore K r _ hs (Filter.Eventually.of_forall fun θ => (s θ).centered)
    have hq : Measurable q := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
    have hmix (a b : E p) : (∫ z, ⟪e z, a⟫ * ⟪Z.toFun z, b⟫ ∂(πq ⊗ₘ K)) = ⟪a, b⟫ := by
      apply bayes_density_mixed_moment K r s hs (fun z => q z.1 * f z.1 z.2)
        ((hq.comp measurable_fst).mul hf).aemeasurable (bayes_product_density_law K q hq f hf hl)
        T a b (hi.inner_const (𝕜 := ℝ) a)
      filter_upwards [hd b] with y hy
      intro θ
      exact bayes_product_density_hasLineDeriv_of_support q (fun x => f x y)
        (priorLogScore q) (fun x => (s x).toFun y) θ b
        (prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc) θ b) (hy θ)
    have hH : (Jπ + averageFisherMatrix K πq s).PosDef := by
      have he : operatorMatrix p (fisherInformation Z) = Jπ + averageFisherMatrix K πq s := by
        ext i j
        exact bayesScore_fisher_matrix K r s hs i j
      rw [← he]
      exact mixed_moment_posDef Z e hmix
    have hb := (bayes_matrix_lowerBound_of_integrable_trace K r s hm htrace hi hH hmix).trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg, secondMoment_trace] at hb
    rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hH, finiteInverseLoss, one_mul,
      ← ofReal_integral_eq_lintegral_ofReal hi.norm.integrable_sq
        (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)]
    exact ENNReal.ofReal_le_ofReal hb
  · have hinf : (∫⁻ z, ENNReal.ofReal (‖e z‖^2) ∂(πq ⊗ₘ K)) = ∞ := by
      by_contra hh
      apply hi
      exact (memLp_two_iff_integrable_sq_norm hem.aestronglyMeasurable).mpr
        ((lintegral_ofReal_ne_top_iff_integrable (hem.aestronglyMeasurable.norm.pow 2)
          (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)).mp hh)
    rw [hinf]
    exact le_top

end FormalDP
end
