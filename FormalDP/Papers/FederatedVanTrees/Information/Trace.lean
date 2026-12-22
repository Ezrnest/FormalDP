import FormalDP.Statistics.VanTrees.Inequality

/-!
# Trace form of the federated van Trees inequality

The statistical step of `thm:general-fed-dp-vantrees`. The bound on transcript
information is a separate hypothesis (`prop:trace-transcript-information-contraction`).
The argument uses a scalar multiple of the total score and needs no matrix inverse.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace FormalDP

variable {p : ℕ}

private theorem trace_projection {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {e Z : Ω → E p} (he : MemLp e 2 μ) (hZ : MemLp Z 2 μ)
    (hm : ∀ a b, (∫ x, ⟪e x, a⟫ * ⟪Z x, b⟫ ∂μ) = ⟪a, b⟫)
    {Γ : ℝ} (hΓ : (∫ x, ‖Z x‖ ^ 2 ∂μ) ≤ Γ) :
    (p : ℝ) ^ 2 / Γ ≤ ∫ x, ‖e x‖ ^ 2 ∂μ := by
  let c : ℝ := p / Γ
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  have one (i : Fin p) :
      2 * c - c ^ 2 * (∫ x, (Z x i) ^ 2 ∂μ) ≤ ∫ x, (e x i) ^ 2 ∂μ := by
    have H := l2_projection_inequality (he.inner_const (𝕜 := ℝ) (b i))
      (hZ.inner_const (𝕜 := ℝ) (c • b i))
    rw [hm, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one] at H
    simpa only [real_inner_smul_right, b, EuclideanSpace.inner_basisFun_real,
      mul_pow, integral_const_mul, one_pow, mul_one] using H
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  have aux {f : Ω → E p} (hf : MemLp f 2 μ) :
      ∑ i, (∫ x, (f x i) ^ 2 ∂μ) = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [← secondMoment_trace f hf]
    simp [Matrix.trace, secondMoment_matrix_apply, pow_two]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, aux he, aux hZ,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  refine le_trans ?_ H
  calc
    _ = (p : ℝ) * (2 * c) - c ^ 2 * Γ := by
      dsimp [c]
      by_cases h : Γ = 0
      · simp [h]
      · field_simp
        ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hΓ (sq_nonneg c)) _

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (K : Kernel (E p) X) [IsMarkovKernel K] (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun t => (q t : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hD : ∀ θ ∈ tsupport (fun t => (q t : ℝ)), Nonempty (KernelDQMAt μ K (s θ).toFun θ))
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
include hc hI

private theorem trace_of_mixed_moment
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πq ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πq)
    (B : E p → ℝ) (hi : Integrable B πq)
    (hb : ∀ᵐ θ ∂πq, Matrix.trace (operatorMatrix p (fisherInformation (s θ))) ≤ B θ)
    (T : X → E p) (hT : Measurable T)
    (hmoment : ∀ a b : E p, MemLp (fun z : E p × X => ⟪T z.2 - z.1, a⟫) 2 (πq ⊗ₘ K) →
      (∫ z, ⟪T z.2 - z.1, a⟫ * ⟪(c1PriorScore q hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫
        ∂(πq ⊗ₘ K)) = ⟪a, b⟫) :
    ENNReal.ofReal ((p : ℝ)^2 / ((∫ θ, B θ ∂πq) +
      Matrix.trace (operatorMatrix p (fisherInformation (c1PriorScore q hc hI))))) ≤
      ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (‖T x - θ‖^2) ∂K θ ∂πq := by
  let e : E p × X → E p := fun z => T z.2 - z.1
  have hem : Measurable e := (hT.comp measurable_snd).sub measurable_fst
  have hl : Measurable (fun z : E p × X => ENNReal.ofReal (‖T z.2 - z.1‖^2)) :=
    ENNReal.measurable_ofReal.comp (hem.norm.pow_const 2)
  rw [← Measure.lintegral_compProd hl]
  change _ ≤ ∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2) ∂(πq ⊗ₘ K)
  by_cases hinf : (∫⁻ z, ENNReal.ofReal (‖e z‖ ^ 2) ∂(πq ⊗ₘ K)) = ∞
  · rw [hinf]; exact le_top
  have hiE := (lintegral_ofReal_ne_top_iff_integrable
    ((hem.norm.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall
      fun z => sq_nonneg ‖e z‖)).mp hinf
  have he := (memLp_two_iff_integrable_sq_norm hem.aestronglyMeasurable).mpr hiE
  rw [← ofReal_integral_eq_lintegral_ofReal hiE (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)]
  have hs := experimentScore_memLp_of_integrable_trace K s hm htrace
  let r := c1PriorScore q hc hI
  let Z := bayesScore K r _ hs (Filter.Eventually.of_forall fun θ => (s θ).centered)
  apply ENNReal.ofReal_le_ofReal
  apply trace_projection he Z.memLp
  · intro a b
    exact hmoment a b
      (he.inner_const (𝕜 := ℝ) a)
  · rw [← secondMoment_trace Z.toFun Z.memLp, secondMoment_score]
    unfold Z
    rw [bayesScore_fisher, map_add, Matrix.trace_add, secondMoment_trace,
      Measure.integral_compProd hs.norm.integrable_sq, add_comm]
    apply add_le_add_left
    have eq (θ : E p) : (∫ x, ‖(s θ).toFun x‖ ^ 2 ∂K θ) =
        Matrix.trace (operatorMatrix p (fisherInformation (s θ))) := by
      rw [← secondMoment_trace _ (s θ).memLp, secondMoment_score]
    simp only [eq]
    exact integral_mono_ae htrace hi hb


include hcompact hD in
/-- Scalar trace van Trees for any integrable upper envelope of the transcript
Fisher trace. The loss is extended, so even infinite-risk estimators are covered. -/
theorem vanTrees_trace_of_envelope
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πq ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πq)
    (B : E p → ℝ) (hi : Integrable B πq)
    (hb : ∀ᵐ θ ∂πq, Matrix.trace (operatorMatrix p (fisherInformation (s θ))) ≤ B θ)
    (T : X → E p) (hT : Measurable T) :
    ENNReal.ofReal ((p : ℝ)^2 / ((∫ θ, B θ ∂πq) +
      Matrix.trace (operatorMatrix p (fisherInformation (c1PriorScore q hc hI))))) ≤
      ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (‖T x - θ‖^2) ∂K θ ∂πq := by
  exact trace_of_mixed_moment K q hc hI s hm htrace B hi hb T hT
    (supportedDQM_error_totalScore_moment K q hc hcompact hI s hD hm htrace T hT)

/-- Trace risk under dominated transcript densities, using the directional
density derivative only on the support of the prior. No DQM assumption or
invertibility of either information matrix is needed. -/
theorem vanTrees_trace_of_density_envelope {ν : Measure X} [SFinite ν]
    (f : E p → X → ℝ≥0) (hf : Measurable (fun z : E p × X => f z.1 z.2))
    (hl : ∀ θ, ν.withDensity (fun y => (f θ y : ℝ≥0∞)) = K θ)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ ∈ tsupport q, HasLineDerivAt ℝ (fun x => (f x y : ℝ))
      ((f θ y : ℝ) * ⟪(s θ).toFun y, b⟫) θ b)
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πq ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πq)
    (B : E p → ℝ) (hi : Integrable B πq)
    (hb : ∀ᵐ θ ∂πq, Matrix.trace (operatorMatrix p (fisherInformation (s θ))) ≤ B θ)
    (T : X → E p) (hT : Measurable T) :
    ENNReal.ofReal ((p : ℝ)^2 / ((∫ θ, B θ ∂πq) +
      Matrix.trace (operatorMatrix p (fisherInformation (c1PriorScore q hc hI))))) ≤
      ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (‖T x - θ‖^2) ∂K θ ∂πq := by
  have hq : Measurable q := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  apply trace_of_mixed_moment K q hc hI s hm htrace B hi hb T hT
  intro a b he
  apply bayes_density_mixed_moment K (c1PriorScore q hc hI) s
    (experimentScore_memLp_of_integrable_trace K s hm htrace)
    (fun z => q z.1 * f z.1 z.2) ((hq.comp measurable_fst).mul hf).aemeasurable
    (bayes_product_density_law K q hq f hf hl) T a b he
  filter_upwards [hd b] with y hy
  intro θ
  exact bayes_product_density_hasLineDeriv_of_support q (fun x => f x y)
    (priorLogScore q) (fun x => (s x).toFun y) θ b
    (prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc) θ b) (hy θ)

/-- The clientwise minimum in `eq:trace-transcript-information-contraction`.
The operator norm and trace are taken on the same one-record Fisher field. -/
def federatedTraceBudget {ι : Type*} [Fintype ι] (n : ι → ℕ) (ρ : ι → ℝ)
    (I : E p →L[ℝ] E p) : ℝ :=
  ∑ l, min ((Real.exp (2 * ρ l) - 1) * (n l : ℝ)^2 * ‖I‖)
    ((n l : ℝ) * Matrix.trace (operatorMatrix p I))

include hcompact hD in
/-- The risk step of `thm:general-fed-dp-vantrees` for a support-DQM transcript.
Supply the trace decomposition and both clientwise upper bounds, without any
integrability assumption on the estimator or positive definiteness of Fisher. -/
theorem federatedVanTrees_of_clientTraces {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (ρ : ι → ℝ) (I : E p → E p →L[ℝ] E p)
    (hOp : Integrable (fun θ => ‖I θ‖) πq)
    (hTr : Integrable (fun θ => Matrix.trace (operatorMatrix p (I θ))) πq)
    (hm : Measurable (fun z : E p × X => (s z.1).toFun z.2))
    (hparts : ∀ᵐ θ ∂πq, ∃ a : ι → ℝ,
      Matrix.trace (operatorMatrix p (fisherInformation (s θ))) = ∑ l, a l ∧
      ∀ l, a l ≤ (Real.exp (2 * ρ l) - 1) * (n l : ℝ)^2 * ‖I θ‖ ∧
        a l ≤ (n l : ℝ) * Matrix.trace (operatorMatrix p (I θ)))
    (T : X → E p) (hT : Measurable T) :
    ENNReal.ofReal ((p : ℝ)^2 / ((∫ θ, federatedTraceBudget n ρ (I θ) ∂πq) +
      Matrix.trace (operatorMatrix p (fisherInformation (c1PriorScore q hc hI))))) ≤
      ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (‖T x - θ‖^2) ∂K θ ∂πq := by
  have hb : ∀ᵐ θ ∂πq, Matrix.trace (operatorMatrix p (fisherInformation (s θ))) ≤
      federatedTraceBudget n ρ (I θ) := by
    filter_upwards [hparts] with θ hθ
    obtain ⟨a, ha, h⟩ := hθ
    rw [ha]
    exact Finset.sum_le_sum fun l _ => le_min (h l).1 (h l).2
  have hi : Integrable (fun θ => federatedTraceBudget n ρ (I θ)) πq :=
    integrable_finsetSum _ fun l _ =>
      (hOp.const_mul ((Real.exp (2 * ρ l) - 1) * (n l : ℝ)^2)).inf
        (hTr.const_mul (n l : ℝ))
  have ht : Integrable (fun θ => Matrix.trace (operatorMatrix p
      (fisherInformation (s θ)))) πq := by
    apply hi.mono' (continuous_trace_operatorMatrix.comp_stronglyMeasurable
      (fisherInformation_stronglyMeasurable K s hm)).aestronglyMeasurable
    filter_upwards [hb] with θ hθ
    rwa [Real.norm_eq_abs, abs_of_nonneg
      ((operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite (s θ))).trace_nonneg]
  exact vanTrees_trace_of_envelope K q hc hcompact hI s hD hm.aestronglyMeasurable
    ht _ hi hb T hT

end FormalDP
