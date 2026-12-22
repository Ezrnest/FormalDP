import FormalDP.LinearAlgebra.OrthogonalCompression
import FormalDP.Statistics.VanTrees.TestIntegration
import FormalDP.Statistics.VanTrees.PriorInformation
import FormalDP.Statistics.VanTrees.Functional

/-!
# Functional van Trees bounds from weak differentiation of experiments

The proof uses the integrated score identity for a compactly supported
prior. It suffices that the target be differentiable within the support.
In particular one may differentiate expectations of bounded tests
only where the prior is positive, without a reference density.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
variable {p d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (K : Kernel (E p) Y) [IsMarkovKernel K] (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hs : ∀ θ, q θ ≠ 0 → HasTestScoreAt K θ (s θ))
    (hb : BayesScoreIdentity K (c1PriorScore q hc hI) s)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "rπ" => c1PriorScore q hc hI
variable (ψ : E p → E d) (hψon : DifferentiableOn ℝ ψ (tsupport q))
    (hψ : ∀ θ ∈ tsupport q, DifferentiableAt ℝ ψ θ)
    (hD : Integrable (fderiv ℝ ψ) (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))
    (hψm : Measurable ψ) (hcompact : HasCompactSupport q)
local notation "Dπ" => rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂πq)
local notation "Jπ" => operatorMatrix p (fisherInformation (rπ))

omit [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))] in
include hc in
/-- Points with positive prior density lie in the interior of every
parameter set containing the prior support. -/
theorem prior_support_subset_interior {Θ : Set (E p)} (hs : tsupport q ⊆ Θ) :
    Function.support q ⊆ interior Θ := by
  have hopen : IsOpen (Function.support q) := by
    simpa [Function.support] using isOpen_ne_fun hc.continuous (continuous_const (y := (0 : ℝ)))
  exact interior_maximal ((subset_tsupport q).trans hs) hopen

omit [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))] in
include hc in
/-- At zeros of the prior the weighted target has zero derivative,
including when the target is differentiable only within the support. -/
theorem prior_zero_product_deriv {f : E p → ℝ} (hf : DifferentiableOn ℝ f (tsupport q))
    {θ : E p} (hz : q θ = 0) :
    HasFDerivAt (fun x => f x * (q x : ℝ)) (0 : E p →L[ℝ] ℝ) θ := by
  have ho : HasFDerivWithinAt (fun x => f x * (q x : ℝ)) (0 : E p →L[ℝ] ℝ) (tsupport q)ᶜ θ := by
    refine (hasFDerivWithinAt_const 0 θ _).congr ?_ (by simp [hz])
    intro x hx
    have hh : q x = 0 := by
      by_contra h
      exact hx (subset_tsupport q h)
    simp [hh]
  by_cases hθ : θ ∈ tsupport q
  · have hg : HasFDerivAt (fun x => (q x : ℝ)) (0 : E p →L[ℝ] ℝ) θ := by
      simpa [hz] using (priorLogScore_hasGradient q hc θ).hasFDerivAt
    have hi : HasFDerivWithinAt (fun x => f x * (q x : ℝ)) (0 : E p →L[ℝ] ℝ) (tsupport q) θ := by
      simpa [hz] using! (hf θ hθ).hasFDerivWithinAt.mul hg.hasFDerivWithinAt
    exact (hi.union ho).hasFDerivAt (by simp)
  exact ho.hasFDerivAt ((isClosed_tsupport q).isOpen_compl.mem_nhds hθ)

include hc hψon hψm hcompact in
theorem compactPrior_target_memLp : MemLp ψ 2 πq := by
  have hq := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have hu : ContinuousOn ψ (tsupport q) := hψon.continuousOn
  obtain ⟨C,hC⟩ := (hcompact.image_of_continuousOn hu).isBounded.exists_norm_le
  apply MemLp.of_bound hψm.aestronglyMeasurable C
  have hs : tsupport (fun θ => (q θ : ℝ)) ⊆ tsupport q := by
    apply closure_mono
    intro θ hθ
    simpa using hθ
  filter_upwards [prior_ae_mem_of_tsupport_subset q hq hs] with θ hθ
  exact hC _ (Set.mem_image_of_mem ψ hθ)

include hψon hD in
/-- The prior part of the mixed moment for a differentiable target. -/
theorem c1Prior_target_score (hL : MemLp ψ 2 πq) (a : E d) (b : E p) :
    (∫ θ, ⟪ψ θ, a⟫ * ⟪(rπ).toFun θ,b⟫ ∂πq) =
      -⟪a, (∫ θ, fderiv ℝ ψ θ ∂πq) b⟫ := by
  have hq := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  let f (θ : E p) := ⟪ψ θ, a⟫
  let df (θ : E p) := ⟪a, fderiv ℝ ψ θ b⟫
  let g (θ : E p) := (q θ : ℝ)
  let dg (θ : E p) := g θ * ⟪(rπ).toFun θ,b⟫
  have hp (θ : E p) : HasLineDerivAt ℝ (fun x => f x * g x)
      (df θ * g θ + f θ * dg θ) θ b := by
    by_cases hz : q θ = 0
    · have hff : DifferentiableOn ℝ f (tsupport q) := hψon.inner ℝ (differentiableOn_const a)
      simpa [dg, g, hz] using (prior_zero_product_deriv q hc hff hz).hasLineDerivAt b
    have hu : tsupport q ∈ 𝓝 θ := mem_interior_iff_mem_nhds.mp
      (prior_support_subset_interior q hc Set.Subset.rfl hz)
    have h := (hψon.differentiableAt hu).hasFDerivAt.hasLineDerivAt b
    have hf : HasLineDerivAt ℝ f (df θ) θ b := by
      unfold HasLineDerivAt at *
      simpa only [inner_zero_right, zero_add, real_inner_comm a, f, df] using
        h.inner ℝ (hasDerivAt_const (0 : ℝ) a)
    have hg : HasLineDerivAt ℝ g (dg θ) θ b :=
      prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc) θ b
    unfold HasLineDerivAt at *
    simpa only [zero_smul, add_zero] using! hf.mul hg
  have hF : MemLp f 2 πq := hL.inner_const (𝕜 := ℝ) a
  have hG := integrable_product_of_memLp_two hF ((rπ).memLp.inner_const (𝕜 := ℝ) b)
  have hd : Integrable df πq := (hD.apply_continuousLinearMap b).const_inner (𝕜 := ℝ) a
  have hi {k : E p → ℝ} (h : Integrable k πq) : Integrable (fun θ => k θ * g θ) := by
    simpa only [g, smul_eq_mul, mul_comm] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hq.aemeasurable).mp h
  have hm : Integrable (fun θ => f θ * dg θ) := by
    simpa only [dg, mul_assoc, mul_comm, mul_left_comm] using hi hG
  have hn := hi (hF.integrable (by norm_num))
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (E p))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ => 1) (f' := fun _ => 0) (g := fun x => f x * g x)
    (g' := fun x => df x * g x + f x * dg x) (v := b)
    (hn.const_mul 0) (((hi hd).add hm).const_mul 1) (hn.const_mul 1)
    (fun θ _ => hasDerivAt_const _ _) (fun θ _ => hp θ)
  change (∫ θ, 1 * (df θ * g θ + f θ * dg θ)) = - ∫ θ, 0 * (f θ * g θ) at he
  simp only [one_mul, zero_mul, integral_zero, neg_zero, integral_add (hi hd) hm] at he
  have he := eq_neg_of_add_eq_zero_right he
  rw [ContinuousLinearMap.integral_apply hD, ← integral_inner (hD.apply_continuousLinearMap b),
    integral_withDensity_eq_integral_smul₀ hq.aemeasurable,
    integral_withDensity_eq_integral_smul₀ hq.aemeasurable]
  change (∫ θ, f θ * dg θ) = - ∫ θ, df θ * g θ at he
  simpa only [dg, f, df, g, NNReal.smul_def, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
    using he

variable (hm : AEStronglyMeasurable (fun z : E p × Y => (s z.1).toFun z.2)
      ((volume.withDensity (fun θ => (q θ : ℝ≥0∞))) ⊗ₘ K))
    (ht : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ))))
      (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))
variable (T : Y → E d) (hT : Measurable T)

namespace BayesScoreIdentity
include hb hm ht hψon hD hψm hcompact hT

/-- The expected derivative identifies the mixed moment for each finite
error direction. Only the tested coordinate needs a second moment. -/
theorem error_moment (a : E d) (b : E p)
    (he : MemLp (fun z : E p × Y => ⟪T z.2 - ψ z.1,a⟫) 2 (πq ⊗ₘ K)) :
    (∫ z, ⟪T z.2 - ψ z.1,a⟫ * ⟪(rπ).toFun z.1 + (s z.1).toFun z.2,b⟫ ∂(πq ⊗ₘ K)) =
      ⟪a, (∫ θ, fderiv ℝ ψ θ ∂πq) b⟫ := by
  let Z := bayesScore K (rπ) _ (experimentScore_memLp_of_integrable_trace K s hm ht)
    (Eventually.of_forall fun θ => (s θ).centered)
  have hL := compactPrior_target_memLp q hc ψ hψon hψm hcompact
  have hp : MemLp (fun z : E p × Y => ψ z.1) 2 (πq ⊗ₘ K) :=
    hL.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd _ K⟩
  have hy : MemLp (fun z : E p × Y => ⟪T z.2,a⟫) 2 (πq ⊗ₘ K) := by
    convert! he.add (hp.inner_const (𝕜 := ℝ) a) using 1
    funext z
    simp only [Pi.add_apply, inner_sub_left, sub_add_cancel]
  have hZ : MemLp (fun z : E p × Y => (rπ).toFun z.1 + (s z.1).toFun z.2)
      2 (πq ⊗ₘ K) := Z.memLp
  have hi := integrable_product_of_memLp_two hy (hZ.inner_const (𝕜 := ℝ) b)
  have hj := integrable_product_of_memLp_two (hp.inner_const (𝕜 := ℝ) a)
    (hZ.inner_const (𝕜 := ℝ) b)
  have hz := hb.integrable_test hZ (fun y => ⟪T y,a⟫)
    (hT.inner (𝕜 := ℝ) (measurable_const (a := a))) b hi
  simp_rw [inner_sub_left, sub_mul]
  rw [integral_sub hi hj, hz, zero_sub, Measure.integral_compProd hj]
  have hu (θ) : (∫ y, ⟪ψ θ,a⟫ * ⟪(rπ).toFun θ + (s θ).toFun y,b⟫ ∂K θ) =
      ⟪ψ θ,a⟫ * ⟪(rπ).toFun θ,b⟫ := by
    have hc' : (∫ y, ⟪(s θ).toFun y,b⟫ ∂K θ) = 0 := by
      simp_rw [real_inner_comm b]
      rw [integral_inner ((s θ).memLp.integrable (by norm_num)), (s θ).centered]
      simp
    rw [integral_const_mul]
    simp_rw [inner_add_left]
    rw [integral_add (integrable_const _) (((s θ).memLp.inner_const (𝕜 := ℝ) b).integrable
      (by norm_num)), hc', integral_const, probReal_univ, one_smul, add_zero]
  simp_rw [hu]
  rw [c1Prior_target_score q hc hI ψ hψon hD hL, neg_neg]

/-- B.1 for families satisfying the integrated score identity. -/
theorem vanTrees_matrix (he : MemLp (fun z : E p × Y => T z.2 - ψ z.1) 2 (πq ⊗ₘ K)) :
    (operatorMatrix d (secondMoment (fun z : E p × Y => T z.2 - ψ z.1) he) -
      Dπ * (Jπ + averageFisherMatrix K πq s)⁻¹ * (Dπ).transpose).PosSemidef := by
  have hL := experimentScore_memLp_of_integrable_trace K s hm ht
  let Z := bayesScore K (rπ) _ hL (Eventually.of_forall fun θ => (s θ).centered)
  refine functional_projection_lowerBound he Z _
    ((c1Prior_fisher_posDef q hc hI).add_posSemidef (averageFisherMatrix_posSemidef K s hL)) ?_
    (∫ θ, fderiv ℝ ψ θ ∂πq) ?_
  · ext i j
    exact bayesScore_fisher_matrix K (rπ) s hL i j
  intro a b
  exact error_moment K q hc hI s hb ψ hψon hD hψm hcompact hm ht T hT a b
    (he.inner_const (𝕜 := ℝ) a)

/-- The trace inequality for arbitrary measurable readouts, including
infinite Bayes risk and singular mean derivatives. -/
theorem vanTrees_trace :
    ENNReal.ofReal (Matrix.trace
      (Dπ * (Jπ + averageFisherMatrix K πq s)⁻¹ * (Dπ).transpose)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - ψ θ‖^2) ∂K θ ∂πq := by
  let e : E p × Y → E d := fun z => T z.2 - ψ z.1
  have he : Measurable e := (hT.comp measurable_snd).sub (hψm.comp measurable_fst)
  have hloss : Measurable (fun z => ENNReal.ofReal (‖e z‖^2)) :=
    (he.norm.pow_const _).ennreal_ofReal
  rw [← Measure.lintegral_compProd hloss]
  by_cases hi : MemLp e 2 (πq ⊗ₘ K)
  · have hb := (vanTrees_matrix K q hc hI s hb ψ hψon hD hψm hcompact hm ht T hT hi).trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg, secondMoment_trace] at hb
    rw [← ofReal_integral_eq_lintegral_ofReal hi.norm.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)]
    exact ENNReal.ofReal_le_ofReal hb
  · have hinf : (∫⁻ z, ENNReal.ofReal (‖e z‖^2) ∂(πq ⊗ₘ K)) = ∞ := by
      by_contra hh
      apply hi
      exact (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr
        ((lintegral_ofReal_ne_top_iff_integrable (he.aestronglyMeasurable.norm.pow 2)
          (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)).mp hh)
    rw [hinf]
    exact le_top

/-- The order on all projected second moments makes sense even when
some coordinates of the estimator have infinite second moments. -/
theorem vanTrees_contrast {r : ℕ} (L : E d →L[ℝ] E r) :
    let A := rectangularOperatorMatrix L
    ENNReal.ofReal (Matrix.trace (A *
      (Dπ * (Jπ + averageFisherMatrix K πq s)⁻¹ * (Dπ).transpose) * A.transpose)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖L (T y - ψ θ)‖^2) ∂K θ ∂πq := by
  intro A
  let D := ContinuousLinearMap.compL ℝ (E p) (E d) (E r) L
  have hq : Measurable q := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have he : fderiv ℝ (L ∘ ψ) =ᵐ[πq] fun x => D (fderiv ℝ ψ x) := by
    apply (ae_withDensity_iff hq.coe_nnreal_ennreal).mpr
    filter_upwards [] with x hx
    have hu : tsupport q ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp
      (prior_support_subset_interior q hc Set.Subset.rfl (by simpa using hx))
    exact (L.hasFDerivAt.comp x (hψon.differentiableAt hu).hasFDerivAt).fderiv
  have hl := vanTrees_trace K q hc hI s hb (L ∘ ψ)
    (L.differentiable.comp_differentiableOn hψon)
    ((D.integrable_comp hD).congr he.symm)
    (L.continuous.measurable.comp hψm) hcompact hm ht
    (L ∘ T) (L.continuous.measurable.comp hT)
  rw [integral_congr_ae he, D.integral_comp_comm hD] at hl
  simp only [A, D, ContinuousLinearMap.compL_apply, rectangularOperatorMatrix_comp,
    Matrix.transpose_mul, Matrix.mul_assoc, Function.comp_apply, map_sub] at hl ⊢
  exact hl

end BayesScoreIdentity

namespace HasTestScoreAt
include hs hm ht hψ hD hψm hcompact hT

theorem error_moment (a : E d) (b : E p)
    (he : MemLp (fun z : E p × Y => ⟪T z.2 - ψ z.1,a⟫) 2 (πq ⊗ₘ K)) :
    (∫ z, ⟪T z.2 - ψ z.1,a⟫ * ⟪(rπ).toFun z.1 + (s z.1).toFun z.2,b⟫ ∂(πq ⊗ₘ K)) =
      ⟪a, (∫ θ, fderiv ℝ ψ θ ∂πq) b⟫ :=
  BayesScoreIdentity.error_moment K q hc hI s (bayes_identity K q hc hI s hs hm ht)
    ψ (fun θ hθ => (hψ θ hθ).differentiableWithinAt) hD hψm hcompact hm ht T hT a b he

theorem vanTrees_matrix (he : MemLp (fun z : E p × Y => T z.2 - ψ z.1) 2 (πq ⊗ₘ K)) :
    (operatorMatrix d (secondMoment (fun z : E p × Y => T z.2 - ψ z.1) he) -
      Dπ * (Jπ + averageFisherMatrix K πq s)⁻¹ * (Dπ).transpose).PosSemidef :=
  BayesScoreIdentity.vanTrees_matrix K q hc hI s (bayes_identity K q hc hI s hs hm ht)
    ψ (fun θ hθ => (hψ θ hθ).differentiableWithinAt) hD hψm hcompact hm ht T hT he

theorem vanTrees_trace :
    ENNReal.ofReal (Matrix.trace
      (Dπ * (Jπ + averageFisherMatrix K πq s)⁻¹ * (Dπ).transpose)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - ψ θ‖^2) ∂K θ ∂πq :=
  BayesScoreIdentity.vanTrees_trace K q hc hI s (bayes_identity K q hc hI s hs hm ht)
    ψ (fun θ hθ => (hψ θ hθ).differentiableWithinAt) hD hψm hcompact hm ht T hT

theorem vanTrees_contrast {r : ℕ} (L : E d →L[ℝ] E r) :
    let A := rectangularOperatorMatrix L
    ENNReal.ofReal (Matrix.trace (A *
      (Dπ * (Jπ + averageFisherMatrix K πq s)⁻¹ * (Dπ).transpose) * A.transpose)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖L (T y - ψ θ)‖^2) ∂K θ ∂πq :=
  BayesScoreIdentity.vanTrees_contrast K q hc hI s (bayes_identity K q hc hI s hs hm ht)
    ψ (fun θ hθ => (hψ θ hθ).differentiableWithinAt) hD hψm hcompact hm ht T hT L

end HasTestScoreAt

end FormalDP
end
