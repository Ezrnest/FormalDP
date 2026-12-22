import FormalDP.Statistics.VanTrees.Integration
import FormalDP.Statistics.Scores.TestDerivative

/-!
# Integration by parts for scores of bounded tests

A parameter need only have a test derivative where the prior density is
positive. On its zero set both the prior and the derivative vanish. A
bounded conditional expectation therefore makes no boundary contribution,
even if the observation law is discontinuous at the boundary.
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
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "rπ" => c1PriorScore q hc hI

/-- Multiplication by a bounded function preserves a zero directional
derivative at a zero of a scalar function. -/
theorem hasLineDerivAt_mul_bounded_zero {f g : E p → ℝ} {x b : E p}
    (h : HasLineDerivAt ℝ f 0 x b) (hx : f x = 0)
    {C : ℝ} (hg : ∀ t, ‖g t‖ ≤ C) :
    HasLineDerivAt ℝ (fun t => f t * g t) 0 x b := by
  unfold HasLineDerivAt at *
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simp only [zero_add, zero_smul, add_zero, hx, zero_mul, sub_zero, smul_eq_mul] at h ⊢
  have hh := (tendsto_zero_iff_norm_tendsto_zero.mp h).mul_const C
  rw [zero_mul] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [] with t
  rw [← mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)

/-- The integrated identity needed for the observation term in the van
Trees argument. This is separate from pointwise likelihood regularity.
The formula uses iterated integrals, so versions can be chosen pointwise. -/
def BayesScoreIdentity {π₀ : Measure (E p)} (K : Kernel (E p) Y)
    (r : Score π₀ p) (s : ∀ θ, Score (K θ) p) : Prop :=
  ∀ (φ : Y → ℝ), Measurable φ → ∀ C : ℝ, (∀ y, ‖φ y‖ ≤ C) → ∀ b : E p,
    (∫ θ, ∫ y, φ y * ⟪r.toFun θ + (s θ).toFun y,b⟫ ∂K θ ∂π₀) = 0

namespace BayesScoreIdentity
variable {π₀ : Measure (E p)} {r : Score π₀ p} {K : Kernel (E p) Y} [IsMarkovKernel K]
    {s : ∀ θ, Score (K θ) p}

omit [IsMarkovKernel K] in
theorem congr_ae {u : ∀ θ, Score (K θ) p} (h : BayesScoreIdentity K r s)
    (he : ∀ θ, (u θ).toFun =ᵐ[K θ] (s θ).toFun) :
    BayesScoreIdentity K r u := by
  intro φ hm C hC b
  refine Eq.trans ?_ (h φ hm C hC b)
  apply integral_congr_ae
  filter_upwards [] with θ
  apply integral_congr_ae
  filter_upwards [he θ] with y hy
  rw [hy]

/-- Passing observations through a fixed randomized channel preserves
the identity. The channel need not be dominated. -/
theorem channel (h : BayesScoreIdentity K r s)
    {W : Type*} [MeasurableSpace W] (L : Kernel Y W) [IsMarkovKernel L] :
    BayesScoreIdentity (L ∘ₖ K) r (fun θ => kernelScore (s θ) L) := by
  intro f hf C hC b
  let g (y : Y) := ∫ w, f w ∂L y
  have hg : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
  have hb (y) : ‖g y‖ ≤ C := by
    simpa [g] using norm_integral_le_of_norm_le_const (μ := L y) (Eventually.of_forall hC)
  refine Eq.trans ?_ (h g hg C hb b)
  apply integral_congr_ae
  filter_upwards [] with θ
  let t := kernelScore (s θ) L
  have hL : MemLp f 2 (L ∘ₘ K θ) := MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  have hK : MemLp g 2 (K θ) := MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hb)
  have hu : ∫ w, f w ∂(L ∘ₘ K θ) = ∫ y, g y ∂K θ := by
    have hi := hL.integrable (by norm_num)
    rw [Measure.comp_eq_comp_const_apply] at hi ⊢
    exact Kernel.integral_comp hi
  have hz : MemLp (fun z : Y × W => f z.2) 2 (K θ ⊗ₘ L) :=
    hL.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd _ _⟩
  have hy : MemLp (fun z : Y × W => ⟪(s θ).toFun z.1,b⟫) 2 (K θ ⊗ₘ L) :=
    (jointScore (s θ) L).memLp.inner_const b
  change (∫ y, f y * ⟪r.toFun θ + t.toFun y,b⟫ ∂(L ∘ₘ K θ)) = _
  simp_rw [inner_add_left, mul_add]
  rw [integral_add ((hL.integrable (by norm_num)).mul_const _)
        (integrable_product_of_memLp_two hL (t.memLp.inner_const (𝕜 := ℝ) b)),
      integral_add ((hK.integrable (by norm_num)).mul_const _)
        (integrable_product_of_memLp_two hK ((s θ).memLp.inner_const (𝕜 := ℝ) b)),
      integral_mul_const, integral_mul_const, hu]
  congr 1
  simp_rw [mul_comm (f _), mul_comm (g _)]
  rw [kernelScore_pairing (s θ) L b hL, Measure.integral_compProd
    (integrable_product_of_memLp_two hy hz)]
  simp only [integral_const_mul, g]

variable [IsProbabilityMeasure π₀]
/-- The bounded identity also handles unbounded observation tests with
an integrable score pairing. -/
theorem integrable_test (h : BayesScoreIdentity K r s)
    (hZ : MemLp (fun z : E p × Y => r.toFun z.1 + (s z.1).toFun z.2) 2 (π₀ ⊗ₘ K))
    (φ : Y → ℝ) (hφ : Measurable φ) (b : E p)
    (hi : Integrable (fun z => φ z.2 * ⟪r.toFun z.1 + (s z.1).toFun z.2,b⟫) (π₀ ⊗ₘ K)) :
    (∫ z, φ z.2 * ⟪r.toFun z.1 + (s z.1).toFun z.2,b⟫ ∂(π₀ ⊗ₘ K)) = 0 := by
  refine integral_observation_mul_zero_of_bounded Prod.snd measurable_snd _
    (hZ.inner_const (𝕜 := ℝ) b).aestronglyMeasurable φ hφ hi ?_
  intro f hf C hC
  rw [Measure.integral_compProd (boundedTest_jointScore_integrable K hZ f hf C hC b)]
  exact h f hf C hC b

end BayesScoreIdentity

namespace HasTestScoreAt

include hs in
/-- Derivative of the prior-weighted test expectation, including every
zero of the prior. -/
theorem bayes_derivative (φ : Y → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (θ b : E p) :
    HasLineDerivAt ℝ (fun t => (q t : ℝ) * ∫ y, φ y ∂K t)
      ((q θ : ℝ) * ∫ y, φ y * ⟪(rπ).toFun θ + (s θ).toFun y,b⟫ ∂K θ) θ b := by
  have hd : HasLineDerivAt ℝ (fun x => (q x : ℝ)) ((q θ : ℝ) * ⟪(rπ).toFun θ,b⟫) θ b :=
    prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc) θ b
  by_cases hz : q θ = 0
  · simp only [hz, NNReal.coe_zero, zero_mul] at hd ⊢
    refine hasLineDerivAt_mul_bounded_zero hd (by rw [hz]; rfl) (C := C) ?_
    intro t
    simpa using norm_integral_le_of_norm_le_const (μ := K t) (Eventually.of_forall hC)
  have ht := hs θ hz φ hφ C hC b
  have hφ' : MemLp φ 2 (K θ) :=
    MemLp.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  have hi := integrable_product_of_memLp_two hφ' ((s θ).memLp.inner_const (𝕜 := ℝ) b)
  have hj := (hφ'.integrable (by norm_num)).mul_const ⟪(rπ).toFun θ,b⟫
  simp_rw [inner_add_left, mul_add]
  rw [integral_add hj hi, integral_mul_const]
  unfold HasLineDerivAt at *
  convert! hd.mul ht using 1
  simp only [zero_smul, add_zero]
  ring

variable (hm : AEStronglyMeasurable (fun z : E p × Y => (s z.1).toFun z.2)
      ((volume.withDensity (fun θ => (q θ : ℝ≥0∞))) ⊗ₘ K))
    (ht : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ))))
      (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))
include hs hm ht

/-- Orthogonality to every bounded observation test. This proof works
without a dominating measure for the observations. -/
theorem bounded_totalScore_zero (φ : Y → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    (∫ z, φ z.2 * ⟪(rπ).toFun z.1 + (s z.1).toFun z.2,b⟫ ∂(πq ⊗ₘ K)) = 0 := by
  let Z := bayesScore K (rπ) _ (experimentScore_memLp_of_integrable_trace K s hm ht)
    (Eventually.of_forall fun θ => (s θ).centered)
  have hq := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  let F (θ : E p) := ∫ y, φ y ∂K θ
  let G (θ : E p) := ∫ y, φ y * ⟪(rπ).toFun θ + (s θ).toFun y,b⟫ ∂K θ
  have hi : Integrable (fun z => φ z.2 * ⟪(rπ).toFun z.1 + (s z.1).toFun z.2,b⟫)
      (πq ⊗ₘ K) := boundedTest_jointScore_integrable K Z.memLp φ hφ C hC b
  have hF : Integrable F πq := by
    refine (MemLp.of_bound (f := F) (p := 2) (μ := πq)
      hφ.stronglyMeasurable.integral_kernel.aestronglyMeasurable C
      (Eventually.of_forall fun t => ?_)).integrable (by norm_num)
    simpa using norm_integral_le_of_norm_le_const (μ := K t) (Eventually.of_forall hC)
  have hG : Integrable G πq := hi.integral_compProd
  have hw : Integrable (fun θ => (q θ : ℝ) * F θ) :=
    (integrable_withDensity_iff_integrable_coe_smul₀ hq.aemeasurable).mp hF
  have hd : Integrable (fun θ => (q θ : ℝ) * G θ) :=
    (integrable_withDensity_iff_integrable_coe_smul₀ hq.aemeasurable).mp hG
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (E p))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ => 1) (f' := fun _ => 0) (v := b)
    (g := fun θ => (q θ : ℝ) * F θ) (g' := fun θ => (q θ : ℝ) * G θ)
    (hw.const_mul 0) (hd.const_mul 1) (hw.const_mul 1)
    (fun θ _ => hasDerivAt_const _ _) (fun θ _ => bayes_derivative K q hc hI s hs φ hφ C hC θ b)
  rw [Measure.integral_compProd hi, integral_withDensity_eq_integral_smul₀ hq.aemeasurable]
  change (∫ θ, (q θ : ℝ) * G θ) = 0
  change (∫ θ, 1 * ((q θ : ℝ) * G θ)) = - ∫ θ, 0 * ((q θ : ℝ) * F θ) at he
  simpa only [one_mul, zero_mul, integral_zero, neg_zero] using he

/-- Bounded test differentiation on the positive prior set suffices for
the integrated identity. -/
theorem bayes_identity : BayesScoreIdentity K (rπ) s := by
  intro φ hφ C hC b
  let Z := bayesScore K (rπ) _ (experimentScore_memLp_of_integrable_trace K s hm ht)
    (Eventually.of_forall fun θ => (s θ).centered)
  have hZ : MemLp (fun z : E p × Y => (rπ).toFun z.1 + (s z.1).toFun z.2)
      2 (πq ⊗ₘ K) := Z.memLp
  rw [← Measure.integral_compProd (boundedTest_jointScore_integrable K hZ φ hφ C hC b)]
  exact bounded_totalScore_zero K q hc hI s hs hm ht φ hφ C hC b

/-- Truncation removes the bound on the estimator as soon as the product
in the desired direction is integrable. -/
theorem totalScore_zero (φ : Y → ℝ) (hφ : Measurable φ) (b : E p)
    (hi : Integrable (fun z => φ z.2 * ⟪(rπ).toFun z.1 + (s z.1).toFun z.2,b⟫) (πq ⊗ₘ K)) :
    (∫ z, φ z.2 * ⟪(rπ).toFun z.1 + (s z.1).toFun z.2,b⟫ ∂(πq ⊗ₘ K)) = 0 := by
  let Z := bayesScore K (rπ) _ (experimentScore_memLp_of_integrable_trace K s hm ht)
    (Eventually.of_forall fun θ => (s θ).centered)
  exact (bayes_identity K q hc hI s hs hm ht).integrable_test Z.memLp φ hφ b hi


end HasTestScoreAt
end FormalDP
end
