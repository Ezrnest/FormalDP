import FormalDP.Statistics.Scores.Moments.SecondMoment
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import FormalDP.Statistics.Scores.Conditional
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import FormalDP.Statistics.Scores.Truncation
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Statistics / VanTrees / Moments

Prior scores are centered and their information transforms under affine rescaling.
-/

section

/-! Prior score centering and the actual gradient-quotient Fisher matrix.
Manuscript: `lem:matrix-van-trees`. Density-score derivative data remain explicit. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal
namespace FormalDP
section DerivativeData
variable {p : ℕ} (q : E p → ℝ≥0) (hq : AEMeasurable q volume)
  [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
include hq

/-- A genuine density derivative has zero mean; integrability follows from the L² score. -/
theorem prior_density_score_centered (r : E p → E p) (hr : MemLp r 2 πq)
    (hd : ∀ θ b, HasLineDerivAt ℝ (fun x => (q x : ℝ)) ((q θ : ℝ) * ⟪r θ, b⟫) θ b) :
    (∫ θ, r θ ∂πq) = 0 := by
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ r (hr.integrable (by norm_num))
  intro b
  have hiq : Integrable (fun θ => (q θ : ℝ)) volume := by
    simpa only [smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hq).mp (integrable_const (1 : ℝ))
  have hid : Integrable (fun θ => (q θ : ℝ) * ⟪r θ, b⟫) volume :=
    (integrable_withDensity_iff_integrable_coe_smul₀ hq).mp
      ((hr.inner_const (𝕜 := ℝ) b).integrable (by norm_num))
  have hz := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (E p))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ => (1 : ℝ)) (f' := fun _ => (0 : ℝ))
    (g := fun θ => (q θ : ℝ)) (g' := fun θ => (q θ : ℝ) * ⟪r θ, b⟫) (v := b)
    (by convert! (integrable_zero (E p) ℝ volume) using 1; ext θ; simp)
    (by simpa only [ContinuousLinearMap.mul_apply', one_mul] using hid) (by simpa only [ContinuousLinearMap.mul_apply', one_mul] using hiq)
    (fun θ _ => (hasFDerivAt_const (1 : ℝ) θ).hasLineDerivAt b) (fun θ _ => hd θ b)
  have hzero : (∫ θ, (q θ : ℝ) * ⟪r θ, b⟫) = 0 := by
    simpa only [ContinuousLinearMap.mul_apply', one_mul, zero_mul, integral_zero, neg_zero] using hz
  rw [integral_withDensity_eq_integral_smul₀ hq]
  simpa only [NNReal.smul_def, smul_eq_mul, real_inner_comm b] using hzero

/-- A prior score constructed from the derivative relation, with centering proved. -/
def priorScore (r : E p → E p) (hr : MemLp r 2 πq)
    (hd : ∀ θ b, HasLineDerivAt ℝ (fun x => (q x : ℝ)) ((q θ : ℝ) * ⟪r θ, b⟫) θ b) :
    Score πq p where
  toFun := r
  memLp := hr
  centered := prior_density_score_centered q hq r hr hd

omit hq [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))] in

/-- Gradient data supply the directional derivative relation, also at zero density. -/
theorem prior_gradient_lineDeriv (r : E p → E p)
    (hd : ∀ θ, HasGradientAt (fun x => (q x : ℝ)) ((q θ : ℝ) • r θ) θ) (θ b : E p) :
    HasLineDerivAt ℝ (fun x => (q x : ℝ)) ((q θ : ℝ) * ⟪r θ, b⟫) θ b := by
  simpa only [InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial] using
    (hd θ).hasFDerivAt.hasLineDerivAt b

/-- Prior Fisher equals the manuscript's gradient-product divided by density integral.
At zero density the derivative relation forces a zero gradient, so no positive lower bound is used. -/
theorem priorScore_fisher_gradient (r : E p → E p) (hr : MemLp r 2 πq)
    (hd : ∀ θ, HasGradientAt (fun x => (q x : ℝ)) ((q θ : ℝ) • r θ) θ) (i j : Fin p) :
    operatorMatrix p (fisherInformation
      (priorScore q hq r hr (prior_gradient_lineDeriv q r hd))) i j =
    ∫ θ, (gradient (fun x => (q x : ℝ)) θ i * gradient (fun x => (q x : ℝ)) θ j) /
      (q θ : ℝ) := by
  rw [← secondMoment_score, secondMoment_matrix_apply, integral_withDensity_eq_integral_smul₀ hq]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [priorScore, NNReal.smul_def, smul_eq_mul, (hd θ).gradient, PiLp.smul_apply]
  by_cases hz : (q θ : ℝ) = 0
  · simp [hz]
  · field_simp
end DerivativeData

/-- A density prior is concentrated on any set containing its topological support. -/
theorem prior_ae_mem_of_tsupport_subset {p : ℕ} (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    {U : Set (E p)} (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U) :
    ∀ᵐ θ ∂volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)), θ ∈ U := by
  rw [ae_withDensity_iff hρ.coe_nnreal_ennreal]
  filter_upwards [] with θ hθ
  apply hs
  apply subset_tsupport
  simpa using hθ

variable {p : ℕ} (q : E p → ℝ≥0)

/-- Canonical logarithmic density gradient, set to zero on the zero-density set. -/
def priorLogScore (θ : E p) : E p := (q θ : ℝ)⁻¹ • gradient (fun x => (q x : ℝ)) θ

/-- A nonnegative density has zero gradient at every zero, including boundary points. -/
theorem prior_gradient_zero {θ : E p} (hz : q θ = 0) :
    gradient (fun x => (q x : ℝ)) θ = 0 := by
  have hmin : IsLocalMin (fun x => (q x : ℝ)) θ :=
    Filter.Eventually.of_forall fun x => by simp only [hz, NNReal.coe_zero]; exact (q x).coe_nonneg
  simp only [gradient, hmin.fderiv_eq_zero, map_zero]

/-- Multiplying the log score by density recovers the actual gradient everywhere. -/
theorem priorLogScore_mul_density (θ : E p) :
    (q θ : ℝ) • priorLogScore q θ = gradient (fun x => (q x : ℝ)) θ := by
  by_cases hz : q θ = 0
  · simp [hz, prior_gradient_zero q hz]
  · rw [priorLogScore, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hz), one_smul]

/-- C1 regularity supplies a measurable canonical log score, despite possible density zeros. -/
theorem priorLogScore_measurable (hc : ContDiff ℝ 1 (fun x => (q x : ℝ))) :
    Measurable (priorLogScore q) := by
  have hg : Continuous (fun θ => gradient (fun x => (q x : ℝ)) θ) :=
    (InnerProductSpace.toDual ℝ (E p)).symm.continuous.comp (hc.continuous_fderiv (by norm_num))
  exact hc.continuous.measurable.inv.smul hg.measurable

/-- The density-weighted score norm is the exact finite-Fisher integrand. -/
theorem priorLogScore_energy (θ : E p) :
    (q θ : ℝ) * ‖priorLogScore q θ‖^2 =
      ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ) := by
  rw [priorLogScore, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (q θ).coe_nonneg]
  by_cases hz : (q θ : ℝ) = 0
  · simp [hz]
  · field_simp

/-- Finite prior Fisher energy gives the canonical score's L² property. -/
theorem priorLogScore_memLp (hc : ContDiff ℝ 1 (fun x => (q x : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume) :
    MemLp (priorLogScore q) 2 (volume.withDensity (fun θ => (q θ : ℝ≥0∞))) := by
  rw [memLp_two_iff_integrable_sq_norm (priorLogScore_measurable q hc).aestronglyMeasurable]
  apply (integrable_withDensity_iff_integrable_coe_smul₀
    (measurable_coe_nnreal_real_iff.mp hc.continuous.measurable).aemeasurable).mpr
  simpa only [smul_eq_mul, priorLogScore_energy] using hI

/-- C1 density regularity gives the canonical gradient-score derivative relation. -/
theorem priorLogScore_hasGradient (hc : ContDiff ℝ 1 (fun x => (q x : ℝ))) (θ : E p) :
    HasGradientAt (fun x => (q x : ℝ)) ((q θ : ℝ) • priorLogScore q θ) θ := by
  rw [priorLogScore_mul_density]
  exact (hc.differentiable (by norm_num) θ).hasGradientAt

/-- Actual prior score from a C1 probability density with finite Fisher energy. -/
def c1PriorScore [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun x => (q x : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume) :
    Score (volume.withDensity (fun θ => (q θ : ℝ≥0∞))) p :=
  priorScore q (measurable_coe_nnreal_real_iff.mp hc.continuous.measurable).aemeasurable
    (priorLogScore q) (priorLogScore_memLp q hc hI)
    (prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc))

/-- The concrete C1 prior score has exactly the gradient-quotient Fisher matrix. -/
theorem c1PriorScore_fisher [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun x => (q x : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (i j : Fin p) :
    operatorMatrix p (fisherInformation (c1PriorScore q hc hI)) i j =
      ∫ θ, (gradient (fun x => (q x : ℝ)) θ i * gradient (fun x => (q x : ℝ)) θ j) /
        (q θ : ℝ) :=
  priorScore_fisher_gradient q _ _ _ (priorLogScore_hasGradient q hc) i j
end FormalDP
end

end

section

/-! Actual affine pushforwards of priors for `eq:lower-prior-info`.
The scale is nonzero; zero-dimensional parameter spaces remain allowed. -/
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Location and positive scale transformation for a local prior. -/
def affinePriorMap (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) : E p ≃ₜ E p where
  toFun x := θ₀ + (c : ℝ) • x
  invFun θ := (c : ℝ)⁻¹ • (θ - θ₀)
  left_inv x := by simp [inv_smul_smul₀ (by exact_mod_cast hc : (c : ℝ) ≠ 0)]
  right_inv θ := by simp [smul_inv_smul₀ (by exact_mod_cast hc : (c : ℝ) ≠ 0)]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Pushforward of a weighted measure under a measurable equivalence. -/
theorem map_withDensity_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (ν : Measure A) (f : A → ℝ≥0∞) (hf : Measurable f) :
    (ν.withDensity f).map e = (ν.map e).withDensity (fun y => f (e.symm y)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hge : Measurable (fun x => g (e x)) := hg.comp e.measurable
  have hfe : Measurable (fun y => f (e.symm y)) := hf.comp e.symm.measurable
  rw [lintegral_map_equiv g e,
    lintegral_withDensity_eq_lintegral_mul ν hf hge,
    lintegral_withDensity_eq_lintegral_mul (ν.map e) hfe hg]
  simp only [Pi.mul_apply]
  rw [lintegral_map_equiv (fun y => f (e.symm y) * g y) e]
  simp only [e.symm_apply_apply]

/-- The exact Jacobian factor of the affine transformation for Euclidean volume. -/
theorem affinePriorMap_volume (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    volume.map (affinePriorMap θ₀ c hc) = ((c⁻¹ ^ p : ℝ≥0) : ℝ≥0∞) • volume := by
  change volume.map ((fun x : E p => θ₀ + x) ∘ (fun x => (c : ℝ) • x)) = _
  rw [← Measure.map_map (measurable_const_add θ₀) (measurable_const_smul (c : ℝ)),
    Measure.map_addHaar_smul volume (by exact_mod_cast hc : (c : ℝ) ≠ 0), Measure.map_smul,
    map_add_left_eq_self]
  congr 1
  simp [abs_of_nonneg (by positivity : 0 ≤ ((c : ℝ)^p)⁻¹),
    ENNReal.ofReal_eq_coe_nnreal]
  apply NNReal.eq
  simp
  exact (measurable_const_add θ₀).aemeasurable

/-- Actual density of the location-scale prior. -/
def affinePriorDensity (ρ : E p → ℝ≥0) (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) (θ : E p) : ℝ≥0 :=
  c⁻¹ ^ p * ρ ((affinePriorMap θ₀ c hc).symm θ)

/-- The scaled density represents the exact affine pushforward, including its Jacobian. -/
theorem affinePriorDensity_law (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))).map (affinePriorMap θ₀ c hc) =
      volume.withDensity (fun θ => (affinePriorDensity ρ θ₀ c hc θ : ℝ≥0∞)) := by
  have h := map_withDensity_measurableEquiv (affinePriorMap θ₀ c hc).toMeasurableEquiv volume _
    hρ.coe_nnreal_ennreal
  change (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))).map (affinePriorMap θ₀ c hc) =
    (volume.map (affinePriorMap θ₀ c hc)).withDensity
      (fun θ => (ρ ((affinePriorMap θ₀ c hc).symm θ) : ℝ≥0∞)) at h
  have hf : Measurable (fun θ => (ρ ((affinePriorMap θ₀ c hc).symm θ) : ℝ≥0∞)) :=
    hρ.coe_nnreal_ennreal.comp (affinePriorMap θ₀ c hc).symm.measurable
  rw [h, affinePriorMap_volume, withDensity_smul_measure, ← withDensity_smul _ hf]
  rfl

/-- The transported density is measurable. -/
theorem affinePriorDensity_measurable (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    Measurable (affinePriorDensity ρ θ₀ c hc) :=
  measurable_const.mul (hρ.comp (affinePriorMap θ₀ c hc).symm.measurable)

/-- Affine transport preserves total probability without a separate normalization assumption. -/
theorem affinePriorDensity_probability (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    IsProbabilityMeasure (volume.withDensity
      (fun θ => (affinePriorDensity ρ θ₀ c hc θ : ℝ≥0∞))) := by
  rw [← affinePriorDensity_law ρ hρ θ₀ c hc]
  exact (Measure.isProbabilityMeasure_map_iff (affinePriorMap θ₀ c hc).measurable.aemeasurable).mpr inferInstance

/-- Differentiability of the inverse affine parameter transformation. -/
theorem affinePriorMap_symm_hasFDerivAt (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) (θ : E p) :
    HasFDerivAt (affinePriorMap θ₀ c hc).symm
      ((c : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (E p)) θ := by
  exact ((hasFDerivAt_id (𝕜 := ℝ) θ).sub_const θ₀).const_smul ((c : ℝ)⁻¹)

/-- Smoothness at every order survives the actual density transformation. -/
theorem affinePriorDensity_contDiff (ρ : E p → ℝ≥0) {n : ℕ∞}
    (hρ : ContDiff ℝ n (fun θ => (ρ θ : ℝ)))
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    ContDiff ℝ n (fun θ => (affinePriorDensity ρ θ₀ c hc θ : ℝ)) := by
  change ContDiff ℝ n (fun θ => ((c : ℝ)⁻¹ ^ p) *
    (ρ ((c : ℝ)⁻¹ • (θ - θ₀)) : ℝ))
  exact contDiff_const.mul (hρ.comp ((contDiff_id.sub contDiff_const).const_smul _))

/-- The score scaling is derived from the derivative of the actual scaled density. -/
theorem affinePriorDensity_hasGradient (ρ : E p → ℝ≥0) (r : E p → E p)
    (hd : ∀ θ, HasGradientAt (fun x => (ρ x : ℝ)) ((ρ θ : ℝ) • r θ) θ)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) (θ : E p) :
    HasGradientAt (fun x => (affinePriorDensity ρ θ₀ c hc x : ℝ))
      ((affinePriorDensity ρ θ₀ c hc θ : ℝ) •
        ((c : ℝ)⁻¹ • r ((affinePriorMap θ₀ c hc).symm θ))) θ := by
  have h := ((hd ((affinePriorMap θ₀ c hc).symm θ)).hasFDerivAt.comp θ
    (affinePriorMap_symm_hasFDerivAt θ₀ c hc θ)).const_mul ((c : ℝ)⁻¹ ^ p)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! h using 1
  ext b
  simp [affinePriorDensity, InnerProductSpace.toDual_apply_apply, mul_assoc, mul_left_comm]

/-- Topological support is transported exactly, including density boundary points. -/
theorem affinePriorDensity_tsupport (ρ : E p → ℝ≥0)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    tsupport (fun θ => (affinePriorDensity ρ θ₀ c hc θ : ℝ)) =
      (affinePriorMap θ₀ c hc).symm ⁻¹' tsupport (fun θ => (ρ θ : ℝ)) := by
  change tsupport ((fun z : ℝ => (c : ℝ)⁻¹ ^ p * z) ∘
    ((fun θ => (ρ θ : ℝ)) ∘ (affinePriorMap θ₀ c hc).symm)) = _
  rw [tsupport_comp_eq (by intro x; simp [hc]), tsupport_comp_eq_preimage]

/-- Compact support survives affine transport. -/
theorem affinePriorDensity_hasCompactSupport (ρ : E p → ℝ≥0)
    (hs : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    HasCompactSupport (fun θ => (affinePriorDensity ρ θ₀ c hc θ : ℝ)) := by
  rw [HasCompactSupport, affinePriorDensity_tsupport]
  exact (affinePriorMap θ₀ c hc).symm.isCompact_preimage.mpr hs

/-- A base support of radius B gives the exact local parameter radius c B. -/
theorem affinePriorDensity_support_radius (ρ : E p → ℝ≥0) (B : ℝ)
    (hs : ∀ θ ∈ tsupport (fun θ => (ρ θ : ℝ)), ‖θ‖ ≤ B)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    ∀ θ ∈ tsupport (fun θ => (affinePriorDensity ρ θ₀ c hc θ : ℝ)),
      ‖θ - θ₀‖ ≤ (c : ℝ) * B := by
  intro θ hθ
  rw [affinePriorDensity_tsupport] at hθ
  have h := hs _ hθ
  have he : θ - θ₀ = (c : ℝ) • (affinePriorMap θ₀ c hc).symm θ := by
    simp [affinePriorMap, smul_inv_smul₀ (by exact_mod_cast hc : (c : ℝ) ≠ 0)]
  rw [he, norm_smul, Real.norm_of_nonneg c.coe_nonneg]
  exact mul_le_mul_of_nonneg_left h c.coe_nonneg

/-- Integrals under the scaled density are integrals along the affine map. -/
theorem affinePriorDensity_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) (f : E p → F) :
    (∫ θ, f θ ∂volume.withDensity
      (fun θ => (affinePriorDensity ρ θ₀ c hc θ : ℝ≥0∞))) =
    ∫ θ, f (affinePriorMap θ₀ c hc θ) ∂volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)) := by
  rw [← affinePriorDensity_law ρ hρ θ₀ c hc]
  exact integral_map_equiv (affinePriorMap θ₀ c hc).toMeasurableEquiv f

/-- Transport a centered square-integrable score onto the actual scaled prior law. -/
def affinePriorScore (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (r : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    Score (volume.withDensity (fun θ => (affinePriorDensity ρ θ₀ c hc θ : ℝ≥0∞))) p where
  toFun θ := (c : ℝ)⁻¹ • r.toFun ((affinePriorMap θ₀ c hc).symm θ)
  memLp := by
    rw [← affinePriorDensity_law ρ hρ θ₀ c hc]
    apply (affinePriorMap θ₀ c hc).toMeasurableEquiv.memLp_map_measure_iff.mpr
    convert! r.memLp.const_smul ((c : ℝ)⁻¹) using 1
    funext θ
    simp
  centered := by
    rw [affinePriorDensity_integral ρ hρ θ₀ c hc]
    simp only [Homeomorph.symm_apply_apply,
      integral_smul, r.centered, smul_zero]

/-- Exact Fisher scaling for the transported score under the actual density law. -/
theorem affinePriorScore_fisher (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (r : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    operatorMatrix p (fisherInformation (affinePriorScore ρ hρ r θ₀ c hc)) =
      ((c : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation r) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← secondMoment_score, secondMoment_matrix_apply,
    ← secondMoment_score, secondMoment_matrix_apply,
    affinePriorDensity_integral ρ hρ θ₀ c hc]
  simp only [affinePriorScore, Homeomorph.symm_apply_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [show ∀ x y : ℝ, ((c : ℝ)⁻¹ * x) * ((c : ℝ)⁻¹ * y) =
    ((c : ℝ)⁻¹ ^ 2) * (x * y) by intros; ring]
  exact integral_const_mul _ _

/-- The canonical logarithmic gradient obeys the same scaling, even at density zeros. -/
theorem affinePriorDensity_logScore (ρ : E p → ℝ≥0)
    (hρ : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) (θ : E p) :
    priorLogScore (affinePriorDensity ρ θ₀ c hc) θ =
      (c : ℝ)⁻¹ • priorLogScore ρ ((affinePriorMap θ₀ c hc).symm θ) := by
  have hg := (affinePriorDensity_hasGradient ρ (priorLogScore ρ)
    (priorLogScore_hasGradient ρ hρ) θ₀ c hc θ).gradient
  unfold priorLogScore at hg ⊢
  rw [hg]
  by_cases hz : ρ ((affinePriorMap θ₀ c hc).symm θ) = 0
  · simp [hz, affinePriorDensity]
  · rw [inv_smul_smul₀ (by simp [affinePriorDensity, hc, hz])]

/-- Finite Fisher energy is inherited by the actual C1 affine density. -/
theorem affinePriorDensity_finiteEnergy (ρ : E p → ℝ≥0)
    (hρ : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (ρ x : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    Integrable (fun θ => ‖gradient (fun x => (affinePriorDensity ρ θ₀ c hc x : ℝ)) θ‖^2 /
      (affinePriorDensity ρ θ₀ c hc θ : ℝ)) volume := by
  have hm := measurable_coe_nnreal_real_iff.mp hρ.continuous.measurable
  have hl := (affinePriorScore ρ hm (c1PriorScore ρ hρ hI) θ₀ c hc).memLp
  have he : (affinePriorScore ρ hm (c1PriorScore ρ hρ hI) θ₀ c hc).toFun =
      priorLogScore (affinePriorDensity ρ θ₀ c hc) := by
    funext θ
    exact (affinePriorDensity_logScore ρ hρ θ₀ c hc θ).symm
  rw [he] at hl
  have hi := (memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable).mp hl
  have hw := (integrable_withDensity_iff_integrable_coe_smul₀
    (affinePriorDensity_measurable ρ hm θ₀ c hc).aemeasurable).mp hi
  simpa only [smul_eq_mul, priorLogScore_energy] using hw

/-- The canonical C1 score is the transported genuine density score. -/
theorem affinePriorDensity_c1Score (ρ : E p → ℝ≥0)
    (hρ : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (ρ x : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    let hm := measurable_coe_nnreal_real_iff.mp hρ.continuous.measurable
    letI := affinePriorDensity_probability ρ hm θ₀ c hc
    c1PriorScore (affinePriorDensity ρ θ₀ c hc)
      (affinePriorDensity_contDiff ρ hρ θ₀ c hc)
      (affinePriorDensity_finiteEnergy ρ hρ hI θ₀ c hc) =
      affinePriorScore ρ hm (c1PriorScore ρ hρ hI) θ₀ c hc := by
  dsimp only
  have he : priorLogScore (affinePriorDensity ρ θ₀ c hc) =
      fun θ => (c : ℝ)⁻¹ • priorLogScore ρ ((affinePriorMap θ₀ c hc).symm θ) :=
    funext (affinePriorDensity_logScore ρ hρ θ₀ c hc)
  change Score.mk _ _ _ = Score.mk _ _ _
  congr 1

/-- Canonical prior Fisher has the exact location-scale factor c⁻². -/
theorem affinePriorDensity_c1Fisher (ρ : E p → ℝ≥0)
    (hρ : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (ρ x : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    let hm := measurable_coe_nnreal_real_iff.mp hρ.continuous.measurable
    letI := affinePriorDensity_probability ρ hm θ₀ c hc
    operatorMatrix p (fisherInformation (c1PriorScore (affinePriorDensity ρ θ₀ c hc)
      (affinePriorDensity_contDiff ρ hρ θ₀ c hc)
      (affinePriorDensity_finiteEnergy ρ hρ hI θ₀ c hc))) =
      ((c : ℝ)⁻¹ ^ 2) • operatorMatrix p (fisherInformation (c1PriorScore ρ hρ hI)) := by
  dsimp only
  rw [affinePriorDensity_c1Score]
  exact affinePriorScore_fisher ρ _ _ θ₀ c hc

/-- Positive-definite prior information remains positive definite at every nonzero scale. -/
theorem affinePriorScore_fisher_posDef (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    (r : Score (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞))) p)
    (hJ : (operatorMatrix p (fisherInformation r)).PosDef)
    (θ₀ : E p) (c : ℝ≥0) (hc : c ≠ 0) :
    (operatorMatrix p (fisherInformation (affinePriorScore ρ hρ r θ₀ c hc))).PosDef := by
  rw [affinePriorScore_fisher]
  exact hJ.smul (sq_pos_of_ne_zero (inv_ne_zero (by exact_mod_cast hc)))

/-- Any shrinking affine support is eventually inside the original open parameter domain. -/
theorem affinePriorDensity_eventually_supported (ρ : E p → ℝ≥0) (B : ℝ)
    (hs : ∀ θ ∈ tsupport (fun θ => (ρ θ : ℝ)), ‖θ‖ ≤ B)
    {U : Set (E p)} (hU : IsOpen U) (θ₀ : E p) (hθ₀ : θ₀ ∈ U)
    (c : ℕ → ℝ≥0) (hc : ∀ n, c n ≠ 0)
    (ht : Filter.Tendsto (fun n => (c n : ℝ)) Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop,
      tsupport (fun θ => (affinePriorDensity ρ θ₀ (c n) (hc n) θ : ℝ)) ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  have htB : Filter.Tendsto (fun n => (c n : ℝ) * B) Filter.atTop (nhds 0) := by
    simpa using ht.mul_const B
  filter_upwards [htB.eventually_lt_const hε] with n hn
  intro θ hθ
  apply hb
  rw [Metric.mem_ball, dist_eq_norm]
  exact (affinePriorDensity_support_radius ρ B hs θ₀ (c n) (hc n) θ hθ).trans_lt hn
end FormalDP
end

end

section

/-! Prior plus conditionally centered experiment score on the actual joint law.
Manuscript: `lem:matrix-van-trees`. Density differentiation and integration by parts
are not asserted by this moment-level construction. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
  {π : Measure Θ} [IsProbabilityMeasure π] {p : ℕ}
  (K : Kernel Θ Y) [IsMarkovKernel K]

/-- Conditional centering implies centering under the prior-experiment joint law. -/
theorem experimentScore_centered {g : Θ × Y → E p} (hg : MemLp g 2 (π ⊗ₘ K))
    (hmean : ∀ᵐ θ ∂π, (∫ y, g (θ, y) ∂K θ) = 0) :
    (∫ z, g z ∂(π ⊗ₘ K)) = 0 := by
  rw [Measure.integral_compProd (hg.integrable (by norm_num))]
  exact (integral_congr_ae hmean).trans (integral_zero _ _)

/-- The prior and experiment scores are orthogonal, derived from conditional centering. -/
theorem prior_experiment_cross_moment (r : Score π p) {g : Θ × Y → E p}
    (hg : MemLp g 2 (π ⊗ₘ K))
    (hmean : ∀ᵐ θ ∂π, (∫ y, g (θ, y) ∂K θ) = 0) (a b : E p) :
    (∫ z, ⟪r.toFun z.1, a⟫ * ⟪g z, b⟫ ∂(π ⊗ₘ K)) = 0 := by
  have hgi := hg.integrable (by norm_num)
  have hfib := (Measure.integrable_compProd_iff hgi.aestronglyMeasurable).mp hgi
  have hi : Integrable (fun z => ⟪r.toFun z.1, a⟫ * ⟪g z, b⟫) (π ⊗ₘ K) :=
    integrable_product_of_memLp_two
    ((jointScore r K).memLp.inner_const (𝕜 := ℝ) a) (hg.inner_const (𝕜 := ℝ) b)
  rw [Measure.integral_compProd hi]
  have he : (fun θ => ∫ y, ⟪r.toFun θ, a⟫ * ⟪g (θ, y), b⟫ ∂K θ) =ᵐ[π] 0 := by
    filter_upwards [hmean, hfib.1] with θ hθ hiθ
    rw [integral_const_mul]
    have hb : (∫ y, ⟪g (θ, y), b⟫ ∂K θ) = 0 := by
      calc
        _ = ∫ y, ⟪b, g (θ, y)⟫ ∂K θ :=
          integral_congr_ae (Filter.Eventually.of_forall fun y => real_inner_comm _ _)
        _ = 0 := by rw [integral_inner hiθ, hθ]; simp
    simp [hb]
  exact (integral_congr_ae he).trans (integral_zero _ _)

/-- The total score is an actual centered L² vector on the joint law. -/
def bayesScore (r : Score π p) (g : Θ × Y → E p) (hg : MemLp g 2 (π ⊗ₘ K))
    (hmean : ∀ᵐ θ ∂π, (∫ y, g (θ, y) ∂K θ) = 0) : Score (π ⊗ₘ K) p where
  toFun := fun z => r.toFun z.1 + g z
  memLp := (jointScore r K).memLp.add hg
  centered := by
    change (∫ z, (jointScore r K).toFun z + g z ∂(π ⊗ₘ K)) = 0
    rw [integral_add ((jointScore r K).memLp.integrable (by norm_num))
      (hg.integrable (by norm_num)), experimentScore_centered K hg hmean]
    exact add_zero _ |>.trans (jointScore r K).centered

/-- Total information is prior information plus the joint experiment second moment. -/
theorem bayesScore_fisher (r : Score π p) (g : Θ × Y → E p)
    (hg : MemLp g 2 (π ⊗ₘ K))
    (hmean : ∀ᵐ θ ∂π, (∫ y, g (θ, y) ∂K θ) = 0) :
    fisherInformation (bayesScore K r g hg hmean) =
      fisherInformation r + secondMoment g hg := by
  rw [← secondMoment_score]
  change secondMoment (fun z => (jointScore r K).toFun z + g z) ((jointScore r K).memLp.add hg) = _
  rw [secondMoment_add_orthogonal (f := (jointScore r K).toFun) (jointScore r K).memLp hg
    (fun a => prior_experiment_cross_moment K r hg hmean a a),
    secondMoment_score]
  have he : fisherInformation (jointScore r K) = fisherInformation r :=
    selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
      (fisherInformation_selfAdjoint _) (jointScore_fisher_quadratic r K)
  rw [he]

/-- Joint measurability and integrable prior-average Fisher trace imply joint L².
This discharges the moment input used in the total-score construction. -/
theorem experimentScore_memLp_of_integrable_trace (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : Θ × Y => (s z.1).toFun z.2) (π ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) π) :
    MemLp (fun z : Θ × Y => (s z.1).toFun z.2) 2 (π ⊗ₘ K) := by
  rw [memLp_two_iff_integrable_sq_norm hm]
  apply (Measure.integrable_compProd_iff (hm.norm.fun_pow 2)).mpr
  refine ⟨Filter.Eventually.of_forall (fun θ => (s θ).memLp.norm.integrable_sq), ?_⟩
  have he : (fun θ => ∫ y, ‖‖(s θ).toFun y‖^2‖ ∂K θ) =
      (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) := by
    funext θ
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    rw [← secondMoment_trace (s θ).toFun (s θ).memLp, secondMoment_score]
  change Integrable (fun θ => ∫ y, ‖‖(s θ).toFun y‖^2‖ ∂K θ) π
  rw [he]
  exact htrace

/-- The joint experiment moment has entries given by prior averages of Fisher entries. -/
theorem experimentScore_secondMoment_matrix (s : ∀ θ, Score (K θ) p)
    (hs : MemLp (fun z : Θ × Y => (s z.1).toFun z.2) 2 (π ⊗ₘ K)) (i j : Fin p) :
    operatorMatrix p (secondMoment (fun z : Θ × Y => (s z.1).toFun z.2) hs) i j =
      ∫ θ, operatorMatrix p (fisherInformation (s θ)) i j ∂π := by
  rw [operatorMatrix_apply, secondMoment_bilinear,
    Measure.integral_compProd (integrable_product_of_memLp_two
      (hs.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ i))
      (hs.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j)))]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [operatorMatrix_apply, ← secondMoment_score, secondMoment_bilinear]

/-- For a family of centered experiment scores, the total Fisher matrix is prior Fisher
plus the entrywise prior average of experiment Fisher. Joint L² remains explicit. -/
theorem bayesScore_fisher_matrix (r : Score π p) (s : ∀ θ, Score (K θ) p)
    (hs : MemLp (fun z : Θ × Y => (s z.1).toFun z.2) 2 (π ⊗ₘ K)) (i j : Fin p) :
    operatorMatrix p (fisherInformation (bayesScore K r
      (fun z : Θ × Y => (s z.1).toFun z.2) hs
      (Filter.Eventually.of_forall fun θ => (s θ).centered))) i j =
    operatorMatrix p (fisherInformation r) i j +
      ∫ θ, operatorMatrix p (fisherInformation (s θ)) i j ∂π := by
  rw [bayesScore_fisher, map_add]
  exact congrArg (fun x => operatorMatrix p (fisherInformation r) i j + x)
    (experimentScore_secondMoment_matrix K s hs i j)

/-- Entrywise prior average of experiment Fisher information. -/
def averageFisherMatrix (π : Measure Θ) (s : ∀ θ, Score (K θ) p) :
    Matrix (Fin p) (Fin p) ℝ := fun i j => ∫ θ, operatorMatrix p (fisherInformation (s θ)) i j ∂π

/-- The actual average experiment Fisher is positive semidefinite. -/
theorem averageFisherMatrix_posSemidef (s : ∀ θ, Score (K θ) p)
    (hs : MemLp (fun z : Θ × Y => (s z.1).toFun z.2) 2 (π ⊗ₘ K)) :
    (averageFisherMatrix K π s).PosSemidef := by
  have he : averageFisherMatrix K π s =
      operatorMatrix p (secondMoment (fun z : Θ × Y => (s z.1).toFun z.2) hs) := by
    ext i j
    exact (experimentScore_secondMoment_matrix K s hs i j).symm
  rw [he]
  exact (operatorMatrix_posSemidef_iff _).mpr (secondMoment_positiveSemidefinite _ _)

/-- Matrix form of the prior-plus-average information identity. -/
theorem prior_add_experiment_information_matrix (r : Score π p)
    (s : ∀ θ, Score (K θ) p)
    (hs : MemLp (fun z : Θ × Y => (s z.1).toFun z.2) 2 (π ⊗ₘ K)) :
    operatorMatrix p (fisherInformation r +
      secondMoment (fun z : Θ × Y => (s z.1).toFun z.2) hs) =
    operatorMatrix p (fisherInformation r) +
      averageFisherMatrix K π s := by
  rw [map_add]
  congr 1
  ext i j
  exact experimentScore_secondMoment_matrix K s hs i j
/-- A bounded observation test can be paired integrably with any joint L² score. -/
theorem boundedTest_jointScore_integrable {X : Type*} [MeasurableSpace X] {π : Measure (E p)} [IsProbabilityMeasure π]
    (K : Kernel (E p) X) [IsMarkovKernel K] {g : E p × X → E p}
    (hg : MemLp g 2 (π ⊗ₘ K)) (φ : X → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    Integrable (fun z => φ z.2 * ⟪g z, b⟫) (π ⊗ₘ K) :=
  integrable_product_of_memLp_two
    (MemLp.of_bound (hφ.comp measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => hC z.2)) (hg.inner_const (𝕜 := ℝ) b)

end FormalDP
end

end

section

/-! Actual Fisher fields and canonical normalization, without measurable selection. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] {p : ℕ}

/-- Jointly measurable score representatives give a measurable actual Fisher operator field. -/
theorem fisherInformation_stronglyMeasurable (K : Kernel Θ X) [IsSFiniteKernel K]
    (s : ∀ θ, Score (K θ) p)
    (hs : Measurable (fun z : Θ × X => (s z.1).toFun z.2)) :
    StronglyMeasurable (fun θ => fisherInformation (s θ)) := by
  borelize (E p →L[ℝ] E p)
  letI : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (MeasurableSpace (Fin p → Fin p → ℝ))
  letI : BorelSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (BorelSpace (Fin p → Fin p → ℝ))
  have hm : Measurable (fun θ => operatorMatrix p (fisherInformation (s θ))) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    simp_rw [fisherInformation_matrix_apply, EuclideanSpace.inner_basisFun_real]
    have hcoord (k : Fin p) : Measurable (fun z : Θ × X => (s z.1).toFun z.2 k) :=
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin p => ℝ) k).continuous.measurable.comp hs
    exact ((hcoord i).mul (hcoord j)).stronglyMeasurable.integral_kernel_prod_right.measurable
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    ((operatorMatrix p).symm.continuous.measurable.comp hm).stronglyMeasurable

/-- Nonzero scaling uniquely identifies the region element from the actual Fisher operator.
This avoids choosing unrelated pointwise witnesses whose measurability would be unknown. -/
theorem normalizedFisher_mem_of_scaled {μ : Measure X} (s : Score μ p)
    {c : ℝ} (hc : c ≠ 0) {S : Set (E p →L[ℝ] E p)}
    (h : ∃ J ∈ S, fisherInformation s = c • J) : c⁻¹ • fisherInformation s ∈ S := by
  obtain ⟨J, hJ, hf⟩ := h
  simpa only [hf, smul_smul, inv_mul_cancel₀ hc, one_smul] using hJ
end FormalDP
end

end
