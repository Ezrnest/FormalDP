import FormalDP.Statistics.VanTrees.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Nondegeneracy of prior information

A genuine density on the full Euclidean parameter space with square
integrable score has no null direction. A bounded increasing test avoids
moment or compactness assumptions on the parameter itself.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

variable {p : ℕ} (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))

/-- The score cannot vanish in a nonzero direction. Integrate against
the arctangent of the coordinate along that direction. -/
theorem densityScore_fisher_posDef (hq : Measurable q) (r : Score πq p)
    (hd : ∀ θ b, HasLineDerivAt ℝ (fun x => (q x : ℝ)) ((q θ : ℝ) * ⟪r.toFun θ,b⟫) θ b) :
    (operatorMatrix p (fisherInformation r)).PosDef := by
  apply (operatorMatrix_posDef_iff _).mpr
  refine ⟨fisherInformation_selfAdjoint r, fun b hb => ?_⟩
  apply lt_of_le_of_ne ((fisherInformation_positiveSemidefinite r).2 b)
  intro hzero
  have hz := (fisherInformation_quadratic_eq_zero_iff r b).mp hzero.symm
  let f (x : E p) := Real.arctan ⟪x,b⟫
  let d (x : E p) := 1 / (1 + ⟪x,b⟫^2) * ‖b‖^2
  have hdf (x) : HasLineDerivAt ℝ f (d x) x b := by
    have hg := ((hasDerivAt_id' (0 : ℝ)).mul_const (‖b‖^2)).const_add ⟪x,b⟫
    unfold HasLineDerivAt
    simpa [f, d, Function.comp_def, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] using
      (Real.hasDerivAt_arctan (⟪x,b⟫ + 0 * ‖b‖^2)).comp (0 : ℝ) hg
  have hf : Integrable f πq := by
    apply Integrable.of_bound (by unfold f; fun_prop) (Real.pi / 2)
    exact Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le
      (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have hdpos (x) : 0 < d x := by unfold d; positivity
  have hdi : Integrable d πq := by
    have hc : Continuous d := by unfold d; fun_prop (disch := intros; positivity)
    apply Integrable.of_bound hc.aestronglyMeasurable (‖b‖^2)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (hdpos x)]
    exact mul_le_of_le_one_left (sq_nonneg _) (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hi {u : E p → ℝ} (hu : Integrable u πq) :
      Integrable (fun θ => u θ * (q θ : ℝ)) := by
    simpa only [smul_eq_mul, mul_comm] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hq.aemeasurable).mp hu
  have hdz : (fun θ => f θ * ((q θ : ℝ) * ⟪r.toFun θ,b⟫)) =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_withDensity_iff hq.coe_nnreal_ennreal] at hz
    filter_upwards [hz] with θ hθ
    by_cases h : q θ = 0
    · simp [h]
    · have h' : ⟪r.toFun θ,b⟫ = 0 := hθ (by simpa using h)
      simp [h']
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := f) (f' := d) (g := fun θ => (q θ : ℝ))
    (g' := fun θ => (q θ : ℝ) * ⟪r.toFun θ,b⟫) (v := b)
    (hi hdi) ((integrable_zero _ _ _).congr hdz.symm) (hi hf)
    (fun x _ => hdf x) (fun x _ => hd x b)
  simp only [ContinuousLinearMap.mul_apply', integral_congr_ae hdz, Pi.zero_apply,
    integral_zero, zero_eq_neg] at he
  have hdzero : (∫ x, d x ∂πq) = 0 := by
    rw [integral_withDensity_eq_integral_smul hq]
    simpa only [NNReal.smul_def, smul_eq_mul, mul_comm] using he
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg (fun x => (hdpos x).le) hdi).mp hdzero).exists
  exact (hdpos x).ne' hx

/-- Under Assumption 1(v–vi) on the full-space prior density, the
positive-definiteness hypothesis in the spectral dual follows. -/
theorem c1Prior_fisher_posDef (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume) :
    (operatorMatrix p (fisherInformation (c1PriorScore q hc hI))).PosDef :=
  densityScore_fisher_posDef q (measurable_coe_nnreal_real_iff.mp hc.continuous.measurable)
    _ (prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc))

end FormalDP
end
