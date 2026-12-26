import FormalDP.Analysis.PathVariation
import FormalDP.Statistics.DensityModels.RegularExperiment
import FormalDP.Statistics.Scores.TestDerivative

/-!
# Local Fisher bounds imply differentiation in L¹

Fix a direction in a regular experiment. The integral of the absolute
density derivative is bounded by the first moment of the directional
score. The integrated excess above K times the current density is at
most the second moment divided by K. Local L¹ continuity permits replacing
the current density in this threshold by the density at the base point.
These estimates suffice for bounded test differentiation and hence
identify the score after parameter-independent randomization.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter Topology
namespace RegularExperiment
variable {p : ℕ} {Y : Type*} [MeasurableSpace Y] {U : Set (E p)}
    (M : RegularExperiment U Y)

/-- Local boundedness in each fixed direction. There is no common bound
over directions or over the entire parameter domain in this definition. -/
def LocallyBoundedFisher (θ : E p) : Prop :=
  ∀ a : E p, ∃ B : ℝ, ∀ᶠ x in 𝓝 θ, ⟪a, fisherInformation (M.score x) a⟫ ≤ B

private def mass (x : E p) (y : Y) := (M.density x y : ℝ)

private def direction (a x : E p) (y : Y) := ⟪(M.score x).toFun y, a⟫

/-- Derivative of the raw density in a specified direction. -/
def densityTangent (a x : E p) (y : Y) := M.mass x y * M.direction a x y

private theorem weighted_integrable {x : E p} {g : Y → ℝ} (hg : Integrable g (M.law x)) :
    Integrable (fun y => M.mass x y * g y) M.ref := by
  rw [← M.withDensity x] at hg
  have hm : Measurable (M.density x) := M.measurable_density.comp measurable_prodMk_left
  exact (integrable_withDensity_iff_integrable_coe_smul₀ hm.aemeasurable).mp hg

private theorem weighted_integral (x : E p) (g : Y → ℝ) :
    (∫ y, M.mass x y * g y ∂M.ref) = ∫ y, g y ∂M.law x := by
  have hm : Measurable (M.density x) := M.measurable_density.comp measurable_prodMk_left
  rw [← M.withDensity x, integral_withDensity_eq_integral_smul hm]
  rfl

private theorem mass_integrable (x : E p) : Integrable (M.mass x) M.ref := by
  simpa only [mul_one] using M.weighted_integrable (x := x) (integrable_const (1 : ℝ))

private theorem mass_integral (x : E p) : ∫ y, M.mass x y ∂M.ref = 1 := by
  simpa using M.weighted_integral x (fun _ => 1)

theorem densityTangent_integrable (a x : E p) : Integrable (M.densityTangent a x) M.ref :=
  M.weighted_integrable (((M.score x).memLp.inner_const a).integrable (by norm_num))

private theorem energy_integrable (a x : E p) :
    Integrable (fun y => M.mass x y * M.direction a x y ^ 2) M.ref :=
  M.weighted_integrable ((M.score x).memLp.inner_const a).integrable_sq

private theorem energy (a x : E p) : ∫ y, M.mass x y * M.direction a x y ^ 2 ∂M.ref =
    ⟪a, fisherInformation (M.score x) a⟫ := by
  rw [M.weighted_integral, fisherInformation_quadratic]
  rfl

theorem densityTangent_measurable (a : E p) :
    Measurable (fun z : E p × Y => M.densityTangent a z.1 z.2) :=
  M.measurable_density.coe_nnreal_real.mul ((continuous_id.inner
    (continuous_const (y := a))).measurable.comp M.measurable_score)

private theorem tangent_bound (a x : E p) :
    ∫ y, ‖M.densityTangent a x y‖ ∂M.ref ≤ 1 + ⟪a, fisherInformation (M.score x) a⟫ := by
  rw [← M.energy, ← M.mass_integral x, ← integral_add (M.mass_integrable x)
    (M.energy_integrable a x)]
  apply integral_mono (M.densityTangent_integrable a x).norm
    ((M.mass_integrable x).add (M.energy_integrable a x))
  intro y
  have hn : 0 ≤ M.mass x y := (M.density x y).coe_nonneg
  change ‖M.mass x y * M.direction a x y‖ ≤ M.mass x y + M.mass x y * M.direction a x y ^ 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
  simpa [mul_add] using mul_le_mul_of_nonneg_left
    (show |M.direction a x y| ≤ 1 + M.direction a x y ^ 2 from by
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (M.direction a x y + 1)],
        by nlinarith [sq_nonneg (M.direction a x y - 1)]⟩) hn

private theorem tangent_tail (a θ x : E p) {K : ℝ} (hK : 0 < K) :
    ∫ y, max (‖M.densityTangent a x y‖ - K * M.mass θ y) 0 ∂M.ref ≤
      K⁻¹ * ⟪a, fisherInformation (M.score x) a⟫ +
        K * ∫ y, ‖M.mass x y - M.mass θ y‖ ∂M.ref := by
  have h₁ := (M.energy_integrable a x).const_mul K⁻¹
  have h₂ := ((M.mass_integrable x).sub (M.mass_integrable θ)).norm.const_mul K
  rw [← M.energy, ← integral_const_mul, ← integral_const_mul]
  have h₂' : Integrable (fun y => K * ‖M.mass x y - M.mass θ y‖) M.ref := h₂
  rw [← integral_add h₁ h₂']
  apply integral_mono (((M.densityTangent_integrable a x).norm.sub
    ((M.mass_integrable θ).const_mul K)).pos_part) (h₁.add h₂')
  intro y
  have hx : 0 ≤ M.mass x y := (M.density x y).coe_nonneg
  have hk : |M.direction a x y| ≤ K + K⁻¹ * M.direction a x y ^ 2 := by
    apply (mul_le_mul_iff_right₀ hK).mp
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
    nlinarith [sq_nonneg (K - |M.direction a x y|), sq_abs (M.direction a x y)]
  change max (‖M.mass x y * M.direction a x y‖ - K * M.mass θ y) 0 ≤
    K⁻¹ * (M.mass x y * M.direction a x y ^ 2) + K * ‖M.mass x y - M.mass θ y‖
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, Real.norm_eq_abs]
  exact max_le (by linarith [mul_le_mul_of_nonneg_left hk hx,
    mul_le_mul_of_nonneg_left (le_abs_self (M.mass x y - M.mass θ y)) hK.le]) (by positivity)


private theorem line_derivative (a θ : E p) (hθ : U ∈ 𝓝 θ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ y, HasDerivAt (fun v => M.mass (θ + v • a) y)
      (M.densityTangent a (θ + u • a) y) u := by
  have ht : Tendsto (fun u : ℝ => θ + u • a) (𝓝 0) (𝓝 θ) := by
    have hl : Continuous (fun u : ℝ => θ + u • a) := by fun_prop
    simpa using hl.tendsto 0
  filter_upwards [ht.eventually (eventually_mem_set.mpr hθ)] with u hu y
  have hd := M.deriv _ hu y a
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero] at hd
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, zero_smul, add_zero, add_smul, add_assoc,
    densityTangent, mass, direction] using hd

private theorem line_measurable (a θ : E p) :
    Measurable (Function.uncurry (fun u : ℝ => M.densityTangent a (θ + u • a))) := by
  have hm : Measurable (fun z : ℝ × Y => (θ + z.1 • a, z.2)) :=
    (measurable_const.fun_add (measurable_fst.fun_smul measurable_const)).prodMk measurable_snd
  unfold Function.uncurry
  simpa only [Function.comp_def] using (M.densityTangent_measurable a).comp hm

/-- Directional L¹ differentiation follows from a local bound on just
that quadratic form of the Fisher operator. -/
theorem density_line_L1 {θ : E p} (hθ : U ∈ 𝓝 θ) (a : E p)
    {B : ℝ} (hb : ∀ᶠ x in 𝓝 θ, ⟪a, fisherInformation (M.score x) a⟫ ≤ B) :
    Tendsto (fun t : ℝ => ∫ y, ‖t⁻¹ * ((M.density (θ + t • a) y : ℝ) -
        (M.density θ y : ℝ)) - M.densityTangent a θ y‖ ∂M.ref)
      (𝓝[≠] 0) (𝓝 0) := by
  let f (u : ℝ) := M.mass (θ + u • a)
  let q (u : ℝ) := M.densityTangent a (θ + u • a)
  have hf (u) : Integrable (f u) M.ref := M.mass_integrable _
  have hq : ∀ᶠ u in 𝓝 0, Integrable (q u) M.ref :=
    Eventually.of_forall fun _ => M.densityTangent_integrable _ _
  have ht : Tendsto (fun u : ℝ => θ + u • a) (𝓝 0) (𝓝 θ) := by
    have hl : Continuous (fun u : ℝ => θ + u • a) := by fun_prop
    simpa using hl.tendsto 0
  have hc := PathVariation.continuous_L1 hf (M.line_measurable a θ)
    (M.line_derivative a θ hθ) hq
    (C := 1 + B) ((ht.eventually hb).mono fun u hu =>
      (M.tangent_bound _ _).trans (by gcongr))
  have hf₀ : f 0 = M.mass θ := by simp [f]
  rw [hf₀] at hc
  suffices hh : Tendsto (fun t => ∫ y, ‖t⁻¹ * (f t y - f 0 y) - q 0 y‖ ∂M.ref)
      (𝓝[≠] 0) (𝓝 0) by simpa only [f, q, zero_smul, add_zero, mass] using hh
  refine PathVariation.differentiable_L1 hf (M.line_measurable a θ)
    (M.line_derivative a θ hθ) hq ?_
  intro ε hε
  obtain ⟨K,hK,hKB⟩ : ∃ K : ℝ, 0 < K ∧ K⁻¹ * B < ε := by
    refine ⟨(|B| + 1) / ε, by positivity, ?_⟩
    rw [inv_mul_lt_iff₀ (by positivity), div_mul_cancel₀ _ hε.ne']
    linarith [le_abs_self B]
  have hm : Measurable (M.mass θ) :=
    (M.measurable_density.comp measurable_prodMk_left).coe_nnreal_real
  refine ⟨fun y => K * M.mass θ y, measurable_const.fun_mul hm, (M.mass_integrable θ).const_mul K,
    fun y => mul_nonneg hK.le (M.density θ y).coe_nonneg, ?_⟩
  have hs := ((hc.const_mul K).const_add (K⁻¹ * B))
  rw [mul_zero, add_zero] at hs
  filter_upwards [ht.eventually hb, hs.eventually (gt_mem_nhds hKB)] with u hu he
  exact (M.tangent_tail a θ (θ + u • a) hK).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K⁻¹)) _).trans he.le)


/-- Local directional Fisher bounds identify the score against every
bounded measurable test, without a common derivative envelope. -/
theorem hasTestScoreAt {θ : E p} (hθ : U ∈ 𝓝 θ) (hb : M.LocallyBoundedFisher θ) :
    HasTestScoreAt M.law θ (M.score θ) := by
  intro g hg C hC a
  obtain ⟨B,hB⟩ := hb a
  let f (t : ℝ) (y : Y) := M.mass (θ + t • a) y * g y
  let q := M.densityTangent a θ
  let s (t : ℝ) (y : Y) := t⁻¹ * (M.mass (θ + t • a) y - M.mass θ y)
  have he (t : ℝ) : ∫ y, g y ∂M.law (θ + t • a) = ∫ y, f t y ∂M.ref :=
    (M.weighted_integral _ _).symm
  have he' : (∫ y, g y * ⟪(M.score θ).toFun y, a⟫ ∂M.law θ) = ∫ y, g y * q y ∂M.ref := by
    rw [← M.weighted_integral]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [q, densityTangent, direction]
    ring
  have hf (t) : Integrable (f t) M.ref :=
    M.weighted_integrable (x := θ + t • a)
      ((MemLp.of_bound (p := 2) hg.aestronglyMeasurable C (Eventually.of_forall hC)).integrable
        (by norm_num))
  have hq : Integrable (fun y => g y * q y) M.ref :=
    (M.densityTangent_integrable a θ).bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
  have hs : Tendsto (fun t => C * ∫ y, ‖s t y - q y‖ ∂M.ref) (𝓝[≠] 0) (𝓝 0) := by
    have h := (M.density_line_L1 hθ a hB).const_mul C
    rw [mul_zero] at h
    exact h
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero, he']
  simp_rw [zero_add, he, smul_eq_mul]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with t ht
  rw [dist_eq_norm, ← integral_sub (hf t) (hf 0), ← integral_const_mul]
  have hfi : Integrable (fun y => t⁻¹ * (f t y - f 0 y)) M.ref :=
    ((hf t).sub (hf 0)).const_mul _
  rw [← integral_sub hfi hq]
  have hsi : Integrable (s t) M.ref :=
    ((M.mass_integrable _).sub (M.mass_integrable _)).const_mul _
  apply lt_of_le_of_lt _ ht
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (((hsi.sub (M.densityTangent_integrable a θ)).norm.const_mul C))
  filter_upwards [] with y
  change ‖t⁻¹ * (f t y - f 0 y) - g y * q y‖ ≤ C * ‖s t y - q y‖
  rw [show t⁻¹ * (f t y - f 0 y) - g y * q y = g y * (s t y - q y) by
    simp only [f, zero_smul, add_zero, s]; ring, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)

/-- A fixed local operator bound suffices, even if it is singular. -/
theorem locallyBoundedFisher_of_le {θ : E p} {J : E p →L[ℝ] E p}
    (h : ∀ᶠ x in 𝓝 θ, LoewnerLE (fisherInformation (M.score x)) J) : M.LocallyBoundedFisher θ := by
  intro a
  refine ⟨⟪a, J a⟫, ?_⟩
  filter_upwards [h] with x hx
  have hh := hx.2 a
  change 0 ≤ ⟪a, J a - fisherInformation (M.score x) a⟫ at hh
  rwa [inner_sub_right, sub_nonneg] at hh

/-- Direct matrix criterion for differentiating expectations in a concrete model. -/
theorem hasTestScoreAt_of_matrix_bound {θ : E p} (hθ : U ∈ 𝓝 θ)
    (J : Matrix (Fin p) (Fin p) ℝ)
    (hb : ∀ x ∈ U, (J - operatorMatrix p (fisherInformation (M.score x))).PosSemidef) :
    HasTestScoreAt M.law θ (M.score θ) := by
  apply M.hasTestScoreAt hθ
  apply M.locallyBoundedFisher_of_le (J := (operatorMatrix p).symm J)
  filter_upwards [hθ] with x hx
  rw [loewnerLE_iff_matrix, (operatorMatrix p).apply_symm_apply]
  exact hb x hx

end RegularExperiment
end FormalDP
end
