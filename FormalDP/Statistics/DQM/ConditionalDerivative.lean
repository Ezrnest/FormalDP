import FormalDP.Probability.ConditionalRoot
import FormalDP.Statistics.DQM.Basic
import FormalDP.Analysis.SquareRoot
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Statistics / DQM / ConditionalDerivative

The derivative of a conditional square root is identified even on zero-energy events.
-/

section

/-! Transfer of tangent support to conditional zero-energy sets for DQM marginalization. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Nonnegative integrable functions vanish on a conditional-measurable set exactly when
 their conditional expectations do. -/
theorem nonneg_zero_on_iff_condExp (hm : m ≤ m₀) {f : X → ℝ}
    (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) {s : Set X} (hs : MeasurableSet[m] s) :
    f =ᵐ[μ.restrict s] 0 ↔ μ[f | m] =ᵐ[μ.restrict s] 0 := by
  rw [← integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hn) hf.integrableOn,
    ← integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (condExp_nonneg hn))
      integrable_condExp.integrableOn,
    setIntegral_condExp hm hf hs]

/-- Zero conditional second moment forces the original function to vanish there almost surely. -/
theorem zero_of_conditional_second_zero (hm : m ≤ m₀) {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, μ[(fun x => f x ^ 2) | m] x = 0 → f x = 0 := by
  let s := {x | μ[(fun x => f x ^ 2) | m] x = 0}
  have hs : MeasurableSet[m] s :=
    measurableSet_eq_fun stronglyMeasurable_condExp.measurable measurable_const
  have hc : μ[(fun x => f x ^ 2) | m] =ᵐ[μ.restrict s] 0 :=
    (ae_restrict_iff' (hm _ hs)).mpr (Filter.Eventually.of_forall fun x hx => hx)
  have hz := (nonneg_zero_on_iff_condExp hm hf.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x)) hs).mpr hc
  have hi := (ae_restrict_iff' (hm _ hs)).mp hz
  filter_upwards [hi] with x hx hzero
  exact sq_eq_zero_iff.mp (hx hzero)

/-- If the perturbation vanishes on the original zero set, its conditional energy vanishes
 on the zero conditional base-energy set. -/
theorem conditional_second_zero_transfer (hm : m ≤ m₀) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hsupport : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    ∀ᵐ x ∂μ, μ[(fun x => f x ^ 2) | m] x = 0 → μ[(fun x => g x ^ 2) | m] x = 0 := by
  let s := {x | μ[(fun x => f x ^ 2) | m] x = 0}
  have hs : MeasurableSet[m] s :=
    measurableSet_eq_fun stronglyMeasurable_condExp.measurable measurable_const
  have hg0 : (fun x => g x ^ 2) =ᵐ[μ.restrict s] 0 := by
    apply (ae_restrict_iff' (hm _ hs)).mpr
    filter_upwards [zero_of_conditional_second_zero hm hf, hsupport] with x hx hgx hzero
    simp [hgx (hx hzero)]
  exact (ae_restrict_iff' (hm _ hs)).mp
    ((nonneg_zero_on_iff_condExp hm hg.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg (g x)) hs).mp hg0)

/-- The same support transfer in the square-root notation used by the nonlinear map. -/
theorem conditionalRoot_zero_transfer (hm : m ≤ m₀) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hsupport : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    ∀ᵐ x ∂μ, conditionalRoot f m μ x = 0 → conditionalRoot g m μ x = 0 := by
  filter_upwards [conditional_second_zero_transfer hm hf hg hsupport,
    conditionalRoot_sq (m := m) f, conditionalRoot_sq (m := m) g] with x ht hf2 hg2 hz
  have hzero : μ[(fun x => f x ^ 2) | m] x = 0 := by rw [← hf2, hz]; norm_num
  have hgz := ht hzero
  rw [hgz] at hg2
  exact sq_eq_zero_iff.mp hg2

/-- DQM square-root tangents satisfy the conditional zero-energy condition needed for
 the zero-base branch of the scalar derivative formula. -/
theorem DQMDensityModel.conditional_tangent_support {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (hm : m ≤ m₀) (θ : U) (h : E p) :
    ∀ᵐ x ∂μ, μ[(fun x => M.sqrtDensityMap θ.val x ^ 2) | m] x = 0 →
      μ[(fun x => M.derivative θ h x ^ 2) | m] x = 0 :=
  conditional_second_zero_transfer hm (Lp.memLp _) (Lp.memLp _)
    (M.derivative_zero_on_sqrtDensity_zero θ h)

end FormalDP
end

end

section

/-! Fixed-direction L² expansion of conditional square roots (`lem:markov-dqm`). -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Conditional square roots admit an integrated first-order expansion in each supported direction.
This fixed-direction statement does not yet assert Fréchet differentiability. -/
theorem conditionalRoot_directional_remainder_tendsto (hm : m ≤ m₀) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hs : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    Tendsto (fun t : ℝ => ∫ x,
      ((conditionalRoot (fun x => f x + t * g x) m μ x - conditionalRoot f m μ x -
        t * conditionalRootTangent f g m μ x) / t) ^ 2 ∂μ) (𝓝[≠] 0) (𝓝 0) := by
  have hlim := integral_sqrt_quadratic_normalized_remainder_tendsto
    (a := μ[(fun x => f x ^ 2) | m]) (b := μ[(fun x => g x ^ 2) | m])
    (c := μ[(fun x => f x * g x) | m])
    (stronglyMeasurable_condExp.mono hm).aemeasurable (stronglyMeasurable_condExp.mono hm).aemeasurable
    (stronglyMeasurable_condExp.mono hm).aemeasurable integrable_condExp
    (condExp_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg (f x)))
    (condExp_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg (g x)))
    (conditional_cauchySchwarz_sq hf hg) (conditional_second_zero_transfer hm hf hg hs)
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro t
  apply integral_congr_ae
  filter_upwards [conditional_quadratic_eq (m := m) hf hg t] with x hx
  simp only [conditionalRoot, conditionalRootTangent]
  rw [hx]

end FormalDP
end

end

section

/-! L²-valued directional derivatives for the marginal DQM proof (`lem:markov-dqm`). -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Conditional square roots respect almost-everywhere changes of the input representative. -/
theorem conditionalRoot_congr_ae {f g : X → ℝ} (h : f =ᵐ[μ] g) :
    conditionalRoot f m μ =ᵐ[μ] conditionalRoot g m μ := by
  have he : (fun x => f x ^ 2) =ᵐ[μ] (fun x => g x ^ 2) := by
    filter_upwards [h] with x hx
    rw [hx]
  filter_upwards [condExp_congr_ae (m := m) he] with x hx
  simp only [conditionalRoot, hx]

/-- The squared norm of the normalized L² residual equals the representative integral. -/
theorem conditionalRootLp_remainder_norm_sq (hm : m ≤ m₀) (f g : Lp ℝ 2 μ) (t : ℝ) :
    ‖t⁻¹ • (conditionalRootLp hm (f + t • g) - conditionalRootLp hm f -
      t • conditionalRootTangentCLM hm f g)‖ ^ 2 =
    ∫ x, ((conditionalRoot (fun x => f x + t * g x) m μ x -
      conditionalRoot f m μ x - t * conditionalRootTangent f g m μ x) / t) ^ 2 ∂μ := by
  have he : (f + t • g : Lp ℝ 2 μ) =ᵐ[μ] (fun x => f x + t * g x) := by
    filter_upwards [Lp.coeFn_add f (t • g), Lp.coeFn_smul t g] with x h1 h2
    simp only [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul t⁻¹
      (conditionalRootLp hm (f + t • g) - conditionalRootLp hm f -
        t • conditionalRootTangentCLM hm f g),
    Lp.coeFn_sub (conditionalRootLp hm (f + t • g) - conditionalRootLp hm f)
      (t • conditionalRootTangentCLM hm f g),
    Lp.coeFn_sub (conditionalRootLp hm (f + t • g)) (conditionalRootLp hm f),
    Lp.coeFn_smul t (conditionalRootTangentCLM hm f g),
    conditionalRootLp_coe hm (f + t • g), conditionalRootLp_coe hm f,
    conditionalRootTangentLp_coe hm f g, conditionalRoot_congr_ae (m := m) he]
    with x h1 h2 h3 h4 h5 h6 h7 h8
  simp only [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4, h5, h6,
    h8, div_eq_mul_inv]
  simp only [conditionalRootTangentCLM_apply, h7]
  ring

/-- The normalized directional residual converges to zero in L² norm. -/
theorem conditionalRootLp_remainder_tendsto (hm : m ≤ m₀) (f g : Lp ℝ 2 μ)
    (hs : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    Tendsto (fun t : ℝ => ‖t⁻¹ • (conditionalRootLp hm (f + t • g) -
      conditionalRootLp hm f - t • conditionalRootTangentCLM hm f g)‖)
      (𝓝[≠] 0) (𝓝 0) := by
  have hsq := conditionalRoot_directional_remainder_tendsto hm (Lp.memLp f) (Lp.memLp g) hs
  have he := hsq.congr' (Filter.Eventually.of_forall
    (fun t => (conditionalRootLp_remainder_norm_sq hm f g t).symm))
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp he
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh

/-- Along every supported affine direction the L²-valued map has the candidate derivative. -/
theorem conditionalRootLp_hasDerivAt (hm : m ≤ m₀) (f g : Lp ℝ 2 μ)
    (hs : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    HasDerivAt (fun t : ℝ => conditionalRootLp hm (f + t • g))
      (conditionalRootTangentCLM hm f g) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  apply (conditionalRootLp_remainder_tendsto hm f g hs).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [slope, vsub_eq_sub, sub_zero, zero_smul, add_zero]
  rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul]

/-- DQM tangents automatically satisfy the support condition for this affine-path derivative. -/
theorem DQMDensityModel.conditional_affine_hasDerivAt {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (hm : m ≤ m₀) (θ : U) (h : E p) :
    HasDerivAt (fun t : ℝ => conditionalRootLp hm
      (M.sqrtDensityMap θ.val + t • M.derivative θ h))
      (conditionalRootTangentCLM hm (M.sqrtDensityMap θ.val) (M.derivative θ h)) 0 :=
  conditionalRootLp_hasDerivAt hm _ _ (M.derivative_zero_on_sqrtDensity_zero θ h)

end FormalDP
end

end

section

/-! Transfer from affine tangent paths to actual DQM parameter paths. -/
noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace FormalDP

/-- A nonexpansive map preserves a derivative along a path if it has the expected derivative
along the corresponding affine tangent path. -/
theorem hasDerivAt_comp_of_nonexpansive
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R : V → W} (hR : ∀ v w, ‖R v - R w‖ ≤ ‖v - w‖)
    {F : ℝ → V} {g : V} {d : W} (hF : HasDerivAt F g 0)
    (hA : HasDerivAt (fun t : ℝ => R (F 0 + t • g)) d 0) :
    HasDerivAt (fun t => R (F t)) d 0 := by
  have hi : (fun t => F t - (F 0 + t • g)) =o[𝓝 0] (fun t : ℝ => t) := by
    simpa only [sub_zero, sub_add_eq_sub_sub] using hF.isLittleO
  have he : (fun t => R (F t) - R (F 0 + t • g)) =O[𝓝 0]
      (fun t => F t - (F 0 + t • g)) :=
    isBigO_of_le _ (fun t => hR _ _)
  have ha : (fun t => R (F 0 + t • g) - R (F 0) - t • d) =o[𝓝 0]
      (fun t : ℝ => t) := by
    simpa only [zero_smul, add_zero, sub_zero] using hA.isLittleO
  apply HasDerivAt.of_isLittleO
  convert! (he.trans_isLittleO hi).add ha using 1
  · funext t
    simp only [sub_zero]
    abel
  · funext t
    simp

variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Conditional square roots preserve the derivative of an actual supported L² path. -/
theorem conditionalRootLp_path_hasDerivAt (hm : m ≤ m₀)
    {F : ℝ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} (hF : HasDerivAt F g 0)
    (hs : ∀ᵐ x ∂μ, F 0 x = 0 → g x = 0) :
    HasDerivAt (fun t => conditionalRootLp hm (F t))
      (conditionalRootTangentCLM hm (F 0) g) 0 :=
  hasDerivAt_comp_of_nonexpansive (conditionalRootLp_norm_sub_le hm) hF
    (conditionalRootLp_hasDerivAt hm (F 0) g hs)

/-- Along each actual parameter line, the conditional DQM square root has the expected derivative. -/
theorem DQMDensityModel.conditional_path_hasDerivAt {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (hm : m ≤ m₀) (θ : U) (h : E p) :
    HasDerivAt (fun t : ℝ => conditionalRootLp hm (M.sqrtDensityMap (θ.val + t • h)))
      (conditionalRootTangentCLM hm (M.sqrtDensityMap θ.val) (M.derivative θ h)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => θ.val + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add θ.val
  have hmder : HasFDerivAt M.sqrtDensityMap (M.derivative θ) (θ.val + (0 : ℝ) • h) := by
    simpa using M.dqm θ
  have hd := hmder.comp_hasDerivAt 0 hl
  have hs := M.derivative_zero_on_sqrtDensity_zero θ h
  simpa only [Function.comp_def, zero_smul, add_zero] using conditionalRootLp_path_hasDerivAt hm hd (by simpa only [Function.comp_def, zero_smul, add_zero] using hs)

end FormalDP
end

end

section

/-! Uniform control of changes in the direction of conditional square-root residuals. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Normalized L² residual, with its total value zero at t=0. -/
def conditionalRootResidual (hm : m ≤ m₀) (f g : Lp ℝ 2 μ) (t : ℝ) : Lp ℝ 2 μ :=
  t⁻¹ • (conditionalRootLp hm (f + t • g) - conditionalRootLp hm f -
    t • conditionalRootTangentCLM hm f g)

/-- The residual has a direction-Lipschitz bound independent of the step size. -/
theorem conditionalRootResidual_norm_sub_le (hm : m ≤ m₀) (f g k : Lp ℝ 2 μ) (t : ℝ) :
    ‖conditionalRootResidual hm f g t - conditionalRootResidual hm f k t‖ ≤ 2 * ‖g - k‖ := by
  by_cases ht : t = 0
  · simp [conditionalRootResidual, ht]
  have he : conditionalRootResidual hm f g t - conditionalRootResidual hm f k t =
      t⁻¹ • (conditionalRootLp hm (f + t • g) - conditionalRootLp hm (f + t • k)) -
        conditionalRootTangentCLM hm f (g - k) := by
    simp only [conditionalRootResidual, smul_sub, smul_smul, inv_mul_cancel₀ ht,
      one_smul, map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖t⁻¹ • (conditionalRootLp hm (f + t • g) - conditionalRootLp hm (f + t • k))‖ +
        ‖conditionalRootTangentCLM hm f (g - k)‖ := norm_sub_le _ _
    _ ≤ ‖t⁻¹‖ * ‖(f + t • g) - (f + t • k)‖ + ‖g - k‖ := by
      rw [norm_smul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (conditionalRootLp_norm_sub_le hm _ _) (norm_nonneg _))
        (conditionalRootTangentLp_norm_le hm f (g - k))
    _ = 2 * ‖g - k‖ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, norm_inv,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]
      ring

/-- At a supported direction the vector-valued normalized residual tends to zero. -/
theorem conditionalRootResidual_tendsto (hm : m ≤ m₀) (f g : Lp ℝ 2 μ)
    (hs : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    Tendsto (conditionalRootResidual hm f g) (𝓝[≠] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact conditionalRootLp_remainder_tendsto hm f g hs

/-- Directions and steps may vary along any filter, including compactness subsequences. -/
theorem conditionalRootResidual_tendsto_varying (hm : m ≤ m₀) (f g : Lp ℝ 2 μ)
    {ι : Type*} {l : Filter ι} {v : ι → Lp ℝ 2 μ} {t : ι → ℝ}
    (ht : Tendsto t l (𝓝[≠] 0)) (hv : Tendsto v l (𝓝 g))
    (hs : ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    Tendsto (fun i => conditionalRootResidual hm f (v i) (t i)) l (𝓝 0) := by
  have hg := (conditionalRootResidual_tendsto hm f g hs).comp ht
  have hd : Tendsto (fun i => ‖conditionalRootResidual hm f (v i) (t i) -
      conditionalRootResidual hm f g (t i)‖) l (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp hv)
    simp only [mul_zero] at hh
    exact squeeze_zero (fun i => norm_nonneg _)
      (fun i => conditionalRootResidual_norm_sub_le hm f (v i) g (t i)) hh
  have hadd := (tendsto_zero_iff_norm_tendsto_zero.mpr hd).add hg
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hadd

end FormalDP
end

end

section

/-! Uniform residual convergence on compact sets of supported directions. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Step-indexed normalized residuals form an equicontinuous family in the direction. -/
theorem conditionalRootResidual_equicontinuous (hm : m ≤ m₀) (f : Lp ℝ 2 μ) :
    Equicontinuous (fun t : ℝ => fun g => conditionalRootResidual hm f g t) := by
  apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => 2 * r)
    (by
      convert! ((continuous_const.mul continuous_id : Continuous (fun r : ℝ => 2 * r)).tendsto 0) using 1; norm_num)
  intro g k t
  simpa only [dist_eq_norm] using conditionalRootResidual_norm_sub_le hm f g k t

/-- Pointwise supported-direction limits are uniform on any compact direction set. -/
theorem conditionalRootResidual_tendstoUniformlyOn (hm : m ≤ m₀) (f : Lp ℝ 2 μ)
    {K : Set (Lp ℝ 2 μ)} (hK : IsCompact K)
    (hs : ∀ g ∈ K, ∀ᵐ x ∂μ, f x = 0 → g x = 0) :
    TendstoUniformlyOn (fun t : ℝ => fun g => conditionalRootResidual hm f g t)
      (fun _ => 0) (𝓝[≠] 0) K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have he : Equicontinuous (fun t : ℝ => fun g : K => conditionalRootResidual hm f g.val t) :=
    (equicontinuous_restrict_iff _).mpr ((conditionalRootResidual_equicontinuous hm f).equicontinuousOn K)
  have hp : Tendsto (fun t : ℝ => fun g : K => conditionalRootResidual hm f g.val t)
      (𝓝[≠] 0) (𝓝 (fun _ => 0)) := by
    rw [tendsto_pi_nhds]
    intro g
    exact conditionalRootResidual_tendsto hm f g.val (hs g.val g.property)
  have hu := (he.tendsto_uniformFun_iff_pi (𝓝[≠] 0) (fun _ => 0)).mpr hp
  exact UniformFun.tendsto_iff_tendstoUniformly.mp hu

/-- Finite-dimensional closed unit balls give compact supported direction sets after a CLM. -/
theorem conditionalRootResidual_uniform_closedBall
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hm : m ≤ m₀) (f : Lp ℝ 2 μ) (A : V →L[ℝ] Lp ℝ 2 μ)
    (hs : ∀ v, ∀ᵐ x ∂μ, f x = 0 → A v x = 0) :
    TendstoUniformlyOn (fun t : ℝ => fun v => conditionalRootResidual hm f (A v) t)
      (fun _ => 0) (𝓝[≠] 0) (Metric.closedBall (0 : V) 1) := by
  have hK : IsCompact (A '' Metric.closedBall (0 : V) 1) :=
    (isCompact_closedBall (0 : V) 1).image A.continuous
  have hz : ∀ g ∈ A '' Metric.closedBall (0 : V) 1,
      ∀ᵐ x ∂μ, f x = 0 → g x = 0 := by
    rintro g ⟨v, hv, rfl⟩
    exact hs v
  have hu := (conditionalRootResidual_tendstoUniformlyOn hm f hK hz).comp A
  exact hu.mono (fun v hv => ⟨v, hv, rfl⟩)

/-- The DQM derivative image of the parameter unit ball satisfies the uniform residual limit. -/
theorem DQMDensityModel.conditional_uniform_closedBall {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (hm : m ≤ m₀) (θ : U) :
    TendstoUniformlyOn (fun t : ℝ => fun h => conditionalRootResidual hm
      (M.sqrtDensityMap θ.val) (M.derivative θ h) t)
      (fun _ => 0) (𝓝[≠] 0) (Metric.closedBall (0 : E p) 1) :=
  conditionalRootResidual_uniform_closedBall hm _ _
    (M.derivative_zero_on_sqrtDensity_zero θ)

end FormalDP
end

end

section

/-! Full finite-dimensional differentiation of conditional square roots along supported maps. -/
noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace FormalDP
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- Uniform direction limits yield the full Fréchet derivative along a finite-dimensional CLM. -/
theorem conditionalRootLp_affine_hasFDerivAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hm : m ≤ m₀) (f : Lp ℝ 2 μ) (A : V →L[ℝ] Lp ℝ 2 μ)
    (hs : ∀ v, ∀ᵐ x ∂μ, f x = 0 → A v x = 0) :
    HasFDerivAt (fun v => conditionalRootLp hm (f + A v))
      ((conditionalRootTangentCLM hm f).comp A) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply IsLittleO.of_bound
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (conditionalRootResidual_uniform_closedBall hm f A hs) ε hε
  have hnorm : Tendsto (fun v : V => ‖v‖) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_norm.tendsto (0 : V))
  have hn := hnorm.eventually
    (eventually_nhdsWithin_iff.mp hu)
  filter_upwards [hn] with v hv
  simp only [zero_add, map_zero, add_zero, ContinuousLinearMap.comp_apply]
  by_cases hz : v = 0
  · simp [hz]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hz
  have hd : ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : V) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ hp.ne', le_refl]
  have he := hv hp.ne' (‖v‖⁻¹ • v) hd
  have hvv : ‖v‖ • A (‖v‖⁻¹ • v) = A v := by
    rw [map_smul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have htv : ‖v‖ • conditionalRootTangentCLM hm f (A (‖v‖⁻¹ • v)) =
      conditionalRootTangentCLM hm f (A v) := by
    rw [← map_smul, hvv]
  simp only [dist_zero_left, conditionalRootResidual, hvv, htv, norm_smul,
    norm_inv, norm_norm] at he
  have hh : ‖conditionalRootLp hm (f + A v) - conditionalRootLp hm f -
      conditionalRootTangentCLM hm f (A v)‖ < ε * ‖v‖ := by
    have hmul := mul_lt_mul_of_pos_left he hp
    simpa only [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_comm] using hmul
  exact hh.le

omit [IsProbabilityMeasure μ] in
/-- A nonexpansive map transfers a full derivative from the affine tangent map to the actual map. -/
theorem hasFDerivAt_comp_of_nonexpansive
    {V W Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : W → Y} (hR : ∀ v w, ‖R v - R w‖ ≤ ‖v - w‖)
    {F : V → W} {A : V →L[ℝ] W} {B : V →L[ℝ] Y} {θ : V}
    (hF : HasFDerivAt F A θ)
    (hA : HasFDerivAt (fun h => R (F θ + A h)) B 0) :
    HasFDerivAt (fun v => R (F v)) B θ := by
  have hi : (fun h => F (θ + h) - (F θ + A h)) =o[𝓝 0] (fun h : V => h) := by
    simpa only [sub_add_eq_sub_sub] using
      hasFDerivAt_iff_isLittleO_nhds_zero.mp hF
  have he : (fun h => R (F (θ + h)) - R (F θ + A h)) =O[𝓝 0]
      (fun h => F (θ + h) - (F θ + A h)) :=
    isBigO_of_le _ (fun h => hR _ _)
  have ha : (fun h => R (F θ + A h) - R (F θ) - B h) =o[𝓝 0]
      (fun h : V => h) := by
    simpa only [zero_add, map_zero, add_zero] using
      hasFDerivAt_iff_isLittleO_nhds_zero.mp hA
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  convert! (he.trans_isLittleO hi).add ha using 1
  funext h
  abel

/-- Conditional square roots preserve finite-dimensional differentiability under tangent support. -/
theorem conditionalRootLp_hasFDerivAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hm : m ≤ m₀) {F : V → Lp ℝ 2 μ} {A : V →L[ℝ] Lp ℝ 2 μ} {θ : V}
    (hF : HasFDerivAt F A θ)
    (hs : ∀ v, ∀ᵐ x ∂μ, F θ x = 0 → A v x = 0) :
    HasFDerivAt (fun v => conditionalRootLp hm (F v))
      ((conditionalRootTangentCLM hm (F θ)).comp A) θ :=
  hasFDerivAt_comp_of_nonexpansive (conditionalRootLp_norm_sub_le hm) hF
    (conditionalRootLp_affine_hasFDerivAt hm (F θ) A hs)

/-- The conditional square root of a DQM model has its full finite-dimensional L² derivative. -/
theorem DQMDensityModel.conditional_hasFDerivAt {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (hm : m ≤ m₀) (θ : U) :
    HasFDerivAt (fun v => conditionalRootLp hm (M.sqrtDensityMap v))
      ((conditionalRootTangentCLM hm (M.sqrtDensityMap θ.val)).comp (M.derivative θ)) θ.val :=
  conditionalRootLp_hasFDerivAt hm (M.dqm θ)
    (M.derivative_zero_on_sqrtDensity_zero θ)

end FormalDP
end

end
