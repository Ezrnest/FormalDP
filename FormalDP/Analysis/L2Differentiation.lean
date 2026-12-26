import FormalDP.Analysis.Lp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating locally dominated curves in L²

Pointwise differentiation of representatives, together with a locally uniform
integrable bound for the squared derivative, gives genuine C¹ curves and
finite-dimensional parameter families in the fixed-reference L² space.
No finite-reference-measure assumption is needed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace FormalDP

/-- Representatives and a local squared-derivative envelope for a real L² curve. -/
structure DominatedL2Curve {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  value : ℝ → X → ℝ
  tangent : ℝ → X → ℝ
  value_memLp : ∀ t, MemLp (value t) 2 μ
  tangent_memLp : ∀ t, MemLp (tangent t) 2 μ
  hasDeriv : ∀ᵐ x ∂μ, ∀ t, HasDerivAt (fun u => value u x) (tangent t x) t
  tangent_continuous : ∀ᵐ x ∂μ, Continuous (fun t => tangent t x)
  local_bound : ∀ t, ∃ r : ℝ, 0 < r ∧ ∃ C : X → ℝ, Integrable C μ ∧
    ∀ᵐ x ∂μ, ∀ u, |u-t| ≤ r → (tangent u x)^2 ≤ C x

namespace DominatedL2Curve
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (F : DominatedL2Curve μ)

def toLp (t : ℝ) : Lp ℝ 2 μ := (F.value_memLp t).toLp _
def tangentMap (t : ℝ) : Lp ℝ 2 μ := (F.tangent_memLp t).toLp _

theorem toLp_coe (t : ℝ) : F.toLp t =ᵐ[μ] F.value t := (F.value_memLp t).coeFn_toLp
theorem tangentMap_coe (t : ℝ) : F.tangentMap t =ᵐ[μ] F.tangent t :=
  (F.tangent_memLp t).coeFn_toLp

private theorem scalar_slope_sq_bound {f d : ℝ → ℝ} {t r C h : ℝ} (hr : 0 < r)
    (hd : ∀ u, HasDerivAt f (d u) u)
    (hb : ∀ u, |u-t| ≤ r → (d u)^2 ≤ C) (hh : |h| ≤ r) (hne : h ≠ 0) :
    ((f (t+h)-f t)/h)^2 ≤ C := by
  have hC : 0 ≤ C := (sq_nonneg _).trans (hb t (by simpa using hr.le))
  have hnorm (u : ℝ) (hu : u ∈ Icc (t-r) (t+r)) : ‖d u‖ ≤ Real.sqrt C := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact hb u (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u (_ : u ∈ Icc (t-r) (t+r)) => (hd u).hasDerivWithinAt)
    hnorm (convex_Icc (t-r) (t+r))
    (show t ∈ Icc (t-r) (t+r) from ⟨by linarith, by linarith⟩)
    (show t+h ∈ Icc (t-r) (t+r) from by
      rw [abs_le] at hh
      constructor <;> linarith [hh.1, hh.2])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show t+h-t = h by ring] at hm
  have hq : |(f (t+h)-f t)/h| ≤ Real.sqrt C := by
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hne)).mpr hm
  have hq2 := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hq
  simpa only [sq_abs, Real.sq_sqrt hC] using hq2

/-- The normalized pointwise remainder vanishes in squared integral. -/
theorem slope_error_tendsto (t : ℝ) :
    Tendsto (fun h : ℝ => ∫ x, ((F.value (t+h) x-F.value t x)/h-F.tangent t x)^2 ∂μ)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨r, hr, C, hC, hb⟩ := F.local_bound t
  have hm (h : ℝ) : AEStronglyMeasurable
      (fun x => ((F.value (t+h) x-F.value t x)/h-F.tangent t x)^2) μ := by
    have hd := ((F.value_memLp (t+h)).aestronglyMeasurable.sub (F.value_memLp t).aestronglyMeasurable).mul_const h⁻¹
    convert! (hd.sub (F.tangent_memLp t).aestronglyMeasurable).pow 2 using 1
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ r := by
    have hh : ∀ᶠ h : ℝ in 𝓝 0, h ∈ Metric.ball 0 r := Metric.ball_mem_nhds 0 hr
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with h hh
    exact (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh : |h| < r).le
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂μ,
      ‖((F.value (t+h) x-F.value t x)/h-F.tangent t x)^2‖ ≤ 4*C x := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with h hh hn
    filter_upwards [F.hasDeriv, hb] with x hx hbx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hq := scalar_slope_sq_bound hr hx hbx hh hn
    have ht := hbx t (by simpa using hr.le)
    nlinarith [sq_nonneg ((F.value (t+h) x-F.value t x)/h+F.tangent t x)]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun h : ℝ =>
      ((F.value (t+h) x-F.value t x)/h-F.tangent t x)^2)
      (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [F.hasDeriv] with x hx
    have hh := ((hx t).tendsto_slope_zero.sub_const (F.tangent t x)).pow 2
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, sub_self,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hh
  have hh := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hm) hbound (hC.const_mul 4) hlim
  simpa only [integral_zero] using hh

/-- The derivative is taken in L², rather than merely at each observation. -/
theorem hasDerivAt (t : ℝ) : HasDerivAt F.toLp (F.tangentMap t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have he (h : ℝ) : ‖h⁻¹ • (F.toLp (t+h)-F.toLp t)-F.tangentMap t‖^2 =
      ∫ x, ((F.value (t+h) x-F.value t x)/h-F.tangent t x)^2 ∂μ := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (F.toLp (t+h)-F.toLp t)) (F.tangentMap t),
      Lp.coeFn_smul h⁻¹ (F.toLp (t+h)-F.toLp t),
      Lp.coeFn_sub (F.toLp (t+h)) (F.toLp t),
      F.toLp_coe (t+h), F.toLp_coe t, F.tangentMap_coe t] with x h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3, h4, h5, h6]
    ring
  have hh := F.slope_error_tendsto t
  simp_rw [← he] at hh
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

/-- Continuity of the tangent in the same fixed L² space. -/
theorem tangentMap_continuous : Continuous F.tangentMap := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨r, hr, C, hC, hb⟩ := F.local_bound t
  have hm (u : ℝ) : AEStronglyMeasurable (fun x => (F.tangent u x-F.tangent t x)^2) μ :=
    ((F.tangent_memLp u).aestronglyMeasurable.sub (F.tangent_memLp t).aestronglyMeasurable).pow 2
  have hnear : ∀ᶠ u : ℝ in 𝓝 t, |u-t| ≤ r := by
    filter_upwards [Metric.ball_mem_nhds t hr] with u hu
    exact (by simpa only [Metric.mem_ball, Real.dist_eq] using hu : |u-t| < r).le
  have hbound : ∀ᶠ u in 𝓝 t, ∀ᵐ x ∂μ, ‖(F.tangent u x-F.tangent t x)^2‖ ≤ 4*C x := by
    filter_upwards [hnear] with u hu
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hx u hu
    have h2 := hx t (by simpa using hr.le)
    nlinarith [sq_nonneg (F.tangent u x+F.tangent t x)]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun u => (F.tangent u x-F.tangent t x)^2)
      (𝓝 t) (𝓝 (0 : ℝ)) := by
    filter_upwards [F.tangent_continuous] with x hx
    simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      ((hx.tendsto t).sub_const (F.tangent t x)).pow 2
  have hh := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hm) hbound (hC.const_mul 4) hlim
  simp only [integral_zero] at hh
  have he (u : ℝ) : ‖F.tangentMap u-F.tangentMap t‖^2 =
      ∫ x, (F.tangent u x-F.tangent t x)^2 ∂μ := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F.tangentMap u) (F.tangentMap t),
      F.tangentMap_coe u, F.tangentMap_coe t] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, h3]
  simp_rw [← he] at hh
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

/-- A local integrable squared tangent envelope promotes scalar C¹ to L² C¹. -/
theorem contDiff : ContDiff ℝ 1 F.toLp := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (F.tangentMap t), ?_, ?_⟩
  · apply continuous_clm_apply.mpr
    intro v
    change Continuous (fun t => v • F.tangentMap t)
    exact (continuous_const (y := v)).smul F.tangentMap_continuous
  · intro t
    exact (F.hasDerivAt t).hasFDerivAt

end DominatedL2Curve

/-- Finite-dimensional parameter families with locally dominated pointwise derivatives. -/
structure DominatedL2Family {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℕ) where
  value : E p → X → ℝ
  tangent : E p → X → E p →L[ℝ] ℝ
  value_memLp : ∀ t, MemLp (value t) 2 μ
  tangent_memLp : ∀ t h, MemLp (fun x => tangent t x h) 2 μ
  hasFDeriv : ∀ᵐ x ∂μ, ∀ t, HasFDerivAt (fun u => value u x) (tangent t x) t
  tangent_continuous : ∀ᵐ x ∂μ, Continuous (fun t => tangent t x)
  local_bound : ∀ t, ∃ r : ℝ, 0 < r ∧ ∃ B : X → ℝ, MemLp B 2 μ ∧
    ∀ᵐ x ∂μ, ∀ u, ‖u-t‖ ≤ r → ‖tangent u x‖ ≤ B x

namespace DominatedL2Family
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} (F : DominatedL2Family μ p)
def toLp (t : E p) : Lp ℝ 2 μ := (F.value_memLp t).toLp _
def derivative (t : E p) : E p →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.toContinuousLinearMap {
    toFun h := (F.tangent_memLp t h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(F.tangent_memLp t (h+k)).coeFn_toLp,
        (F.tangent_memLp t h).coeFn_toLp, (F.tangent_memLp t k).coeFn_toLp,
        Lp.coeFn_add ((F.tangent_memLp t h).toLp _) ((F.tangent_memLp t k).toLp _)]
        with x hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk, map_add]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(F.tangent_memLp t (c • h)).coeFn_toLp,
        (F.tangent_memLp t h).coeFn_toLp, Lp.coeFn_smul c ((F.tangent_memLp t h).toLp _)]
        with x hch hh hc
      simp only [Pi.smul_apply, RingHom.id_apply] at hc ⊢
      rw [hc, hch, hh, map_smul] }
theorem toLp_coe (t : E p) : F.toLp t =ᵐ[μ] F.value t := (F.value_memLp t).coeFn_toLp
theorem derivative_coe (t h : E p) : F.derivative t h =ᵐ[μ] fun x => F.tangent t x h :=
  (F.tangent_memLp t h).coeFn_toLp

theorem hasFDerivAt (t : E p) : HasFDerivAt F.toLp (F.derivative t) t := by
  obtain ⟨r, hr, B, hB, hb⟩ := F.local_bound t
  let err := fun h x => (F.value (t+h) x-F.value t x-F.tangent t x h)/‖h‖
  have hm (h : E p) : AEStronglyMeasurable (fun x => (err h x)^2) μ :=
    ((((F.value_memLp (t+h)).aestronglyMeasurable.sub (F.value_memLp t).aestronglyMeasurable).sub
      (F.tangent_memLp t h).aestronglyMeasurable).mul_const ‖h‖⁻¹).pow 2
  have hsmall : ∀ᶠ h : E p in 𝓝 0, ‖h‖ ≤ r := by
    filter_upwards [Metric.ball_mem_nhds (0 : E p) hr] with h hh
    exact (by simpa using hh : ‖h‖ < r).le
  have hbound : ∀ᶠ h : E p in 𝓝 0, ∀ᵐ x ∂μ, ‖(err h x)^2‖ ≤ 4*(B x)^2 := by
    filter_upwards [hsmall] with h hh
    filter_upwards [F.hasFDeriv, hb] with x hx hbx
    have hB0 : 0 ≤ B x := (norm_nonneg _).trans (hbx t (by simpa using hr.le))
    by_cases hn : h = 0
    · simp [err, hn]; positivity
    have hs := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun u => F.value u x) (f' := fun u => F.tangent u x) (C := B x)
      (fun u (_ : u ∈ Metric.closedBall t r) => (hx u).hasFDerivWithinAt)
      (fun u (hu : u ∈ Metric.closedBall t r) => hbx u (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu))
      (convex_closedBall t r) (Metric.mem_closedBall_self hr.le)
      (show t+h ∈ Metric.closedBall t r by simpa [Metric.mem_closedBall, dist_eq_norm] using hh)
    simp only [add_sub_cancel_left, Real.norm_eq_abs] at hs
    have hd := ((F.tangent t x).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (hbx t (by simpa using hr.le)) (norm_nonneg h))
    have he : |err h x| ≤ 2*B x := by
      dsimp [err]
      rw [abs_div, abs_norm]
      apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (F.value (t+h) x-F.value t x) (F.tangent t x h)).trans
          ((add_le_add hs hd).trans_eq (by ring))
    have he2 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*B x)).mpr he
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (err h x))]
    simpa only [sq_abs, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using he2
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun h : E p => (err h x)^2) (𝓝 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [F.hasFDeriv] with x hx
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hx t)).norm_right.tendsto_div_nhds_zero.pow 2
  have hi := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
    hbound (hB.integrable_sq.const_mul 4) hlim
  simp only [integral_zero] at hi
  have he (h : E p) : (‖F.toLp (t+h)-F.toLp t-F.derivative t h‖/‖h‖)^2 =
      ∫ x, (err h x)^2 ∂μ := by
    rw [div_pow, real_l2_norm_sq, ← integral_div]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F.toLp (t+h)-F.toLp t) (F.derivative t h),
      Lp.coeFn_sub (F.toLp (t+h)) (F.toLp t), F.toLp_coe (t+h), F.toLp_coe t,
      F.derivative_coe t h] with x h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, h3, h4, h5]
    exact (div_pow _ _ _).symm
  simp_rw [← he] at hi
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← Asymptotics.isLittleO_norm_norm]
  apply Asymptotics.isLittleO_of_tendsto
  · intro h hh
    have hz : h = 0 := norm_eq_zero.mp hh
    simp [hz]
  · simpa only [Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _)), Real.sqrt_zero] using hi.sqrt

theorem derivative_apply_continuous (h : E p) : Continuous (fun t => F.derivative t h) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨r, hr, B, hB, hb⟩ := F.local_bound t
  have hm (u : E p) : AEStronglyMeasurable (fun x => (F.tangent u x h-F.tangent t x h)^2) μ :=
    ((F.tangent_memLp u h).aestronglyMeasurable.sub (F.tangent_memLp t h).aestronglyMeasurable).pow 2
  have hnear : ∀ᶠ u : E p in 𝓝 t, ‖u-t‖ ≤ r := by
    filter_upwards [Metric.ball_mem_nhds t hr] with u hu
    exact (by simpa [Metric.mem_ball, dist_eq_norm] using hu : ‖u-t‖ < r).le
  have hbnd : ∀ᶠ u in 𝓝 t, ∀ᵐ x ∂μ,
      ‖(F.tangent u x h-F.tangent t x h)^2‖ ≤ 4*‖h‖^2*(B x)^2 := by
    filter_upwards [hnear] with u hu
    filter_upwards [hb] with x hx
    have hB0 : 0 ≤ B x := (norm_nonneg _).trans (hx t (by simpa using hr.le))
    have hu' := ((F.tangent u x).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (hx u hu) (norm_nonneg h))
    have ht' := ((F.tangent t x).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (hx t (by simpa using hr.le)) (norm_nonneg h))
    have he := (norm_sub_le (F.tangent u x h) (F.tangent t x h)).trans (add_le_add hu' ht')
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ B x*‖h‖+B x*‖h‖)).mpr he
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs, sq_abs] using hsq.trans_eq (by ring)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun u => (F.tangent u x h-F.tangent t x h)^2)
      (𝓝 t) (𝓝 (0 : ℝ)) := by
    filter_upwards [F.tangent_continuous] with x hx
    simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (((hx.clm_apply (continuous_const (y := h))).tendsto t).sub_const (F.tangent t x h)).pow 2
  have hi := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
    hbnd (hB.integrable_sq.const_mul (4*‖h‖^2)) hlim
  simp only [integral_zero] at hi
  have he (u : E p) : ‖F.derivative u h-F.derivative t h‖^2 =
      ∫ x, (F.tangent u x h-F.tangent t x h)^2 ∂μ := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F.derivative u h) (F.derivative t h),
      F.derivative_coe u h, F.derivative_coe t h] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, h3]
  simp_rw [← he] at hi
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hi.sqrt

theorem contDiff : ContDiff ℝ 1 F.toLp := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨F.derivative, continuous_clm_apply.mpr F.derivative_apply_continuous, F.hasFDerivAt⟩
end DominatedL2Family

end FormalDP
