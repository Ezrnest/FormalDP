import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.CompactSelection
import FormalDP.Statistics.DensityModels.CentralL1
import FormalDP.Statistics.Decision.OnePointRisk

/-!
# Actual finite regular paths and their limit profile

DP Supplement S2: `lem:regular-path-profile` and
`lem:regular-path-limit-transfer`. The only risk bound is on the scalar path.
Central L¹ differentiability determines its pairwise input distance; actual
iid output laws select a common compactified kernel on all real inputs.
Moving-target lower semicontinuity and measurable restoration retain the
risk bound, including κ=0 and κ=1. No moment or UI certificate is supplied.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP

/-- The manuscript normalization q₀(h)=1 turns path TV into real distance. -/
theorem CentralL1DensityModel.regularPath_scaledTV_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U) (h : E p) (hh : ‖M₀.derivative h‖ / 2 = 1)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) (t s : ℝ) :
    Tendsto (fun n => τ n * (probabilityTV
      (M₀.localLineLaw (t • h) (τ n)⁻¹) (M₀.localLineLaw (s • h) (τ n)⁻¹)).toReal)
      atTop (𝓝 (dist t s)) := by
  have hlim := M₀.localLineLaw_pair_scaledTV_tendsto (t • h) (s • h) τ hτ
  have heq : ‖M₀.derivative (t • h - s • h)‖ / 2 = dist t s := by
    rw [← sub_smul, map_smul, norm_smul, Real.norm_eq_abs, mul_div_assoc, hh, mul_one]
    exact (Real.dist_eq t s).symm
  rwa [heq] at hlim

/-- Both coefficients of the finite regular-path profile converge, including
arbitrary zero/positive interleaving at the endpoint κ=0. -/
theorem CentralL1DensityModel.regularPath_profile_coefficients_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U) (h : E p) (hh : ‖M₀.derivative h‖ / 2 = 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (t s : ℝ) :
    let τ := fun n => dpTau n (ε n) (δ n)
    let d := fun n => τ n * (probabilityTV
      (M₀.localLineLaw (t • h) (τ n)⁻¹) (M₀.localLineLaw (s • h) (τ n)⁻¹)).toReal
    Tendsto (fun n => finiteProfileAlpha n (dpKappa (ε n) (δ n)) (d n))
      atTop (𝓝 (κ * dist t s)) ∧
    Tendsto (fun n => dpFiniteProfileDefect n (ε n) (δ n) (d n))
      atTop (𝓝 (dpProfileDelta κ (dist t s))) := by
  dsimp only
  have hd := M₀.regularPath_scaledTV_tendsto h hh _ hτ t s
  refine ⟨finiteProfileAlpha_tendsto hκ hd, ?_⟩
  apply finiteProfileDefect_tendsto hκ hd
  · filter_upwards [dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn
    exact ⟨dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn,
      dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn⟩
  · exact Eventually.of_forall (fun n =>
      mul_nonneg (dpTau_nonneg n (hε n) (hδ n)) ENNReal.toReal_nonneg)

/-- A path-only risk bound yields a full real-input profile kernel. No risk
control in directions outside the path is assumed. -/
theorem CentralL1DensityModel.exists_regularPath_profile_of_risk_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U) (h : E p) (hh : ‖M₀.derivative h‖ / 2 = 1)
    (M : ∀ n, Mechanism X ℝ n) (w : ℝ → ℕ → ℝ)
    (hw : ∀ t, Tendsto (w t) atTop (𝓝 t))
    (ε δ : ℕ → ℝ) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (C : ℝ)
    (hrisk : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ R n →
      (∫⁻ z, ENNReal.ofReal ((z - w t n)^2) ∂iidOutputLaw (M n)
        (M₀.localLineLaw (t • h) (dpTau n (ε n) (δ n))⁻¹)) ≤ ENNReal.ofReal C) :
    ∃ K : ProfileKernel κ ℝ ℝ,
      (⨆ t : ℝ, ∫⁻ z, ENNReal.ofReal ((z-t)^2) ∂K.kernel t) ≤ ENNReal.ofReal C := by
  let τ := fun n => dpTau n (ε n) (δ n)
  let P : ℝ → ℕ → ProbabilityMeasure X := fun t n =>
    ⟨M₀.localLineLaw (t • h) (τ n)⁻¹, inferInstance⟩
  let Mc : ∀ n, Mechanism X (OnePoint ℝ) n := fun n =>
    (M n).postprocess (fun z : ℝ => (z : OnePoint ℝ)) OnePoint.continuous_coe.measurable
  let m : MetricSpace (OnePoint ℝ) := TopologicalSpace.metrizableSpaceMetric (OnePoint ℝ)
  let htop : (inferInstance : TopologicalSpace (OnePoint ℝ)) =
      @UniformSpace.toTopologicalSpace (OnePoint ℝ)
        (@PseudoMetricSpace.toUniformSpace (OnePoint ℝ) m.toPseudoMetricSpace) := by rfl
  letI : MetricSpace (OnePoint ℝ) := m.replaceTopology htop
  have hMc : ∀ n, IsApproxDP (Mc n) (ε n) (δ n) := fun n =>
    (hM n).postprocess (M n) _ OnePoint.continuous_coe.measurable
  obtain ⟨u, hu, Kc, hweak⟩ := exists_actual_iid_profile_kernel_limit
    κ hκ0 hκ1 P Mc ε δ hMc hε hδ hτ hκ
    (fun t s => M₀.regularPath_scaledTV_tendsto h hh τ hτ t s)
  let K : ProfileKernel κ ℝ ℝ := Kc.postprocess (onePointRestore 0)
    (measurable_onePointRestore 0)
  refine ⟨K, iSup_le fun t => ?_⟩
  let L : ℕ → ProbabilityMeasure ℝ := fun n => actualIidOutputLaw P M t (u n)
  have hweak' : Tendsto (fun n => onePointMap (L n)) atTop
      (𝓝 (⟨Kc.kernel t, inferInstance⟩ : ProbabilityMeasure (OnePoint ℝ))) := by
    apply (hweak t).congr'
    filter_upwards [] with n
    apply Subtype.ext
    change iidOutputLaw ((M (u n)).postprocess _ _) (P t (u n) : Measure X) =
      (iidOutputLaw (M (u n)) (P t (u n) : Measure X)).map _
    unfold iidOutputLaw Mechanism.postprocess
    rw [← Measure.map_comp _ _ OnePoint.continuous_coe.measurable]
  have hbound := onePointRestore_squaredRisk_le_liminf_moving_target
    L (⟨Kc.kernel t, inferInstance⟩ : ProbabilityMeasure (OnePoint ℝ)) hweak'
    (fun n => w t (u n)) t 0 ((hw t).comp hu.tendsto_atTop)
  have hr : ∀ᶠ n in atTop, movingSquaredRisk (L n) (w t (u n)) ≤ ENNReal.ofReal C := by
    filter_upwards [hu.tendsto_atTop.eventually hrisk,
      (hR.comp hu.tendsto_atTop).eventually (eventually_ge_atTop |t|)] with n hn hRn
    simpa [movingSquaredRisk, L, actualIidOutputLaw, P, τ, iidOutputLaw,
      Real.norm_eq_abs, sq_abs] using hn t hRn
  have hle : liminf (fun n => movingSquaredRisk (L n) (w t (u n))) atTop ≤
      ENNReal.ofReal C := (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        (limsup_le_of_le (by isBoundedDefault) hr)
  simpa [K, ProfileKernel.postprocess_kernel, Real.norm_eq_abs, sq_abs] using hbound.trans hle

/-- The original nonlinear scalar target has the manuscript path normalization. -/
theorem CentralL1DensityModel.regularPath_target_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U) (ψ : E p → ℝ) (J : E p →L[ℝ] ℝ)
    (hψ : HasFDerivAt ψ J M₀.center) (h : E p) (d : ℝ)
    (hd : d ≠ 0) (hJh : J h = d) (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (t : ℝ) :
    Tendsto (fun n => τ n / d *
      (ψ (M₀.localLinePoint (t • h) (τ n)⁻¹) - ψ M₀.center)) atTop (𝓝 t) := by
  have hp : HasDerivAt (fun r : ℝ => M₀.center + r • (t • h)) (t • h) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) M₀.center).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (t • h)) using 1
    simp
  have hg : HasDerivAt (fun r : ℝ => ψ (M₀.center + r • (t • h))) (J (t • h)) 0 := by
    exact (by simpa using hψ : HasFDerivAt ψ J
      (M₀.center + (0 : ℝ) • (t • h))).comp_hasDerivAt 0 hp
  have hpos : ∀ᶠ n in atTop, 0 < τ n := hτ.eventually (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp hτ, ?_⟩
    filter_upwards [hpos] with n hn
    exact inv_ne_zero hn.ne'
  have hh := (hg.tendsto_slope_zero.comp hinv).div_const d
  have heq : J (t • h) / d = t := by simp [hJh, hd]
  rw [heq] at hh
  apply hh.congr'
  filter_upwards [(tendsto_inv_atTop_zero.comp hτ).eventually
    (M₀.parameterLine_eventually_eq (t • h))] with n hn
  simp only [Function.comp_def, zero_smul, add_zero, inv_inv, smul_eq_mul]
  simp only [Function.comp_def] at hn
  rw [CentralL1DensityModel.localLinePoint, hn, zero_add]
  ring

/-- Manuscript `lem:regular-path-limit-transfer`, for the actual estimator
and the original nonlinear target. The given risk bound is only on the
one-dimensional expanding path window. -/
theorem CentralL1DensityModel.regularPath_limit_transfer
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    (ψ : E p → ℝ) (J : E p →L[ℝ] ℝ) (hψ : HasFDerivAt ψ J M₀.center)
    (h : E p) (hh : ‖M₀.derivative h‖ / 2 = 1)
    (d : ℝ) (hd : d ≠ 0) (hJh : J h = d)
    (M : ∀ n, Mechanism X ℝ n)
    (ε δ : ℕ → ℝ) (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (C : ℝ)
    (hrisk : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ R n →
      ENNReal.ofReal ((dpTau n (ε n) (δ n) / d)^2) *
        (∫⁻ z, ENNReal.ofReal ((z - ψ (M₀.localLinePoint (t • h)
          (dpTau n (ε n) (δ n))⁻¹))^2) ∂iidOutputLaw (M n)
            (M₀.localLineLaw (t • h) (dpTau n (ε n) (δ n))⁻¹)) ≤ ENNReal.ofReal C) :
    ∃ K : ProfileKernel κ ℝ ℝ,
      (⨆ t : ℝ, ∫⁻ z, ENNReal.ofReal ((z-t)^2) ∂K.kernel t) ≤ ENNReal.ofReal C := by
  let τ := fun n => dpTau n (ε n) (δ n)
  let r : ℕ → ℝ → ℝ := fun n z => τ n / d * (z - ψ M₀.center)
  have hr : ∀ n, Measurable (r n) := by intro n; fun_prop
  let Mn : ∀ n, Mechanism X ℝ n := fun n => (M n).postprocess (r n) (hr n)
  let w : ℝ → ℕ → ℝ := fun t n => r n (ψ (M₀.localLinePoint (t • h) (τ n)⁻¹))
  have hw : ∀ t, Tendsto (w t) atTop (𝓝 t) := fun t =>
    M₀.regularPath_target_tendsto ψ J hψ h d hd hJh τ hτ t
  apply M₀.exists_regularPath_profile_of_risk_bound h hh Mn w hw ε δ
    (fun n => (hM n).postprocess (M n) (r n) (hr n)) hε hδ hτ hκ hκ0 hκ1 R hR C
  filter_upwards [hrisk] with n hn
  intro t ht
  change (∫⁻ z, ENNReal.ofReal ((z - w t n)^2) ∂iidOutputLaw
    ((M n).postprocess (r n) (hr n)) (M₀.localLineLaw (t • h) (τ n)⁻¹)) ≤ _
  rw [iidOutputLaw_postprocess_lintegral _ _ _ (hr n) _ (by fun_prop)]
  have heq (z : ℝ) : (r n z - w t n)^2 = (τ n / d)^2 *
      (z - ψ (M₀.localLinePoint (t • h) (τ n)⁻¹))^2 := by dsimp [r, w]; ring
  simp_rw [heq, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop)]
  exact hn t ht

end FormalDP
