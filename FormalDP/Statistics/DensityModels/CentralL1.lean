import FormalDP.Analysis.Asymptotics
import Mathlib.MeasureTheory.Function.Holder
import FormalDP.Statistics.DensityModels.TangentPerturbation
import FormalDP.Statistics.DensityModels.TotalVariation
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Statistics / DensityModels / CentralL1

The privacy-dominated part of the differential-privacy manuscript needs only
an (L^1) expansion at one parameter value.  This interface deliberately
does not require a square-root-density map or DQM on a neighbourhood.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/--
Central (L^1) regularity for a dominated probability model.

The density map is an (L^1(\mu))-valued extension, while `densityMap_eq`
identifies it with the actual density on the parameter domain.  The only
differentiability requirement is the displayed Frechet remainder at `center`;
in particular no DQM or score field away from the center is stored here.
-/
structure CentralL1DensityModel (μ : Measure X) (U : Set (E p)) where
  center : E p
  center_mem : center ∈ U
  open_domain : IsOpen U
  density : E p → X → ℝ≥0
  measurable_density : ∀ θ : U, AEMeasurable (density θ.val) μ
  probability : ∀ θ : U,
    IsProbabilityMeasure (μ.withDensity fun x => density θ.val x)
  densityMap : E p → Lp ℝ 1 μ
  densityMap_eq : ∀ θ : U,
    densityMap θ.val =ᵐ[μ] fun x => (density θ.val x : ℝ)
  score : X → E p
  derivative : E p →L[ℝ] Lp ℝ 1 μ
  derivative_eq : ∀ h : E p, derivative h =ᵐ[μ]
    fun x => (density center x : ℝ) * ⟪score x, h⟫
  score_integrable : MemLp score 1 (μ.withDensity fun x => density center x)
  score_centered : (∫ x, score x ∂(μ.withDensity fun x => density center x)) = 0
  frechet_remainder :
    (fun h => densityMap (center + h) - densityMap center - derivative h) =o[𝓝 0]
      (fun h : E p => h)

namespace CentralL1DensityModel

variable {U : Set (E p)} (M : CentralL1DensityModel μ U)

instance probabilityAt (θ : U) :
    IsProbabilityMeasure (μ.withDensity fun x => M.density θ.val x) :=
  M.probability θ

instance centerProbability :
    IsProbabilityMeasure (μ.withDensity fun x => M.density M.center x) :=
  M.probability ⟨M.center, M.center_mem⟩

/-! The observation laws are shared by finite-observation upper bounds and
local-line lower bounds. The full parameter-domain law stays distinct from
the local line and from its total extension outside the parameter domain. -/

/- The dominated observation law of a parameter in the central model. -/
def modelLaw {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U) (θ : U) : Measure X :=
  μ.withDensity fun x => M.density θ.val x

theorem modelLaw_isProbability {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U) (θ : U) :
    IsProbabilityMeasure (M.modelLaw θ) := by
  exact M.probability θ

instance modelLawProbability {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U) (θ : U) :
    IsProbabilityMeasure (M.modelLaw θ) :=
  M.modelLaw_isProbability θ

/-- The parameter value selected by the central local line.  Outside the
domain the existing `localParameterLine` convention returns the center. -/
def localLinePoint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (h : E p) (t : ℝ) : E p :=
  (localParameterLine ⟨M.center, M.center_mem⟩ h t).val

/-- The one-record law at a point of the central local line. -/
def localLineLaw {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (h : E p) (t : ℝ) : Measure X :=
  μ.withDensity fun x => M.density (localParameterLine
    ⟨M.center, M.center_mem⟩ h t).val x

theorem localLineLaw_eq_modelLaw {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (h : E p) (t : ℝ) :
    M.localLineLaw h t = M.modelLaw (localParameterLine
      ⟨M.center, M.center_mem⟩ h t) := by
  rfl

/-- The center law used as the reference member of a local pair. -/
def centerLaw {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U) : Measure X :=
  μ.withDensity fun x => M.density M.center x

theorem localLineLaw_isProbability {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (h : E p) (t : ℝ) : IsProbabilityMeasure (M.localLineLaw h t) := by
  exact M.probability _

instance localLineLawProbability {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (h : E p) (t : ℝ) : IsProbabilityMeasure (M.localLineLaw h t) :=
  M.localLineLaw_isProbability h t

theorem centerLaw_isProbability {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U) :
    IsProbabilityMeasure M.centerLaw := by
  exact M.probability ⟨M.center, M.center_mem⟩

instance centerLawProbability {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U) :
    IsProbabilityMeasure M.centerLaw :=
  M.centerLaw_isProbability


/-- The actual probability model, extended by its center outside the open
parameter domain. This totalization does not change any valid experiment. -/
def modelProbability (θ : E p) : ProbabilityMeasure X := by
  classical
  exact if hθ : θ ∈ U then ⟨M.modelLaw ⟨θ, hθ⟩, inferInstance⟩
    else ⟨M.centerLaw, inferInstance⟩

theorem modelProbability_coe_of_mem {θ : E p} (hθ : θ ∈ U) :
    (M.modelProbability θ : Measure X) = M.modelLaw ⟨θ, hθ⟩ := by
  simp only [modelProbability, dif_pos hθ]
  rfl

theorem modelProbability_coe_center :
    (M.modelProbability M.center : Measure X) = M.centerLaw :=
  M.modelProbability_coe_of_mem M.center_mem

theorem center_density_aemeasurable :
    AEMeasurable (M.density M.center) μ :=
  M.measurable_density ⟨M.center, M.center_mem⟩

theorem weightedScore_integrable (h : E p) :
    Integrable (fun x => (M.density M.center x : ℝ) * ⟪M.score x, h⟫) μ := by
  have hd : Integrable (fun x => M.derivative h x) μ :=
    memLp_one_iff_integrable.mp (Lp.memLp (M.derivative h))
  exact hd.congr (M.derivative_eq h)

theorem derivative_eq_toL1 (h : E p) :
    M.derivative h =
      (M.weightedScore_integrable h).toL1
        (fun x => (M.density M.center x : ℝ) * ⟪M.score x, h⟫) := by
  apply Lp.ext
  exact (M.derivative_eq h).trans
    (M.weightedScore_integrable h).coeFn_toL1.symm

/- The Frechet derivative is a centered L¹ tangent, as required by the
privacy profile's zero-mass perturbation space. -/
theorem derivative_centered (h : E p) :
    ((L1.integralCLM (α := X) (E := ℝ) (μ := μ)) (M.derivative h)) = (0 : ℝ) := by
  rw [M.derivative_eq_toL1 h]
  rw [← L1.integral_eq]
  rw [← MeasureTheory.integral_eq _ (M.weightedScore_integrable h)]
  change (∫ x, M.density M.center x • ⟪M.score x, h⟫ ∂μ) = 0
  rw [← integral_withDensity_eq_integral_smul₀ M.center_density_aemeasurable]
  have hscore : Integrable M.score (μ.withDensity fun x => M.density M.center x) :=
    M.score_integrable.integrable (by norm_num)
  have hinner :
      (∫ x, ⟪M.score x, h⟫ ∂(μ.withDensity fun x => M.density M.center x)) = 0 := by
    rw [show (∫ x, ⟪M.score x, h⟫ ∂(μ.withDensity fun x => M.density M.center x)) =
      ∫ x, ⟪h, M.score x⟫ ∂(μ.withDensity fun x => M.density M.center x) by
        apply integral_congr_ae
        filter_upwards [] with x
        exact real_inner_comm _ _]
    rw [integral_inner hscore h, M.score_centered]
    simp
  rw [hinner]

theorem densityMap_eq_toL1 (θ : U) :
    M.densityMap θ.val =
      (probabilityDensity_integrable (M.density θ.val) (M.measurable_density θ)).toL1
        (fun x => (M.density θ.val x : ℝ)) := by
  apply Lp.ext
  exact (M.densityMap_eq θ).trans
    (probabilityDensity_integrable _ (M.measurable_density θ)).coeFn_toL1.symm

theorem norm_derivative (h : E p) :
    ‖M.derivative h‖ =
      ∫ x, ‖⟪M.score x, h⟫‖ ∂(μ.withDensity fun x => M.density M.center x) := by
  rw [M.derivative_eq_toL1 h, ← integral_norm_eq_toL1_norm]
  rw [integral_withDensity_eq_integral_smul₀ M.center_density_aemeasurable]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [Real.norm_eq_abs, NNReal.smul_def, smul_eq_mul, norm_mul,
    abs_of_nonneg (M.density M.center x).coe_nonneg]

theorem densityMap_hasFDerivAt :
    HasFDerivAt M.densityMap M.derivative M.center :=
  hasFDerivAt_iff_isLittleO_nhds_zero.mpr M.frechet_remainder

/-- A globally bounded scalar query inherits the model's central L¹
Fréchet derivative. The derivative is its full score pairing. -/
theorem hasFDerivAt_integral_of_bounded
    (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (a : E p →L[ℝ] ℝ)
    (hcal : ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) = a h) :
    HasFDerivAt (fun θ => ∫ x, f x ∂(μ.withDensity fun x => M.density θ x))
      a M.center := by
  have hfLp : MemLp f ∞ μ := memLp_top_of_bound hf.aestronglyMeasurable B
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hB x))
  let Q : Lp ℝ 1 μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (hfLp.toLp f)
  have hQ (g : Lp ℝ 1 μ) : Q g = ∫ x, f x * g x ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hfLp.coeFn_toLp] with x hx
    simp only [ContinuousLinearMap.mul_apply', hx]
  have hactual (θ : U) : Q (M.densityMap θ.val) =
      ∫ x, f x ∂(μ.withDensity fun x => M.density θ.val x) := by
    rw [hQ, integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)]
    apply integral_congr_ae
    filter_upwards [M.densityMap_eq θ] with x hx
    simp [hx, mul_comm, NNReal.smul_def]
  have hderiv : Q.comp M.derivative = a := by
    ext h
    change Q (M.derivative h) = a h
    rw [hQ, ← hcal h]
    change (∫ x, f x * M.derivative h x ∂μ) =
      ∫ x, ⟪M.score x, h⟫ * f x ∂(μ.withDensity fun x => M.density M.center x)
    rw [integral_withDensity_eq_integral_smul₀ M.center_density_aemeasurable]
    apply integral_congr_ae
    filter_upwards [M.derivative_eq h] with x hx
    simp [hx, NNReal.smul_def, mul_comm, mul_left_comm]
  have hd := Q.hasFDerivAt.comp M.center M.densityMap_hasFDerivAt
  rw [hderiv] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [M.open_domain.mem_nhds M.center_mem] with θ hθ
  exact (hactual ⟨θ, hθ⟩).symm

/-- The exact TV/L¹ identity for any two parameters in the domain. -/
theorem probabilityTV_pair_eq_densityMap_norm (θ η : U) :
    (probabilityTV (μ.withDensity fun x => M.density θ.val x)
      (μ.withDensity fun x => M.density η.val x)).toReal =
        ‖M.densityMap θ.val - M.densityMap η.val‖ / 2 := by
  rw [probabilityTV_withDensity_toReal _ _ (M.measurable_density θ)
      (M.measurable_density η),
    densityHalfL1_eq_norm _ _
      (probabilityDensity_integrable _ (M.measurable_density θ))
      (probabilityDensity_integrable _ (M.measurable_density η)),
    ← M.densityMap_eq_toL1 θ, ← M.densityMap_eq_toL1 η]

/-- The exact TV/L1 identity at the center, for every valid parameter. -/
theorem probabilityTV_eq_densityMap_norm (θ : U) :
    (probabilityTV (μ.withDensity fun x => M.density θ.val x)
      (μ.withDensity fun x => M.density M.center x)).toReal =
        ‖M.densityMap θ.val - M.densityMap M.center‖ / 2 := by
  rw [probabilityTV_withDensity_toReal _ _ (M.measurable_density θ)
      M.center_density_aemeasurable,
    densityHalfL1_eq_norm _ _
      (probabilityDensity_integrable _ (M.measurable_density θ))
      (probabilityDensity_integrable _ M.center_density_aemeasurable),
    ← M.densityMap_eq_toL1 θ,
    ← M.densityMap_eq_toL1 ⟨M.center, M.center_mem⟩]

/-! The central `L¹` model also gives TV continuity for arbitrary parameter
sequences (or filters) converging to the center.  This is the ambient
parameter-space form of the local-line convergence used by the DP lower-bound
interfaces below. -/

theorem probabilityTV_tendsto_zero_of_tendsto_center
    {α : Type*} {l : Filter α} (θ : α → U)
    (hθ : Tendsto θ l (𝓝 (⟨M.center, M.center_mem⟩ : U))) :
    Tendsto (fun i => probabilityTV
      (μ.withDensity fun x => M.density (θ i).val x)
      (μ.withDensity fun x => M.density M.center x)) l (𝓝 0) := by
  have hθval : Tendsto (fun i => (θ i).val) l (𝓝 M.center) := by
    change Tendsto (Subtype.val ∘ θ) l (𝓝 M.center)
    exact (continuous_subtype_val.tendsto
      (⟨M.center, M.center_mem⟩ : U)).comp hθ
  have hmap : Tendsto (fun i => M.densityMap (θ i).val)
      l (𝓝 (M.densityMap M.center)) :=
    M.densityMap_hasFDerivAt.continuousAt.tendsto.comp hθval
  have hnorm : Tendsto (fun i =>
      ‖M.densityMap (θ i).val - M.densityMap M.center‖ / 2) l (𝓝 0) := by
    have hsub : Tendsto (fun i =>
        M.densityMap (θ i).val - M.densityMap M.center) l (𝓝 0) := by
      simpa only [sub_self] using
        hmap.sub (tendsto_const_nhds : Tendsto (fun _ : α => M.densityMap M.center)
          l (𝓝 (M.densityMap M.center)))
    have hnorm' : Tendsto (fun i =>
        ‖M.densityMap (θ i).val - M.densityMap M.center‖) l (𝓝 0) := by
      simpa only [norm_zero] using hsub.norm
    simpa only [zero_div] using hnorm'.div_const (2 : ℝ)
  have hreal : Tendsto (fun i =>
      (probabilityTV
        (μ.withDensity fun x => M.density (θ i).val x)
        (μ.withDensity fun x => M.density M.center x)).toReal) l (𝓝 0) := by
    apply hnorm.congr'
    filter_upwards [] with i
    exact (M.probabilityTV_eq_densityMap_norm (θ i)).symm
  rw [← ENNReal.tendsto_toReal_iff
    (fun i => ne_top_of_le_ne_top ENNReal.one_ne_top
      (probabilityTV_le_one _ _)) (by simp)]
  simpa using hreal

theorem parameterLine_eventually_eq (h : E p) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (localParameterLine ⟨M.center, M.center_mem⟩ h t).val = M.center + t • h := by
  have hp : Continuous (fun t : ℝ => M.center + t • h) := by fun_prop
  have ht : Tendsto (fun t : ℝ => M.center + t • h) (𝓝 0) (𝓝 M.center) := by
    simpa using hp.tendsto 0
  filter_upwards [ht.eventually (M.open_domain.mem_nhds M.center_mem)] with t ht
  unfold localParameterLine
  split_ifs with hmem
  · rfl
  · exact (hmem ht).elim

/--
The two-sided first-order expansion of event-based probability TV along every
central direction.  The actual density is used through `localParameterLine`,
so the statement remains meaningful for a density map extended outside `U`.
-/
theorem probabilityTV_directional_ratio (h : E p) :
    Tendsto (fun t : ℝ =>
      (probabilityTV
        (μ.withDensity fun x => M.density (localParameterLine
          ⟨M.center, M.center_mem⟩ h t).val x)
        (μ.withDensity fun x => M.density M.center x)).toReal / |t|)
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((∫ x, ‖⟪M.score x, h⟫‖
        ∂(μ.withDensity fun x => M.density M.center x)) / 2)) := by
  have hr := (norm_directional_increment_ratio_tendsto
    M.densityMap M.derivative M.center h M.densityMap_hasFDerivAt).div_const 2
  rw [M.norm_derivative h] at hr
  apply hr.congr'
  filter_upwards [
    (M.parameterLine_eventually_eq h).filter_mono nhdsWithin_le_nhds] with t ht
  rw [M.probabilityTV_eq_densityMap_norm, ht]
  ring

/-- Two local alternatives approaching the same center have first-order TV
separation given by the difference of their central score directions.  Only
central Fréchet differentiability is needed, including when the two directions
coincide or the derivative of their difference vanishes. -/
theorem probabilityTV_pair_directional_ratio (h k : E p) :
    Tendsto (fun t : ℝ =>
      (probabilityTV
        (μ.withDensity fun x => M.density (localParameterLine
          ⟨M.center, M.center_mem⟩ h t).val x)
        (μ.withDensity fun x => M.density (localParameterLine
          ⟨M.center, M.center_mem⟩ k t).val x)).toReal / |t|)
      (𝓝[≠] (0 : ℝ)) (𝓝 (‖M.derivative (h - k)‖ / 2)) := by
  have hd (v : E p) : HasDerivAt
      (fun t : ℝ => M.densityMap (M.center + t • v)) (M.derivative v) 0 := by
    have hp : HasDerivAt (fun t : ℝ => M.center + t • v) v 0 := by
      convert! (hasDerivAt_const (0 : ℝ) M.center).add
        ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
      simp
    exact (by simpa using M.densityMap_hasFDerivAt :
      HasFDerivAt M.densityMap M.derivative (M.center + (0 : ℝ) • v)).comp_hasDerivAt 0 hp
  have hr := (norm_increment_ratio_tendsto _ _ ((hd h).sub (hd k))).div_const 2
  simp only [Pi.sub_apply, zero_smul, add_zero, sub_self, sub_zero,
    ← M.derivative.map_sub] at hr
  apply hr.congr'
  filter_upwards [
    (M.parameterLine_eventually_eq h).filter_mono nhdsWithin_le_nhds,
    (M.parameterLine_eventually_eq k).filter_mono nhdsWithin_le_nhds] with t ht kt
  rw [M.probabilityTV_pair_eq_densityMap_norm, ht, kt]
  ring

/-- The actual local density map may be compared with any fixed L¹ affine
direction. Domain totalization is inactive near the center. -/
theorem densityMap_affine_comparison_ratio (h : E p) (g : Lp ℝ 1 μ) :
    Tendsto (fun t : ℝ =>
      ‖M.densityMap (localParameterLine ⟨M.center, M.center_mem⟩ h t).val -
        (M.densityMap M.center + t • g)‖ / |t|)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖M.derivative h - g‖) := by
  apply (norm_directional_affine_comparison_ratio_tendsto
    M.densityMap M.derivative M.center h g M.densityMap_hasFDerivAt).congr'
  filter_upwards [(M.parameterLine_eventually_eq h).filter_mono nhdsWithin_le_nhds]
    with t ht
  rw [ht]

/-- Privacy-scale form of the affine comparison, with the manuscript half-L¹
normalization and no pointwise positivity requirement on the initial scales. -/
theorem densityMap_affine_comparison_scaled (h : E p) (g : Lp ℝ 1 μ)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun n => τ n *
      (‖M.densityMap (localParameterLine ⟨M.center, M.center_mem⟩ h (τ n)⁻¹).val -
        (M.densityMap M.center + (τ n)⁻¹ • g)‖ / 2))
      atTop (𝓝 (‖M.derivative h - g‖ / 2)) := by
  have hpos : ∀ᶠ n in atTop, 0 < τ n := hτ.eventually (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp hτ, ?_⟩
    filter_upwards [hpos] with n hn
    exact inv_ne_zero hn.ne'
  apply (((M.densityMap_affine_comparison_ratio h g).comp hinv).div_const 2).congr'
  filter_upwards [hpos] with n hn
  simp only [Function.comp_def, abs_of_pos (inv_pos.mpr hn), div_inv_eq_mul]
  ring

end CentralL1DensityModel
end FormalDP

namespace FormalDP.CentralL1DensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)

/-- The affine comparison norm equals the manuscript distance from the
score direction to a raw tangent function under the center law. -/
theorem norm_derivative_sub_weightedTangent
    (h : E p) (g : X → ℝ)
    (hwg : Integrable (fun x => (M.density M.center x : ℝ) * g x) μ) :
    ‖M.derivative h - hwg.toL1 (fun x => (M.density M.center x : ℝ) * g x)‖ =
      ∫ x, ‖⟪M.score x, h⟫ - g x‖
        ∂(μ.withDensity fun x => M.density M.center x) := by
  have hd := M.weightedScore_integrable h
  have hi : Integrable (fun x => (M.density M.center x : ℝ) *
      (⟪M.score x, h⟫ - g x)) μ := by
    convert hd.sub hwg using 1
    funext x
    simp only [Pi.sub_apply, mul_sub]
  have heq : M.derivative h -
      hwg.toL1 (fun x => (M.density M.center x : ℝ) * g x) =
      hi.toL1 (fun x => (M.density M.center x : ℝ) *
        (⟪M.score x, h⟫ - g x)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (M.derivative h)
      (hwg.toL1 (fun x => (M.density M.center x : ℝ) * g x)),
      M.derivative_eq h, hwg.coeFn_toL1, hi.coeFn_toL1] with x hs hd hg hh
    rw [hs, Pi.sub_apply, hd, hg, hh]
    ring
  rw [heq, ← integral_norm_eq_toL1_norm]
  rw [integral_withDensity_eq_integral_smul₀ M.center_density_aemeasurable]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [norm_mul, Real.norm_eq_abs, NNReal.smul_def, smul_eq_mul,
    abs_of_nonneg (M.density M.center x).coe_nonneg]

end FormalDP.CentralL1DensityModel

namespace FormalDP.CentralL1DensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)

/-- Exact comparison with the actual bounded tangent law on every valid scale. -/
theorem probabilityTV_tangentLaw_eq_affine_norm
    (h : E p) (g : X → ℝ) (B : ℝ) (τ : ℕ → ℝ)
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B) (hg : Measurable g)
    (hgi : Integrable g (μ.withDensity fun x => M.density M.center x))
    (hmean : ∫ x, g x ∂(μ.withDensity fun x => M.density M.center x) = 0)
    (n : ℕ) (hvalid : B ≤ τ n) :
    (probabilityTV
      (μ.withDensity fun x => M.density
        (localParameterLine ⟨M.center, M.center_mem⟩ h (τ n)⁻¹).val x)
      (tangentProbabilityLaw (μ.withDensity fun x => M.density M.center x)
        B g τ hB hbound hg hgi hmean n : Measure X)).toReal =
      ‖M.densityMap (localParameterLine ⟨M.center, M.center_mem⟩ h (τ n)⁻¹).val -
        (M.densityMap M.center + (τ n)⁻¹ •
          tangentWeightedL1 M.center_density_aemeasurable hgi)‖ / 2 := by
  let θ : U := localParameterLine ⟨M.center, M.center_mem⟩ h (τ n)⁻¹
  let k : X → ℝ≥0 := fun x => M.density M.center x * tangentDensity B g τ n x
  have hk : AEMeasurable k μ := M.center_density_aemeasurable.mul
    (tangentDensity_measurable hg).aemeasurable
  have hlaw : tangentLaw (μ.withDensity fun x => M.density M.center x) B g τ n =
      μ.withDensity (fun x => (k x : ℝ≥0∞)) := by
    simpa only [k, ENNReal.coe_mul] using
      (tangentLaw_eq_withDensity_mul_nnreal M.center_density_aemeasurable hg
        (B := B) (τ := τ) (n := n))
  letI : IsProbabilityMeasure (tangentLaw
      (μ.withDensity fun x => M.density M.center x) B g τ n) :=
    tangentLaw_isProbability hB hbound hg hgi hmean n
  letI : IsProbabilityMeasure (μ.withDensity fun x => (k x : ℝ≥0∞)) := by
    rw [← hlaw]
    infer_instance
  have hki := probabilityDensity_integrable k hk
  have hkLp : hki.toL1 (fun x => (k x : ℝ)) =
      M.densityMap M.center + (τ n)⁻¹ •
        tangentWeightedL1 M.center_density_aemeasurable hgi := by
    apply Lp.ext
    filter_upwards [hki.coeFn_toL1,
      M.densityMap_eq ⟨M.center, M.center_mem⟩,
      tangentWeightedL1_coeFn M.center_density_aemeasurable hgi,
      Lp.coeFn_add (M.densityMap M.center)
        ((τ n)⁻¹ • tangentWeightedL1 M.center_density_aemeasurable hgi),
      Lp.coeFn_smul (τ n)⁻¹ (tangentWeightedL1 M.center_density_aemeasurable hgi)]
      with x hkx hc hw ha hs
    rw [hkx, ha, Pi.add_apply, hs, Pi.smul_apply, hc, hw]
    simp only [k, NNReal.coe_mul, smul_eq_mul,
      tangentDensity_coe_of_valid hB hbound hvalid]
    ring
  change (probabilityTV (μ.withDensity fun x => M.density θ.val x)
    (tangentLaw (μ.withDensity fun x => M.density M.center x) B g τ n)).toReal = _
  simp only [hlaw]
  rw [probabilityTV_withDensity_toReal _ _ (M.measurable_density θ) hk,
    densityHalfL1_eq_norm _ _
      (probabilityDensity_integrable _ (M.measurable_density θ)) hki,
    ← M.densityMap_eq_toL1 θ, hkLp]

/-- Actual parametric-to-tangent TV approximation on the privacy scale. -/
theorem probabilityTV_tangentLaw_scaled_tendsto
    (h : E p) (g : X → ℝ) (B : ℝ) (τ : ℕ → ℝ)
    (hB : 0 ≤ B) (hbound : ∀ x, |g x| ≤ B) (hg : Measurable g)
    (hgi : Integrable g (μ.withDensity fun x => M.density M.center x))
    (hmean : ∫ x, g x ∂(μ.withDensity fun x => M.density M.center x) = 0)
    (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun n => τ n * (probabilityTV
      (μ.withDensity fun x => M.density
        (localParameterLine ⟨M.center, M.center_mem⟩ h (τ n)⁻¹).val x)
      (tangentProbabilityLaw (μ.withDensity fun x => M.density M.center x)
        B g τ hB hbound hg hgi hmean n : Measure X)).toReal)
      atTop (𝓝 ((∫ x, ‖⟪M.score x, h⟫ - g x‖
        ∂(μ.withDensity fun x => M.density M.center x)) / 2)) := by
  have hlim := M.densityMap_affine_comparison_scaled h
    (tangentWeightedL1 M.center_density_aemeasurable hgi) τ hτ
  have hnorm := M.norm_derivative_sub_weightedTangent h g
    (tangentWeighted_integrable M.center_density_aemeasurable hgi)
  change ‖M.derivative h - tangentWeightedL1 M.center_density_aemeasurable hgi‖ = _ at hnorm
  rw [hnorm] at hlim
  apply hlim.congr'
  filter_upwards [hτ.eventually (eventually_ge_atTop B)] with n hn
  rw [M.probabilityTV_tangentLaw_eq_affine_norm h g B τ hB hbound hg hgi hmean n hn]

end FormalDP.CentralL1DensityModel

namespace FormalDP.CentralL1DensityModel

/-- A nonzero target derivative supplies a fixed target-separated alternative
in every neighborhood, with arbitrarily small one-record TV from the center.
Only central L¹ regularity and target differentiability are used. -/
theorem exists_nearby_target_separated_pair
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U)
    (ψ : E p → E d) (J : E p →L[ℝ] E d)
    (hψ : HasFDerivAt ψ J M₀.center) (hJ : J ≠ 0)
    (V : Set (E p)) (hV : V ∈ 𝓝 M₀.center) (η : ℝ) (hη : 0 < η) :
    ∃ θ : U, θ.val ∈ V ∧ ψ θ.val ≠ ψ M₀.center ∧
      probabilityTV (M₀.modelLaw θ) M₀.centerLaw ≤ ENNReal.ofReal η := by
  have hcont : Tendsto (fun θ => ‖M₀.densityMap θ - M₀.densityMap M₀.center‖ / 2)
      (𝓝 M₀.center) (𝓝 0) := by
    simpa using (M₀.densityMap_hasFDerivAt.continuousAt.tendsto.sub
      (tendsto_const_nhds (x := M₀.densityMap M₀.center))).norm.div_const (2 : ℝ)
  have hsmall := hcont.eventually (gt_mem_nhds hη)
  have hex : ∃ θ : E p, θ ∈ U ∧ θ ∈ V ∧
      ‖M₀.densityMap θ - M₀.densityMap M₀.center‖ / 2 < η ∧
      ψ θ ≠ ψ M₀.center := by
    by_contra! hn
    have heq : ψ =ᶠ[𝓝 M₀.center] (fun _ => ψ M₀.center) := by
      filter_upwards [M₀.open_domain.mem_nhds M₀.center_mem, hV, hsmall] with θ hU hV hsmall
      exact hn θ hU hV hsmall
    exact hJ (hψ.unique ((hasFDerivAt_const (ψ M₀.center) M₀.center).congr_of_eventuallyEq heq))
  obtain ⟨θ, hU, hV, hsmall, hne⟩ := hex
  refine ⟨⟨θ, hU⟩, hV, hne, ?_⟩
  have htv := M₀.probabilityTV_eq_densityMap_norm ⟨θ, hU⟩
  have htop : probabilityTV (M₀.modelLaw ⟨θ, hU⟩) M₀.centerLaw ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (probabilityTV_le_one _ _)
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (htv.trans_le hsmall.le)

end FormalDP.CentralL1DensityModel

namespace FormalDP

/-- Pairwise TV expansion on an arbitrary diverging scale. -/
theorem CentralL1DensityModel.localLineLaw_pair_scaledTV_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}
    (M₀ : CentralL1DensityModel μ U) (h k : E p)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun n => τ n * (probabilityTV
      (M₀.localLineLaw h (τ n)⁻¹) (M₀.localLineLaw k (τ n)⁻¹)).toReal)
      atTop (𝓝 (‖M₀.derivative (h-k)‖ / 2)) := by
  have hpos : ∀ᶠ n in atTop, 0 < τ n := hτ.eventually (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp hτ, ?_⟩
    filter_upwards [hpos] with n hn
    exact inv_ne_zero hn.ne'
  apply ((M₀.probabilityTV_pair_directional_ratio h k).comp hinv).congr'
  filter_upwards [hpos] with n hn
  simp only [Function.comp_def, abs_of_pos (inv_pos.mpr hn), div_inv_eq_mul]
  simp only [CentralL1DensityModel.localLineLaw]
  ring

end FormalDP

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace BigOperators
namespace FormalDP
namespace CentralL1DensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ} {U : Set (E p)}
  (M : CentralL1DensityModel μ U)

/-- The central density remainder in the original dominating-measure L¹ space. -/
def frechetRemainder (t : E p) : Lp ℝ 1 μ :=
  M.densityMap (M.center + t) - M.densityMap M.center - M.derivative t

/-- The center remainder admits a common local modulus on a ball in the
actual parameter domain, independent of partitions and release kernels. -/
theorem exists_frechetRemainder_modulus :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ t : E p, ‖t‖ ≤ ρ → M.center + t ∈ U) ∧
      ∃ ω : ℝ → ℝ, Monotone ω ∧ (∀ u, 0 ≤ ω u) ∧ Tendsto ω (𝓝 0) (𝓝 0) ∧
        ∀ t, ‖t‖ ≤ ρ → ‖M.frechetRemainder t‖ ≤ ‖t‖ * ω ‖t‖ := by
  obtain ⟨r, hr, ω, hmono, hnn, hlim, hb⟩ :=
    exists_monotone_littleO_norm_modulus M.frechetRemainder
      (by simp [frechetRemainder]) M.frechet_remainder
  obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhds_iff.mp (M.open_domain.mem_nhds M.center_mem)
  refine ⟨min r (δ / 2), lt_min hr (half_pos hδ), ?_, ω, hmono, hnn, hlim, ?_⟩
  · intro t ht
    apply hU
    have hlt : ‖t‖ < δ := (ht.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  · intro t ht
    exact hb t (ht.trans (min_le_left _ _))


end CentralL1DensityModel
end FormalDP
end
