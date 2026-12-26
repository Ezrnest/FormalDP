import FormalDP.Analysis.Lp
import FormalDP.Statistics.DensityModels.Score
import FormalDP.Statistics.Scores.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import FormalDP.Statistics.DensityModels.Differentiation

/-!
# Statistics / DQM / Basic

Square-root density derivatives determine scores and Fisher information in dominated DQM models.
-/

section

/-! Dominated open-domain DQM interface for `ass:regular`.
The derivative is tied to the actual square-root density and probability score.
No C¹ or positive-density assumption is imposed. -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- DQM data to be verified for a dominated model on an open parameter domain.
The L² map is an extension outside the domain; all requirements are local inside it. -/
structure DQMDensityModel (μ : Measure X) (U : Set (E p)) where
  open_domain : IsOpen U
  density : E p → X → ℝ≥0
  measurable_density : ∀ θ : U, AEMeasurable (density θ.val) μ
  probability : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x)
  score : ∀ θ : U, Score (μ.withDensity fun x => density θ.val x) p
  sqrtDensityMap : E p → Lp ℝ 2 μ
  sqrtDensityMap_eq : ∀ θ : U, sqrtDensityMap θ.val =ᵐ[μ]
    fun x => Real.sqrt (density θ.val x : ℝ)
  derivative : U → E p →L[ℝ] Lp ℝ 2 μ
  dqm : ∀ θ : U, HasFDerivAt sqrtDensityMap (derivative θ) θ.val
  derivative_eq : ∀ (θ : U) (h : E p), derivative θ h =ᵐ[μ]
    fun x => (1 / 2 : ℝ) * ⟪(score θ).toFun x, h⟫ * Real.sqrt (density θ.val x : ℝ)

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

instance probabilityAt (θ : U) :
    IsProbabilityMeasure (μ.withDensity fun x => M.density θ.val x) := M.probability θ

/-- The supplied tangent is the unique Fréchet derivative of the square-root density map. -/
theorem fderiv_eq (θ : U) : fderiv ℝ M.sqrtDensityMap θ.val = M.derivative θ :=
  (M.dqm θ).fderiv

theorem derivative_unique (θ : U) (A : E p →L[ℝ] Lp ℝ 2 μ)
    (hA : HasFDerivAt M.sqrtDensityMap A θ.val) : A = M.derivative θ :=
  hA.unique (M.dqm θ)

/-- DQM needs pointwise differentiability, not continuity of the derivative. -/
theorem continuousAt_sqrtDensity (θ : U) : ContinuousAt M.sqrtDensityMap θ.val :=
  (M.dqm θ).continuousAt

/-- The L² remainder is o(‖h‖), with the correct one-half score tangent. -/
theorem remainder_isLittleO (θ : U) :
    (fun h => M.sqrtDensityMap (θ.val + h) - M.sqrtDensityMap θ.val - M.derivative θ h)
      =o[𝓝 0] (fun h : E p => h) :=
  hasFDerivAt_iff_isLittleO_nhds_zero.mp (M.dqm θ)

/-- The square-root tangent carries exactly one quarter of the Fisher quadratic form. -/
theorem derivative_norm_sq (θ : U) (h : E p) :
    ‖M.derivative θ h‖ ^ 2 = (1 / 4 : ℝ) * ⟪h, fisherInformation (M.score θ) h⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, fisherInformation_quadratic,
    integral_withDensity_eq_integral_smul₀ (M.measurable_density θ), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [M.derivative_eq θ h] with x hx
  rw [hx]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, NNReal.smul_def, smul_eq_mul]
  have hs := Real.sq_sqrt (NNReal.coe_nonneg (M.density θ.val x))
  simp only [mul_pow, hs]
  ring

/-- Probability normalization places the square-root density on the L² unit sphere. -/
theorem sqrtDensity_norm_sq (θ : U) : ‖M.sqrtDensityMap θ.val‖ ^ 2 = 1 := by
  have hi := integral_withDensity_eq_integral_smul₀ (M.measurable_density θ) (fun _ : X => (1 : ℝ))
  have hmass : (∫ x, (M.density θ.val x : ℝ) ∂μ) = 1 := by
    simpa [NNReal.smul_def] using hi.symm
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hmass]
  apply integral_congr_ae
  filter_upwards [M.sqrtDensityMap_eq θ] with x hx
  rw [hx]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (NNReal.coe_nonneg _)

/-- Centering makes every score tangent orthogonal to the square-root density. -/
theorem derivative_orthogonal (θ : U) (h : E p) :
    ⟪M.sqrtDensityMap θ.val, M.derivative θ h⟫ = 0 := by
  have hi := score_mean_inner (M.score θ) h
  rw [integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)] at hi
  rw [L2.inner_def]
  calc
    _ = (1 / 2 : ℝ) * ∫ x, M.density θ.val x • ⟪(M.score θ).toFun x, h⟫ ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [M.sqrtDensityMap_eq θ, M.derivative_eq θ h] with x hx hd
      rw [hx, hd]
      simp only [Real.inner_apply, NNReal.smul_def, smul_eq_mul]
      calc
        _ = (1 / 2 : ℝ) * ⟪(M.score θ).toFun x, h⟫ *
            (Real.sqrt (M.density θ.val x : ℝ)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (NNReal.coe_nonneg _)]; ring

    _ = 0 := by rw [hi, mul_zero]

end DQMDensityModel
end FormalDP
end

end

section

/-! DQM implies Fréchet differentiability of the actual density in L¹.
Manuscript: `ass:regular`, `lem:matrix-van-trees`. No pointwise density derivative
or continuity of the DQM tangent is required. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- Pointwise L² multiplication into L¹, using Mathlib's Hölder bilinear map. -/
def l2MultiplyL1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 2 2 1

theorem l2MultiplyL1_coe (f g : Lp ℝ 2 μ) :
    l2MultiplyL1 f g =ᵐ[μ] fun x => f x * g x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f g

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- An L¹ density map obtained by squaring the given L² square-root map. -/
def densityL1Map (θ : E p) : Lp ℝ 1 μ :=
  l2MultiplyL1 (M.sqrtDensityMap θ) (M.sqrtDensityMap θ)

/-- The bilinear product rule defines a bounded linear L¹ tangent. -/
def densityL1Derivative (θ : U) : E p →L[ℝ] Lp ℝ 1 μ :=
  l2MultiplyL1.precompR (E p) (M.sqrtDensityMap θ.val) (M.derivative θ) +
    l2MultiplyL1.precompL (E p) (M.derivative θ) (M.sqrtDensityMap θ.val)

/-- This is the actual density, rather than an independent differentiable surrogate. -/
theorem densityL1Map_coe (θ : U) :
    M.densityL1Map θ.val =ᵐ[μ] fun x => (M.density θ.val x : ℝ) := by
  filter_upwards [l2MultiplyL1_coe (M.sqrtDensityMap θ.val) (M.sqrtDensityMap θ.val),
    M.sqrtDensityMap_eq θ] with x hx hs
  change l2MultiplyL1 (M.sqrtDensityMap θ.val) (M.sqrtDensityMap θ.val) x = _
  rw [hx, hs, ← pow_two, Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- DQM alone supplies the full L¹ Fréchet density derivative on the open domain. -/
theorem densityL1Map_hasFDerivAt (θ : U) :
    HasFDerivAt M.densityL1Map (M.densityL1Derivative θ) θ.val :=
  l2MultiplyL1.hasFDerivAt_of_bilinear (M.dqm θ) (M.dqm θ)

/-- The actual L¹ derivative is density times directional score, with coefficient one. -/
theorem densityL1Derivative_coe (θ : U) (h : E p) :
    M.densityL1Derivative θ h =ᵐ[μ]
      fun x => (M.density θ.val x : ℝ) * ⟪(M.score θ).toFun x, h⟫ := by
  change (l2MultiplyL1 (M.sqrtDensityMap θ.val) (M.derivative θ h) +
    l2MultiplyL1 (M.derivative θ h) (M.sqrtDensityMap θ.val) : Lp ℝ 1 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (l2MultiplyL1 (M.sqrtDensityMap θ.val) (M.derivative θ h))
      (l2MultiplyL1 (M.derivative θ h) (M.sqrtDensityMap θ.val)),
    l2MultiplyL1_coe (M.sqrtDensityMap θ.val) (M.derivative θ h),
    l2MultiplyL1_coe (M.derivative θ h) (M.sqrtDensityMap θ.val),
    M.sqrtDensityMap_eq θ, M.derivative_eq θ h] with x hadd hp hq hs hd
  simp only [hadd, Pi.add_apply, hp, hq, hs, hd]
  calc
    _ = (Real.sqrt (M.density θ.val x : ℝ))^2 * ⟪(M.score θ).toFun x, h⟫ := by ring
    _ = _ := by rw [Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- The density-weighted tangent is integrable even for an infinite reference measure. -/
theorem densityL1Derivative_integrable (θ : U) (h : E p) :
    Integrable (fun x => (M.density θ.val x : ℝ) * ⟪(M.score θ).toFun x, h⟫) μ :=
  (memLp_one_iff_integrable.mp (Lp.memLp (M.densityL1Derivative θ h))).congr
    (M.densityL1Derivative_coe θ h)

/-- The L¹ tangent agrees with the actual Bochner-integrable derivative representative. -/
theorem densityL1Derivative_eq_toL1 (θ : U) (h : E p) :
    M.densityL1Derivative θ h = (M.densityL1Derivative_integrable θ h).toL1
      (fun x => (M.density θ.val x : ℝ) * ⟪(M.score θ).toFun x, h⟫) := by
  apply Lp.ext
  exact (M.densityL1Derivative_coe θ h).trans
    (M.densityL1Derivative_integrable θ h).coeFn_toL1.symm
end DQMDensityModel
end FormalDP
end

end

section

/-! Squared-integral remainder formulation of dominated DQM (`ass:regular`). -/
noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- Squaring the L² error and parameter norm preserves the exact differentiability condition. -/
theorem hasFDerivAt_iff_squared_l2_remainder
    (F : E p → Lp ℝ 2 μ) (A : E p →L[ℝ] Lp ℝ 2 μ) (θ : E p) :
    HasFDerivAt F A θ ↔
      (fun h => ‖F (θ + h) - F θ - A h‖ ^ 2) =o[𝓝 0]
        (fun h : E p => ‖h‖ ^ 2) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  constructor
  · intro h
    exact h.norm_left.norm_right.pow (by norm_num : 0 < (2 : ℕ))
  · intro h
    exact (h.of_pow (by norm_num : (2 : ℕ) ≠ 0)).of_norm_left.of_norm_right

/-- An integral criterion usable in either direction when verifying a concrete DQM model. -/
theorem hasFDerivAt_iff_integral_squared_remainder
    (F : E p → Lp ℝ 2 μ) (A : E p →L[ℝ] Lp ℝ 2 μ) (θ : E p) :
    HasFDerivAt F A θ ↔
      (fun h => ∫ x, (F (θ + h) x - F θ x - A h x) ^ 2 ∂μ) =o[𝓝 0]
        (fun h : E p => ‖h‖ ^ 2) := by
  have heq (h : E p) : (∫ x, (F (θ + h) x - F θ x - A h x) ^ 2 ∂μ) =
      ‖F (θ + h) - F θ - A h‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F (θ + h) - F θ) (A h),
      Lp.coeFn_sub (F (θ + h)) (F θ)] with x hx hy
    simp only [Pi.sub_apply] at hx hy
    rw [hx, hy]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  simp_rw [heq]
  exact hasFDerivAt_iff_squared_l2_remainder F A θ

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The pointwise square-root density residual, with the one-half score tangent. -/
def quadraticRemainder (θ : U) (h : E p) (x : X) : ℝ :=
  Real.sqrt (M.density (θ.val + h) x : ℝ) - Real.sqrt (M.density θ.val x : ℝ) -
    (1 / 2 : ℝ) * ⟪(M.score θ).toFun x, h⟫ * Real.sqrt (M.density θ.val x : ℝ)

/-- Representatives of the L² residual agree with the actual density residual in the domain. -/
theorem remainder_coe_ae (θ : U) (h : E p) (hh : θ.val + h ∈ U) :
    (M.sqrtDensityMap (θ.val + h) - M.sqrtDensityMap θ.val - M.derivative θ h : Lp ℝ 2 μ)
      =ᵐ[μ] M.quadraticRemainder θ h := by
  filter_upwards [Lp.coeFn_sub (M.sqrtDensityMap (θ.val + h) - M.sqrtDensityMap θ.val)
      (M.derivative θ h),
    Lp.coeFn_sub (M.sqrtDensityMap (θ.val + h)) (M.sqrtDensityMap θ.val),
    M.sqrtDensityMap_eq ⟨θ.val + h, hh⟩, M.sqrtDensityMap_eq θ, M.derivative_eq θ h]
    with x hx hy ha hb hd
  simp only [Pi.sub_apply, hx, hy, ha, hb, hd, quadraticRemainder]

theorem quadraticRemainder_memLp (θ : U) (h : E p) (hh : θ.val + h ∈ U) :
    MemLp (M.quadraticRemainder θ h) 2 μ :=
  MemLp.ae_eq (M.remainder_coe_ae θ h hh) (Lp.memLp _)

/-- The classical squared-integral remainder equals the squared L² residual norm. -/
theorem integral_quadraticRemainder_sq (θ : U) (h : E p) (hh : θ.val + h ∈ U) :
    (∫ x, M.quadraticRemainder θ h x ^ 2 ∂μ) =
      ‖M.sqrtDensityMap (θ.val + h) - M.sqrtDensityMap θ.val - M.derivative θ h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.remainder_coe_ae θ h hh] with x hx
  rw [hx]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The usual DQM integral is o(‖h‖²); openness supplies all sufficiently small increments. -/
theorem integral_quadraticRemainder_isLittleO (θ : U) :
    (fun h => ∫ x, M.quadraticRemainder θ h x ^ 2 ∂μ) =o[𝓝 0]
      (fun h : E p => ‖h‖ ^ 2) := by
  have he := (hasFDerivAt_iff_squared_l2_remainder M.sqrtDensityMap (M.derivative θ) θ.val).mp
    (M.dqm θ)
  have hU : ∀ᶠ h in 𝓝 (0 : E p), θ.val + h ∈ U :=
    (continuous_const.add continuous_id).continuousAt.tendsto.eventually
      (by simpa using M.open_domain.mem_nhds θ.property)
  apply he.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hU] with h hh
  exact (M.integral_quadraticRemainder_sq θ h hh).symm

end DQMDensityModel
end FormalDP
end

end

section

/-! Sample-space reindexing of dominated DQM models, used to identify products
with finite datasets in `lem:markov-dqm`. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p : ℕ}

/-- A measure-preserving equivalence also preserves every pulled-back density law. -/
theorem measurePreserving_withDensity_equiv (e : Y ≃ᵐ X) (he : MeasurePreserving e ν μ)
    (f : X → ℝ≥0∞) :
    MeasurePreserving e (ν.withDensity (f ∘ e)) (μ.withDensity f) := by
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  have hi := MeasurePreserving.lintegral_map_equiv (s.indicator f) e he
  have hiFun : (fun y => s.indicator f (e y)) = (e ⁻¹' s).indicator (f ∘ e) := by
    funext y
    by_cases hy : e y ∈ s <;> simp [hy]
  rw [lintegral_indicator hs, hiFun, lintegral_indicator (e.measurable hs)] at hi
  exact hi.symm

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)
  (e : Y ≃ᵐ X) (he : MeasurePreserving e ν μ)

/-- The L² isometry implementing a change of sample-space representation. -/
def reindexL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℝ e he).toContinuousLinearMap

/-- Reindex the entire model, including its score and square-root derivative. -/
def reindex : DQMDensityModel ν U where
  open_domain := M.open_domain
  density := fun θ y => M.density θ (e y)
  measurable_density := fun θ => (M.measurable_density θ).comp_quasiMeasurePreserving
    he.quasiMeasurePreserving
  probability := fun θ => by
    have hp := measurePreserving_withDensity_equiv e he (fun x => M.density θ.val x)
    have hm : IsProbabilityMeasure ((ν.withDensity (fun y => M.density θ.val (e y))).map e) := by
      have hmap := hp.map_eq
      dsimp only [Function.comp_def] at hmap
      rw [hmap]
      infer_instance
    exact Measure.isProbabilityMeasure_of_map e.measurable.aemeasurable
  score := fun θ => {
    toFun := (M.score θ).toFun ∘ e
    memLp := (M.score θ).memLp.comp_measurePreserving
      (measurePreserving_withDensity_equiv e he (fun x => M.density θ.val x))
    centered := by
      have hp := measurePreserving_withDensity_equiv e he (fun x => M.density θ.val x)
      exact (hp.integral_comp e.measurableEmbedding (M.score θ).toFun).trans (M.score θ).centered }
  sqrtDensityMap := fun θ => reindexL2 e he (M.sqrtDensityMap θ)
  sqrtDensityMap_eq := fun θ => by
    exact (Lp.coeFn_compMeasurePreserving (M.sqrtDensityMap θ.val) he).trans
      (he.quasiMeasurePreserving.ae_eq_comp (M.sqrtDensityMap_eq θ))
  derivative := fun θ => (reindexL2 e he).comp (M.derivative θ)
  dqm := fun θ => (reindexL2 e he).hasFDerivAt.comp θ.val (M.dqm θ)
  derivative_eq := fun θ h => by
    exact (Lp.coeFn_compMeasurePreserving (M.derivative θ h) he).trans
      (he.quasiMeasurePreserving.ae_eq_comp (M.derivative_eq θ h))

/-- The new density law maps exactly to the original model law. -/
theorem reindex_law (θ : U) :
    (ν.withDensity (fun y => (M.reindex e he).density θ.val y)).map e =
      μ.withDensity (fun x => M.density θ.val x) :=
  (measurePreserving_withDensity_equiv e he (fun x => M.density θ.val x)).map_eq

theorem reindex_score (θ : U) (y : Y) :
    ((M.reindex e he).score θ).toFun y = (M.score θ).toFun (e y) := rfl

theorem reindex_dqm (θ : U) :
    HasFDerivAt (fun t => reindexL2 e he (M.sqrtDensityMap t))
      ((reindexL2 e he).comp (M.derivative θ)) θ.val :=
  (M.reindex e he).dqm θ

theorem reindex_fisher_quadratic (θ : U) (h : E p) :
    ⟪h, fisherInformation ((M.reindex e he).score θ) h⟫ =
      ⟪h, fisherInformation (M.score θ) h⟫ := by
  rw [fisherInformation_quadratic, fisherInformation_quadratic]
  exact (measurePreserving_withDensity_equiv e he (fun x => M.density θ.val x)).integral_comp
    e.measurableEmbedding (fun x => ⟪(M.score θ).toFun x, h⟫ ^ 2)

theorem reindex_fisher (θ : U) :
    fisherInformation ((M.reindex e he).score θ) = fisherInformation (M.score θ) :=
  selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (fisherInformation_selfAdjoint _) (M.reindex_fisher_quadratic e he θ)

end DQMDensityModel
end FormalDP
end

end

section

/-! Smooth parameter pullback of an actual dominated DQM experiment.
The reference measure and density law are retained; dimensions may change. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p r : ℕ}
  {U : Set (E p)} {V : Set (E r)} (M : DQMDensityModel μ U)
  (f : E r → E p) (hf : Set.MapsTo f V U)
  (D : V → E r →L[ℝ] E p) (hD : ∀ θ : V, HasFDerivAt f (D θ) θ.val)

/-- Reparameterization uses the adjoint derivative applied to the original actual score. -/
def submodel (hV : IsOpen V) : DQMDensityModel μ V where
  open_domain := hV
  density := fun θ => M.density (f θ)
  measurable_density := fun θ => M.measurable_density ⟨f θ.val, hf θ.property⟩
  probability := fun θ => M.probability ⟨f θ.val, hf θ.property⟩
  score := fun θ => {
    toFun := fun x => (D θ).adjoint ((M.score ⟨f θ.val, hf θ.property⟩).toFun x)
    memLp := (M.score ⟨f θ.val, hf θ.property⟩).memLp.continuousLinearMap_comp _
    centered := by
      rw [(D θ).adjoint.integral_comp_comm
        ((M.score ⟨f θ.val, hf θ.property⟩).memLp.integrable (by norm_num))]
      rw [(M.score ⟨f θ.val, hf θ.property⟩).centered, map_zero] }
  sqrtDensityMap := M.sqrtDensityMap ∘ f
  sqrtDensityMap_eq := fun θ => M.sqrtDensityMap_eq ⟨f θ.val, hf θ.property⟩
  derivative := fun θ => (M.derivative ⟨f θ.val, hf θ.property⟩).comp (D θ)
  dqm := fun θ => (M.dqm ⟨f θ.val, hf θ.property⟩).comp θ.val (hD θ)
  derivative_eq := fun θ h => by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using
      M.derivative_eq ⟨f θ.val, hf θ.property⟩ (D θ h)

/-- The pulled-back model is the original density family evaluated at f(θ). -/
theorem submodel_law (hV : IsOpen V) (θ : V) :
    μ.withDensity (fun x => (M.submodel f hf D hD hV).density θ.val x) =
      μ.withDensity (fun x => M.density (f θ.val) x) := rfl

/-- Actual Fisher quadratic forms obey the parameter chain rule. -/
theorem submodel_fisher_quadratic (hV : IsOpen V) (θ : V) (h : E r) :
    ⟪h, fisherInformation ((M.submodel f hf D hD hV).score θ) h⟫ =
      ⟪D θ h, fisherInformation (M.score ⟨f θ.val, hf θ.property⟩) (D θ h)⟫ := by
  rw [fisherInformation_quadratic, fisherInformation_quadratic]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [submodel, ContinuousLinearMap.adjoint_inner_left]

/-- The information operator of the actual DQM submodel is the rectangular congruence. -/
theorem submodel_fisher (hV : IsOpen V) (θ : V) :
    fisherInformation ((M.submodel f hf D hD hV).score θ) =
      (D θ).adjoint.comp ((fisherInformation (M.score ⟨f θ.val, hf θ.property⟩)).comp (D θ)) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _) ?_
  · intro h
    rw [submodel_fisher_quadratic]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  · simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      fisherInformation_selfAdjoint, ContinuousLinearMap.comp_assoc]

/-- Restrict the actual model to an open parameter neighborhood, preserving its
ambient square-root map and derivative. -/
def restrict (V : Set (E p)) (hV : IsOpen V) (hVU : V ⊆ U) : DQMDensityModel μ V :=
  M.submodel id hVU (fun _ => ContinuousLinearMap.id ℝ (E p))
    (fun θ => hasFDerivAt_id θ.val) hV

/-- Translate the parameter origin without changing the observation reference. -/
def translate (c : E p) : DQMDensityModel μ {θ | θ - c ∈ U} :=
  M.submodel (fun θ => θ - c) (fun _ h => h)
    (fun _ => ContinuousLinearMap.id ℝ (E p))
    (fun θ => (hasFDerivAt_id θ.val).sub_const c)
    (M.open_domain.preimage (continuous_id.sub continuous_const))


end DQMDensityModel
end FormalDP
end

end

section

/-! Zero-density support of DQM tangents, needed for the zero-base marginalization branch. -/
noncomputable section
open MeasureTheory
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
  {U : Set (FormalDP.E p)} (M : FormalDP.DQMDensityModel μ U)

theorem derivative_zero_on_density_zero (θ : U) (h : FormalDP.E p) :
    ∀ᵐ x ∂μ, M.density θ.val x = 0 → M.derivative θ h x = 0 := by
  filter_upwards [M.derivative_eq θ h] with x hx hz
  simp [hx, hz]

theorem derivative_zero_on_sqrtDensity_zero (θ : U) (h : FormalDP.E p) :
    ∀ᵐ x ∂μ, M.sqrtDensityMap θ.val x = 0 → M.derivative θ h x = 0 := by
  filter_upwards [M.derivative_eq θ h, M.sqrtDensityMap_eq θ] with x hx hs hz
  rw [hx, ← hs, hz, mul_zero]

end FormalDP.DQMDensityModel
end

end

section

/-! DQM differentiation of bounded test expectations through the L¹ density map.
This does not require a pointwise derivative of any density representative. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- A bounded measurable test acts continuously on L¹ by integration. -/
def boundedTestL1 (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 ((memLp_top_of_bound hφ C hC).toLp φ)

theorem boundedTestL1_apply (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (f : Lp ℝ 1 μ) :
    boundedTestL1 φ hφ C hC f = ∫ x, φ x * f x ∂μ := by
  rw [boundedTestL1, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(memLp_top_of_bound hφ C hC).coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.mul_apply', hx]

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)
  (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)

/-- At every valid parameter the L¹ pairing is the actual probability expectation. -/
theorem boundedTest_density_eq (θ : U) :
    boundedTestL1 φ hφ C hC (M.densityL1Map θ.val) =
      ∫ x, φ x ∂μ.withDensity (fun x => M.density θ.val x) := by
  rw [boundedTestL1_apply, integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)]
  apply integral_congr_ae
  filter_upwards [M.densityL1Map_coe θ] with x hx
  simp only [hx, NNReal.smul_def, smul_eq_mul, mul_comm]

/-- The derivative of a bounded-test expectation is its actual score pairing. -/
theorem boundedTest_derivative_eq (θ : U) (h : E p) :
    (boundedTestL1 φ hφ C hC).comp (M.densityL1Derivative θ) h =
      ∫ x, φ x * ⟪(M.score θ).toFun x, h⟫
        ∂μ.withDensity (fun x => M.density θ.val x) := by
  rw [ContinuousLinearMap.comp_apply, boundedTestL1_apply,
    integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)]
  apply integral_congr_ae
  filter_upwards [M.densityL1Derivative_coe θ h] with x hx
  simp only [hx, NNReal.smul_def, smul_eq_mul]
  ring

/-- Fréchet differentiability of the actual probability expectation on the open domain.
The test is only bounded almost everywhere under the common dominating measure. -/
theorem boundedExpectation_hasFDerivAt (θ : U) :
    HasFDerivAt (fun t : E p => ∫ x, φ x ∂μ.withDensity (fun x => M.density t x))
      ((boundedTestL1 φ hφ C hC).comp (M.densityL1Derivative θ)) θ.val := by
  have hd := (boundedTestL1 φ hφ C hC).hasFDerivAt.comp θ.val (M.densityL1Map_hasFDerivAt θ)
  apply hd.congr_of_eventuallyEq
  filter_upwards [M.open_domain.mem_nhds θ.property] with t ht
  exact (M.boundedTest_density_eq φ hφ C hC ⟨t, ht⟩).symm

include hφ C hC in
/-- Directional expectation differentiation expressed entirely as a probability score moment. -/
theorem boundedExpectation_hasLineDerivAt (θ : U) (h : E p) :
    HasLineDerivAt ℝ (fun t : E p => ∫ x, φ x ∂μ.withDensity (fun x => M.density t x))
      (∫ x, φ x * ⟪(M.score θ).toFun x, h⟫
        ∂μ.withDensity (fun x => M.density θ.val x)) θ.val h := by
  rw [← M.boundedTest_derivative_eq φ hφ C hC θ h]
  exact (M.boundedExpectation_hasFDerivAt φ hφ C hC θ).hasLineDerivAt h
/-- The expectation is continuous on the open domain, without continuity of its derivative. -/
theorem boundedExpectation_continuousOn (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    ContinuousOn (fun θ : E p => ∫ x, φ x ∂μ.withDensity (fun x => M.density θ x)) U := by
  intro θ hθ
  exact (M.boundedExpectation_hasFDerivAt φ hφ C hC ⟨θ, hθ⟩).continuousAt.continuousWithinAt

end DQMDensityModel
end FormalDP
end

end

section

/-! The same actual model under the manuscript's DQM and L¹-C¹ assumptions.
Avoids maintaining separately chosen densities or score families for the two interfaces. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- C¹ regularity of the actual L¹ density map supplies the existing C¹ model interface.
The derivative/score identity follows from DQM and is not an additional hypothesis. -/
def toC1DensityScoreModel (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) : C1DensityScoreModel μ U where
  open_domain := M.open_domain
  density := M.density
  measurable_density := M.measurable_density
  probability := M.probability
  score := M.score
  densityMap := M.densityL1Map
  densityMap_eq := M.densityL1Map_coe
  smooth := hC1
  derivative_eq := by
    intro θ i
    rw [(M.densityL1Map_hasFDerivAt θ).fderiv]
    simpa only [densityWeightedScore, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_basisFun_real] using
      M.densityL1Derivative_coe θ (EuclideanSpace.basisFun (Fin p) ℝ i)

/-- DQM plus L¹-C¹ regularity derives the vector L¹ continuity used in local region matching. -/
theorem continuous_densityScore_of_C1 (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) :
    Continuous (fun θ : U =>
      (densityWeightedScore_integrable (M.density θ.val) (M.measurable_density θ) (M.score θ)).toL1
        (densityWeightedScore (M.density θ.val) (M.score θ))) :=
  (M.toC1DensityScoreModel hC1).continuous_densityScore
end FormalDP.DQMDensityModel
end

end

noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : ℕ}
set_option maxHeartbeats 600000 in
/-- DQM identifies pointwise directional density derivatives on a full parameter domain. -/
theorem DQMDensityModel.densityDerivative_pointwise
    (M : DQMDensityModel μ (Set.univ : Set (E p))) (θ : E p) (g : X → E p)
    (hg : ∀ᵐ x ∂μ, HasFDerivAt (fun t => (M.density t x : ℝ)) (innerSL ℝ (g x)) θ)
    (h : E p) :
    (fun x => (M.density θ x : ℝ) * ⟪(M.score ⟨θ, Set.mem_univ θ⟩).toFun x,h⟫) =ᵐ[μ]
      fun x => ⟪g x,h⟫ := by
  have hline : HasDerivAt (fun t : ℝ => θ+t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add θ
  have hm := (M.densityL1Map_hasFDerivAt ⟨θ, Set.mem_univ θ⟩)
  have hm' : HasFDerivAt M.densityL1Map (M.densityL1Derivative ⟨θ, Set.mem_univ θ⟩)
      (θ+(0 : ℝ) • h) := by simpa using hm
  have he := l1_derivative_eq_pointwise
    (fun t => M.densityL1Map (θ+t • h)) (M.densityL1Derivative ⟨θ, Set.mem_univ θ⟩ h)
    (fun t x => (M.density (θ+t • h) x : ℝ)) (fun x => ⟪g x,h⟫)
    (by simpa only [Function.comp_def] using hm'.comp_hasDerivAt 0 hline)
    (fun t => M.densityL1Map_coe ⟨θ+t • h, Set.mem_univ _⟩) (by
      filter_upwards [hg] with x hx
      have hx' : HasFDerivAt (fun t => (M.density t x : ℝ)) (innerSL ℝ (g x))
          (θ+(0 : ℝ) • h) := by simpa using hx
      simpa only [Function.comp_def, innerSL_apply_apply] using hx'.comp_hasDerivAt 0 hline)
  exact (M.densityL1Derivative_coe ⟨θ, Set.mem_univ θ⟩ h).symm.trans he

end FormalDP
end


noncomputable section
open MeasureTheory
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Fisher information is determined by the L² derivative of the root,
so constructing the score does not change the manuscript's Fisher object. -/
theorem fisher_eq_four_gram_derivative (θ : U) :
    fisherInformation (M.score θ) = (4 : ℝ) • gram (M.derivative θ) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _) (by
    simp only [map_smul, gram_selfAdjoint])
  intro h
  rw [smul_apply, real_inner_smul_right, gram_inner, real_inner_self_eq_norm_sq]
  linarith [M.derivative_norm_sq θ h]

/-- Smooth square-root densities give the same smoothness of the actual
L¹ density through the continuous bilinear square map. -/
theorem densityL1Map_contDiffOn_of_sqrtDensity {k : WithTop ℕ∞}
    (hF : ContDiffOn ℝ k M.sqrtDensityMap U) : ContDiffOn ℝ k M.densityL1Map U := by
  have h := (l2MultiplyL1 (μ := μ)).isBoundedBilinearMap.contDiff.comp_contDiffOn (hF.prodMk hF)
  unfold densityL1Map
  simpa only [Function.comp_def] using h
end DQMDensityModel

end FormalDP
