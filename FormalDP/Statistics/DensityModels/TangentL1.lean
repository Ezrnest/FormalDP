import FormalDP.Statistics.DensityModels.CentralL1

/-!
# The centered `L¹` tangent space

The privacy-dominated profile problem uses the closed zero-integral subspace
of `L¹(P₀)` with the manuscript's half-`L¹` norm.  This file records that
space without imposing the stronger `L²` or neighbourhood-DQM assumptions.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The zero-integral subspace of `L¹(μ)`. -/
def TangentL1 (μ : Measure X) : Submodule ℝ (Lp ℝ 1 μ) :=
  (L1.integralCLM : Lp ℝ 1 μ →L[ℝ] ℝ).ker

namespace TangentL1

theorem isClosed (μ : Measure X) :
    IsClosed (TangentL1 μ : Set (Lp ℝ 1 μ)) := by
  exact ContinuousLinearMap.isClosed_ker L1.integralCLM

/-! The zero-integral subspace is closed in the ambient complete `L¹` space.
This instance is the completion interface used by later profile-extension
arguments; it does not provide a compactness or separability assumption. -/

instance completeSpace (μ : Measure X) : CompleteSpace (TangentL1 μ) :=
  (isClosed μ).completeSpace_coe

@[simp] theorem integral_zero (f : TangentL1 μ) : L1.integralCLM (f : Lp ℝ 1 μ) = 0 :=
  f.property

/-- The manuscript norm on the centered tangent space. -/
def halfNorm (f : TangentL1 μ) : ℝ := ‖(f : Lp ℝ 1 μ)‖ / 2

@[simp] theorem halfNorm_zero : halfNorm (0 : TangentL1 μ) = 0 := by
  simp [halfNorm]

theorem halfNorm_add_le (f g : TangentL1 μ) :
    halfNorm (f + g) ≤ halfNorm f + halfNorm g := by
  change ‖(f : Lp ℝ 1 μ) + (g : Lp ℝ 1 μ)‖ / 2 ≤
    ‖(f : Lp ℝ 1 μ)‖ / 2 + ‖(g : Lp ℝ 1 μ)‖ / 2
  calc
    ‖(f : Lp ℝ 1 μ) + (g : Lp ℝ 1 μ)‖ / 2 ≤
        (‖(f : Lp ℝ 1 μ)‖ + ‖(g : Lp ℝ 1 μ)‖) / 2 :=
      div_le_div_of_nonneg_right
        (norm_add_le (f : Lp ℝ 1 μ) (g : Lp ℝ 1 μ))
        (by norm_num : (0 : ℝ) ≤ 2)
    _ = ‖(f : Lp ℝ 1 μ)‖ / 2 + ‖(g : Lp ℝ 1 μ)‖ / 2 := by ring

theorem halfNorm_smul (a : ℝ) (f : TangentL1 μ) :
    halfNorm (a • f) = |a| * halfNorm f := by
  change ‖a • (f : Lp ℝ 1 μ)‖ / 2 = |a| * (‖(f : Lp ℝ 1 μ)‖ / 2)
  rw [norm_smul, Real.norm_eq_abs]
  ring

@[simp] theorem halfNorm_neg (f : TangentL1 μ) :
    halfNorm (-f) = halfNorm f := by
  change ‖-(f : Lp ℝ 1 μ)‖ / 2 = ‖(f : Lp ℝ 1 μ)‖ / 2
  rw [norm_neg]

theorem halfNorm_nonneg (f : TangentL1 μ) : 0 ≤ halfNorm f := by
  unfold halfNorm
  positivity

theorem halfNorm_eq_zero_iff (f : TangentL1 μ) :
    halfNorm f = 0 ↔ (f : Lp ℝ 1 μ) = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    dsimp [halfNorm] at h
    linarith
  · intro h
    simp [halfNorm, h]

theorem halfNorm_sub (f g : TangentL1 μ) :
    halfNorm (f - g) = ‖(f : Lp ℝ 1 μ) - (g : Lp ℝ 1 μ)‖ / 2 := by
  rfl

/-- The half-`L¹` norm is 1/2-Lipschitz with respect to subtraction.

This is the metric stability property needed when comparing a centered
tangent with an approximating score direction.  It is purely a property of
the closed tangent subspace and does not add a model or privacy assumption. -/
theorem abs_halfNorm_sub_le (f g : TangentL1 μ) :
    |halfNorm f - halfNorm g| ≤ halfNorm (f - g) := by
  change |‖(f : Lp ℝ 1 μ)‖ / 2 - ‖(g : Lp ℝ 1 μ)‖ / 2| ≤
    ‖(f : Lp ℝ 1 μ) - (g : Lp ℝ 1 μ)‖ / 2
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right
    (abs_norm_sub_norm_le (f : Lp ℝ 1 μ) (g : Lp ℝ 1 μ))
    (by norm_num)

/-! The half-`L¹` metric has the same convergent sequences as the ambient
`L¹` metric.  Keeping this equivalence explicit prevents later profile
arguments from silently replacing the manuscript's half norm by the ordinary
`L¹` norm. -/

theorem halfNorm_sub_tendsto_zero_iff {α : Type*} {l : Filter α}
    (f : α → TangentL1 μ) (g : TangentL1 μ) :
    Tendsto (fun i => halfNorm (f i - g)) l (𝓝 0) ↔
      Tendsto f l (𝓝 g) := by
  constructor
  · intro h
    have hmul : Tendsto (fun i => (2 : ℝ) * halfNorm (f i - g)) l (𝓝 0) := by
      simpa using h.const_mul (2 : ℝ)
    have hnorm : Tendsto
        (fun i => ‖(f i : Lp ℝ 1 μ) - (g : Lp ℝ 1 μ)‖) l (𝓝 0) := by
      apply hmul.congr'
      filter_upwards [] with i
      rw [halfNorm_sub]
      ring
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  · intro h
    have hsub : Tendsto (fun i => f i - g) l (𝓝 (0 : TangentL1 μ)) := by
      have hsub' := h.sub
        (tendsto_const_nhds : Tendsto (fun _ : α => g) l (𝓝 g))
      simpa only [sub_self] using hsub'
    have hnorm : Tendsto (fun i => ‖(f i - g : TangentL1 μ)‖) l (𝓝 0) := by
      simpa only [norm_zero] using hsub.norm
    have hhalf : Tendsto (fun i => ‖(f i - g : TangentL1 μ)‖ / 2) l (𝓝 0) := by
      simpa only [zero_div] using hnorm.div_const (2 : ℝ)
    simpa [halfNorm] using hhalf

/-- The score direction represented in the centered tangent space. -/
def ofDerivative (v : Lp ℝ 1 μ) (hv : L1.integralCLM v = 0) : TangentL1 μ :=
  ⟨v, hv⟩

@[simp] theorem ofDerivative_coe (v : Lp ℝ 1 μ) (hv : L1.integralCLM v = 0) :
    ((ofDerivative v hv : TangentL1 μ) : Lp ℝ 1 μ) = v := rfl

end TangentL1

namespace CentralL1DensityModel

variable {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)

/-! ### The central derivative as a manuscript tangent -/

/-- The central `L¹` derivative is a centered density perturbation relative to
the dominating measure.

The derivative is represented relative to `μ`, so its zero-integral condition
is exactly the defining constraint of `TangentL1 μ`.  Its half norm is the
corresponding half `L¹(P₀)` norm of the score perturbation.  This is the
narrow interface used by the privacy profile lower-bound layer; it does not
assert that all centered tangents arise from the model. -/
def derivativeTangent (h : E p) : TangentL1 μ :=
  TangentL1.ofDerivative (M.derivative h) (M.derivative_centered h)

@[simp] theorem derivativeTangent_coe (h : E p) :
    ((M.derivativeTangent h : TangentL1 μ) : Lp ℝ 1 μ) = M.derivative h := rfl

@[simp] theorem derivativeTangent_zero :
    M.derivativeTangent (0 : E p) = 0 := by
  apply Subtype.ext
  change M.derivative (0 : E p) = 0
  simp

theorem derivativeTangent_add (h₁ h₂ : E p) :
    M.derivativeTangent (h₁ + h₂) =
      M.derivativeTangent h₁ + M.derivativeTangent h₂ := by
  apply Subtype.ext
  change M.derivative (h₁ + h₂) = M.derivative h₁ + M.derivative h₂
  exact M.derivative.map_add h₁ h₂

theorem derivativeTangent_smul (a : ℝ) (h : E p) :
    M.derivativeTangent (a • h) = a • M.derivativeTangent h := by
  apply Subtype.ext
  change M.derivative (a • h) = a • M.derivative h
  exact M.derivative.map_smul a h

theorem derivativeTangent_halfNorm (h : E p) :
    TangentL1.halfNorm (M.derivativeTangent h) =
      (∫ x, ‖⟪M.score x, h⟫‖
        ∂(μ.withDensity fun x => M.density M.center x)) / 2 := by
  change ‖M.derivative h‖ / 2 = _
  rw [M.norm_derivative h]

/-- The directional TV derivative is the half-norm of the central tangent.

This packages the exact normalization `‖f‖₁/2` used by the DP profile and
keeps the conclusion at the level justified by the central `L¹` expansion. -/
theorem probabilityTV_directional_ratio_eq_tangent_halfNorm (h : E p) :
    Tendsto (fun t : ℝ =>
      (probabilityTV
        (μ.withDensity fun x => M.density (localParameterLine
          ⟨M.center, M.center_mem⟩ h t).val x)
        (μ.withDensity fun x => M.density M.center x)).toReal / |t|)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (TangentL1.halfNorm (M.derivativeTangent h))) := by
  rw [M.derivativeTangent_halfNorm h]
  exact M.probabilityTV_directional_ratio h

/-- The central `L¹` expansion also gives finite-TV convergence at the center
along every local parameter line, on the punctured neighborhood used for the
directional derivative. -/
theorem probabilityTV_parameterLine_tendsto_zero (h : E p) :
    Tendsto (fun t : ℝ =>
      probabilityTV
        (μ.withDensity fun x => M.density (localParameterLine
          ⟨M.center, M.center_mem⟩ h t).val x)
        (μ.withDensity fun x => M.density M.center x))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let F : ℝ → ℝ := fun t =>
    (probabilityTV
      (μ.withDensity fun x => M.density (localParameterLine
        ⟨M.center, M.center_mem⟩ h t).val x)
      (μ.withDensity fun x => M.density M.center x)).toReal
  have hratio : Tendsto (fun t : ℝ => F t / |t|) (𝓝[≠] (0 : ℝ))
      (𝓝 (TangentL1.halfNorm (M.derivativeTangent h))) := by
    simpa [F] using M.probabilityTV_directional_ratio_eq_tangent_halfNorm h
  have habs : Tendsto (fun t : ℝ => |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [abs_zero] using
      (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun t : ℝ => (F t / |t|) * |t|)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hratio.mul habs
  have hF : Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := by simpa using ht
    dsimp [F]
    field_simp [abs_ne_zero.mpr ht']
  rw [← ENNReal.tendsto_toReal_iff
    (fun t => ne_top_of_le_ne_top ENNReal.one_ne_top
      (probabilityTV_le_one _ _)) (by simp)]
  simpa [F] using hF

/-- The local pair-TV limit uses the tangent distance between both inputs,
with the manuscript's factor one-half retained. -/
theorem probabilityTV_pair_directional_ratio_eq_tangent_halfNorm (h k : E p) :
    Tendsto (fun t : ℝ =>
      (probabilityTV
        (μ.withDensity fun x => M.density (localParameterLine
          ⟨M.center, M.center_mem⟩ h t).val x)
        (μ.withDensity fun x => M.density (localParameterLine
          ⟨M.center, M.center_mem⟩ k t).val x)).toReal / |t|)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (TangentL1.halfNorm (M.derivativeTangent h - M.derivativeTangent k))) := by
  simpa only [TangentL1.halfNorm_sub, derivativeTangent_coe, map_sub] using
    M.probabilityTV_pair_directional_ratio h k

end CentralL1DensityModel
end FormalDP
end

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Ordinary L¹ coordinates for the manuscript half-L¹ tangent metric. -/
def halfTangentCoordinate (g : X → ℝ) (hg : Integrable g μ)
    (hmean : ∫ x, g x ∂μ = 0) : TangentL1 μ :=
  (1 / 2 : ℝ) • TangentL1.ofDerivative (hg.toL1 g) (by
    rw [← L1.integral_eq, ← MeasureTheory.integral_eq g hg, hmean])

/-- The factor one-half is part of the coordinate, so profile distances
are exactly the required half-L¹ distances between raw directions. -/
theorem halfTangentCoordinate_dist
    (g k : X → ℝ) (hg : Integrable g μ) (hk : Integrable k μ)
    (hgm : ∫ x, g x ∂μ = 0) (hkm : ∫ x, k x ∂μ = 0) :
    dist (halfTangentCoordinate g hg hgm) (halfTangentCoordinate k hk hkm) =
      (∫ x, ‖g x - k x‖ ∂μ) / 2 := by
  rw [dist_eq_norm]
  change ‖(1 / 2 : ℝ) • hg.toL1 g - (1 / 2 : ℝ) • hk.toL1 k‖ = _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  rw [← dist_eq_norm, ← integral_norm_sub_eq_toL1_dist g k hg hk]
  norm_num
  ring

/-- Actual tangent probability laws have the profile distance of the
half-L¹ coordinates, even when each direction has a different bound. -/
theorem tangentProbabilityLaw_scaledTV_tendsto_dist
    [IsProbabilityMeasure μ] {g k : X → ℝ} {B C : ℝ} {τ : ℕ → ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hgB : ∀ x, |g x| ≤ B)
    (hkC : ∀ x, |k x| ≤ C) (hg : Measurable g) (hk : Measurable k)
    (hgi : Integrable g μ) (hki : Integrable k μ)
    (hgm : ∫ x, g x ∂μ = 0) (hkm : ∫ x, k x ∂μ = 0)
    (hτ : Tendsto τ atTop atTop) :
    Tendsto (fun n => τ n * (probabilityTV
      (tangentProbabilityLaw μ B g τ hB hgB hg hgi hgm n : Measure X)
      (tangentProbabilityLaw μ C k τ hC hkC hk hki hkm n : Measure X)).toReal)
      atTop (𝓝 (dist (halfTangentCoordinate g hgi hgm)
        (halfTangentCoordinate k hki hkm))) := by
  rw [halfTangentCoordinate_dist]
  exact tangentPair_tv_scaled_tendsto hB hC hgB hkC hg hk hgi hki hgm hkm hτ
end FormalDP

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP.CentralL1DensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)

theorem scoreDirection_integrable (h : E p) :
    Integrable (fun x => ⟪M.score x, h⟫)
      (μ.withDensity fun x => M.density M.center x) := by
  exact (M.score_integrable.inner_const (𝕜 := ℝ) h).integrable (by norm_num)

theorem scoreDirection_integral_zero (h : E p) :
    (∫ x, ⟪M.score x, h⟫ ∂(μ.withDensity fun x => M.density M.center x)) = 0 := by
  have hi := M.score_integrable.integrable (by norm_num)
  have he : (fun x => ⟪M.score x, h⟫) = (fun x => ⟪h, M.score x⟫) := by
    funext x
    exact real_inner_comm _ _
  rw [he, integral_inner hi h, M.score_centered]
  simp

/-- Score slice in ordinary L¹ coordinates for the manuscript half-L¹ metric. -/
def scoreHalfTangentCoordinate (h : E p) :
    TangentL1 (μ.withDensity fun x => M.density M.center x) :=
  halfTangentCoordinate (fun x => ⟪M.score x, h⟫)
    (M.scoreDirection_integrable h) (M.scoreDirection_integral_zero h)

/-- Actual model-to-tangent TV converges to the exact ambient profile distance. -/
theorem probabilityTV_tangentLaw_scaled_tendsto_coordinate_dist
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
      atTop (𝓝 (dist (M.scoreHalfTangentCoordinate h)
        (halfTangentCoordinate g hgi hmean))) := by
  rw [scoreHalfTangentCoordinate, halfTangentCoordinate_dist]
  exact M.probabilityTV_tangentLaw_scaled_tendsto h g B τ hB hbound hg hgi hmean hτ
end FormalDP.CentralL1DensityModel

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

local instance tangentDenseFactOneLeOne : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
local instance tangentDenseFactOneNeTop : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

def centeredProjection (f : Lp ℝ 1 μ) : TangentL1 μ :=
  TangentL1.ofDerivative
    (f - Lp.const 1 μ (L1.integralCLM f)) (by
      rw [map_sub]
      have hc : L1.integralCLM ((Lp.const 1 μ) (1 : ℝ)) = 1 := by
        rw [← L1.integral_eq]
        rw [L1.integral_eq_setToL1]
        rw [← indicatorConstLp_univ]
        rw [L1.setToL1_const]
        simp [weightedSMul_apply]
      have hc' (c : ℝ) : L1.integralCLM ((Lp.const 1 μ) c) = c := by
        rw [← L1.integral_eq]
        rw [L1.integral_eq_setToL1]
        rw [← indicatorConstLp_univ]
        rw [L1.setToL1_const]
        simp [weightedSMul_apply]
      rw [hc']
      simp)

@[simp] theorem centeredProjection_coe (f : Lp ℝ 1 μ) :
    ((centeredProjection f : TangentL1 μ) : Lp ℝ 1 μ) =
      f - Lp.const 1 μ (L1.integralCLM f) := rfl

@[simp] theorem centeredProjection_on_tangent (f : TangentL1 μ) :
    centeredProjection (f : Lp ℝ 1 μ) = f := by
  apply Subtype.ext
  change (f : Lp ℝ 1 μ) - Lp.const 1 μ (L1.integralCLM (f : Lp ℝ 1 μ)) = (f : Lp ℝ 1 μ)
  rw [sub_eq_self]
  have hf : L1.integralCLM (f : Lp ℝ 1 μ) = 0 := f.property
  rw [hf]
  simp

theorem centeredProjection_dist_le (f : Lp ℝ 1 μ) (g : TangentL1 μ) :
    dist (centeredProjection f) g ≤ 2 * dist f (g : Lp ℝ 1 μ) := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖f - Lp.const 1 μ (L1.integralCLM f) - (g : Lp ℝ 1 μ)‖ ≤
    2 * ‖f - (g : Lp ℝ 1 μ)‖
  have hc : ‖Lp.const 1 μ (1 : ℝ)‖ = 1 := by
    rw [Lp.norm_const 1 μ 1 (by norm_num)]
    simp
  have hi : ‖L1.integralCLM (f - (g : Lp ℝ 1 μ))‖ ≤
      ‖f - (g : Lp ℝ 1 μ)‖ := by
    have h := L1.norm_integral_le (f - (g : Lp ℝ 1 μ))
    simpa only [L1.integral_eq] using h
  calc
    ‖f - Lp.const 1 μ (L1.integralCLM f) - (g : Lp ℝ 1 μ)‖ =
        ‖(f - (g : Lp ℝ 1 μ)) -
          Lp.const 1 μ (L1.integralCLM (f - (g : Lp ℝ 1 μ)))‖ := by
      congr 1
      have hI : L1.integralCLM (f - (g : Lp ℝ 1 μ)) =
          L1.integralCLM f - L1.integralCLM (g : Lp ℝ 1 μ) :=
        map_sub (L1.integralCLM) f (g : Lp ℝ 1 μ)
      rw [hI]
      have hg : L1.integralCLM (g : Lp ℝ 1 μ) = 0 := TangentL1.integral_zero g
      rw [hg]
      simp
      abel
    _ ≤ ‖f - (g : Lp ℝ 1 μ)‖ +
        ‖Lp.const 1 μ (L1.integralCLM (f - (g : Lp ℝ 1 μ)))‖ :=
      norm_sub_le _ _
    _ = ‖f - (g : Lp ℝ 1 μ)‖ +
        ‖L1.integralCLM (f - (g : Lp ℝ 1 μ))‖ := by
      rw [Lp.norm_const 1 μ _ (by norm_num)]
      simp
    _ ≤ 2 * ‖f - (g : Lp ℝ 1 μ)‖ := by linarith

def centeredSimpleRep (s : Lp.simpleFunc ℝ 1 μ) : X → ℝ :=
  fun x => Lp.simpleFunc.toSimpleFunc s x - L1.integralCLM (s : Lp ℝ 1 μ)

theorem centeredSimpleRep_measurable (s : Lp.simpleFunc ℝ 1 μ) :
    Measurable (centeredSimpleRep (μ := μ) s) :=
  (Lp.simpleFunc.toSimpleFunc s).measurable.sub measurable_const

theorem centeredSimpleRep_bounded (s : Lp.simpleFunc ℝ 1 μ) :
    ∃ C, ∀ x, ‖centeredSimpleRep (μ := μ) s x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Lp.simpleFunc.toSimpleFunc s).exists_forall_norm_le
  refine ⟨C + ‖L1.integralCLM (s : Lp ℝ 1 μ)‖, fun x => ?_⟩
  dsimp [centeredSimpleRep]
  exact (norm_sub_le _ _).trans (add_le_add (hC x) (le_refl _))

theorem centeredSimpleRep_memLp (s : Lp.simpleFunc ℝ 1 μ) :
    MemLp (centeredSimpleRep (μ := μ) s) 1 μ :=
  (Lp.simpleFunc.memLp s).sub (memLp_const (L1.integralCLM (s : Lp ℝ 1 μ)))

theorem centeredSimple_integral_eq (s : Lp.simpleFunc ℝ 1 μ) :
    L1.integralCLM (s : Lp ℝ 1 μ) =
      ∫ x, Lp.simpleFunc.toSimpleFunc s x ∂μ := by
  rw [← L1.integral_eq]
  rw [L1.SimpleFunc.integral_L1_eq_integral]
  rw [L1.SimpleFunc.integral_eq_integral]
  exact SimpleFunc.integral_eq_integral _
    (Lp.simpleFunc.toSimpleFunc s).integrable_of_isFiniteMeasure

theorem centeredSimpleRep_integral_zero (s : Lp.simpleFunc ℝ 1 μ) :
    ∫ x, centeredSimpleRep (μ := μ) s x ∂μ = 0 := by
  change (∫ x, Lp.simpleFunc.toSimpleFunc s x -
      L1.integralCLM (s : Lp ℝ 1 μ) ∂μ) = 0
  rw [integral_sub (Lp.simpleFunc.toSimpleFunc s).integrable_of_isFiniteMeasure
    (integrable_const (L1.integralCLM (s : Lp ℝ 1 μ)))]
  rw [integral_const, probReal_univ]
  rw [centeredSimple_integral_eq]
  ring

def centeredSimple (s : Lp.simpleFunc ℝ 1 μ) : TangentL1 μ :=
  centeredProjection (s : Lp ℝ 1 μ)

theorem dense_centeredSimpleRange :
    Dense (Set.range (centeredSimple (μ := μ))) := by
  apply Metric.dense_iff.mpr
  intro f r hr
  have hsimp : Dense (Lp.simpleFunc ℝ 1 μ : Set (Lp ℝ 1 μ)) :=
    Lp.simpleFunc.dense (E := ℝ) (p := (1 : ℝ≥0∞)) (μ := μ) (by norm_num)
  obtain ⟨y, hyball, hyS⟩ :=
    (Metric.dense_iff.mp hsimp (f : Lp ℝ 1 μ) (r / 2) (by linarith))
  let s : Lp.simpleFunc ℝ 1 μ := ⟨y, hyS⟩
  refine ⟨centeredSimple s, ?_, ⟨s, rfl⟩⟩
  have hd := centeredProjection_dist_le (s : Lp ℝ 1 μ) f
  have hyball' : dist (s : Lp ℝ 1 μ) (f : Lp ℝ 1 μ) < r / 2 := by
    simpa [s, dist_comm] using hyball
  have htwo : 2 * dist (s : Lp ℝ 1 μ) (f : Lp ℝ 1 μ) < r := by
    nlinarith
  exact hd.trans_lt htwo

theorem exists_countable_dense_centeredSimple
    [IsSeparable μ] :
    ∃ D : Set (TangentL1 μ),
      D ⊆ Set.range (centeredSimple (μ := μ)) ∧ D.Countable ∧ Dense D := by
  exact dense_centeredSimpleRange.exists_countable_dense_subset

theorem centeredSimpleRep_toLp (s : Lp.simpleFunc ℝ 1 μ) :
      MemLp.toLp (centeredSimpleRep (μ := μ) s)
      (centeredSimpleRep_memLp (μ := μ) s) =
      ((centeredProjection (s : Lp ℝ 1 μ) : TangentL1 μ) : Lp ℝ 1 μ) := by
  let hmem : MemLp
      (fun x => Lp.simpleFunc.toSimpleFunc s x -
        L1.integralCLM (s : Lp ℝ 1 μ)) 1 μ :=
    (Lp.simpleFunc.memLp s).sub
      (memLp_const (L1.integralCLM (s : Lp ℝ 1 μ)))
  have heq : MemLp.toLp
      (fun x => Lp.simpleFunc.toSimpleFunc s x -
        L1.integralCLM (s : Lp ℝ 1 μ)) hmem =
      ((centeredProjection (s : Lp ℝ 1 μ) : TangentL1 μ) : Lp ℝ 1 μ) := by
    let hf : MemLp (Lp.simpleFunc.toSimpleFunc s : X → ℝ) 1 μ :=
      Lp.simpleFunc.memLp s
    let hg : MemLp (fun _ : X => L1.integralCLM (s : Lp ℝ 1 μ)) 1 μ :=
      memLp_const (L1.integralCLM (s : Lp ℝ 1 μ))
    have hsub := MemLp.toLp_sub
      (f := (Lp.simpleFunc.toSimpleFunc s : X → ℝ))
      (g := fun _ : X => L1.integralCLM (s : Lp ℝ 1 μ))
      (hf := hf) (hg := hg)
    calc
      MemLp.toLp (fun x => Lp.simpleFunc.toSimpleFunc s x -
          L1.integralCLM (s : Lp ℝ 1 μ)) hmem =
          MemLp.toLp ((Lp.simpleFunc.toSimpleFunc s : X → ℝ) -
            (fun _ => L1.integralCLM (s : Lp ℝ 1 μ))) (hf.sub hg) := by
        apply (MemLp.toLp_eq_toLp_iff hmem (hf.sub hg)).2
        exact Eventually.of_forall (fun x => rfl)
      _ = MemLp.toLp (Lp.simpleFunc.toSimpleFunc s) hf -
          MemLp.toLp (fun _ : X => L1.integralCLM (s : Lp ℝ 1 μ)) hg := hsub
      _ = ((centeredProjection (s : Lp ℝ 1 μ) : TangentL1 μ) : Lp ℝ 1 μ) := by
        have hs : MemLp.toLp (Lp.simpleFunc.toSimpleFunc s) hf =
            (s : Lp ℝ 1 μ) := by
          have hf' : hf = Lp.simpleFunc.memLp s := Subsingleton.elim _ _
          rw [hf']
          exact congrArg (fun q : Lp.simpleFunc ℝ 1 μ =>
            (q : Lp ℝ 1 μ)) (Lp.simpleFunc.toLp_toSimpleFunc s)
        have hc : MemLp.toLp
            (fun _ : X => L1.integralCLM (s : Lp ℝ 1 μ)) hg =
            Lp.const 1 μ (L1.integralCLM (s : Lp ℝ 1 μ)) := by
          convert MemLp.toLp_const
            (p := (1 : ℝ≥0∞)) (μ := μ)
            (L1.integralCLM (s : Lp ℝ 1 μ)) using 1
        rw [hs, hc, centeredProjection_coe]
  exact heq

theorem centeredSimple_actual_rep (s : Lp.simpleFunc ℝ 1 μ) :
    ∃ g : X → ℝ, Measurable g ∧
      (∃ C, ∀ x, ‖g x‖ ≤ C) ∧
      (∃ hg : MemLp g 1 μ,
        MemLp.toLp g hg =
          ((centeredSimple s : TangentL1 μ) : Lp ℝ 1 μ) ∧
        (∫ x, g x ∂μ) = 0) := by
  refine ⟨centeredSimpleRep (μ := μ) s,
    centeredSimpleRep_measurable (μ := μ) s,
    centeredSimpleRep_bounded (μ := μ) s,
    ?_⟩
  refine ⟨centeredSimpleRep_memLp (μ := μ) s, ?_, ?_⟩
  · exact centeredSimpleRep_toLp (μ := μ) s
  · exact centeredSimpleRep_integral_zero (μ := μ) s

theorem exists_countable_dense_actual_centered
    [IsSeparable μ] :
    ∃ D : Set (TangentL1 μ), D.Countable ∧ Dense D ∧
      (∀ f ∈ D, ∃ g : X → ℝ, Measurable g ∧
        (∃ C, ∀ x, ‖g x‖ ≤ C) ∧
        (∃ hg : MemLp g 1 μ, MemLp.toLp g hg =
          ((f : TangentL1 μ) : Lp ℝ 1 μ) ∧ (∫ x, g x ∂μ) = 0)) := by
  obtain ⟨D, hDsub, hDcount, hDdense⟩ :=
    exists_countable_dense_centeredSimple (μ := μ)
  refine ⟨D, hDcount, hDdense, ?_⟩
  intro f hf
  rcases hDsub hf with ⟨s, hs⟩
  have hfs : f = centeredSimple s := hs.symm
  subst f
  rcases centeredSimple_actual_rep (μ := μ) s with
    ⟨g, hgmeas, hgbound, hglp, hglpeq, hgintegral⟩
  exact ⟨g, hgmeas, hgbound, ⟨hglp, hglpeq, hgintegral⟩⟩

theorem exists_countable_dense_actual_half_centered
    [StandardBorelSpace X] :
    ∃ D : Set (TangentL1 μ), D.Countable ∧ Dense D ∧
      (∀ f ∈ D, ∃ g : X → ℝ, Measurable g ∧
        (∃ C, ∀ x, ‖g x‖ ≤ C) ∧
        (∃ hg : MemLp g 1 μ,
          ∃ hmean : (∫ x, g x ∂μ) = 0,
          MemLp.toLp g hg =
            (2 : ℝ) • ((f : TangentL1 μ) : Lp ℝ 1 μ) ∧
          halfTangentCoordinate g (hg.integrable (by norm_num))
              hmean = f)) := by
  obtain ⟨D, hDcount, hDdense, hDrep⟩ :=
    exists_countable_dense_actual_centered (μ := μ)
  refine ⟨D, hDcount, hDdense, ?_⟩
  intro f hf
  rcases hDrep f hf with ⟨g₀, hg₀meas, hg₀bound, ⟨hg₀, htoLp₀, hmean₀⟩⟩
  let g : X → ℝ := fun x => (2 : ℝ) * g₀ x
  have hgmeas : Measurable g := by
    exact measurable_const.mul hg₀meas
  have hgbound : ∃ C, ∀ x, ‖g x‖ ≤ C := by
    rcases hg₀bound with ⟨C, hC⟩
    refine ⟨2 * C, ?_⟩
    intro x
    dsimp [g]
    rw [abs_mul]
    calc
      |(2 : ℝ)| * |g₀ x| ≤ |(2 : ℝ)| * C :=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hC x)
          (abs_nonneg _)
      _ = 2 * C := by norm_num
  have hg : MemLp g 1 μ := by
    convert hg₀.const_smul (2 : ℝ) using 1 <;>
      ext x <;> simp [g, smul_eq_mul]
  have hmean : (∫ x, g x ∂μ) = 0 := by
    dsimp [g]
    rw [integral_const_mul, hmean₀]
    simp
  have htoLp : MemLp.toLp g hg =
      (2 : ℝ) • ((f : TangentL1 μ) : Lp ℝ 1 μ) := by
    calc
      MemLp.toLp g hg =
          MemLp.toLp ((2 : ℝ) • g₀) (hg₀.const_smul (2 : ℝ)) := by
        apply (MemLp.toLp_eq_toLp_iff hg (hg₀.const_smul (2 : ℝ))).2
        filter_upwards [] with x
        simp [g]
      _ = (2 : ℝ) • MemLp.toLp g₀ hg₀ := by
        exact MemLp.toLp_const_smul (μ := μ) (p := (1 : ℝ≥0∞))
          (f := g₀) (2 : ℝ) hg₀
      _ = (2 : ℝ) • ((f : TangentL1 μ) : Lp ℝ 1 μ) := by rw [htoLp₀]
  refine ⟨g, hgmeas, hgbound, ⟨hg, hmean, htoLp, ?_⟩⟩
  apply Subtype.ext
  rw [halfTangentCoordinate]
  change (1 / 2 : ℝ) • (hg.integrable (by norm_num)).toL1 g =
    (f : Lp ℝ 1 μ)
  have htoL1 : (hg.integrable (by norm_num)).toL1 g = MemLp.toLp g hg := by
    unfold Integrable.toL1
    congr
  rw [htoL1]
  rw [htoLp, smul_smul]
  norm_num

end FormalDP

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem halfTangentCoordinate_norm (g : X → ℝ) (hg : Integrable g μ)
    (hm : ∫ x, g x ∂μ = 0) :
    ‖halfTangentCoordinate g hg hm‖ = (∫ x, ‖g x‖ ∂μ) / 2 := by
  have hz : halfTangentCoordinate (fun _ : X => (0 : ℝ))
      (integrable_zero X ℝ μ) (by simp) = 0 := by
    apply Subtype.ext
    simp only [halfTangentCoordinate]
    change (1/2 : ℝ) • (integrable_zero X ℝ μ).toL1 (fun _ => 0) = 0
    unfold Integrable.toL1
    simp only [show (fun _ : X => (0 : ℝ)) = (0 : X → ℝ) from rfl,
      MemLp.toLp_zero, smul_zero]
  have he := halfTangentCoordinate_dist g (fun _ => (0 : ℝ)) hg
    (integrable_zero X ℝ μ) hm (by simp)
  simpa only [hz, dist_zero_right, sub_zero] using he
namespace CentralL1DensityModel
variable {p : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
theorem scoreHalfTangentCoordinate_norm (h : E p) :
    ‖M.scoreHalfTangentCoordinate h‖ =
      (∫ x, |⟪M.score x, h⟫| ∂(μ.withDensity fun x => M.density M.center x)) / 2 := by
  simpa only [scoreHalfTangentCoordinate, Real.norm_eq_abs] using
    halfTangentCoordinate_norm (fun x => ⟪M.score x, h⟫)
      (M.scoreDirection_integrable h) (M.scoreDirection_integral_zero h)
end CentralL1DensityModel
end FormalDP
