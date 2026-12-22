import FormalDP.Statistics.DensityModels.CentralL1FromDQM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# DQM at a single center

The DP manuscript's `ass:dqm-regularity` requires differentiability only at
the distinguished center. Laws and square roots are represented throughout
the open domain; no off-center score or differentiability is assumed.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- A dominated family with DQM at one center, without neighborhood DQM. -/
structure CentralDQMDensityModel (μ : Measure X) (U : Set (E p)) where
  center : E p
  center_mem : center ∈ U
  open_domain : IsOpen U
  density : E p → X → ℝ≥0
  measurable_density : ∀ θ : U, AEMeasurable (density θ.val) μ
  probability : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x)
  score : Score (μ.withDensity fun x => density center x) p
  sqrtDensityMap : E p → Lp ℝ 2 μ
  sqrtDensityMap_eq : ∀ θ : U, sqrtDensityMap θ.val =ᵐ[μ]
    fun x => Real.sqrt (density θ.val x : ℝ)
  derivative : E p →L[ℝ] Lp ℝ 2 μ
  dqm : HasFDerivAt sqrtDensityMap derivative center
  derivative_eq : ∀ h : E p, derivative h =ᵐ[μ]
    fun x => (1 / 2 : ℝ) * ⟪score.toFun x, h⟫ * Real.sqrt (density center x : ℝ)

namespace CentralDQMDensityModel
variable {U : Set (E p)} (M : CentralDQMDensityModel μ U)

/-- The distinguished center as a point of the original parameter domain. -/
abbrev centerPoint : U := ⟨M.center, M.center_mem⟩

instance probabilityAt (θ : U) :
    IsProbabilityMeasure (μ.withDensity fun x => M.density θ.val x) := M.probability θ

instance centerProbability :
    IsProbabilityMeasure (μ.withDensity fun x => M.density M.center x) :=
  M.probability M.centerPoint

theorem remainder_isLittleO :
    (fun h => M.sqrtDensityMap (M.center + h) - M.sqrtDensityMap M.center -
      M.derivative h) =o[𝓝 0] (fun h : E p => h) :=
  hasFDerivAt_iff_isLittleO_nhds_zero.mp M.dqm

theorem derivative_unique (A : E p →L[ℝ] Lp ℝ 2 μ)
    (hA : HasFDerivAt M.sqrtDensityMap A M.center) : A = M.derivative :=
  hA.unique M.dqm

theorem derivative_norm_sq (h : E p) :
    ‖M.derivative h‖ ^ 2 = (1 / 4 : ℝ) * ⟪h, fisherInformation M.score h⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, fisherInformation_quadratic,
    integral_withDensity_eq_integral_smul₀ (M.measurable_density ⟨M.center, M.center_mem⟩),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [M.derivative_eq h] with x hx
  rw [hx]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, NNReal.smul_def,
    smul_eq_mul]
  have hs := Real.sq_sqrt (NNReal.coe_nonneg (M.density M.center x))
  simp only [mul_pow, hs]
  ring

theorem sqrtDensity_norm_sq (θ : U) : ‖M.sqrtDensityMap θ.val‖ ^ 2 = 1 := by
  have hi := integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)
    (fun _ : X => (1 : ℝ))
  have hmass : (∫ x, (M.density θ.val x : ℝ) ∂μ) = 1 := by
    simpa [NNReal.smul_def] using hi.symm
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hmass]
  apply integral_congr_ae
  filter_upwards [M.sqrtDensityMap_eq θ] with x hx
  rw [hx]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (NNReal.coe_nonneg _)

/-- Squaring the actual L² roots defines the density map even away from the center. -/
def densityL1Map (θ : E p) : Lp ℝ 1 μ :=
  l2MultiplyL1 (M.sqrtDensityMap θ) (M.sqrtDensityMap θ)

def densityL1Derivative : E p →L[ℝ] Lp ℝ 1 μ :=
  l2MultiplyL1.precompR (E p) (M.sqrtDensityMap M.center) M.derivative +
    l2MultiplyL1.precompL (E p) M.derivative (M.sqrtDensityMap M.center)

theorem densityL1Map_coe (θ : U) :
    M.densityL1Map θ.val =ᵐ[μ] fun x => (M.density θ.val x : ℝ) := by
  filter_upwards [l2MultiplyL1_coe (M.sqrtDensityMap θ.val) (M.sqrtDensityMap θ.val),
    M.sqrtDensityMap_eq θ] with x hx hs
  change l2MultiplyL1 (M.sqrtDensityMap θ.val) (M.sqrtDensityMap θ.val) x = _
  rw [hx, hs, ← pow_two, Real.sq_sqrt (NNReal.coe_nonneg _)]

theorem densityL1Map_hasFDerivAt :
    HasFDerivAt M.densityL1Map M.densityL1Derivative M.center :=
  l2MultiplyL1.hasFDerivAt_of_bilinear M.dqm M.dqm

theorem densityL1Derivative_coe (h : E p) :
    M.densityL1Derivative h =ᵐ[μ]
      fun x => (M.density M.center x : ℝ) * ⟪M.score.toFun x, h⟫ := by
  change (l2MultiplyL1 (M.sqrtDensityMap M.center) (M.derivative h) +
    l2MultiplyL1 (M.derivative h) (M.sqrtDensityMap M.center) : Lp ℝ 1 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (l2MultiplyL1 (M.sqrtDensityMap M.center) (M.derivative h))
      (l2MultiplyL1 (M.derivative h) (M.sqrtDensityMap M.center)),
    l2MultiplyL1_coe (M.sqrtDensityMap M.center) (M.derivative h),
    l2MultiplyL1_coe (M.derivative h) (M.sqrtDensityMap M.center),
    M.sqrtDensityMap_eq ⟨M.center, M.center_mem⟩, M.derivative_eq h] with x hadd hp hq hs hd
  simp only [hadd, Pi.add_apply, hp, hq, hs, hd]
  calc
    _ = (Real.sqrt (M.density M.center x : ℝ))^2 * ⟪M.score.toFun x, h⟫ := by ring
    _ = _ := by rw [Real.sq_sqrt (NNReal.coe_nonneg _)]

/-- Central DQM gives the original central L¹ model without σ-finiteness. -/
def toCentralL1 : CentralL1DensityModel μ U where
  center := M.center
  center_mem := M.center_mem
  open_domain := M.open_domain
  density := M.density
  measurable_density := M.measurable_density
  probability := M.probability
  densityMap := M.densityL1Map
  densityMap_eq := M.densityL1Map_coe
  score := M.score.toFun
  derivative := M.densityL1Derivative
  derivative_eq := M.densityL1Derivative_coe
  score_integrable := M.score.memLp.mono_exponent (by norm_num)
  score_centered := M.score.centered
  frechet_remainder := hasFDerivAt_iff_isLittleO_nhds_zero.mp M.densityL1Map_hasFDerivAt

@[simp] theorem toCentralL1_center : M.toCentralL1.center = M.center := rfl
@[simp] theorem toCentralL1_density : M.toCentralL1.density = M.density := rfl
@[simp] theorem toCentralL1_score : M.toCentralL1.score = M.score.toFun := rfl

section
variable (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ) (C : ℝ)
  (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)

/-- At every valid parameter the L¹ pairing is the actual probability expectation. -/
theorem boundedTest_density_eq (θ : U) :
    boundedTestL1 φ hφ C hC (M.densityL1Map θ.val) =
      ∫ x, φ x ∂μ.withDensity (fun x => M.density θ.val x) := by
  rw [boundedTestL1_apply, integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)]
  apply integral_congr_ae
  filter_upwards [M.densityL1Map_coe θ] with x hx
  simp only [hx, NNReal.smul_def, smul_eq_mul, mul_comm]

/-- The derivative of a bounded-test expectation is its actual score pairing. -/
theorem boundedTest_derivative_eq (h : E p) :
    (boundedTestL1 φ hφ C hC).comp (M.densityL1Derivative) h =
      ∫ x, φ x * ⟪M.score.toFun x, h⟫
        ∂μ.withDensity (fun x => M.density M.center x) := by
  rw [ContinuousLinearMap.comp_apply, boundedTestL1_apply,
    integral_withDensity_eq_integral_smul₀ (M.measurable_density ⟨M.center, M.center_mem⟩)]
  apply integral_congr_ae
  filter_upwards [M.densityL1Derivative_coe h] with x hx
  simp only [hx, NNReal.smul_def, smul_eq_mul]
  ring

/-- Fréchet differentiability of the actual probability expectation at the distinguished center.
The test is only bounded almost everywhere under the common dominating measure. -/
theorem boundedExpectation_hasFDerivAt :
    HasFDerivAt (fun t : E p => ∫ x, φ x ∂μ.withDensity (fun x => M.density t x))
      ((boundedTestL1 φ hφ C hC).comp (M.densityL1Derivative)) M.center := by
  have hd := (boundedTestL1 φ hφ C hC).hasFDerivAt.comp M.center (M.densityL1Map_hasFDerivAt)
  apply hd.congr_of_eventuallyEq
  filter_upwards [M.open_domain.mem_nhds M.center_mem] with t ht
  exact (M.boundedTest_density_eq φ hφ C hC ⟨t, ht⟩).symm

end

end CentralDQMDensityModel

/-- Probability normalization derives score centering from central DQM.
No centering condition, off-center derivative, or σ-finiteness is supplied. -/
theorem centralDQM_score_centered {U : Set (E p)} (hU : IsOpen U)
    (θ₀ : E p) (hθ₀ : θ₀ ∈ U) (density : E p → X → ℝ≥0)
    (hm : ∀ θ : U, AEMeasurable (density θ.val) μ)
    (hprob : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x))
    (F : E p → Lp ℝ 2 μ)
    (hF : ∀ θ : U, F θ.val =ᵐ[μ] fun x => Real.sqrt (density θ.val x : ℝ))
    (s : X → E p) (hs : MemLp s 2 (μ.withDensity fun x => density θ₀ x))
    (A : E p →L[ℝ] Lp ℝ 2 μ) (hA : HasFDerivAt F A θ₀)
    (hAs : ∀ h, A h =ᵐ[μ]
      fun x => (1 / 2 : ℝ) * ⟪s x, h⟫ * Real.sqrt (density θ₀ x : ℝ)) :
    (∫ x, s x ∂μ.withDensity (fun x => density θ₀ x)) = 0 := by
  letI := hprob ⟨θ₀, hθ₀⟩
  have hnorm : (fun θ => ‖F θ‖ ^ 2) =ᶠ[𝓝 θ₀] (fun _ => (1 : ℝ)) := by
    filter_upwards [hU.mem_nhds hθ₀] with θ hθ
    letI := hprob ⟨θ, hθ⟩
    have hi := integral_withDensity_eq_integral_smul₀ (hm ⟨θ, hθ⟩)
      (fun _ : X => (1 : ℝ))
    have hmass : (∫ x, (density θ x : ℝ) ∂μ) = 1 := by
      simpa [NNReal.smul_def] using hi.symm
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hmass]
    apply integral_congr_ae
    filter_upwards [hF ⟨θ, hθ⟩] with x hx
    rw [hx]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (NNReal.coe_nonneg _)
  have hz := hA.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) θ₀).congr_of_eventuallyEq hnorm)
  have horth (h : E p) : ⟪F θ₀, A h⟫ = 0 := by
    have hh := congrArg (fun L : E p →L[ℝ] ℝ => L h) hz
    simp [two_smul] at hh
    linarith
  have hint (h : E p) : (∫ x, ⟪s x, h⟫ ∂μ.withDensity (fun x => density θ₀ x)) = 0 := by
    have hh := horth h
    rw [L2.inner_def] at hh
    have he : (∫ x, ⟪F θ₀ x, A h x⟫ ∂μ) =
        (1 / 2 : ℝ) * ∫ x, ⟪s x, h⟫ ∂μ.withDensity (fun x => density θ₀ x) := by
      rw [integral_withDensity_eq_integral_smul₀ (hm ⟨θ₀, hθ₀⟩), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hF ⟨θ₀, hθ₀⟩, hAs h] with x hx hd
      rw [hx, hd, Real.inner_apply]
      simp only [NNReal.smul_def, smul_eq_mul]
      have hsqrt := Real.sq_sqrt (NNReal.coe_nonneg (density θ₀ x))
      linear_combination (1 / 2 * ⟪s x, h⟫) * hsqrt
    rw [he] at hh
    linarith
  apply ext_inner_left ℝ
  intro h
  rw [inner_zero_right, ← integral_inner (hs.integrable (by norm_num))]
  simpa only [real_inner_comm] using hint h

/-- Construct the central interface from the original square-root derivative
and L² score; centering is proved by probability normalization. -/
def CentralDQMDensityModel.ofRootDerivative {U : Set (E p)} (hU : IsOpen U)
    (θ₀ : E p) (hθ₀ : θ₀ ∈ U) (density : E p → X → ℝ≥0)
    (hm : ∀ θ : U, AEMeasurable (density θ.val) μ)
    (hprob : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x))
    (F : E p → Lp ℝ 2 μ)
    (hF : ∀ θ : U, F θ.val =ᵐ[μ] fun x => Real.sqrt (density θ.val x : ℝ))
    (s : X → E p) (hs : MemLp s 2 (μ.withDensity fun x => density θ₀ x))
    (A : E p →L[ℝ] Lp ℝ 2 μ) (hA : HasFDerivAt F A θ₀)
    (hAs : ∀ h, A h =ᵐ[μ]
      fun x => (1 / 2 : ℝ) * ⟪s x, h⟫ * Real.sqrt (density θ₀ x : ℝ)) :
    CentralDQMDensityModel μ U where
  center := θ₀
  center_mem := hθ₀
  open_domain := hU
  density := density
  measurable_density := hm
  probability := hprob
  score := ⟨s, hs, centralDQM_score_centered hU θ₀ hθ₀ density hm hprob F hF s hs A hA hAs⟩
  sqrtDensityMap := F
  sqrtDensityMap_eq := hF
  derivative := A
  dqm := hA
  derivative_eq := hAs

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Forget off-center regularity while preserving the whole statistical family. -/
def toCentralDQM (θ₀ : U) : CentralDQMDensityModel μ U where
  center := θ₀.val
  center_mem := θ₀.property
  open_domain := M.open_domain
  density := M.density
  measurable_density := M.measurable_density
  probability := M.probability
  score := M.score θ₀
  sqrtDensityMap := M.sqrtDensityMap
  sqrtDensityMap_eq := M.sqrtDensityMap_eq
  derivative := M.derivative θ₀
  dqm := M.dqm θ₀
  derivative_eq := M.derivative_eq θ₀

@[simp] theorem toCentralDQM_density (θ₀ : U) :
    (M.toCentralDQM θ₀).density = M.density := rfl

@[simp] theorem toCentralDQM_score (θ₀ : U) :
    (M.toCentralDQM θ₀).score = M.score θ₀ := rfl

@[simp] theorem toCentralDQM_toCentralL1 (θ₀ : U) :
    (M.toCentralDQM θ₀).toCentralL1 = M.toCentralL1 θ₀ := rfl

end DQMDensityModel
end FormalDP

/-! Center-only parameter pullbacks of actual DQM models. -/

namespace FormalDP
namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p r : ℕ}
  {U : Set (E p)} {V : Set (E r)} (M : DQMDensityModel μ U)
  (f : E r → E p) (hf : Set.MapsTo f V U)
  (θ₀ : E r) (hθ₀ : θ₀ ∈ V) (B : E r →L[ℝ] E p)
  (hB : HasFDerivAt f B θ₀)

/-- A parameter map differentiable only at its center pulls back the actual
DQM experiment to a central DQM model, retaining every law on the domain. -/
def centralSubmodel (hV : IsOpen V) : CentralDQMDensityModel μ V where
  center := θ₀
  center_mem := hθ₀
  open_domain := hV
  density := fun θ => M.density (f θ)
  measurable_density := fun θ => M.measurable_density ⟨f θ.val, hf θ.property⟩
  probability := fun θ => M.probability ⟨f θ.val, hf θ.property⟩
  score := {
    toFun := fun x => B.adjoint ((M.score ⟨f θ₀, hf hθ₀⟩).toFun x)
    memLp := (M.score ⟨f θ₀, hf hθ₀⟩).memLp.continuousLinearMap_comp _
    centered := by
      rw [B.adjoint.integral_comp_comm
        ((M.score ⟨f θ₀, hf hθ₀⟩).memLp.integrable (by norm_num))]
      rw [(M.score ⟨f θ₀, hf hθ₀⟩).centered, map_zero] }
  sqrtDensityMap := M.sqrtDensityMap ∘ f
  sqrtDensityMap_eq := fun θ => M.sqrtDensityMap_eq ⟨f θ.val, hf θ.property⟩
  derivative := (M.derivative ⟨f θ₀, hf hθ₀⟩).comp B
  dqm := (M.dqm ⟨f θ₀, hf hθ₀⟩).comp θ₀ hB
  derivative_eq := fun h => by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using
      M.derivative_eq ⟨f θ₀, hf hθ₀⟩ (B h)

/-- The center-only pullback retains the original probability law. -/
theorem centralSubmodel_law (hV : IsOpen V) (θ : V) :
    μ.withDensity (fun x => (M.centralSubmodel f hf θ₀ hθ₀ B hB hV).density θ.val x) =
      μ.withDensity (fun x => M.density (f θ.val) x) := rfl

/-- Fisher quadratic forms require only the derivative at the chosen center. -/
theorem centralSubmodel_fisher_quadratic (hV : IsOpen V) (h : E r) :
    ⟪h, fisherInformation (M.centralSubmodel f hf θ₀ hθ₀ B hB hV).score h⟫ =
      ⟪B h, fisherInformation (M.score ⟨f θ₀, hf hθ₀⟩) (B h)⟫ := by
  rw [fisherInformation_quadratic, fisherInformation_quadratic]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [centralSubmodel, ContinuousLinearMap.adjoint_inner_left]

/-- The actual central Fisher operator is the derivative congruence. -/
theorem centralSubmodel_fisher (hV : IsOpen V) :
    fisherInformation (M.centralSubmodel f hf θ₀ hθ₀ B hB hV).score =
      B.adjoint.comp ((fisherInformation (M.score ⟨f θ₀, hf hθ₀⟩)).comp B) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _) ?_
  · intro h
    rw [centralSubmodel_fisher_quadratic]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  · simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      fisherInformation_selfAdjoint, ContinuousLinearMap.comp_assoc]
end DQMDensityModel
end FormalDP


/-! Root differentiability produces the actual score, including its zero-density support.
This supplies the DQM interface implicit in `ass:compact-general-model`. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- Quotient score coordinates remain square integrable under the actual
law, including density zeros and arbitrary dominating measures. -/
theorem rootDensityQuotient_memLp
    (density : X → ℝ≥0) (hm : AEMeasurable density μ) (g : Lp ℝ 2 μ)
    (hz : ∀ᵐ x ∂μ, density x = 0 → g x = 0) :
    MemLp (fun x => 2 * g x / Real.sqrt (density x : ℝ)) 2
      (μ.withDensity fun x => density x) := by
  let c := fun x => 2 * g x / Real.sqrt (density x : ℝ)
  have hc : AEMeasurable c μ :=
    (aemeasurable_const.mul (Lp.stronglyMeasurable g).measurable.aemeasurable).div
      (Real.continuous_sqrt.measurable.comp_aemeasurable hm.coe_nnreal_real)
  apply (memLp_two_iff_integrable_sq
    (hc.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous μ _))).mpr
  rw [integrable_withDensity_iff_integrable_smul₀ hm]
  have he : (fun x => density x • (c x) ^ 2) =ᵐ[μ] fun x => 4 * g x ^ 2 := by
    filter_upwards [hz] with x hx
    dsimp [c]
    simp only [NNReal.smul_def, smul_eq_mul]
    by_cases hd : density x = 0
    · rw [hx hd]
      simp [hd]
    · have hr : Real.sqrt (density x : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast pos_iff_ne_zero.mpr hd)).ne'
      have hsq := Real.sq_sqrt (NNReal.coe_nonneg (density x))
      field_simp
      nlinarith
  exact ((Lp.memLp g).integrable_sq.const_mul 4).congr he.symm

/-- The score determined by all coordinate derivatives of a root density. -/
def rootDensityScoreVector (density : X → ℝ≥0)
    (A : E p →L[ℝ] Lp ℝ 2 μ) (x : X) : E p :=
  ∑ i : Fin p, (2 * A (EuclideanSpace.basisFun (Fin p) ℝ i) x /
    Real.sqrt (density x : ℝ)) • EuclideanSpace.basisFun (Fin p) ℝ i

theorem rootDensityScoreVector_memLp
    (density : X → ℝ≥0) (hm : AEMeasurable density μ)
    (A : E p →L[ℝ] Lp ℝ 2 μ)
    (hz : ∀ h, ∀ᵐ x ∂μ, density x = 0 → A h x = 0) :
    MemLp (rootDensityScoreVector density A) 2
      (μ.withDensity fun x => density x) := by
  exact memLp_finsetSum _ (fun i _ =>
    (rootDensityQuotient_memLp density hm _ (hz _)).continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin p) ℝ i)))

theorem rootDensityScoreVector_tangent
    (density : X → ℝ≥0) (A : E p →L[ℝ] Lp ℝ 2 μ)
    (hz : ∀ h, ∀ᵐ x ∂μ, density x = 0 → A h x = 0) (h : E p) :
    A h =ᵐ[μ] fun x => (1 / 2 : ℝ) * ⟪rootDensityScoreVector density A x, h⟫ *
      Real.sqrt (density x : ℝ) := by
  have hc (i : Fin p) : A (EuclideanSpace.basisFun (Fin p) ℝ i) =ᵐ[μ]
      fun x => (((1 / 2 : ℝ) * Real.sqrt (density x : ℝ)) •
        rootDensityScoreVector density A x) i := by
    filter_upwards [hz (EuclideanSpace.basisFun (Fin p) ℝ i)] with x hx
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hv : rootDensityScoreVector density A x i =
        2 * A (EuclideanSpace.basisFun (Fin p) ℝ i) x / Real.sqrt (density x : ℝ) := by
      simp [rootDensityScoreVector, EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hv]
    by_cases hd : density x = 0
    · rw [hx hd]
      simp [hd]
    · have hr : Real.sqrt (density x : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast pos_iff_ne_zero.mpr hd)).ne'
      field_simp
  have he := lpDerivative_apply_ae A
    (fun x => ((1 / 2 : ℝ) * Real.sqrt (density x : ℝ)) • rootDensityScoreVector density A x) hc h
  filter_upwards [he] with x hx
  rw [hx]
  simp only [real_inner_smul_left]
  ring

/-- Construct an actual open-domain DQM model solely from differentiability
of the nonnegative square-root density in L². The score, its L² membership,
centering, and tangent representation are derived internally. -/
def DQMDensityModel.ofSqrtDensity
    {U : Set (E p)} (hU : IsOpen U) (density : E p → X → ℝ≥0)
    (hm : ∀ θ : U, AEMeasurable (density θ.val) μ)
    (hprob : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x))
    (F : E p → Lp ℝ 2 μ)
    (hF : ∀ θ : U, F θ.val =ᵐ[μ] fun x => Real.sqrt (density θ.val x : ℝ))
    (hdiff : DifferentiableOn ℝ F U) : DQMDensityModel μ U := by
  let A : U → E p →L[ℝ] Lp ℝ 2 μ := fun θ => fderiv ℝ F θ.val
  have hA (θ : U) : HasFDerivAt F (A θ) θ.val :=
    ((hdiff θ.val θ.property).differentiableAt (hU.mem_nhds θ.property)).hasFDerivAt
  have hz (θ : U) (h : E p) : ∀ᵐ x ∂μ, density θ.val x = 0 → A θ h x = 0 := by
    have hn : ∀ᶠ t in 𝓝 θ.val, ∀ᵐ x ∂μ, 0 ≤ F t x := by
      filter_upwards [hU.mem_nhds θ.property] with t ht
      filter_upwards [hF ⟨t, ht⟩] with x hx
      rw [hx]
      exact Real.sqrt_nonneg _
    filter_upwards [l2_hasFDerivAt_zero_on_zero (hA θ) hn h, hF θ] with x hx hfx
    intro hd
    exact hx (by simp [hfx, hd])
  let s := fun θ : U => rootDensityScoreVector (density θ.val) (A θ)
  have hs (θ : U) : MemLp (s θ) 2 (μ.withDensity fun x => density θ.val x) :=
    rootDensityScoreVector_memLp _ (hm θ) _ (hz θ)
  have he (θ : U) (h : E p) : A θ h =ᵐ[μ] fun x =>
      (1 / 2 : ℝ) * ⟪s θ x, h⟫ * Real.sqrt (density θ.val x : ℝ) :=
    rootDensityScoreVector_tangent _ _ (hz θ) h
  exact {
    open_domain := hU
    density := density
    measurable_density := hm
    probability := hprob
    score := fun θ => ⟨s θ, hs θ, centralDQM_score_centered hU θ.val θ.property
      density hm hprob F hF (s θ) (hs θ) (A θ) (hA θ) (he θ)⟩
    sqrtDensityMap := F
    sqrtDensityMap_eq := hF
    derivative := A
    dqm := hA
    derivative_eq := he }

namespace DQMDensityModel
variable {U : Set (E p)} (hU : IsOpen U) (density : E p → X → ℝ≥0)
    (hm : ∀ θ : U, AEMeasurable (density θ.val) μ)
    (hprob : ∀ θ : U, IsProbabilityMeasure (μ.withDensity fun x => density θ.val x))
    (F : E p → Lp ℝ 2 μ)
    (hF : ∀ θ : U, F θ.val =ᵐ[μ] fun x => Real.sqrt (density θ.val x : ℝ))
    (hdiff : DifferentiableOn ℝ F U)

@[simp] theorem ofSqrtDensity_density :
    (ofSqrtDensity hU density hm hprob F hF hdiff).density = density := rfl

@[simp] theorem ofSqrtDensity_sqrtDensityMap :
    (ofSqrtDensity hU density hm hprob F hF hdiff).sqrtDensityMap = F := rfl

/-- The Fisher operator of the constructed actual score is exactly four
times the Gram operator of the supplied root map's unique derivative. -/
theorem ofSqrtDensity_fisher (θ : U) :
    fisherInformation ((ofSqrtDensity hU density hm hprob F hF hdiff).score θ) =
      (4 : ℝ) • gram (fderiv ℝ F θ.val) :=
  (ofSqrtDensity hU density hm hprob F hF hdiff).fisher_eq_four_gram_derivative θ
end DQMDensityModel

end FormalDP
