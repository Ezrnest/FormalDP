import Mathlib.MeasureTheory.Integral.DominatedConvergence
import FormalDP.Statistics.DQM.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.CompactlySupported
import FormalDP.Statistics.VanTrees.Projection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import FormalDP.Statistics.VanTrees.Moments
import FormalDP.Statistics.DQM.Experiments.ProductKernel

/-!
# Statistics / VanTrees / Integration

Truncation and weak integration by parts establish the Bayesian score identity.
-/

section

/-! Scalar observation truncation preserves the finite-direction scope of van Trees.
The limit needs only integrability of the tested product, not an unweighted risk. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP

/-- Bounded observation tests determine every integrable observation-score pairing.
Truncation is scalar, so this result does not impose moments on other directions. -/
theorem integral_observation_mul_zero_of_bounded
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    (Y : Ω → X) (hY : Measurable Y) (g : Ω → ℝ) (hg : AEStronglyMeasurable g P)
    (φ : X → ℝ) (hφ : Measurable φ)
    (hi : Integrable (fun z => φ (Y z) * g z) P)
    (hz : ∀ (ψ : X → ℝ), Measurable ψ → ∀ C : ℝ, (∀ x, ‖ψ x‖ ≤ C) →
      (∫ z, ψ (Y z) * g z ∂P) = 0) :
    (∫ z, φ (Y z) * g z ∂P) = 0 := by
  let ψ : ℕ → X → ℝ := fun n x => if ‖φ x‖ ≤ (n : ℝ) then φ x else 0
  have hm (n : ℕ) : Measurable (ψ n) :=
    Measurable.ite (measurableSet_le hφ.norm measurable_const) hφ measurable_const
  have hb (n : ℕ) (x : X) : ‖ψ n x‖ ≤ (n : ℝ) := by
    dsimp [ψ]
    split_ifs with hx
    · exact hx
    · simp
  have hlim : Tendsto (fun n => ∫ z, ψ n (Y z) * g z ∂P) atTop
      (𝓝 (∫ z, φ (Y z) * g z ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖φ (Y z) * g z‖)
      (fun n => ((hm n).comp hY).aestronglyMeasurable.mul hg) hi.norm
    · intro n
      filter_upwards [] with z
      change ‖(if ‖φ (Y z)‖ ≤ (n : ℝ) then φ (Y z) else 0) * g z‖ ≤ ‖φ (Y z) * g z‖
      split_ifs
      · exact le_rfl
      · simpa only [zero_mul, norm_zero] using norm_nonneg (φ (Y z) * g z)
    · filter_upwards [] with z
      obtain ⟨N, hN⟩ := exists_nat_gt ‖φ (Y z)‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : ‖φ (Y z)‖ ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
      simp only [Pi.mul_apply, Function.comp_apply, ψ, ite_eq_left hle]
  have hz' (n : ℕ) : (∫ z, ψ n (Y z) * g z ∂P) = 0 := hz (ψ n) (hm n) n (hb n)
  exact tendsto_nhds_unique hlim (by simpa only [hz'] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
end FormalDP
end

end

section

/-! Weak parameter integration by parts for bounded tests under DQM.
The score moment is extended by zero outside the open model domain. Only its
prior-weighted integrability is assumed; no samplewise density derivative is used.
This supplies a bounded-test step toward `lem:matrix-van-trees`. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology
namespace FormalDP
variable {p : ℕ}

/-- A continuous multiplier localizes functions continuous at its support points. -/
theorem continuous_mul_of_continuousAt_tsupport {q F : E p → ℝ}
    (hq : Continuous q) (hF : ∀ θ ∈ tsupport q, ContinuousAt F θ) :
    Continuous (fun θ => q θ * F θ) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  by_cases hθ : θ ∈ tsupport q
  · exact hq.continuousAt.mul (hF θ hθ)
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hθ] with t ht
    simp [ht]

/-- A compact multiplier supported inside an open domain localizes a continuous function. -/
theorem continuous_mul_of_tsupport_subset {U : Set (E p)} (hU : IsOpen U)
    {q F : E p → ℝ} (hq : Continuous q) (hF : ContinuousOn F U)
    (hs : tsupport q ⊆ U) : Continuous (fun θ => q θ * F θ) :=
  continuous_mul_of_continuousAt_tsupport hq
    (fun θ hθ => (hF θ (hs hθ)).continuousAt (hU.mem_nhds (hs hθ)))

/-- Compact localization also supplies integrability under parameter volume. -/
theorem integrable_mul_of_compact_tsupport_subset {U : Set (E p)} (hU : IsOpen U)
    {q F : E p → ℝ} (hq : Continuous q) (hF : ContinuousOn F U)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ U) :
    Integrable (fun θ => q θ * F θ) :=
  (continuous_mul_of_tsupport_subset hU hq hF hs).integrable_of_hasCompactSupport hc.mul_right

namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set (E p)}
    (M : DQMDensityModel μ U)

/-- The actual score pairing, zero outside the valid parameter domain. -/
def boundedScoreMoment (φ : X → ℝ) (b : E p) (θ : E p) : ℝ := by
  classical
  exact if h : θ ∈ U then
    ∫ x, φ x * ⟪(M.score ⟨θ, h⟩).toFun x, b⟫ ∂μ.withDensity (fun x => M.density θ x)
  else 0

theorem boundedScoreMoment_eq (φ : X → ℝ) (b : E p) (θ : U) :
    M.boundedScoreMoment φ b θ.val =
      ∫ x, φ x * ⟪(M.score θ).toFun x, b⟫
        ∂μ.withDensity (fun x => M.density θ.val x) := by
  simp [boundedScoreMoment, θ.property]

/-- DQM yields weak integration by parts for every bounded measurable test and compact
C1 parameter multiplier. The only remaining analytic input is integrability of the
multiplier times the score moment. All other product integrability follows from support. -/
theorem boundedExpectation_weakIntegrationByParts
    (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)
    (q : E p → ℝ) (hq : ContDiff ℝ 1 q) (hc : HasCompactSupport q)
    (hs : tsupport q ⊆ U) (b : E p)
    (hscore : Integrable (fun θ => q θ * M.boundedScoreMoment φ b θ)) :
    (∫ θ, q θ * M.boundedScoreMoment φ b θ) =
      - ∫ θ, fderiv ℝ q θ b * (∫ x, φ x ∂μ.withDensity (fun x => M.density θ x)) := by
  have hF := M.boundedExpectation_continuousOn φ hφ C hC
  have hqF := integrable_mul_of_compact_tsupport_subset M.open_domain hq.continuous hF hc hs
  have hdF := integrable_mul_of_compact_tsupport_subset M.open_domain
    ((hq.continuous_fderiv (by norm_num)).clm_apply continuous_const) hF
    (hc.fderiv_apply ℝ b) ((tsupport_fderiv_apply_subset ℝ b).trans hs)
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) hdF hscore hqF
  · intro θ _
    exact ((hq.differentiable (by norm_num)) θ).hasFDerivAt.hasLineDerivAt b
  · intro θ hθ
    have h := M.boundedExpectation_hasLineDerivAt φ hφ C hC ⟨θ, hs hθ⟩ b
    rw [← M.boundedScoreMoment_eq] at h
    exact h
end DQMDensityModel
end FormalDP
end

end

section

/-! Density-level integration by parts for `lem:matrix-van-trees`.
The directional derivative conditions below are explicit analytic obligations. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal
namespace FormalDP
variable {p : ℕ}

/-- The error in a fixed direction has the exact affine parameter derivative. -/
theorem hasLineDerivAt_error_inner (c θ a b : E p) :
    HasLineDerivAt ℝ (fun x : E p => ⟪c - x, a⟫) (-⟪b, a⟫) θ b := by
  unfold HasLineDerivAt
  have he : (fun t : ℝ => ⟪c - (θ + t • b), a⟫) =
      (fun t => ⟪c - θ, a⟫ - t * ⟪b, a⟫) := by
    funext t
    simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
    ring
  rw [he]
  convert! (hasDerivAt_const (0 : ℝ) ⟪c - θ, a⟫).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const ⟪b, a⟫) using 1
  simp

/-- Integration by parts for an affine estimation error and a scalar density slice.
No boundedness of the estimator value is needed. -/
theorem integral_error_mul_density_derivative {q dq : E p → ℝ} (c a b : E p)
    (hq : Integrable q) (heq : Integrable (fun θ => ⟪c - θ, a⟫ * q θ))
    (hedq : Integrable (fun θ => ⟪c - θ, a⟫ * dq θ))
    (hd : ∀ θ, HasLineDerivAt ℝ q (dq θ) θ b) :
    (∫ θ, ⟪c - θ, a⟫ * dq θ) = ⟪a, b⟫ * ∫ θ, q θ := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (E p))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun θ => ⟪c - θ, a⟫) (f' := fun _ => -⟪b, a⟫)
    (g := q) (g' := dq) (v := b)
    (hq.const_mul (-⟪b, a⟫)) hedq heq
    (fun θ _ => hasLineDerivAt_error_inner c θ a b) (fun θ _ => hd θ)
  change (∫ θ, ⟪c - θ, a⟫ * dq θ) = -(∫ θ, -⟪b, a⟫ * q θ) at h
  rw [h, integral_const_mul, neg_mul, neg_neg, real_inner_comm b a]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]

/-- Fubini lifts the slice identity to the full dominating product measure. -/
theorem integral_joint_error_mul_density_derivative (q dq : E p × Y → ℝ)
    (T : Y → E p) (a b : E p)
    (hq : Integrable q (volume.prod ν))
    (heq : Integrable (fun z => ⟪T z.2 - z.1, a⟫ * q z) (volume.prod ν))
    (hedq : Integrable (fun z => ⟪T z.2 - z.1, a⟫ * dq z) (volume.prod ν))
    (hd : ∀ᵐ y ∂ν, ∀ θ, HasLineDerivAt ℝ (fun x => q (x, y)) (dq (θ, y)) θ b) :
    (∫ z, ⟪T z.2 - z.1, a⟫ * dq z ∂(volume.prod ν)) =
      ⟪a, b⟫ * ∫ z, q z ∂(volume.prod ν) := by
  rw [integral_prod_symm _ hedq, integral_prod_symm _ hq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hq.prod_left_ae, heq.prod_left_ae, hedq.prod_left_ae, hd]
    with y hqy heqy hedqy hdy
  exact integral_error_mul_density_derivative (T y) a b hqy heqy hedqy hdy
variable (q : E p × Y → ℝ≥0) (hq : AEMeasurable q (volume.prod ν))
  [IsProbabilityMeasure ((volume.prod ν).withDensity (fun z => (q z : ℝ≥0∞)))]

include hq
local notation "Pq" => Measure.withDensity (Measure.prod volume ν) (fun z => (q z : ℝ≥0∞))

/-- The mixed moment follows from actual density derivatives, rather than being assumed.
The finite-moment assumption is only on the tested scalar error direction. -/
theorem density_error_score_mixed_moment (Z : E p × Y → E p) (hZ : MemLp Z 2 Pq)
    (T : Y → E p) (a b : E p)
    (he : MemLp (fun z : E p × Y => ⟪T z.2 - z.1, a⟫) 2 Pq)
    (hd : ∀ᵐ y ∂ν, ∀ θ, HasLineDerivAt ℝ (fun x => (q (x, y) : ℝ))
      ((q (θ, y) : ℝ) * ⟪Z (θ, y), b⟫) θ b) :
    (∫ z, ⟪T z.2 - z.1, a⟫ * ⟪Z z, b⟫ ∂Pq) = ⟪a, b⟫ := by
  have hiq : Integrable (fun z => (q z : ℝ)) (volume.prod ν) := by
    simpa only [smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hq).mp (integrable_const (1 : ℝ))
  have hmass : (∫ z, (q z : ℝ) ∂(volume.prod ν)) = 1 := by
    have h := integral_withDensity_eq_integral_smul₀ hq (fun _ => (1 : ℝ))
    simpa [NNReal.smul_def] using h.symm
  have hie : Integrable (fun z => ⟪T z.2 - z.1, a⟫ * (q z : ℝ)) (volume.prod ν) := by
    simpa only [smul_eq_mul, mul_comm] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hq).mp (he.integrable (by norm_num))
  have hip := integrable_product_of_memLp_two he (hZ.inner_const (𝕜 := ℝ) b)
  have hid : Integrable (fun z => ⟪T z.2 - z.1, a⟫ * ((q z : ℝ) * ⟪Z z, b⟫))
      (volume.prod ν) := by
    convert! (integrable_withDensity_iff_integrable_coe_smul₀ hq).mp hip using 1
    funext z
    simp only [smul_eq_mul]
    ring
  calc
    _ = ∫ z, ⟪T z.2 - z.1, a⟫ * ((q z : ℝ) * ⟪Z z, b⟫) ∂(volume.prod ν) := by
      rw [integral_withDensity_eq_integral_smul₀ hq]
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [NNReal.smul_def, smul_eq_mul]
      ring
    _ = _ := by
      rw [integral_joint_error_mul_density_derivative _ _ T a b hiq hie hid hd, hmass, mul_one]

/-- Density-level extended weighted information bound with the mixed moment discharged.
This does not assert that DQM alone supplies the pointwise line derivatives. -/
theorem density_weighted_information_lowerBound (Z : E p × Y → E p) (hZ : MemLp Z 2 Pq)
    (T : Y → E p) (hT : Measurable T)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ, HasLineDerivAt ℝ (fun x => (q (x, y) : ℝ))
      ((q (θ, y) : ℝ) * ⟪Z (θ, y), b⟫) θ b)
    (hH : PositiveDefinite (secondMoment Z hZ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W * (operatorMatrix p (secondMoment Z hZ))⁻¹)) ≤
      ∫⁻ z, ENNReal.ofReal ⟪T z.2 - z.1, W (T z.2 - z.1)⟫ ∂Pq := by
  have he : Measurable (fun z : E p × Y => T z.2 - z.1) :=
    (hT.comp measurable_snd).sub measurable_fst
  apply weighted_projection_extended he.aestronglyMeasurable hZ _ W hH hW
    (fun a => (secondMoment_quadratic Z hZ a).symm)
  exact fun a ha b => density_error_score_mixed_moment q hq Z hZ T a b ha (hd b)

/-- The finite-error density bound gives the full matrix order as well. -/
theorem density_matrix_information_lowerBound (Z : E p × Y → E p) (hZ : MemLp Z 2 Pq)
    (T : Y → E p) (he : MemLp (fun z : E p × Y => T z.2 - z.1) 2 Pq)
    (hd : ∀ b, ∀ᵐ y ∂ν, ∀ θ, HasLineDerivAt ℝ (fun x => (q (x, y) : ℝ))
      ((q (θ, y) : ℝ) * ⟪Z (θ, y), b⟫) θ b)
    (hH : PositiveDefinite (secondMoment Z hZ)) :
    (operatorMatrix p (secondMoment (fun z : E p × Y => T z.2 - z.1) he) -
      (operatorMatrix p (secondMoment Z hZ))⁻¹).PosSemidef := by
  apply secondMoment_projection_inverse_lowerBound he hZ hH
  exact fun a b => density_error_score_mixed_moment q hq Z hZ T a b
    (he.inner_const (𝕜 := ℝ) a) (hd b)
end FormalDP
end

end

section

/-! DQM weak integration by parts on the actual prior-experiment joint law.
Manuscript: `lem:matrix-van-trees`. Average Fisher integrability supplies the
previously explicit bounded-test integrability input. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal Topology
namespace FormalDP
variable {p : ℕ} {X : Type*} [MeasurableSpace X]

namespace DQMDensityModel
variable {μ : Measure X} {U : Set (E p)} (M : DQMDensityModel μ U)
    (K : Kernel (E p) X) [IsMarkovKernel K]
    (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
include hρ
local notation "πρ" => Measure.withDensity volume (fun θ => (ρ θ : ℝ≥0∞))

omit [IsMarkovKernel K] [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))] in
/-- Only the prior-supported part of the global kernel must agree with the DQM model. -/
theorem boundedScoreMoment_eq_kernel_ae
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (s : ∀ θ, Score (K θ) p)
    (hK : ∀ θ : U, K θ.val = μ.withDensity (fun x => M.density θ.val x))
    (hS : ∀ θ : U, (s θ.val).toFun =ᵐ[K θ.val] (M.score θ).toFun)
    (φ : X → ℝ) (b : E p) :
    M.boundedScoreMoment φ b =ᵐ[πρ]
      fun θ => ∫ x, φ x * ⟪(s θ).toFun x, b⟫ ∂K θ := by
  filter_upwards [prior_ae_mem_of_tsupport_subset ρ hρ hs] with θ hθ
  rw [M.boundedScoreMoment_eq φ b ⟨θ, hθ⟩]
  let g : X → ℝ := fun x => φ x * ⟪(M.score ⟨θ, hθ⟩).toFun x, b⟫
  change (∫ x, g x ∂μ.withDensity (fun x => M.density θ x)) = _
  rw [← hK ⟨θ, hθ⟩]
  change (∫ x, φ x * ⟪(M.score ⟨θ, hθ⟩).toFun x, b⟫ ∂K θ) = _
  apply integral_congr_ae
  filter_upwards [hS ⟨θ, hθ⟩] with x hx
  rw [hx]

/-- Average Fisher trace and joint measurability discharge the weighted-score
integrability required by the DQM weak integration-by-parts theorem. -/
theorem boundedScoreMoment_prior_integrable
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (s : ∀ θ, Score (K θ) p)
    (hK : ∀ θ : U, K θ.val = μ.withDensity (fun x => M.density θ.val x))
    (hS : ∀ θ : U, (s θ.val).toFun =ᵐ[K θ.val] (M.score θ).toFun)
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πρ ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πρ)
    (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    Integrable (fun θ => (ρ θ : ℝ) * M.boundedScoreMoment φ b θ) := by
  have hi := boundedTest_jointScore_integrable K
    (experimentScore_memLp_of_integrable_trace K s hm htrace) φ hφ C hC b
  have hmom : Integrable (M.boundedScoreMoment φ b) πρ := by
    have h := hi.integral_compProd
    exact h.congr (M.boundedScoreMoment_eq_kernel_ae K ρ hρ hs s hK hS φ b).symm
  simpa only [NNReal.smul_def, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul hρ).mp hmom

/-- The actual joint experiment-score pairing equals the negative prior derivative
pairing. Its integrability follows from finite average Fisher, not a density derivative. -/
theorem boundedTest_experimentScore_integrationByParts
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (s : ∀ θ, Score (K θ) p)
    (hK : ∀ θ : U, K θ.val = μ.withDensity (fun x => M.density θ.val x))
    (hS : ∀ θ : U, (s θ.val).toFun =ᵐ[K θ.val] (M.score θ).toFun)
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πρ ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πρ)
    (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    (∫ z, φ z.2 * ⟪(s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) =
      - ∫ θ, fderiv ℝ (fun t => (ρ t : ℝ)) θ b *
        (∫ x, φ x ∂μ.withDensity (fun x => M.density θ x)) := by
  rw [Measure.integral_compProd (boundedTest_jointScore_integrable K
    (experimentScore_memLp_of_integrable_trace K s hm htrace) φ hφ C hC b)]
  rw [← integral_congr_ae (M.boundedScoreMoment_eq_kernel_ae K ρ hρ hs s hK hS φ b),
    integral_withDensity_eq_integral_smul₀ hρ.aemeasurable]
  simp only [NNReal.smul_def, smul_eq_mul]
  exact M.boundedExpectation_weakIntegrationByParts φ hφ.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC) (fun θ => (ρ θ : ℝ)) hc hcompact hs b
    (M.boundedScoreMoment_prior_integrable K ρ hρ hs s hK hS hm htrace φ hφ C hC b)

/-- A density derivative paired with the model expectation is the actual joint
prior-score pairing. Agreement of the kernel is needed only on prior support. -/
theorem boundedTest_priorScore_pairing
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (hK : ∀ θ : U, K θ.val = μ.withDensity (fun x => M.density θ.val x))
    (r : Score πρ p)
    (hd : ∀ θ b, fderiv ℝ (fun t => (ρ t : ℝ)) θ b = (ρ θ : ℝ) * ⟪r.toFun θ, b⟫)
    (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    (∫ z, φ z.2 * ⟪r.toFun z.1, b⟫ ∂(πρ ⊗ₘ K)) =
      ∫ θ, fderiv ℝ (fun t => (ρ t : ℝ)) θ b *
        (∫ x, φ x ∂μ.withDensity (fun x => M.density θ x)) := by
  have hi : Integrable (fun z : E p × X => φ z.2 * ⟪r.toFun z.1, b⟫) (πρ ⊗ₘ K) := by
    simpa only [jointScore, Function.comp_apply] using
      boundedTest_jointScore_integrable K (jointScore r K).memLp φ hφ C hC b
  rw [Measure.integral_compProd hi,
    integral_withDensity_eq_integral_smul₀ hρ.aemeasurable]
  apply integral_congr_ae
  filter_upwards [] with θ
  simp only [NNReal.smul_def, smul_eq_mul, integral_mul_const, hd]
  by_cases hz : (ρ θ : ℝ) = 0
  · simp [hz]
  · have hθ : θ ∈ U := hs (subset_tsupport _ hz)
    rw [hK ⟨θ, hθ⟩]
    ring

/-- Under DQM and finite average Fisher, every bounded observation test is
orthogonal to the total prior-plus-experiment score. No samplewise derivative or
mixed-moment assumption is required. -/
theorem boundedTest_totalScore_zero
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (r : Score πρ p)
    (hd : ∀ θ b, fderiv ℝ (fun t => (ρ t : ℝ)) θ b = (ρ θ : ℝ) * ⟪r.toFun θ, b⟫)
    (s : ∀ θ, Score (K θ) p)
    (hK : ∀ θ : U, K θ.val = μ.withDensity (fun x => M.density θ.val x))
    (hS : ∀ θ : U, (s θ.val).toFun =ᵐ[K θ.val] (M.score θ).toFun)
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πρ ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πρ)
    (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    (∫ z, φ z.2 * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = 0 := by
  have hi : Integrable (fun z : E p × X => φ z.2 * ⟪r.toFun z.1, b⟫) (πρ ⊗ₘ K) := by
    simpa only [jointScore, Function.comp_apply] using
      boundedTest_jointScore_integrable K (jointScore r K).memLp φ hφ C hC b
  simp_rw [inner_add_left, mul_add]
  rw [integral_add hi
    (boundedTest_jointScore_integrable K
      (experimentScore_memLp_of_integrable_trace K s hm htrace) φ hφ C hC b),
    M.boundedTest_priorScore_pairing K ρ hρ hs hK r hd φ hφ C hC b,
    M.boundedTest_experimentScore_integrationByParts K ρ hρ hc hcompact hs s hK hS hm htrace
      φ hφ C hC b, add_neg_cancel]

/-- Canonical C1-prior version: the prior score and its derivative identity are
constructed from the density and finite Fisher energy, including zero-density points. -/
theorem boundedTest_c1TotalScore_zero
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hK : ∀ θ : U, K θ.val = μ.withDensity (fun x => M.density θ.val x))
    (hS : ∀ θ : U, (s θ.val).toFun =ᵐ[K θ.val] (M.score θ).toFun)
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πρ ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πρ)
    (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    (∫ z, φ z.2 * ⟪(c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫
      ∂(πρ ⊗ₘ K)) = 0 := by
  apply M.boundedTest_totalScore_zero K ρ hρ hc hcompact hs (c1PriorScore ρ hc hI)
    ?_ s hK hS hm htrace φ hφ C hC b
  intro θ b
  have h := congrArg (fun L : E p →L[ℝ] ℝ => L b)
    (priorLogScore_hasGradient ρ hc θ).hasFDerivAt.fderiv
  simpa only [c1PriorScore, priorScore, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, conj_trivial] using h

/-- The bounded identity extends to arbitrary measurable observation tests whenever
this scalar score product is integrable. Other estimator directions need no moments. -/
theorem integrableTest_c1TotalScore_zero
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hs : tsupport (fun θ => (ρ θ : ℝ)) ⊆ U)
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hK : ∀ θ : U, K θ.val = μ.withDensity (fun x => M.density θ.val x))
    (hS : ∀ θ : U, (s θ.val).toFun =ᵐ[K θ.val] (M.score θ).toFun)
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πρ ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πρ)
    (φ : X → ℝ) (hφ : Measurable φ) (b : E p)
    (hi : Integrable (fun z => φ z.2 *
      ⟪(c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫) (πρ ⊗ₘ K)) :
    (∫ z, φ z.2 * ⟪(c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫
      ∂(πρ ⊗ₘ K)) = 0 := by
  have htotal : MemLp (fun z : E p × X =>
      (c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2) 2 (πρ ⊗ₘ K) := by
    exact (bayesScore K (c1PriorScore ρ hc hI) _
      (experimentScore_memLp_of_integrable_trace K s hm htrace)
      (Filter.Eventually.of_forall fun θ => (s θ).centered)).memLp
  apply integral_observation_mul_zero_of_bounded Prod.snd measurable_snd _
    (htotal.inner_const (𝕜 := ℝ) b).aestronglyMeasurable φ hφ hi
  intro ψ hψ C hC
  exact M.boundedTest_c1TotalScore_zero K ρ hρ hc hcompact hs hI s hK hS hm htrace ψ hψ C hC b
end DQMDensityModel
end FormalDP
end

end

section

/-! Compact-prior parameter moments and the affine part of van Trees. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
namespace FormalDP
variable {p : ℕ} (ρ : E p → ℝ≥0) (hρ : Measurable ρ)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
local notation "πρ" => Measure.withDensity volume (fun θ => (ρ θ : ℝ≥0∞))
include hρ

/-- Compact support gives the prior parameter a finite second moment. -/
theorem compactPrior_parameter_memLp (hc : HasCompactSupport (fun θ => (ρ θ : ℝ))) :
    MemLp (fun θ : E p => θ) 2 πρ := by
  obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
  apply MemLp.of_bound measurable_id.aestronglyMeasurable C
  filter_upwards [prior_ae_mem_of_tsupport_subset ρ hρ (Set.Subset.refl _)] with θ hθ
  exact hC θ hθ

/-- The negative parameter has the exact identity mixed moment with the prior score. -/
theorem prior_neg_parameter_score_moment
    (r : Score πρ p) (he : MemLp (fun θ : E p => θ) 2 πρ)
    (hd : ∀ θ b, HasLineDerivAt ℝ (fun t => (ρ t : ℝ))
      ((ρ θ : ℝ) * ⟪r.toFun θ, b⟫) θ b) (a b : E p) :
    (∫ θ, ⟪-θ, a⟫ * ⟪r.toFun θ, b⟫ ∂πρ) = ⟪a, b⟫ := by
  have hn : MemLp (fun θ : E p => ⟪-θ, a⟫) 2 πρ := by
    convert! (he.inner_const (𝕜 := ℝ) a).neg using 1
    funext θ
    simp
  have hiq : Integrable (fun θ => (ρ θ : ℝ)) := by
    simpa only [smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hρ.aemeasurable).mp
        (integrable_const (1 : ℝ))
  have hmass : (∫ θ, (ρ θ : ℝ)) = 1 := by
    have h := integral_withDensity_eq_integral_smul₀ (μ := volume) hρ.aemeasurable (fun _ => (1 : ℝ))
    simpa [NNReal.smul_def] using h.symm
  have hie : Integrable (fun θ => ⟪(0 : E p) - θ, a⟫ * (ρ θ : ℝ)) := by
    simpa only [zero_sub, smul_eq_mul, mul_comm] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hρ.aemeasurable).mp
        (hn.integrable (by norm_num))
  have hip := integrable_product_of_memLp_two hn (r.memLp.inner_const (𝕜 := ℝ) b)
  have hid : Integrable (fun θ => ⟪(0 : E p) - θ, a⟫ * ((ρ θ : ℝ) * ⟪r.toFun θ, b⟫)) := by
    convert! (integrable_withDensity_iff_integrable_coe_smul₀ hρ.aemeasurable).mp hip using 1
    funext θ
    simp only [zero_sub, smul_eq_mul]
    ring
  calc
    _ = ∫ θ, ⟪(0 : E p) - θ, a⟫ * ((ρ θ : ℝ) * ⟪r.toFun θ, b⟫) := by
      rw [integral_withDensity_eq_integral_smul₀ hρ.aemeasurable]
      apply integral_congr_ae
      filter_upwards [] with θ
      simp only [zero_sub, NNReal.smul_def, smul_eq_mul]
      ring
    _ = _ := by
      rw [integral_error_mul_density_derivative 0 a b hiq hie hid (fun θ => hd θ b), hmass, mul_one]

/-- Lifting the compact-prior parameter to the joint law preserves L². -/
theorem compactPrior_jointParameter_memLp {X : Type*} [MeasurableSpace X]
    (K : Kernel (E p) X) [IsMarkovKernel K]
    (hc : HasCompactSupport (fun θ => (ρ θ : ℝ))) :
    MemLp (fun z : E p × X => z.1) 2 (πρ ⊗ₘ K) :=
  (compactPrior_parameter_memLp ρ hρ hc).comp_measurePreserving
    ⟨measurable_fst, Measure.fst_compProd _ K⟩

/-- Conditional experiment centering removes its cross moment with the parameter;
the remaining prior term equals the identity pairing. -/
theorem prior_neg_jointParameter_totalScore_moment {X : Type*} [MeasurableSpace X]
    (K : Kernel (E p) X) [IsMarkovKernel K]
    (hc : HasCompactSupport (fun θ => (ρ θ : ℝ))) (r : Score πρ p)
    (hd : ∀ θ b, HasLineDerivAt ℝ (fun t => (ρ t : ℝ))
      ((ρ θ : ℝ) * ⟪r.toFun θ, b⟫) θ b)
    (s : ∀ θ, Score (K θ) p)
    (hs : MemLp (fun z : E p × X => (s z.1).toFun z.2) 2 (πρ ⊗ₘ K)) (a b : E p) :
    (∫ z, ⟪-z.1, a⟫ * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = ⟪a, b⟫ := by
  have hn : MemLp (fun z : E p × X => ⟪-z.1, a⟫) 2 (πρ ⊗ₘ K) := by
    convert! ((compactPrior_jointParameter_memLp ρ hρ K hc).inner_const (𝕜 := ℝ) a).neg using 1
    funext z
    simp
  have hr : Integrable (fun z : E p × X => ⟪-z.1, a⟫ * ⟪r.toFun z.1, b⟫) (πρ ⊗ₘ K) := by
    simpa only [jointScore, Function.comp_apply] using integrable_product_of_memLp_two hn
      ((jointScore r K).memLp.inner_const (𝕜 := ℝ) b)
  have hi := integrable_product_of_memLp_two hn (hs.inner_const (𝕜 := ℝ) b)
  simp_rw [inner_add_left, mul_add]
  rw [integral_add hr hi, Measure.integral_compProd hr, Measure.integral_compProd hi]
  have hz : (∫ θ, ∫ x, ⟪-θ, a⟫ * ⟪(s θ).toFun x, b⟫ ∂K θ ∂πρ) = 0 := by
    have hzero (θ : E p) : (∫ x, ⟪(s θ).toFun x, b⟫ ∂K θ) = 0 := by
      calc
        _ = ∫ x, ⟪b, (s θ).toFun x⟫ ∂K θ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
        _ = 0 := by
          rw [integral_inner ((s θ).memLp.integrable (by norm_num)), (s θ).centered]
          simp
    simp_rw [integral_const_mul, hzero, mul_zero]
    exact integral_zero _ _
  simp only [integral_const, probReal_univ, one_smul, hz, add_zero]
  exact prior_neg_parameter_score_moment ρ hρ r (compactPrior_parameter_memLp ρ hρ hc) hd a b
/-- The generic affine-error step: integrable observation tests orthogonal to the total
score, together with the prior derivative identity, give the exact mixed moment.
Only the chosen scalar error direction has to lie in L². -/
theorem error_totalScore_moment_of_integrableTest_zero {X : Type*} [MeasurableSpace X]
    (K : Kernel (E p) X) [IsMarkovKernel K]
    (hc : HasCompactSupport (fun θ => (ρ θ : ℝ))) (r : Score πρ p)
    (hd : ∀ θ b, HasLineDerivAt ℝ (fun t => (ρ t : ℝ))
      ((ρ θ : ℝ) * ⟪r.toFun θ, b⟫) θ b)
    (s : ∀ θ, Score (K θ) p)
    (hs : MemLp (fun z : E p × X => (s z.1).toFun z.2) 2 (πρ ⊗ₘ K))
    (T : X → E p) (hT : Measurable T) (a b : E p)
    (he : MemLp (fun z : E p × X => ⟪T z.2 - z.1, a⟫) 2 (πρ ⊗ₘ K))
    (hzero : ∀ φ : X → ℝ, Measurable φ →
      Integrable (fun z : E p × X => φ z.2 * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫) (πρ ⊗ₘ K) →
      (∫ z, φ z.2 * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = 0) :
    (∫ z, ⟪T z.2 - z.1, a⟫ * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = ⟪a, b⟫ := by
  have htotal : MemLp (fun z : E p × X => r.toFun z.1 + (s z.1).toFun z.2) 2 (πρ ⊗ₘ K) := by
    exact (bayesScore K r _ hs (Filter.Eventually.of_forall fun θ => (s θ).centered)).memLp
  have hp := (compactPrior_jointParameter_memLp ρ hρ K hc).inner_const (𝕜 := ℝ) a
  have ht : MemLp (fun z : E p × X => ⟪T z.2, a⟫) 2 (πρ ⊗ₘ K) := by
    convert! he.add hp using 1
    funext z
    simp only [Pi.add_apply, inner_sub_left]
    ring
  have hn : MemLp (fun z : E p × X => ⟪-z.1, a⟫) 2 (πρ ⊗ₘ K) := by
    convert! hp.neg using 1
    funext z
    simp
  have hit := integrable_product_of_memLp_two ht (htotal.inner_const (𝕜 := ℝ) b)
  have hin := integrable_product_of_memLp_two hn (htotal.inner_const (𝕜 := ℝ) b)
  have hz := hzero (fun x => ⟪T x, a⟫) (hT.inner measurable_const) hit
  have hprior := prior_neg_jointParameter_totalScore_moment ρ hρ K hc r hd s hs a b
  calc
    _ = (∫ z, ⟪T z.2, a⟫ * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) +
        ∫ z, ⟪-z.1, a⟫ * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K) := by
      rw [← integral_add hit hin]
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [inner_sub_left, inner_neg_left]
      ring
    _ = _ := by rw [hz, hprior, zero_add]
end FormalDP
end

end

section

/-! Joint score integration by parts with DQM only on the prior support. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace FormalDP
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (K : Kernel (E p) X) [IsMarkovKernel K]
    (ρ : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (ρ θ : ℝ≥0∞)))]
local notation "πρ" => Measure.withDensity volume (fun θ => (ρ θ : ℝ≥0∞))

/-- Support-only DQM supplies the experiment part of parameter integration by parts.
No differentiability or continuity of the experiment is required off the prior support. -/
theorem supportedDQM_experiment_integrationByParts
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (s : ∀ θ, Score (K θ) p)
    (hD : ∀ θ ∈ tsupport (fun t => (ρ t : ℝ)), Nonempty (KernelDQMAt μ K (s θ).toFun θ))
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πρ ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πρ)
    (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    (∫ z, φ z.2 * ⟪(s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) =
      - ∫ θ, fderiv ℝ (fun t => (ρ t : ℝ)) θ b * (∫ x, φ x ∂K θ) := by
  have hρ : Measurable ρ := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have hF : ∀ θ ∈ tsupport (fun t => (ρ t : ℝ)), ContinuousAt (fun t => ∫ x, φ x ∂K t) θ :=
    fun θ hθ => (Classical.choice (hD θ hθ)).boundedExpectation_continuousAt φ
      hφ.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hiF := (continuous_mul_of_continuousAt_tsupport hc.continuous hF).integrable_of_hasCompactSupport (μ := volume)
    hcompact.mul_right
  have hidF := (continuous_mul_of_continuousAt_tsupport
    ((hc.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    (fun θ hθ => hF θ (tsupport_fderiv_apply_subset ℝ b hθ))).integrable_of_hasCompactSupport (μ := volume)
      (hcompact.fderiv_apply ℝ b).mul_right
  have hi := boundedTest_jointScore_integrable K
    (experimentScore_memLp_of_integrable_trace K s hm htrace) φ hφ C hC b
  have hscore : Integrable (fun θ => (ρ θ : ℝ) * (∫ x, φ x * ⟪(s θ).toFun x, b⟫ ∂K θ)) := by
    simpa only [smul_eq_mul, Kernel.prodMkLeft_apply] using
      (integrable_withDensity_iff_integrable_coe_smul₀ hρ.aemeasurable).mp hi.integral_compProd
  rw [Measure.integral_compProd hi, integral_withDensity_eq_integral_smul₀ hρ.aemeasurable]
  simp only [NNReal.smul_def, smul_eq_mul]
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) hidF hscore hiF
  · intro θ _
    exact ((hc.differentiable (by norm_num)) θ).hasFDerivAt.hasLineDerivAt b
  · intro θ hθ
    exact (Classical.choice (hD θ hθ)).boundedExpectation_hasLineDerivAt φ
      hφ.aestronglyMeasurable C (Filter.Eventually.of_forall hC) b

/-- Bounded observations are orthogonal to the canonical total score under support-only DQM. -/
theorem supportedDQM_boundedTest_totalScore_zero
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hD : ∀ θ ∈ tsupport (fun t => (ρ t : ℝ)), Nonempty (KernelDQMAt μ K (s θ).toFun θ))
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πρ ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πρ)
    (φ : X → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (b : E p) :
    (∫ z, φ z.2 * ⟪(c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = 0 := by
  let r := c1PriorScore ρ hc hI
  have hρ : Measurable ρ := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have hir : Integrable (fun z : E p × X => φ z.2 * ⟪r.toFun z.1, b⟫) (πρ ⊗ₘ K) := by
    simpa only [jointScore, Function.comp_apply] using
      boundedTest_jointScore_integrable K (jointScore r K).memLp φ hφ C hC b
  have his := boundedTest_jointScore_integrable K
    (experimentScore_memLp_of_integrable_trace K s hm htrace) φ hφ C hC b
  have hd (θ : E p) : fderiv ℝ (fun t => (ρ t : ℝ)) θ b = (ρ θ : ℝ) * ⟪r.toFun θ, b⟫ := by
    have h := congrArg (fun L : E p →L[ℝ] ℝ => L b)
      (priorLogScore_hasGradient ρ hc θ).hasFDerivAt.fderiv
    simpa only [r, c1PriorScore, priorScore, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, conj_trivial] using h
  have hprior : (∫ z, φ z.2 * ⟪r.toFun z.1, b⟫ ∂(πρ ⊗ₘ K)) =
      ∫ θ, fderiv ℝ (fun t => (ρ t : ℝ)) θ b * (∫ x, φ x ∂K θ) := by
    rw [Measure.integral_compProd hir, integral_withDensity_eq_integral_smul₀ hρ.aemeasurable]
    apply integral_congr_ae
    filter_upwards [] with θ
    simp only [NNReal.smul_def, smul_eq_mul, integral_mul_const, hd]
    ring
  simp_rw [inner_add_left, mul_add]
  rw [integral_add hir his, hprior,
    supportedDQM_experiment_integrationByParts K ρ hc hcompact s hD hm htrace φ hφ C hC b,
    add_neg_cancel]

/-- Scalar truncation removes boundedness, retaining only integrability of the tested product. -/
theorem supportedDQM_integrableTest_totalScore_zero
    (hc : ContDiff ℝ 1 (fun θ => (ρ θ : ℝ)))
    (hcompact : HasCompactSupport (fun θ => (ρ θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun t => (ρ t : ℝ)) θ‖^2 / (ρ θ : ℝ)) volume)
    (s : ∀ θ, Score (K θ) p)
    (hD : ∀ θ ∈ tsupport (fun t => (ρ t : ℝ)), Nonempty (KernelDQMAt μ K (s θ).toFun θ))
    (hm : AEStronglyMeasurable (fun z : E p × X => (s z.1).toFun z.2) (πρ ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) πρ)
    (φ : X → ℝ) (hφ : Measurable φ) (b : E p)
    (hi : Integrable (fun z : E p × X => φ z.2 *
      ⟪(c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫) (πρ ⊗ₘ K)) :
    (∫ z, φ z.2 * ⟪(c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(πρ ⊗ₘ K)) = 0 := by
  have htotal : MemLp (fun z : E p × X =>
      (c1PriorScore ρ hc hI).toFun z.1 + (s z.1).toFun z.2) 2 (πρ ⊗ₘ K) := by
    exact (bayesScore K (c1PriorScore ρ hc hI) _
      (experimentScore_memLp_of_integrable_trace K s hm htrace)
      (Filter.Eventually.of_forall fun θ => (s θ).centered)).memLp
  apply integral_observation_mul_zero_of_bounded Prod.snd measurable_snd _
    (htotal.inner_const (𝕜 := ℝ) b).aestronglyMeasurable φ hφ hi
  intro ψ hψ C hC
  exact supportedDQM_boundedTest_totalScore_zero K ρ hc hcompact hI s hD hm htrace ψ hψ C hC b
end FormalDP
end

end
