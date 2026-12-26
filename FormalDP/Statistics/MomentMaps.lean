import FormalDP.Statistics.DQM.Basic
import FormalDP.Statistics.Scores.Covariance
import FormalDP.Statistics.DensityModels.Score
import Mathlib.Analysis.Matrix.Normed

/-!
# Statistics / MomentMaps

The mean and covariance of bounded statistics vary continuously with the model law.
-/

section

/-! Actual mean maps of diameter-bounded statistics under a dominated DQM model.
The L¹-C¹ assumption supplies regularity; DQM identifies the derivative with the score. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}

/-- Vector-valued bounded tests act continuously on scalar L¹ densities. -/
def boundedVectorTestL1 (φ : X → E d) (hφ : AEStronglyMeasurable φ μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) : Lp ℝ 1 μ →L[ℝ] E d :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E d →L[ℝ] E d).flip.lpPairing μ ∞ 1
    ((memLp_top_of_bound hφ C hC).toLp φ)

theorem boundedVectorTestL1_apply (φ : X → E d) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (f : Lp ℝ 1 μ) :
    boundedVectorTestL1 φ hφ C hC f = ∫ x, f x • φ x ∂μ := by
  rw [boundedVectorTestL1, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(memLp_top_of_bound hφ C hC).coeFn_toLp] with x hx
  simp [hx]

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The mean is defined using the model's actual probability laws. -/
def statisticMeanMap (Φ : UnitDiameterStatistic X (E d)) (θ : E p) : E d :=
  ∫ x, Φ.toFun x ∂μ.withDensity (fun x => M.density θ x)

theorem boundedVectorTest_density_eq (φ : X → E d) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (θ : U) :
    boundedVectorTestL1 φ hφ C hC (M.densityL1Map θ.val) =
      ∫ x, φ x ∂μ.withDensity (fun x => M.density θ.val x) := by
  rw [boundedVectorTestL1_apply, integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)]
  apply integral_congr_ae
  filter_upwards [M.densityL1Map_coe θ] with x hx
  simp only [hx, NNReal.smul_def]

theorem boundedVectorTest_derivative_eq (φ : X → E d) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (θ : U) (h : E p) :
    (boundedVectorTestL1 φ hφ C hC).comp (M.densityL1Derivative θ) h =
      ∫ x, ⟪(M.score θ).toFun x, h⟫ • φ x
        ∂μ.withDensity (fun x => M.density θ.val x) := by
  rw [ContinuousLinearMap.comp_apply, boundedVectorTestL1_apply,
    integral_withDensity_eq_integral_smul₀ (M.measurable_density θ)]
  apply integral_congr_ae
  filter_upwards [M.densityL1Derivative_coe θ h] with x hx
  simp only [hx, NNReal.smul_def, mul_smul]

include M in
/-- Diameter bounds suffice even when the dominating measure is infinite. -/
theorem statistic_bounded_test (Φ : UnitDiameterStatistic X (E d)) (θ : U) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, ‖Φ.toFun x‖ ≤ C := by
  letI := M.probability θ
  let x₀ := Classical.choice (nonempty_of_isProbabilityMeasure
    (μ.withDensity (fun x => M.density θ.val x)))
  refine ⟨1 + ‖Φ.toFun x₀‖, Filter.Eventually.of_forall fun x => ?_⟩
  calc
    ‖Φ.toFun x‖ ≤ ‖Φ.toFun x - Φ.toFun x₀‖ + ‖Φ.toFun x₀‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + ‖Φ.toFun x₀‖ := by linarith [Φ.diameter_le x x₀]

/-- The derivative of the actual vector mean is the manuscript's score operator. -/
theorem statisticMeanMap_hasFDerivAt (Φ : UnitDiameterStatistic X (E d)) (θ : U) :
    HasFDerivAt (M.statisticMeanMap Φ)
      (scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2)) θ.val := by
  obtain ⟨C, hC⟩ := M.statistic_bounded_test Φ θ
  let T := boundedVectorTestL1 Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC
  have he : T.comp (M.densityL1Derivative θ) =
      scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2) := by
    apply ContinuousLinearMap.ext
    intro h
    exact M.boundedVectorTest_derivative_eq Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC θ h
  rw [← he]
  apply (T.hasFDerivAt.comp θ.val (M.densityL1Map_hasFDerivAt θ)).congr_of_eventuallyEq
  filter_upwards [M.open_domain.mem_nhds θ.property] with t ht
  exact (M.boundedVectorTest_density_eq Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC ⟨t, ht⟩).symm

/-- L¹-C¹ density regularity makes every bounded statistic's actual mean C¹. -/
theorem statisticMeanMap_contDiffOn (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (Φ : UnitDiameterStatistic X (E d)) : ContDiffOn ℝ 1 (M.statisticMeanMap Φ) U := by
  by_cases hU : U.Nonempty
  · obtain ⟨θ, hθ⟩ := hU
    obtain ⟨C, hC⟩ := M.statistic_bounded_test Φ ⟨θ, hθ⟩
    let T := boundedVectorTestL1 Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC
    apply (T.contDiff.comp_contDiffOn hC1).congr
    intro t ht
    exact (M.boundedVectorTest_density_eq Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC ⟨t, ht⟩).symm
  · exact fun θ hθ => (hU ⟨θ, hθ⟩).elim
end DQMDensityModel
end FormalDP
end

end

section

/-! Continuity of the actual covariance under the manuscript's dominated DQM model.
Bounded test expectations suffice; no continuity of the score or invertibility is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}

/-- Coordinate covariance is the actual scalar covariance, including singular laws. -/
theorem statisticCovarianceMatrix_eq_covariance [IsProbabilityMeasure μ]
    (Φ : UnitDiameterStatistic X (E d)) (i j : Fin d) :
    statisticCovarianceMatrix Φ μ i j =
      covariance (fun x => Φ.toFun x i) (fun x => Φ.toFun x j) μ := by
  have hm (k : Fin d) : (∫ x, Φ.toFun x k ∂μ) = (∫ x, Φ.toFun x ∂μ) k := by
    simpa only [EuclideanSpace.basisFun_inner] using integral_inner (𝕜 := ℝ)
      ((Φ.memLp μ 2).integrable (by norm_num)) (EuclideanSpace.basisFun (Fin d) ℝ k)
  rw [statisticCovarianceMatrix_apply]
  simp only [EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real,
    centeredStatistic, covariance, hm, PiLp.sub_apply]

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Covariance of two bounded measurable tests varies continuously with the parameter. -/
theorem boundedCovariance_continuousOn (f g : X → ℝ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (C D : ℝ) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hD : ∀ᵐ x ∂μ, ‖g x‖ ≤ D) :
    ContinuousOn (fun θ : E p => covariance f g
      (μ.withDensity (fun x => M.density θ x))) U := by
  have hfg : ∀ᵐ x ∂μ, ‖f x * g x‖ ≤ |C| * |D| := by
    filter_upwards [hC, hD] with x hx hy
    rw [norm_mul]
    exact mul_le_mul (hx.trans (le_abs_self C)) (hy.trans (le_abs_self D))
      (norm_nonneg _) (abs_nonneg _)
  have hc := (M.boundedExpectation_continuousOn (fun x => f x * g x)
    (hf.mul hg) (|C| * |D|) hfg).sub
    ((M.boundedExpectation_continuousOn f hf C hC).mul
      (M.boundedExpectation_continuousOn g hg D hD))
  apply hc.congr
  intro θ hθ
  letI := M.probability ⟨θ, hθ⟩
  have ha := withDensity_absolutelyContinuous μ (fun x => M.density θ x)
  exact (covariance_eq_sub (MemLp.of_bound (hf.mono_ac ha) C (ha.ae_le hC))
    (MemLp.of_bound (hg.mono_ac ha) D (ha.ae_le hD)))

/-- The actual matrix covariance is continuous on the model's parameter domain.
DQM already suffices; the later inverse construction uses the stronger L¹-C¹ assumption. -/
theorem statisticCovarianceMatrix_continuous (Φ : UnitDiameterStatistic X (E d)) :
    Continuous (fun θ : U => statisticCovarianceMatrix Φ
      (μ.withDensity (fun x => M.density θ.val x))) := by
  by_cases hU : U.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hU
    obtain ⟨C, hC⟩ := M.statistic_bounded_test Φ ⟨θ₀, hθ₀⟩
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hb (k : Fin d) : ∀ᵐ x ∂μ, ‖Φ.toFun x k‖ ≤ C :=
      hC.mono fun x hx => (PiLp.norm_apply_le (Φ.toFun x) k).trans hx
    have hm (k : Fin d) : AEStronglyMeasurable (fun x => Φ.toFun x k) μ := by
      have h := Φ.measurable_toFun
      fun_prop
    have hc := (M.boundedCovariance_continuousOn (fun x => Φ.toFun x i)
      (fun x => Φ.toFun x j) (hm i) (hm j) C C (hb i) (hb j)).restrict
    apply hc.congr
    intro θ
    exact (statisticCovarianceMatrix_eq_covariance Φ i j).symm
  · haveI : IsEmpty U := ⟨fun θ => hU ⟨θ.val, θ.property⟩⟩
    exact continuous_iff_continuousAt.mpr (fun θ => isEmptyElim θ)
end DQMDensityModel
end FormalDP
end

end

section

/-! Uniform L¹ control of actual bounded expectations and their score derivatives.
The bounds are chosen before the test and its output dimension. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}

/-- A vector test bounded by C defines an L¹ functional of operator norm at most C. -/
theorem boundedVectorTestL1_norm_le (φ : X → E d) (hφ : AEStronglyMeasurable φ μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    ‖boundedVectorTestL1 φ hφ C hC‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro f
  rw [boundedVectorTestL1_apply]
  have hf : Integrable f μ := memLp_one_iff_integrable.mp (Lp.memLp f)
  have he : (∫ x, ‖f x‖ ∂μ) = ‖f‖ := by
    rw [integral_norm_eq_toL1_norm f hf, Integrable.toL1_coeFn]
  calc
    ‖∫ x, f x • φ x ∂μ‖ ≤ ∫ x, ‖f x‖ * C ∂μ := by
      apply norm_integral_le_of_norm_le (hf.norm.mul_const C)
      filter_upwards [hC] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = C * ‖f‖ := by rw [integral_mul_const, he, mul_comm]

/-- The scalar L¹ pairing has the same uniform bound. -/
theorem boundedTestL1_norm_le (f : X → ℝ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖boundedTestL1 f hf C hC‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro g
  rw [boundedTestL1_apply]
  have hg : Integrable g μ := memLp_one_iff_integrable.mp (Lp.memLp g)
  have he : (∫ x, ‖g x‖ ∂μ) = ‖g‖ := by
    rw [integral_norm_eq_toL1_norm g hg, Integrable.toL1_coeFn]
  calc
    ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, C * ‖g x‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hg.norm.const_mul C)
      filter_upwards [hC] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = C * ‖g‖ := by rw [integral_const_mul, he]

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Uniform change of bounded scalar expectations, with the actual density distance. -/
theorem boundedExpectation_dist_le (f : X → ℝ) (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (θ t : U) :
    dist (∫ x, f x ∂μ.withDensity (fun x => M.density θ.val x))
      (∫ x, f x ∂μ.withDensity (fun x => M.density t.val x)) ≤
        C * dist (M.densityL1Map θ.val) (M.densityL1Map t.val) := by
  rw [← M.boundedTest_density_eq f hf C hC θ, ← M.boundedTest_density_eq f hf C hC t]
  exact ((boundedTestL1 f hf C hC).lipschitz.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_right (boundedTestL1_norm_le f hf hC0 hC) (dist_nonneg))

/-- Uniform change of actual vector means, independent of the statistic dimension. -/
theorem statisticMeanMap_dist_le (Φ : UnitDiameterStatistic X (E d))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖Φ.toFun x‖ ≤ C) (θ t : U) :
    dist (M.statisticMeanMap Φ θ.val) (M.statisticMeanMap Φ t.val) ≤
      C * dist (M.densityL1Map θ.val) (M.densityL1Map t.val) := by
  let T := boundedVectorTestL1 Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC
  have he (u : U) : T (M.densityL1Map u.val) = M.statisticMeanMap Φ u.val :=
    M.boundedVectorTest_density_eq Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC u
  rw [← he θ, ← he t]
  exact (T.lipschitz.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right
    (boundedVectorTestL1_norm_le Φ.toFun Φ.measurable_toFun.aestronglyMeasurable hC0 hC) dist_nonneg)

/-- The actual score operator changes uniformly with the L¹ density derivative. -/
theorem statisticScoreOperator_dist_le (Φ : UnitDiameterStatistic X (E d))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖Φ.toFun x‖ ≤ C) (θ t : U) :
    dist (scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2))
      (scoreOperator (M.score t) Φ.toFun (Φ.memLp _ 2)) ≤
        C * dist (M.densityL1Derivative θ) (M.densityL1Derivative t) := by
  let T := boundedVectorTestL1 Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC
  have he (u : U) : T.comp (M.densityL1Derivative u) =
      scoreOperator (M.score u) Φ.toFun (Φ.memLp _ 2) := by
    apply ContinuousLinearMap.ext
    intro h
    exact M.boundedVectorTest_derivative_eq Φ.toFun Φ.measurable_toFun.aestronglyMeasurable C hC u h
  rw [← he θ, ← he t, dist_eq_norm, ← ContinuousLinearMap.comp_sub, dist_eq_norm]
  exact (T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right
    (boundedVectorTestL1_norm_le Φ.toFun Φ.measurable_toFun.aestronglyMeasurable hC0 hC) (norm_nonneg _))

/-- C¹ controls the actual density derivative continuously in operator norm. -/
theorem densityL1Derivative_continuous (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) :
    Continuous M.densityL1Derivative := by
  have hc := (hC1.continuousOn_fderiv_of_isOpen M.open_domain (by norm_num)).restrict
  apply hc.congr
  intro θ
  exact (M.densityL1Map_hasFDerivAt θ).fderiv

/-- One parameter neighborhood controls all bounded statistics and all dimensions,
for both the actual means and actual score operators. -/
theorem eventually_uniform_statistic_mean_score
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 θ, ∀ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)),
      (∀ᵐ x ∂μ, ‖Φ.toFun x‖ ≤ 1) →
      dist (M.statisticMeanMap Φ t.val) (M.statisticMeanMap Φ θ.val) < ε ∧
      dist (scoreOperator (M.score t) Φ.toFun (Φ.memLp _ 2))
        (scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2)) < ε := by
  have hd : Continuous (fun t : U => M.densityL1Map t.val) := hC1.continuousOn.restrict
  have hD := M.densityL1Derivative_continuous hC1
  have he := (hd.continuousAt (x := θ)).dist (continuousAt_const (y := M.densityL1Map θ.val))
  have hE := (hD.continuousAt (x := θ)).dist (continuousAt_const (y := M.densityL1Derivative θ))
  have he0 : dist (M.densityL1Map θ.val) (M.densityL1Map θ.val) < ε := by simpa
  have hE0 : dist (M.densityL1Derivative θ) (M.densityL1Derivative θ) < ε := by simpa
  filter_upwards [he.eventually (eventually_lt_nhds he0),
    hE.eventually (eventually_lt_nhds hE0)] with t ht hT
  intro d Φ hΦ
  constructor
  · exact (M.statisticMeanMap_dist_le Φ zero_le_one hΦ t θ).trans_lt (by simpa using ht)
  · exact (M.statisticScoreOperator_dist_le Φ zero_le_one hΦ t θ).trans_lt (by simpa using hT)
end DQMDensityModel
end FormalDP
end

end

section

/-! Uniform covariance stability from the actual L¹ density distance.
All coordinate tests and all output dimensions share one parameter neighborhood. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix.Norms.Elementwise
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Unit bounded scalar tests have covariance modulus at most three times the
L¹ density distance, with no smoothness assumption beyond the actual model. -/
theorem boundedCovariance_dist_le (f g : X → ℝ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf1 : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hg1 : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) (θ t : U) :
    dist (covariance f g (μ.withDensity (fun x => M.density θ.val x)))
      (covariance f g (μ.withDensity (fun x => M.density t.val x))) ≤
        3 * dist (M.densityL1Map θ.val) (M.densityL1Map t.val) := by
  let P (u : U) := μ.withDensity (fun x => M.density u.val x)
  let e (u : U) (k : X → ℝ) := ∫ x, k x ∂P u
  let D := dist (M.densityL1Map θ.val) (M.densityL1Map t.val)
  have hac (u : U) := withDensity_absolutelyContinuous μ (fun x => M.density u.val x)
  have hm (u : U) (k : X → ℝ) (hk : AEStronglyMeasurable k μ)
      (hk1 : ∀ᵐ x ∂μ, ‖k x‖ ≤ 1) : MemLp k 2 (P u) :=
    MemLp.of_bound (hk.mono_ac (hac u)) 1 ((hac u).ae_le hk1)
  have hb (u : U) (k : X → ℝ) (hk1 : ∀ᵐ x ∂μ, ‖k x‖ ≤ 1) : ‖e u k‖ ≤ 1 := by
    letI := M.probability u
    simpa [e, P] using norm_integral_le_of_norm_le_const ((hac u).ae_le hk1)
  have hfg : ∀ᵐ x ∂μ, ‖f x * g x‖ ≤ 1 := by
    filter_upwards [hf1, hg1] with x hx hy
    simpa only [norm_mul, one_mul] using mul_le_mul hx hy (norm_nonneg _) zero_le_one
  have hd (k : X → ℝ) (hk : AEStronglyMeasurable k μ)
      (hk1 : ∀ᵐ x ∂μ, ‖k x‖ ≤ 1) : ‖e θ k - e t k‖ ≤ D := by
    simpa only [one_mul, dist_eq_norm, e, P, D] using M.boundedExpectation_dist_le k hk zero_le_one hk1 θ t
  have hprod : ‖e θ f * e θ g - e t f * e t g‖ ≤ 2 * D := by
    calc
      _ = ‖(e θ f - e t f) * e θ g + e t f * (e θ g - e t g)‖ := by congr 1; ring
      _ ≤ ‖(e θ f - e t f) * e θ g‖ + ‖e t f * (e θ g - e t g)‖ := norm_add_le _ _
      _ ≤ D * 1 + 1 * D := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul (hd f hf hf1) (hb θ g hg1) (norm_nonneg _) dist_nonneg)
          (mul_le_mul (hb t f hf1) (hd g hg hg1) (norm_nonneg _) zero_le_one)
      _ = 2 * D := by ring
  have he (u : U) : covariance f g (P u) = e u (fun x => f x * g x) - e u f * e u g := by
    letI := M.probability u
    exact covariance_eq_sub (hm u f hf hf1) (hm u g hg hg1)
  change dist (covariance f g (P θ)) (covariance f g (P t)) ≤ 3 * D
  rw [he θ, he t, dist_eq_norm]
  calc
    _ = ‖(e θ (fun x => f x * g x) - e t (fun x => f x * g x)) -
        (e θ f * e θ g - e t f * e t g)‖ := by congr 1; ring
    _ ≤ ‖e θ (fun x => f x * g x) - e t (fun x => f x * g x)‖ +
        ‖e θ f * e θ g - e t f * e t g‖ := norm_sub_le _ _
    _ ≤ D + 2 * D := add_le_add (hd _ (hf.mul hg) hfg) hprod
    _ = 3 * D := by ring

/-- The matrix elementwise norm has the same dimension-independent covariance bound.
This norm is used only for finite-dimensional topology, not as an operator norm. -/
theorem statisticCovarianceMatrix_dist_le (Φ : UnitDiameterStatistic X (E d))
    (hΦ : ∀ᵐ x ∂μ, ‖Φ.toFun x‖ ≤ 1) (θ t : U) :
    dist (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ.val x)))
      (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density t.val x))) ≤
        3 * dist (M.densityL1Map θ.val) (M.densityL1Map t.val) := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro j
  have hb (k : Fin d) : ∀ᵐ x ∂μ, ‖Φ.toFun x k‖ ≤ 1 :=
    hΦ.mono fun x hx => (PiLp.norm_apply_le (Φ.toFun x) k).trans hx
  have hm (k : Fin d) : AEStronglyMeasurable (fun x => Φ.toFun x k) μ := by
    have h := Φ.measurable_toFun
    fun_prop
  simpa only [Matrix.sub_apply, statisticCovarianceMatrix_eq_covariance, dist_eq_norm] using
    M.boundedCovariance_dist_le _ _ (hm i) (hm j) (hb i) (hb j) θ t

/-- Centering by any fixed observed input gives the same covariance bound for every
original diameter-one statistic, without an extra norm restriction on the statistic. -/
theorem statisticCovarianceMatrix_dist_le_of_diameter (Φ : UnitDiameterStatistic X (E d))
    (x₀ : X) (θ t : U) :
    dist (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ.val x)))
      (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density t.val x))) ≤
        3 * dist (M.densityL1Map θ.val) (M.densityL1Map t.val) := by
  have hΦ : ∀ᵐ x ∂μ, ‖(Φ.translate (-Φ.toFun x₀)).toFun x‖ ≤ 1 :=
    Eventually.of_forall fun x => by simpa only [UnitDiameterStatistic.translate, ← sub_eq_add_neg] using Φ.diameter_le x x₀
  simpa only [statisticCovarianceMatrix_translate] using
    M.statisticCovarianceMatrix_dist_le (Φ.translate (-Φ.toFun x₀)) hΦ θ t

/-- DQM continuity alone controls covariance uniformly over all statistics and dimensions. -/
theorem eventually_uniform_statistic_covariance (θ : U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 θ, ∀ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)),
      dist (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density t.val x)))
        (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ.val x))) < ε := by
  letI := M.probability θ
  let x₀ := Classical.choice (nonempty_of_isProbabilityMeasure
    (μ.withDensity (fun x => M.density θ.val x)))
  have hc : ContinuousAt (fun t : U => M.densityL1Map t.val) θ :=
    (M.densityL1Map_hasFDerivAt θ).continuousAt.comp continuousAt_subtype_val
  have hd := hc.dist (continuousAt_const (y := M.densityL1Map θ.val))
  have he : dist (M.densityL1Map θ.val) (M.densityL1Map θ.val) < ε / 3 := by simpa using (div_pos hε (by norm_num : (0 : ℝ) < 3))
  filter_upwards [hd.eventually (eventually_lt_nhds he)] with t ht
  intro d Φ
  exact (M.statisticCovarianceMatrix_dist_le_of_diameter Φ x₀ t θ).trans_lt (by linarith)
/-- A single neighborhood controls both actual matrices uniformly over every
parameter-dimensional diameter-one statistic. This is the input needed for
fixed-dimension compression of the unified information region. -/
theorem eventually_uniform_statistic_matrices
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 θ, ∀ Φ : UnitDiameterStatistic X (E p),
      dist (statisticScoreMatrix (M.score t) Φ) (statisticScoreMatrix (M.score θ) Φ) < ε ∧
      dist (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density t.val x)))
        (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ.val x))) < ε := by
  letI := M.probability θ
  let x₀ := Classical.choice (nonempty_of_isProbabilityMeasure
    (μ.withDensity (fun x => M.density θ.val x)))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (operatorMatrix p).toContinuousLinearMap.uniformContinuous ε hε
  filter_upwards [M.eventually_uniform_statistic_mean_score hC1 θ hδ,
    M.eventually_uniform_statistic_covariance θ hε] with t ht hv
  intro Φ
  refine ⟨?_, hv p Φ⟩
  let Ψ := Φ.translate (-Φ.toFun x₀)
  have hΨ : ∀ᵐ x ∂μ, ‖Ψ.toFun x‖ ≤ 1 :=
    Eventually.of_forall fun x => by simpa only [Ψ, UnitDiameterStatistic.translate, ← sub_eq_add_neg] using Φ.diameter_le x x₀
  have he := hd (ht p Ψ hΨ).2
  change dist (statisticScoreMatrix (M.score t) Ψ) (statisticScoreMatrix (M.score θ) Ψ) < ε at he
  simpa only [Ψ, statisticScoreMatrix_translate] using he
end FormalDP.DQMDensityModel
end

end
