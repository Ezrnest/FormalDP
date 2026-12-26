import FormalDP.Statistics.Models.GaussianLinearLocation
import FormalDP.Statistics.DensityModels.CentralL1FromDQM
import FormalDP.Papers.PreciseEfficiency.Applications.ScalarDP
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectivePartition

/-!
# Gaussian contrasts under approximate DP

The Gaussian contrasts use `eq:gaussian-linear-functional-constant`
and `eq:gaussian-linear-functional-statistic`
from the examples and their supplementary proofs.
The actual full-covariance model has the prescribed half-L1 score norm;
the source sign statistic is a global minimum-sensitivity calibrated query.
The same prescribed finite-budget sign release has exact risk and attains
the full original-data minimax value on a common slow score window.
Zero contrasts, finite zero-budget prefixes, and both profile endpoints are retained.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal Topology
namespace FormalDP
variable {p : ℕ}

def gaussianDPCentral (B : E p ≃L[ℝ] E p) (θ₀ : E p) :
    CentralL1DensityModel (gaussianLinearLocationReference B) (Set.univ : Set (E p)) :=
  (gaussianLinearLocationDQM B).toCentralL1 ⟨θ₀, Set.mem_univ _⟩

theorem gaussianDPCentral_law (B : E p ≃L[ℝ] E p) (θ₀ : E p) (θ : Set.univ (α := E p)) :
    (gaussianDPCentral B θ₀).modelLaw θ = gaussianLinearLocationLaw B θ.val :=
  gaussianLinearLocationDQM_law B θ

theorem gaussianDPCentral_identifiable (B : E p ≃L[ℝ] E p) (θ₀ : E p) :
    Function.Injective (dpAmbientScoreMap (gaussianDPCentral B θ₀).centerLaw
      (gaussianDPCentral B θ₀).score
      ((gaussianDPCentral B θ₀).score_integrable.integrable (by norm_num))
      (gaussianDPCentral B θ₀).score_centered) := by
  exact dpAmbientScoreMap_injective_of_fisher_pos _
    ((gaussianLinearLocationDQM B).score ⟨θ₀, Set.mem_univ _⟩)
    (gaussianLinearLocationDQM_fisher_posDef B _)

/-- The original half-L1 score norm for the full covariance model. -/
theorem gaussianDPCentral_score_norm (B : E p ≃L[ℝ] E p) (θ₀ h : E p) :
    ‖(gaussianDPCentral B θ₀).scoreHalfTangentCoordinate h‖ =
      ‖B.symm h‖ * (∫ x : ℝ, |x| ∂gaussianReal 0 1) / 2 := by
  rw [CentralL1DensityModel.scoreHalfTangentCoordinate_norm]
  change (∫ x, |⟪((gaussianLinearLocationDQM B).score ⟨θ₀, Set.mem_univ _⟩).toFun x, h⟫|
    ∂(gaussianLinearLocationReference B).withDensity
      (fun x => ((gaussianLinearLocationDQM B).density θ₀ x : ℝ≥0∞))) / 2 = _
  simp_rw [gaussianLinearLocationDQM_score]
  rw [gaussianLinearLocationDQM_law B ⟨θ₀, Set.mem_univ _⟩]
  have hh := gaussianLinearLocationDQM_score_abs_mean B ⟨θ₀, Set.mem_univ _⟩ h
  simp only [gaussianLinearLocationDQM_score] at hh
  rw [hh]

/-- The source's sign statistic satisfies the full calibration class. -/
theorem gaussianDPContrast_statistic_calibrated (B : E p ≃L[ℝ] E p) (θ₀ a : E p) :
    (gaussianDPCentral B θ₀).ScalarDPCalibratedStatistic (innerSL ℝ a)
      (gaussianLinearContrastStatistic B θ₀ a) := by
  refine ⟨gaussianLinearContrastStatistic_measurable B θ₀ a,
    ⟨_, gaussianLinearContrastStatistic_abs_le B θ₀ a⟩, ?_, ?_⟩
  · change (∫ x, gaussianLinearContrastStatistic B θ₀ a x
      ∂(gaussianLinearLocationReference B).withDensity
        (fun x => ((gaussianLinearLocationDQM B).density θ₀ x : ℝ≥0∞))) = 0
    rw [gaussianLinearLocationDQM_law B ⟨θ₀, Set.mem_univ _⟩]
    exact gaussianLinearContrastStatistic_mean B θ₀ a
  · intro h
    change (∫ x, ⟪((gaussianLinearLocationDQM B).score ⟨θ₀, Set.mem_univ _⟩).toFun x, h⟫ *
      gaussianLinearContrastStatistic B θ₀ a x ∂(gaussianLinearLocationReference B).withDensity
        (fun x => ((gaussianLinearLocationDQM B).density θ₀ x : ℝ≥0∞))) = ⟪a, h⟫
    simp_rw [gaussianLinearLocationDQM_score]
    rw [gaussianLinearLocationDQM_law B ⟨θ₀, Set.mem_univ _⟩]
    simpa only [gaussianLinearLocationDQM_score] using
      gaussianLinearContrastStatistic_score_pairing B ⟨θ₀, Set.mem_univ _⟩ a h

/-- Minimum global sensitivity, including a zero target and zero dimension. -/
theorem gaussianDPContrast_sensitivity (B : E p ≃L[ℝ] E p) (θ₀ a : E p) :
    (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) =
      2 * gaussianLinearContrastScale B a := by
  let M := gaussianDPCentral B θ₀
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  obtain ⟨hd0, _, L, hL, hLn⟩ := scalarSliceDualNorm_duality A (innerSL ℝ a)
    (gaussianDPCentral_identifiable B θ₀)
  have hup := M.scalarDPSensitivity_le_oscillation (gaussianDPCentral_identifiable B θ₀)
    (innerSL ℝ a) (gaussianLinearContrastStatistic B θ₀ a)
    (gaussianDPContrast_statistic_calibrated B θ₀ a)
  rw [gaussianLinearContrastStatistic_oscillation] at hup
  refine le_antisymm hup ?_
  change 2 * gaussianLinearContrastScale B a ≤ scalarSliceDualNorm A (innerSL ℝ a)
  by_cases hn : ‖B.toContinuousLinearMap.adjoint a‖ = 0
  · simpa [gaussianLinearContrastScale, hn] using hd0
  have hnpos : 0 < ‖B.toContinuousLinearMap.adjoint a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  have hq (h : E p) : ‖A h‖ =
      ‖B.symm h‖ * (∫ x : ℝ, |x| ∂gaussianReal 0 1) / 2 :=
    gaussianDPCentral_score_norm B θ₀ h
  have hbound := L.le_opNorm (A (B (B.toContinuousLinearMap.adjoint a)))
  rw [hL, hLn, hq, B.symm_apply_apply] at hbound
  have he : (innerSL ℝ a) (B (B.toContinuousLinearMap.adjoint a)) =
      ‖B.toContinuousLinearMap.adjoint a‖ ^ 2 := by
    change ⟪a, B.toContinuousLinearMap (B.toContinuousLinearMap.adjoint a)⟫ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [he, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hbound
  unfold gaussianLinearContrastScale
  rw [← mul_div_assoc, div_le_iff₀ standardNormal_abs_mean_pos]
  have hh : ‖B.toContinuousLinearMap.adjoint a‖ * (2 * ‖B.toContinuousLinearMap.adjoint a‖) ≤
      ‖B.toContinuousLinearMap.adjoint a‖ *
        (scalarSliceDualNorm A (innerSL ℝ a) * (∫ x : ℝ, |x| ∂gaussianReal 0 1)) := by
    nlinarith [hbound]
  exact le_of_mul_le_mul_left hh hnpos

/-- `eq:gaussian-linear-functional-constant`, in the actual covariance. -/
theorem gaussianDPContrast_sensitivity_sq (B : E p ≃L[ℝ] E p) (θ₀ a : E p) :
    (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) ^ 2 =
      2 * Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫ := by
  rw [gaussianDPContrast_sensitivity, gaussianLinearContrastScale_eq_sqrt, mul_pow,
    Real.sq_sqrt (by rw [gaussianLinearLocationCovariance_quadratic]; positivity)]
  ring

/-- The manuscript score norm, with the actual inverse-covariance Fisher operator. -/
theorem gaussianDPCentral_score_norm_explicit (B : E p ≃L[ℝ] E p) (θ₀ h : E p) :
    ‖(gaussianDPCentral B θ₀).scoreHalfTangentCoordinate h‖ =
      Real.sqrt ⟪h, fisherInformation ((gaussianLinearLocationDQM B).score
        ⟨θ₀, Set.mem_univ _⟩) h⟫ / Real.sqrt (2 * Real.pi) := by
  rw [gaussianDPCentral_score_norm, gaussianLinearLocationDQM_fisher]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  change ‖B.symm h‖ * (∫ x : ℝ, |x| ∂gaussianReal 0 1) / 2 =
    ‖B.symm h‖ / Real.sqrt (2 * Real.pi)
  rw [standardNormal_abs_mean]
  have hpdf : gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp [gaussianPDFReal_def]
  rw [hpdf]
  ring

/-- The exact range width in the original covariance units. -/
theorem gaussianDPContrast_sensitivity_eq_sqrt (B : E p ≃L[ℝ] E p) (θ₀ a : E p) :
    (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) =
      Real.sqrt (2 * Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫) := by
  have hn : 0 ≤ (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) := by
    rw [gaussianDPContrast_sensitivity]
    exact mul_nonneg (by norm_num) (gaussianLinearContrastScale_nonneg B a)
  apply (sq_eq_sq₀ hn (Real.sqrt_nonneg _)).mp
  rw [gaussianDPContrast_sensitivity_sq, Real.sq_sqrt (by
    rw [gaussianLinearLocationCovariance_quadratic]
    positivity)]

/-- The Gaussian contrast privacy-regime constant in the manuscript. -/
theorem gaussianDPContrast_constant (B : E p ≃L[ℝ] E p) (θ₀ a : E p) (κ : ℝ) :
    (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) ^ 2 * scalarProfileMoment κ =
      2 * Real.pi * scalarProfileMoment κ * ⟪a, gaussianLinearLocationCovariance B a⟫ := by
  rw [gaussianDPContrast_sensitivity_sq]
  ring

/-- The prescribed sign statistic attains minimum sensitivity in the complete class. -/
theorem gaussianDPContrast_statistic_minimizes (B : E p ≃L[ℝ] E p) (θ₀ a : E p) :
    (gaussianDPCentral B θ₀).ScalarDPCalibratedStatistic (innerSL ℝ a)
        (gaussianLinearContrastStatistic B θ₀ a) ∧
      scalarOscillation (gaussianLinearContrastStatistic B θ₀ a) =
        (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) := by
  exact ⟨gaussianDPContrast_statistic_calibrated B θ₀ a,
    (gaussianLinearContrastStatistic_oscillation B θ₀ a).trans
      (gaussianDPContrast_sensitivity B θ₀ a).symm⟩


/-- The fixed unit-width hyperplane query; its value on the hyperplane is zero. -/
def gaussianDPContrastQuery (θ₀ a x : E p) : ℝ := halfSign ⟪a, x - θ₀⟫

theorem gaussianDPContrastQuery_measurable (θ₀ a : E p) :
    Measurable (gaussianDPContrastQuery θ₀ a) :=
  measurable_halfSign.comp (by fun_prop)

theorem gaussianDPContrastQuery_abs_le (θ₀ a x : E p) :
    |gaussianDPContrastQuery θ₀ a x| ≤ 1 / 2 := halfSign_abs_le _

/-- Symmetry centers the actual fixed query, including a zero target. -/
theorem gaussianDPContrastQuery_mean (B : E p ≃L[ℝ] E p) (θ₀ a : E p) :
    (∫ x, gaussianDPContrastQuery θ₀ a x ∂gaussianLinearLocationLaw B θ₀) = 0 := by
  unfold gaussianLinearLocationLaw
  rw [integral_map (by fun_prop) (gaussianDPContrastQuery_measurable θ₀ a).aestronglyMeasurable]
  have he (z : E p) : gaussianDPContrastQuery θ₀ a (θ₀ + B z) =
      Real.sign ⟪B.toContinuousLinearMap.adjoint a, z⟫ / 2 := by
    unfold gaussianDPContrastQuery halfSign
    rw [add_sub_cancel_left]
    congr 2
    exact (B.toContinuousLinearMap.adjoint_inner_left z a).symm
  simp_rw [he]
  rw [integral_div, standardGaussian_sign_mean, zero_div]

/-- Restoring target units recovers exactly the source sign statistic. -/
theorem gaussianDPContrastQuery_restore (B : E p ≃L[ℝ] E p) (θ₀ a x : E p) :
    (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) *
      gaussianDPContrastQuery θ₀ a x = gaussianLinearContrastStatistic B θ₀ a x := by
  rw [gaussianDPContrast_sensitivity]
  unfold gaussianDPContrastQuery halfSign gaussianLinearContrastStatistic
  ring

/-- Identification with the generic centered linear statistic, with no nonzero-target assumption. -/
theorem gaussianDPContrastQuery_linearStatistic (B : E p ≃L[ℝ] E p) (θ₀ a : E p) :
    (gaussianDPCentral B θ₀).scalarDPLinearStatistic (innerSL ℝ a)
      (gaussianDPContrastQuery θ₀ a) = gaussianLinearContrastStatistic B θ₀ a := by
  funext x
  unfold CentralL1DensityModel.scalarDPLinearStatistic
  have hm : (∫ x, gaussianDPContrastQuery θ₀ a x ∂(gaussianDPCentral B θ₀).centerLaw) = 0 := by
    change (∫ x, gaussianDPContrastQuery θ₀ a x
      ∂(gaussianDPCentral B θ₀).modelLaw ⟨θ₀, Set.mem_univ _⟩) = 0
    rw [gaussianDPCentral_law, gaussianDPContrastQuery_mean]
  rw [hm, sub_zero, gaussianDPContrastQuery_restore]

/-- The source empirical sign release, centered at the prescribed local center. -/
def gaussianDPContrastMechanism (B : E p ≃L[ℝ] E p) (θ₀ a : E p)
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism (E p) (E 1) n :=
  dpFiniteBudgetAffineMeanMechanism
    (dpUnitScalarStatistic (gaussianDPContrastQuery θ₀ a)
      (gaussianDPContrastQuery_measurable θ₀ a) (gaussianDPContrastQuery_abs_le θ₀ a))
    (scalarE1 ⟪a, θ₀⟫) ((gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a))
    n ε δ hε hδ

theorem gaussianDPContrastMechanism_isApproxDP (B : E p ≃L[ℝ] E p) (θ₀ a : E p)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (gaussianDPContrastMechanism B θ₀ a n ε δ hε hδ) ε δ :=
  dpFiniteBudgetAffineMeanMechanism_isApproxDP _ _ _ n hε hδ

theorem gaussianDPContrastMechanism_eq_scalarQuery (B : E p ≃L[ℝ] E p) (θ₀ a : E p)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    gaussianDPContrastMechanism B θ₀ a n ε δ hε hδ =
      (gaussianDPCentral B θ₀).scalarDPQueryMechanism (innerSL ℝ a) (innerSL ℝ a)
        (gaussianDPContrastQuery θ₀ a) (gaussianDPContrastQuery_measurable θ₀ a)
        (gaussianDPContrastQuery_abs_le θ₀ a) n ε δ hε hδ := by
  unfold gaussianDPContrastMechanism CentralL1DensityModel.scalarDPQueryMechanism
  have hm : (∫ x, gaussianDPContrastQuery θ₀ a x ∂(gaussianDPCentral B θ₀).centerLaw) = 0 := by
    change (∫ x, gaussianDPContrastQuery θ₀ a x
      ∂(gaussianDPCentral B θ₀).modelLaw ⟨θ₀, Set.mem_univ _⟩) = 0
    rw [gaussianDPCentral_law, gaussianDPContrastQuery_mean]
  simp only [hm, mul_zero, sub_zero]
  rfl

/-- `eq:linear-functional-release` for the original Gaussian sign query. -/
theorem gaussianDPContrastMechanism_release_law (B : E p ≃L[ℝ] E p) (θ₀ a : E p)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) (S : Dataset (E p) n) :
    (gaussianDPContrastMechanism B θ₀ a n ε δ hε hδ).kernel S =
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).law.map
        (fun z => scalarE1 (⟪a, θ₀⟫ + (n : ℝ)⁻¹ *
          ∑ i, gaussianLinearContrastStatistic B θ₀ a (S i)) +
          (Real.sqrt (2 * Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫) /
            dpTau n ε δ) • z) := by
  have hr := (gaussianDPCentral B θ₀).scalarDPLinearStatistic_release_law
    (innerSL ℝ a) (gaussianDPContrastQuery θ₀ a) (gaussianDPContrastQuery_measurable θ₀ a)
    (gaussianDPContrastQuery_abs_le θ₀ a) hn hε hδ hγ S
  rw [← gaussianDPContrastMechanism_eq_scalarQuery, gaussianDPContrastQuery_linearStatistic,
    gaussianDPContrast_sensitivity_eq_sqrt] at hr
  exact hr

/-- Exact finite-sample bias, sampling variance, and privacy noise risk under the actual Gaussian law. -/
theorem gaussianDPContrastMechanism_squaredRisk (B : E p ≃L[ℝ] E p) (θ₀ a θ : E p)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (gaussianDPContrastMechanism B θ₀ a n ε δ hε hδ)
      (iidLaw (gaussianLinearLocationLaw B θ) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 ⟪a, θ⟫)) =
      ENNReal.ofReal (((∫ x, gaussianLinearContrastStatistic B θ₀ a x
          ∂gaussianLinearLocationLaw B θ) - ⟪a, θ - θ₀⟫) ^ 2 +
        variance (gaussianLinearContrastStatistic B θ₀ a) (gaussianLinearLocationLaw B θ) / n +
        (2 * Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫) *
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2) := by
  have hr := (gaussianDPCentral B θ₀).scalarDPLinearStatistic_squaredRisk
    (innerSL ℝ a) (gaussianDPContrastQuery θ₀ a) (gaussianDPContrastQuery_measurable θ₀ a)
    (gaussianDPContrastQuery_abs_le θ₀ a) ⟨θ, Set.mem_univ _⟩ hn hε hδ hγ
  rw [← gaussianDPContrastMechanism_eq_scalarQuery, gaussianDPContrastQuery_linearStatistic,
    gaussianDPCentral_law, gaussianDPContrast_sensitivity_sq] at hr
  exact hr

/-- The source's variance bound holds under every probability law. -/
theorem gaussianDPContrastStatistic_variance_le (B : E p ≃L[ℝ] E p) (θ₀ a : E p)
    (P : Measure (E p)) [IsProbabilityMeasure P] :
    variance (gaussianLinearContrastStatistic B θ₀ a) P ≤
      2 * Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫ / 4 := by
  have h := (gaussianDPCentral B θ₀).scalarDPLinearStatistic_variance_le
    (innerSL ℝ a) (gaussianDPContrastQuery θ₀ a) (gaussianDPContrastQuery_measurable θ₀ a)
    (gaussianDPContrastQuery_abs_le θ₀ a) P
  rwa [gaussianDPContrastQuery_linearStatistic, gaussianDPContrast_sensitivity_sq] at h

/-- The half-sign query has the exact normalized response in every direction. -/
theorem gaussianDPContrastQuery_calibration (B : E p ≃L[ℝ] E p) (θ₀ a h : E p) :
    (∫ x, ⟪(gaussianDPCentral B θ₀).score x, h⟫ * gaussianDPContrastQuery θ₀ a x
      ∂(gaussianDPCentral B θ₀).centerLaw) =
      ⟪a, h⟫ / (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) := by
  by_cases ha : a = 0
  · simp [ha, gaussianDPContrastQuery, halfSign]
  have hat : innerSL ℝ a ≠ 0 := by
    intro hz
    have he := congrArg (fun f : E p →L[ℝ] ℝ => f a) hz
    change ⟪a, a⟫ = 0 at he
    exact ha (inner_self_eq_zero.mp he)
  have hd := (gaussianDPCentral B θ₀).scalarDPSensitivity_pos
    (gaussianDPCentral_identifiable B θ₀) (innerSL ℝ a) hat
  have hp := (gaussianDPContrast_statistic_calibrated B θ₀ a).2.2.2 h
  simp_rw [← gaussianDPContrastQuery_restore B θ₀ a] at hp
  have he : (fun x => ⟪(gaussianDPCentral B θ₀).score x, h⟫ *
      ((gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) * gaussianDPContrastQuery θ₀ a x)) =
      (fun x => (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) *
        (⟪(gaussianDPCentral B θ₀).score x, h⟫ * gaussianDPContrastQuery θ₀ a x)) := by
    funext x
    ring
  rw [he, integral_const_mul] at hp
  apply (eq_div_iff hd.ne').mpr
  simpa only [mul_comm, innerSL_apply_apply] using hp

/-- The specified Gaussian sign release attains `2π vκ aᵀΣa` on the same
slow score window as the full original-data DP minimax risk. -/
theorem exists_gaussianDPContrast_efficiency_window
    (B : E p ≃L[ℝ] E p) (θ₀ a : E p) (ha : a ≠ 0)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ R : ℕ → ℝ, (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (gaussianDPContrastMechanism B θ₀ a n
        (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk (fun θ : Set.univ (α := E p) => gaussianLinearLocationLaw B θ.val)
          (fun θ => scalarE1 ⟪a, θ.val⟫)
          (gaussianDPContrastMechanism B θ₀ a n (ε n) (δ n) (hε n) (hδ n))
          (ContinuousLinearMap.id ℝ (E 1))
          ((gaussianDPCentral B θ₀).scoreHalfTangentWindow R
            (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (2 * Real.pi * scalarProfileMoment κ *
          ⟪a, gaussianLinearLocationCovariance B a⟫))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk (fun θ : Set.univ (α := E p) => gaussianLinearLocationLaw B θ.val)
          (fun θ => scalarE1 ⟪a, θ.val⟫) n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          ((gaussianDPCentral B θ₀).scoreHalfTangentWindow R
            (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (2 * Real.pi * scalarProfileMoment κ *
          ⟪a, gaussianLinearLocationCovariance B a⟫))) := by
  have hat : innerSL ℝ a ≠ 0 := by
    intro hz
    have he := congrArg (fun f : E p →L[ℝ] ℝ => f a) hz
    change ⟪a, a⟫ = 0 at he
    exact ha (inner_self_eq_zero.mp he)
  obtain ⟨R, hRnn, hR, hphys, hpriv, _, hrisk, hmin⟩ :=
    (gaussianDPCentral B θ₀).exists_scalarDPQuery_efficiency_window
      (gaussianDPCentral_identifiable B θ₀) (innerSL ℝ a) hat
      (innerSL ℝ a) (innerSL ℝ a).hasFDerivAt
      (gaussianDPContrastQuery θ₀ a) (gaussianDPContrastQuery_measurable θ₀ a)
      (gaussianDPContrastQuery_abs_le θ₀ a) (gaussianDPContrastQuery_calibration B θ₀ a)
      ε δ hε hδ hτ hlam hκ0 hκ1 hκ
  have hlaw : (gaussianDPCentral B θ₀).modelLaw =
      (fun θ : Set.univ (α := E p) => gaussianLinearLocationLaw B θ.val) :=
    funext (gaussianDPCentral_law B θ₀)
  refine ⟨R, hRnn, hR, hphys, ?_, ?_, ?_⟩
  · simpa only [← gaussianDPContrastMechanism_eq_scalarQuery] using hpriv
  · simpa only [← gaussianDPContrastMechanism_eq_scalarQuery, gaussianDPContrast_constant,
      hlaw, innerSL_apply_apply] using hrisk
  · simpa only [gaussianDPContrast_constant, hlaw, innerSL_apply_apply] using hmin

/-- The zero contrast is released exactly, for every sample size and budget. -/
theorem gaussianDPContrastMechanism_zero (B : E p ≃L[ℝ] E p) (θ₀ : E p)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    gaussianDPContrastMechanism B θ₀ 0 n ε δ hε hδ =
      Mechanism.deterministic (fun _ => (0 : E 1)) measurable_const := by
  apply Mechanism.ext
  apply Kernel.ext
  intro S
  unfold gaussianDPContrastMechanism dpFiniteBudgetAffineMeanMechanism
  rw [Mechanism.postprocess_apply, Mechanism.deterministic_apply]
  rw [gaussianDPContrast_sensitivity]
  simp [gaussianLinearContrastScale, scalarE1]

/-- The same release has zero risk for the zero target without any asymptotic conditions. -/
theorem gaussianDPContrastMechanism_risk_zero (B : E p ≃L[ℝ] E p) (θ₀ θ : E p)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    mechanismRisk (gaussianDPContrastMechanism B θ₀ 0 n ε δ hε hδ)
      (iidLaw (gaussianLinearLocationLaw B θ) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 ⟪(0 : E p), θ⟫)) = 0 := by
  rw [gaussianDPContrastMechanism_zero,
    mechanismRisk_deterministic _ _ _ _ (measurable_quadraticLoss _ _)]
  simp [scalarE1, quadraticLoss]

/-- Full-mechanism minimax risk for the zero contrast on any parameter set. -/
theorem gaussianDPContrast_minimax_zero (B : E p ≃L[ℝ] E p)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (T : Set (Set.univ (α := E p))) :
    approxDPMinimaxRisk (fun θ : Set.univ (α := E p) => gaussianLinearLocationLaw B θ.val)
      (fun θ => scalarE1 ⟪(0 : E p), θ.val⟫) n ε δ
      (ContinuousLinearMap.id ℝ (E 1)) T = 0 := by
  apply le_antisymm _ bot_le
  refine (approxDPMinimaxRisk_le _ _ _
    (gaussianDPContrastMechanism_isApproxDP B 0 0 n hε hδ) _ T).trans ?_
  unfold worstCaseQuadraticRisk
  apply iSup_le
  intro θ
  exact le_of_eq (gaussianDPContrastMechanism_risk_zero B 0 θ.val.val n hε hδ)

/-- A finite zero-budget or empty-sample prefix uses the known local target. -/
theorem gaussianDPContrastMechanism_fallback (B : E p ≃L[ℝ] E p) (θ₀ a : E p)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hz : n = 0 ∨ dpGamma ε δ = 0) :
    gaussianDPContrastMechanism B θ₀ a n ε δ hε hδ =
      Mechanism.deterministic (fun _ => scalarE1 ⟪a, θ₀⟫) measurable_const := by
  apply Mechanism.ext
  apply Kernel.ext
  intro S
  unfold gaussianDPContrastMechanism dpFiniteBudgetAffineMeanMechanism dpFiniteBudgetMeanMechanism
  rw [ite_eq_left hz, Mechanism.postprocess_apply, Mechanism.deterministic_apply]
  simp [Mechanism.deterministic_apply]

/-- The actual Gaussian risk obeys the source's variance envelope. -/
theorem gaussianDPContrastMechanism_squaredRisk_le (B : E p ≃L[ℝ] E p) (θ₀ a θ : E p)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (gaussianDPContrastMechanism B θ₀ a n ε δ hε hδ)
      (iidLaw (gaussianLinearLocationLaw B θ) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 ⟪a, θ⟫)) ≤
      ENNReal.ofReal (((∫ x, gaussianLinearContrastStatistic B θ₀ a x
          ∂gaussianLinearLocationLaw B θ) - ⟪a, θ - θ₀⟫) ^ 2 +
        (2 * Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫) / (4 * n) +
        (2 * Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫) *
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2) := by
  rw [gaussianDPContrastMechanism_squaredRisk B θ₀ a θ hn hε hδ hγ]
  apply ENNReal.ofReal_le_ofReal
  have hv := div_le_div_of_nonneg_right
    (gaussianDPContrastStatistic_variance_le B θ₀ a (gaussianLinearLocationLaw B θ))
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [div_div] at hv
  linarith

/-- The pure-DP endpoint is `4π aᵀΣa`, as in the source specialization. -/
theorem gaussianDPContrast_pure_constant (B : E p ≃L[ℝ] E p) (θ₀ a : E p) :
    (gaussianDPCentral B θ₀).scalarDPSensitivity (innerSL ℝ a) ^ 2 * scalarProfileMoment 1 =
      4 * Real.pi * ⟪a, gaussianLinearLocationCovariance B a⟫ := by
  rw [gaussianDPContrast_constant, scalarProfileMoment_one]
  ring

end FormalDP
