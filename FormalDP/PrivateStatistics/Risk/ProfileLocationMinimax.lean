import FormalDP.PrivateStatistics.Risk.ProfileAdditiveLocation
import FormalDP.Probability.LinearImageMoments
import FormalDP.PrivateStatistics.Risk.ProfileLocationReduction
import FormalDP.Probability.GaussianSmallBall
import FormalDP.LinearAlgebra.Factorization
import FormalDP.PrivateStatistics.Risk.ProfileNoise
import FormalDP.Privacy.LinearProfileNoise
import FormalDP.PrivateStatistics.Risk.ScalarProfileSymmetrization
import FormalDP.PrivateStatistics.Risk.ScalarProfileConstant
import FormalDP.Privacy.ProfilePullback
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Centered additive competitors for finite-dimensional profile location minimax. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP

/-- A feasible centered finite-second-moment additive noise law with its actual
profile kernel. No optimal law or attainment is assumed. -/
structure CenteredAdditiveProfile (κ : ℝ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] where
  noise : ProbabilityMeasure E
  kernel : ProfileKernel κ E E
  additive : ∀ x, kernel.kernel x = (noise : Measure E).map (fun z => x + z)
  centered : ∫ z : E, z ∂(noise : Measure E) = 0
  finiteMoment : probabilityMeasureNormSecondMoment noise ≠ ∞

/-- Infimum of a nonnegative loss over centered feasible additive noise laws.
The infimum is infinity when the feasible class is empty. -/
def centeredAdditiveProfileValue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (κ : ℝ) (loss : E → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ A : CenteredAdditiveProfile κ E, ∫⁻ z, loss z ∂(A.noise : Measure E)

/-- Every nontrivial real normed input space inherits the sharp scalar
second-moment lower bound by a norm-one linear readout. No symmetry of the
noise or finite-dimensionality of the input is required. -/
theorem CenteredAdditiveProfile.normSecondMoment_lower_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Nontrivial G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {κ : ℝ} (A : CenteredAdditiveProfile κ G) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (scalarProfileMoment κ) ≤
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(A.noise : Measure G) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  obtain ⟨L, hLnorm, hLx⟩ := exists_dual_vector ℝ x hxnorm
  let v : G := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hxnorm]
  have hLv : L v = 1 := by simp [v, map_smul, hLx, hxnorm]
  have hlip (s t : ℝ) : dist (s • v) (t • v) ≤ dist s t := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, dist_eq_norm]
  let K : ProfileKernel κ ℝ ℝ :=
    (A.kernel.pullback (fun t : ℝ => t • v) (by fun_prop) hκ hκ1 hlip).postprocess
      L L.continuous.measurable
  let μ : Measure ℝ := (A.noise : Measure G).map L
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff L.continuous.measurable.aemeasurable).mpr inferInstance
  have hK (t : ℝ) : K.kernel t = μ.map (fun z => t + z) := by
    simp only [K, ProfileKernel.postprocess_kernel, ProfileKernel.pullback_kernel_apply,
      A.additive]
    dsimp [μ]
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp [hLv]
  have h := additiveProfile_secondMoment_lower_bound_of_symmetrization μ K hK hκ hκ1
  rw [show μ = (A.noise : Measure G).map L from rfl,
    lintegral_map (by fun_prop) L.continuous.measurable] at h
  refine h.trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
  have hz := L.le_opNorm z
  rw [hLnorm, one_mul] at hz
  simpa only [Real.norm_eq_abs, sq_abs] using
    (sq_le_sq₀ (norm_nonneg (L z)) (norm_nonneg z)).mpr hz

/-- A coercive linear change of loss preserves a uniform positive lower
bound on the full additive infimum. The original privacy norm is unchanged. -/
theorem centeredAdditiveProfileValue_norm_sq_lower_bound
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Nontrivial G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {κ : ℝ} (B : G ≃L[ℝ] H) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (scalarProfileMoment κ) ≤
      ENNReal.ofReal (‖B.symm.toContinuousLinearMap‖ ^ 2) *
        centeredAdditiveProfileValue κ (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) := by
  letI : Nontrivial H := B.toEquiv.nontrivial_congr.mp inferInstance
  have hc : ENNReal.ofReal (‖B.symm.toContinuousLinearMap‖ ^ 2) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos B.symm.norm_pos))
  unfold centeredAdditiveProfileValue
  rw [ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top]
  refine le_iInf fun A => (A.normSecondMoment_lower_bound hκ hκ1).trans ?_
  have hm : Measurable (fun z : G => ENNReal.ofReal (‖B z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (B.continuous.norm.pow 2).measurable
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hz := B.symm.toContinuousLinearMap.le_opNorm (B z)
  simp only [ContinuousLinearEquiv.coe_coe, B.symm_apply_apply] at hz
  calc
    ‖z‖ ^ 2 ≤ (‖B.symm.toContinuousLinearMap‖ * ‖B z‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hz
    _ = _ := mul_pow _ _ _

/-- A positive-definite quadratic loss has strictly positive additive value
on a nontrivial input space. This does not assume an optimizing noise exists. -/
theorem centeredAdditiveProfileValue_quadratic_pos
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Nontrivial G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {κ : ℝ} (F : G ≃L[ℝ] E d) (W : E d →L[ℝ] E d)
    (hW : PositiveDefinite W) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    0 < centeredAdditiveProfileValue κ (fun z => quadraticLoss W 0 (F z)) := by
  obtain ⟨B, hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  have h := centeredAdditiveProfileValue_norm_sq_lower_bound (F.trans B) hκ hκ1
  have he : (fun z => ENNReal.ofReal (‖(F.trans B) z‖ ^ 2)) =
      (fun z => quadraticLoss W 0 (F z)) := by
    funext z
    simp only [ContinuousLinearEquiv.trans_apply, hB, quadraticLoss, sub_zero]
  rw [he] at h
  have hp := ENNReal.ofReal_pos.mpr (scalarProfileMoment_pos hκ hκ1)
  by_contra hn
  have hz := le_antisymm (not_lt.mp hn) bot_le
  rw [hz, mul_zero] at h
  exact (not_le_of_gt hp) h

/-- Each feasible noise law is a genuine competitor in the full location problem. -/
theorem centeredAdditiveProfile_location_upper
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {κ : ℝ} (A : CenteredAdditiveProfile κ E) (P : ProbabilityMeasure E)
    (loss : E → ℝ≥0∞) (hloss : Measurable loss) :
    profileLocationMinimaxRisk κ P loss ≤
      ∫⁻ z, loss z ∂(additiveOutputProbabilityMeasure P A.noise : Measure E) :=
  profileLocationMinimaxRisk_le_additive A.kernel P A.noise A.additive loss hloss

/-- The inverse quadratic factor bounds the original-norm risk without changing
any input distance in the profile constraint. -/
theorem profileLocationRisk_norm_le_quadratic
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {κ : ℝ} (K : ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (B : E ≃L[ℝ] H) (t : E) :
    K.locationRisk (P : Measure E) t (fun z => ENNReal.ofReal (‖z‖ ^ 2)) ≤
      ENNReal.ofReal (‖B.symm.toContinuousLinearMap‖ ^ 2) *
        K.locationRisk (P : Measure E) t (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) := by
  apply K.locationRisk_le_mul_of_loss_le (P : Measure E) t _ _
    (ENNReal.measurable_ofReal.comp ((B.continuous.norm.pow 2).measurable))
  intro z
  dsimp only [Function.comp_apply]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h := B.symm.toContinuousLinearMap.le_opNorm (B z)
  simp only [ContinuousLinearEquiv.coe_coe, B.symm_apply_apply] at h
  calc
    ‖z‖ ^ 2 ≤ (‖B.symm.toContinuousLinearMap‖ * ‖B z‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
    _ = ‖B.symm.toContinuousLinearMap‖ ^ 2 * ‖B z‖ ^ 2 := mul_pow _ _ _

/-- Centered additive competitors give the quadratic minimax upper bound,
including an empty feasible class and infinite additive value. -/
theorem profileLocationMinimaxRisk_quadratic_le
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (P : ProbabilityMeasure E) (B : E →L[ℝ] H)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hPmean : ∫ x : E, x ∂(P : Measure E) = 0) :
    profileLocationMinimaxRisk κ P (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) ≤
      probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B P) +
        centeredAdditiveProfileValue κ (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) := by
  unfold centeredAdditiveProfileValue
  rw [ENNReal.add_iInf]
  refine le_iInf fun A => ?_
  have hp := linearImageProbabilityMeasure_normSecondMoment_ne_top B P hP2
  have hq := linearImageProbabilityMeasure_normSecondMoment_ne_top B A.noise A.finiteMoment
  have hm : (∫ z : H, z ∂(linearImageProbabilityMeasure B P : Measure H)) = 0 := by
    rw [linearImageProbabilityMeasure_integral_id B P hP2, hPmean, map_zero]
  have hs := (additiveOutputProbabilityMeasure_normSecondMoment_eq_of_finite
    (linearImageProbabilityMeasure B P) (linearImageProbabilityMeasure B A.noise) hp hq hm).2
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (‖B z‖ ^ 2)
        ∂(additiveOutputProbabilityMeasure P A.noise : Measure E) :=
      centeredAdditiveProfile_location_upper A P _ (by fun_prop)
    _ = probabilityMeasureNormSecondMoment
        (linearImageProbabilityMeasure B (additiveOutputProbabilityMeasure P A.noise)) :=
      (linearImageProbabilityMeasure_normSecondMoment_eq_lintegral B _).symm
    _ = probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B P) +
        probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B A.noise) := by
      rw [linearImageProbabilityMeasure_additiveOutput, hs]
    _ = _ := by rw [linearImageProbabilityMeasure_normSecondMoment_eq_lintegral B A.noise]

/-- Exact quadratic risk of an actual centered additive profile kernel at
every location. The input norm and the Hilbert loss norm may differ. -/
theorem CenteredAdditiveProfile.locationRisk_quadratic
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (A : CenteredAdditiveProfile κ E) (P : ProbabilityMeasure E)
    (B : E →L[ℝ] H) (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hPmean : ∫ x : E, x ∂(P : Measure E) = 0) (t : E) :
    A.kernel.locationRisk (P : Measure E) t (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) =
      (∫⁻ z, ENNReal.ofReal (‖B z‖ ^ 2) ∂(P : Measure E)) +
        ∫⁻ z, ENNReal.ofReal (‖B z‖ ^ 2) ∂(A.noise : Measure E) := by
  rw [A.kernel.locationRisk_additive P A.noise A.additive t _ (by fun_prop),
    ← linearImageProbabilityMeasure_normSecondMoment_eq_lintegral B _,
    linearImageProbabilityMeasure_additiveOutput]
  have hm : (∫ z : H, z ∂(linearImageProbabilityMeasure B P : Measure H)) = 0 := by
    rw [linearImageProbabilityMeasure_integral_id B P hP2, hPmean, map_zero]
  rw [(additiveOutputProbabilityMeasure_normSecondMoment_eq_of_finite _ _
    (linearImageProbabilityMeasure_normSecondMoment_ne_top B P hP2)
    (linearImageProbabilityMeasure_normSecondMoment_ne_top B A.noise A.finiteMoment) hm).2,
    linearImageProbabilityMeasure_normSecondMoment_eq_lintegral,
    linearImageProbabilityMeasure_normSecondMoment_eq_lintegral]

set_option maxHeartbeats 800000 in
/-- Full-class quadratic lower bound from actual cube averages. The privacy
norm on `E` is independent of the Hilbert norm used for the loss. -/
theorem profileLocationRisk_quadratic_lower_bound
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (P : ProbabilityMeasure E) (B : E ≃L[ℝ] H)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hPmean : ∫ x : E, x ∂(P : Measure E) = 0)
    (hPball : ∀ r : ℝ, 0 < r → 0 < (P : Measure E) {x | ‖x‖ ≤ r})
    (K : ProfileKernel κ E E) :
    probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B.toContinuousLinearMap P) +
        centeredAdditiveProfileValue κ (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) ≤
      ⨆ t : E, K.locationRisk (P : Measure E) t (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) := by
  let C := ⨆ t : E, K.locationRisk (P : Measure E) t (fun z => ENNReal.ofReal (‖B z‖ ^ 2))
  change _ ≤ C
  by_cases hC : C = ∞
  · rw [hC]; exact le_top
  let c : ℝ≥0∞ := ENNReal.ofReal (‖B.symm.toContinuousLinearMap‖ ^ 2)
  have hnorm : (⨆ t : E, K.locationRisk (P : Measure E) t
      (fun z => ENNReal.ofReal (‖z‖ ^ 2))) ≤ c * C := by
    refine iSup_le fun t => ?_
    exact (profileLocationRisk_norm_le_quadratic K P B t).trans
      (mul_le_mul_right (le_iSup (fun u : E => K.locationRisk (P : Measure E) u
        (fun z => ENNReal.ofReal (‖B z‖ ^ 2))) t) c)
  let e := (Module.finBasis ℝ E).equivFunL.symm
  obtain ⟨u, μ, A, hu, hμ, hA, hnormlim, hlosslim⟩ :=
    K.exists_additiveProfile_of_uniform_normSecondMoment_and_loss_locationRisk
      P e hκ hκ1 hPball (c * C) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
      hnorm (fun z : E => ‖B z‖ ^ 2) (B.continuous.norm.pow 2)
      (fun z => sq_nonneg _) C le_rfl
  have hμ2 : probabilityMeasureNormSecondMoment μ ≠ ∞ := by
    apply (normSecondMoment_ne_top_iff_integrable μ).mpr
    exact additiveOutputProbabilityMeasure_integrable_norm_sq_right P μ
      ((normSecondMoment_ne_top_iff_integrable P).mp hP2)
      ((normSecondMoment_ne_top_iff_integrable _).mp
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) hnormlim))
  have hBP2 := linearImageProbabilityMeasure_normSecondMoment_ne_top B.toContinuousLinearMap P hP2
  have hBμ2 := linearImageProbabilityMeasure_normSecondMoment_ne_top B.toContinuousLinearMap μ hμ2
  have hBPmean : (∫ z : H, z ∂(linearImageProbabilityMeasure B.toContinuousLinearMap P : Measure H)) = 0 := by
    rw [linearImageProbabilityMeasure_integral_id _ P hP2, hPmean, map_zero]
  have hsplit := (additiveOutputProbabilityMeasure_normSecondMoment_eq_of_finite
    (linearImageProbabilityMeasure B.toContinuousLinearMap P)
    (linearImageProbabilityMeasure B.toContinuousLinearMap μ) hBP2 hBμ2 hBPmean).2
  have hcenter := linearImageProbabilityMeasure_normMeanCentered_normSecondMoment_le B μ hμ2
  have hcenter2 : probabilityMeasureNormSecondMoment (normMeanCenteredProbabilityMeasure μ) ≠ ∞ :=
    (linearEquivImage_normSecondMoment_ne_top_iff B _).mp
      (ne_top_of_le_ne_top hBμ2 hcenter)
  let N : CenteredAdditiveProfile κ E := {
    noise := normMeanCenteredProbabilityMeasure μ
    kernel := A.postprocess (fun z => z - ∫ x : E, x ∂(μ : Measure E)) (by fun_prop)
    additive := fun x => A.postprocess_sub_additive_kernel μ hA _ x
    centered := normMeanCenteredProbabilityMeasure_integral_id μ hμ2
    finiteMoment := hcenter2 }
  have hvalue : centeredAdditiveProfileValue κ (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) ≤
      probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B.toContinuousLinearMap μ) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (‖B z‖ ^ 2) ∂(N.noise : Measure E) := iInf_le _ N
      _ = probabilityMeasureNormSecondMoment
          (linearImageProbabilityMeasure B.toContinuousLinearMap (normMeanCenteredProbabilityMeasure μ)) :=
        (linearImageProbabilityMeasure_normSecondMoment_eq_lintegral
          B.toContinuousLinearMap (normMeanCenteredProbabilityMeasure μ)).symm
      _ ≤ _ := hcenter
  calc
    _ ≤ probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B.toContinuousLinearMap P) +
        probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B.toContinuousLinearMap μ) :=
      add_le_add le_rfl hvalue
    _ = probabilityMeasureNormSecondMoment
        (linearImageProbabilityMeasure B.toContinuousLinearMap (additiveOutputProbabilityMeasure P μ)) := by
      rw [linearImageProbabilityMeasure_additiveOutput, hsplit]
    _ = ∫⁻ z, ENNReal.ofReal (‖B z‖ ^ 2) ∂(additiveOutputProbabilityMeasure P μ : Measure E) :=
      linearImageProbabilityMeasure_normSecondMoment_eq_lintegral _ _
    _ ≤ C := hlosslim

/-- Exact minimax decomposition over all profile kernels and the whole parameter
space, without assuming existence of an optimal vector noise law. -/
theorem profileLocationMinimaxRisk_quadratic_eq
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (P : ProbabilityMeasure E) (B : E ≃L[ℝ] H)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hPmean : ∫ x : E, x ∂(P : Measure E) = 0)
    (hPball : ∀ r : ℝ, 0 < r → 0 < (P : Measure E) {x | ‖x‖ ≤ r}) :
    profileLocationMinimaxRisk κ P (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) =
      probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B.toContinuousLinearMap P) +
        centeredAdditiveProfileValue κ (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) := by
  apply le_antisymm
  · exact profileLocationMinimaxRisk_quadratic_le P B.toContinuousLinearMap hP2 hPmean
  · exact le_iInf (fun K => profileLocationRisk_quadratic_lower_bound P B hκ hκ1 hP2 hPmean hPball K)

/-- Manuscript `lem:vector-translation-averaging`: a possibly degenerate centered
Gaussian input needs no additional small-ball or moment hypothesis. -/
theorem gaussianProfileLocationMinimaxRisk_quadratic_eq
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (P : ProbabilityMeasure E) [IsGaussian (P : Measure E)]
    (B : E ≃L[ℝ] H) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hPmean : ∫ x : E, x ∂(P : Measure E) = 0) :
    profileLocationMinimaxRisk κ P (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) =
      (∫⁻ z, ENNReal.ofReal (‖B z‖ ^ 2) ∂(P : Measure E)) +
        centeredAdditiveProfileValue κ (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) := by
  have hp : probabilityMeasureNormSecondMoment P ≠ ∞ :=
    gaussian_normSecondMoment_ne_top (μ := (P : Measure E))
  have hb : ∀ r : ℝ, 0 < r → 0 < (P : Measure E) {x | ‖x‖ ≤ r} := by
    intro r hr
    exact centeredGaussian_closedNormBall_pos hPmean hr
  rw [profileLocationMinimaxRisk_quadratic_eq P B hκ hκ1 hp hPmean hb,
    linearImageProbabilityMeasure_normSecondMoment_eq_lintegral]
  rfl

/-- Positive-definite operator formulation of
`eq:vector-translation-minimax-risk`, retaining zero dimension and Gaussian
covariance degeneracy. The infimum does not assert optimal-noise attainment. -/
theorem gaussianProfileLocationMinimaxRisk_positiveDefinite_eq
    {d : ℕ} {κ : ℝ} (P : ProbabilityMeasure (E d))
    [IsGaussian (P : Measure (E d))]
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hPmean : ∫ x : E d, x ∂(P : Measure (E d)) = 0) :
    profileLocationMinimaxRisk κ P (fun z => ENNReal.ofReal (inner ℝ z (W z))) =
      (∫⁻ z, ENNReal.ofReal (inner ℝ z (W z)) ∂(P : Measure (E d))) +
        centeredAdditiveProfileValue κ (fun z => ENNReal.ofReal (inner ℝ z (W z))) := by
  obtain ⟨B, hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  simpa only [hB] using gaussianProfileLocationMinimaxRisk_quadratic_eq P B hκ hκ1 hPmean


namespace ProfileKernel
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  {κ : ℝ}

def coordinateScaledLocationRisk (K : ProfileKernel κ E H) (P : Measure E)
    (F : E ≃L[ℝ] H) (a : ℝ) (loss : H → ℝ≥0∞) (h : H) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, loss (z - h) ∂K.kernel (a • F.symm h + x) ∂P

theorem coordinateScaledLocationRisk_postprocess
    (K : ProfileKernel κ E H) (P : Measure E) (F : E ≃L[ℝ] H)
    (a : ℝ) (loss : H → ℝ≥0∞) (hloss : Measurable loss)
    (hscale : ∀ c z, loss (c • z) = ENNReal.ofReal (c ^ 2) * loss z) (h : H) :
    (K.postprocess (fun z => a • F.symm z) (by fun_prop)).locationRisk P
      (a • F.symm h) (fun z => loss (F z)) =
        ENNReal.ofReal (a ^ 2) * K.coordinateScaledLocationRisk P F a loss h := by
  unfold locationRisk coordinateScaledLocationRisk
  simp only [postprocess_kernel]
  simp_rw [lintegral_map (show Measurable (fun z : E => loss (F (z - a • F.symm h))) by fun_prop)
    (show Measurable (fun z : H => a • F.symm z) by fun_prop)]
  simp only [map_sub, map_smul, F.apply_symm_apply, ← smul_sub, hscale]
  have hm : Measurable (fun z : H => loss (z - h)) := hloss.comp (by fun_prop)
  simp_rw [lintegral_const_mul _ hm]
  exact lintegral_const_mul _ (hm.lintegral_kernel.comp (by fun_prop))

theorem coordinateScaledLocationRisk_postprocess_inv
    (K : ProfileKernel κ E E) (P : Measure E) (F : E ≃L[ℝ] H)
    (a : ℝ) (ha : a ≠ 0) (loss : H → ℝ≥0∞) (hloss : Measurable loss)
    (hscale : ∀ c z, loss (c • z) = ENNReal.ofReal (c ^ 2) * loss z) (h : H) :
    (K.postprocess (fun z => a⁻¹ • F z) (by fun_prop)).coordinateScaledLocationRisk
      P F a loss h =
      (ENNReal.ofReal (a ^ 2))⁻¹ * K.locationRisk P (a • F.symm h) (fun z => loss (F z)) := by
  unfold locationRisk coordinateScaledLocationRisk
  simp only [postprocess_kernel]
  simp_rw [lintegral_map (show Measurable (fun z : H => loss (z - h)) by fun_prop)
    (show Measurable (fun z : E => a⁻¹ • F z) by fun_prop)]
  have he (z : E) : a⁻¹ • F z - h = a⁻¹ • F (z - a • F.symm h) := by
    simp [map_sub, smul_sub, smul_smul, ha]
  simp_rw [he, hscale, inv_pow, ENNReal.ofReal_inv_of_pos (sq_pos_of_ne_zero ha)]
  have hm : Measurable (fun z : E => loss (F (z - a • F.symm h))) := by fun_prop
  simp_rw [lintegral_const_mul _ hm]
  exact lintegral_const_mul _ (hm.lintegral_kernel.comp (by fun_prop))
end ProfileKernel

theorem coordinateScaledLocationMinimaxRisk_eq
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (κ : ℝ) (P : ProbabilityMeasure E) (F : E ≃L[ℝ] H)
    (a : ℝ) (ha : a ≠ 0) (loss : H → ℝ≥0∞) (hloss : Measurable loss)
    (hscale : ∀ c z, loss (c • z) = ENNReal.ofReal (c ^ 2) * loss z) :
    (⨅ K : ProfileKernel κ E H, ⨆ h : H, K.coordinateScaledLocationRisk (P : Measure E) F a loss h) =
      (ENNReal.ofReal (a ^ 2))⁻¹ * profileLocationMinimaxRisk κ P (fun z => loss (F z)) := by
  let q : ℝ≥0∞ := ENNReal.ofReal (a ^ 2)
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero ha)).ne'
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  apply le_antisymm
  · unfold profileLocationMinimaxRisk
    rw [ENNReal.mul_iInf_of_ne (ENNReal.inv_ne_zero.mpr hqt) (ENNReal.inv_ne_top.mpr hq0)]
    refine le_iInf fun K => ?_
    refine iInf_le_of_le (K.postprocess (fun z => a⁻¹ • F z) (by fun_prop)) ?_
    refine iSup_le fun h => ?_
    rw [K.coordinateScaledLocationRisk_postprocess_inv _ F a ha loss hloss hscale h]
    exact mul_le_mul_right (le_iSup (fun t : E => K.locationRisk (P : Measure E) t (fun z => loss (F z))) (a • F.symm h)) _
  · refine le_iInf fun K => ?_
    have hle := iInf_le (fun L : ProfileKernel κ E E =>
      ⨆ t : E, L.locationRisk (P : Measure E) t (fun z => loss (F z)))
      (K.postprocess (fun z => a • F.symm z) (by fun_prop))
    have hsup : (⨆ t : E, (K.postprocess (fun z => a • F.symm z) (by fun_prop)).locationRisk
        (P : Measure E) t (fun z => loss (F z))) ≤
        q * ⨆ h : H, K.coordinateScaledLocationRisk (P : Measure E) F a loss h := by
      refine iSup_le fun t => ?_
      have ht : a • F.symm (a⁻¹ • F t) = t := by simp [map_smul, smul_smul, ha]
      rw [← ht, K.coordinateScaledLocationRisk_postprocess _ F a loss hloss hscale]
      exact mul_le_mul_right (le_iSup _ (a⁻¹ • F t)) q
    calc
      _ ≤ q⁻¹ * (q * ⨆ h : H, K.coordinateScaledLocationRisk (P : Measure E) F a loss h) :=
        mul_le_mul_right (hle.trans hsup) q⁻¹
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqt, one_mul]

/-- An actual additive channel followed by the original inverse action scale
has exactly the sampling-plus-noise quadratic risk. -/
theorem CenteredAdditiveProfile.coordinateScaledLocationRisk_quadratic
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {κ : ℝ} (N : CenteredAdditiveProfile κ G) (P : ProbabilityMeasure G)
    (F : G ≃L[ℝ] E d) (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (a : ℝ) (ha : a ≠ 0) (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hPmean : ∫ x : G, x ∂(P : Measure G) = 0) (h : E d) :
    (N.kernel.postprocess (fun z => a⁻¹ • F z) (by fun_prop)).coordinateScaledLocationRisk
      (P : Measure G) F a (quadraticLoss W 0) h =
        (ENNReal.ofReal (a ^ 2))⁻¹ *
          ((∫⁻ x, quadraticLoss W 0 (F x) ∂(P : Measure G)) +
            ∫⁻ x, quadraticLoss W 0 (F x) ∂(N.noise : Measure G)) := by
  have hscale (c : ℝ) (z : E d) : quadraticLoss W 0 (c • z) =
      ENNReal.ofReal (c ^ 2) * quadraticLoss W 0 z := by
    simp only [quadraticLoss, sub_zero, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    ring
  rw [N.kernel.coordinateScaledLocationRisk_postprocess_inv _ F a ha _
    (measurable_quadraticLoss W 0) hscale]
  congr 1
  obtain ⟨B, hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  have he : (fun x => quadraticLoss W 0 (F x)) =
      (fun x => ENNReal.ofReal (‖(F.trans B) x‖ ^ 2)) := by
    funext x
    simp only [ContinuousLinearEquiv.trans_apply, hB, quadraticLoss, sub_zero]
  rw [he]
  exact N.locationRisk_quadratic P (F.trans B).toContinuousLinearMap hP2 hPmean _


/-- Scaling and invertible action coordinates in a centered Gaussian location
experiment. Input privacy distances remain those of the original space. -/
theorem gaussianCoordinateScaledLocationMinimaxRisk_eq
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {d : ℕ} {κ : ℝ}
    (P : ProbabilityMeasure G) [IsGaussian (P : Measure G)]
    (F : G ≃L[ℝ] E d) (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (a : ℝ) (ha : a ≠ 0) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hmean : ∫ x, x ∂(P : Measure G) = 0) :
    (⨅ K : ProfileKernel κ G (E d), ⨆ h : E d,
      K.coordinateScaledLocationRisk (P : Measure G) F a (quadraticLoss W 0) h) =
      (ENNReal.ofReal (a ^ 2))⁻¹ *
        ((∫⁻ x, quadraticLoss W 0 (F x) ∂(P : Measure G)) +
          centeredAdditiveProfileValue κ (fun x => quadraticLoss W 0 (F x))) := by
  have hscale (c : ℝ) (z : E d) : quadraticLoss W 0 (c • z) =
      ENNReal.ofReal (c ^ 2) * quadraticLoss W 0 z := by
    simp only [quadraticLoss, sub_zero, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    ring
  rw [coordinateScaledLocationMinimaxRisk_eq κ P F a ha _
    (measurable_quadraticLoss W 0) hscale]
  obtain ⟨B, hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  have he : (fun x => quadraticLoss W 0 (F x)) =
      (fun x => ENNReal.ofReal (‖(F.trans B) x‖ ^ 2)) := by
    funext x
    simp only [ContinuousLinearEquiv.trans_apply, hB, quadraticLoss, sub_zero]
  rw [he, gaussianProfileLocationMinimaxRisk_quadratic_eq P (F.trans B) hκ hκ1 hmean]

/-- A concrete centered finite-moment additive profile on any space with
finite Euclidean coordinates, including the κ=0 profile endpoint. -/
def linearEquivCenteredAdditiveProfile
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompleteSpace G]
    {d : ℕ} (F : G ≃L[ℝ] E d) (κ : ℝ) (hκ : 0 ≤ κ) :
    CenteredAdditiveProfile κ G where
  noise := linearImageProbabilityMeasure F.symm.toContinuousLinearMap
    (centeredNoiseProbabilityMeasure (linearProfileNoise F.toContinuousLinearMap κ))
  kernel := (linearProfileKernel F.toContinuousLinearMap κ hκ).postprocess F.symm
    F.symm.continuous.measurable
  additive := by
    intro x
    rw [ProfileKernel.postprocess_kernel, linearProfileKernel_apply]
    change ((linearProfileNoise F.toContinuousLinearMap κ).law.map (fun z => F x + z)).map F.symm =
      ((linearProfileNoise F.toContinuousLinearMap κ).law.map F.symm).map (fun z => x + z)
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp only [Function.comp_apply, map_add, F.symm_apply_apply]
  centered := by
    rw [linearImageProbabilityMeasure_coe, integral_map (by fun_prop) (by fun_prop)]
    change (∫ x, F.symm.toContinuousLinearMap x ∂(linearProfileNoise F.toContinuousLinearMap κ).law) = 0
    rw [F.symm.toContinuousLinearMap.integral_comp_comm
      (linearProfileNoise F.toContinuousLinearMap κ).integrable_id,
      (linearProfileNoise F.toContinuousLinearMap κ).integral_id, map_zero]
  finiteMoment := by
    apply linearImageProbabilityMeasure_normSecondMoment_ne_top
    apply (normSecondMoment_ne_top_iff_integrable _).mpr
    exact (linearProfileNoise F.toContinuousLinearMap κ).secondMoment_integrable

/-- The explicit competitor bounds the centered additive infimum by a finite
number; this does not assert that an optimizing vector noise exists. -/
theorem centeredAdditiveProfileValue_quadratic_ne_top
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompleteSpace G]
    {d : ℕ} (F : G ≃L[ℝ] E d) {κ : ℝ} (hκ : 0 ≤ κ)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    centeredAdditiveProfileValue κ (fun x => quadraticLoss W 0 (F x)) ≠ ∞ := by
  let A := linearEquivCenteredAdditiveProfile F κ hκ
  have hfinite : (∫⁻ x, quadraticLoss W 0 (F x) ∂(A.noise : Measure G)) ≠ ∞ := by
    change (∫⁻ x, quadraticLoss W 0 (F x)
      ∂(linearProfileNoise F.toContinuousLinearMap κ).law.map F.symm) ≠ ∞
    rw [lintegral_map (show Measurable (fun x : G => quadraticLoss W 0 (F x)) from
      (measurable_quadraticLoss W 0).comp F.continuous.measurable) F.symm.continuous.measurable]
    simp only [F.apply_symm_apply, quadraticLoss, sub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((linearProfileNoise F.toContinuousLinearMap κ).weightedSecondMoment_integrable W hW)
      (Filter.Eventually.of_forall hW.2)]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfinite (iInf_le _ A)

/-- Every centered admissible noise has finite PSD quadratic cost after a
continuous linear readout; no coercive loss is needed. -/
theorem CenteredAdditiveProfile.quadraticMoment_ne_top
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} {κ : ℝ} (A : CenteredAdditiveProfile κ G)
    (F : G →L[ℝ] E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    (∫⁻ x, quadraticLoss W 0 (F x) ∂(A.noise : Measure G)) ≠ ∞ := by
  have hL : MemLp (fun x : G => x) 2 (A.noise : Measure G) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
      ((normSecondMoment_ne_top_iff_integrable A.noise).mp A.finiteMoment)
  have hint := memLp_two_integrable_quadratic (fun x : G => F x)
    (hL.continuousLinearMap_comp F) W hW
  simp only [quadraticLoss, sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => hW.2 (F x))]
  exact ENNReal.ofReal_ne_top

section AdditiveNoise
open scoped RealInnerProductSpace
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompleteSpace G]
  {d : ℕ} {κ : ℝ}

def CenteredAdditiveProfile.linearNoise (A : CenteredAdditiveProfile κ G)
    (F : G →L[ℝ] E d) : FiniteDimensionalCenteredNoise d where
  law := (A.noise : Measure G).map F
  probability := (Measure.isProbabilityMeasure_map_iff F.continuous.measurable.aemeasurable).mpr inferInstance
  memLp_two := by
    apply (memLp_map_measure_iff (by fun_prop) F.continuous.measurable.aemeasurable).mpr
    have hL : MemLp (fun x : G => x) 2 (A.noise : Measure G) :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
        ((normSecondMoment_ne_top_iff_integrable A.noise).mp A.finiteMoment)
    exact hL.continuousLinearMap_comp F
  centered := by
    rw [integral_map F.continuous.measurable.aemeasurable (by fun_prop)]
    have hL : MemLp (fun x : G => x) 2 (A.noise : Measure G) :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
        ((normSecondMoment_ne_top_iff_integrable A.noise).mp A.finiteMoment)
    rw [F.integral_comp_comm (hL.integrable (by norm_num)), A.centered, map_zero]

theorem CenteredAdditiveProfile.linearNoise_kernel (A : CenteredAdditiveProfile κ G)
    (F : G →L[ℝ] E d) (x : G) :
    (A.kernel.postprocess F F.continuous.measurable).kernel x =
      (A.linearNoise F).translatedLaw (F x) := by
  rw [ProfileKernel.postprocess_kernel, A.additive]
  change ((A.noise : Measure G).map (fun z => x + z)).map F =
    ((A.noise : Measure G).map F).map (fun z => F x + z)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp

theorem CenteredAdditiveProfile.linearNoise_weightedMoment (A : CenteredAdditiveProfile κ G)
    (F : G →L[ℝ] E d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal ((A.linearNoise F).weightedSecondMoment W) =
      ∫⁻ x, quadraticLoss W 0 (F x) ∂(A.noise : Measure G) := by
  have hi := (A.linearNoise F).weightedSecondMoment_integrable W hW
  unfold FiniteDimensionalCenteredNoise.weightedSecondMoment
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hW.2)]
  change (∫⁻ z, ENNReal.ofReal ⟪z, W z⟫ ∂(A.noise : Measure G).map F) = _
  rw [lintegral_map (by fun_prop) F.continuous.measurable]
  simp [quadraticLoss]
end AdditiveNoise

end FormalDP
