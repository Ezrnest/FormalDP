import FormalDP.Probability.HilbertAdditiveMoments

/-! Linear images separate the norm controlling privacy from the norm defining quadratic loss. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Actual pushforward of a probability law under a continuous linear map. -/
def linearImageProbabilityMeasure (B : E →L[ℝ] F) (P : ProbabilityMeasure E) :
    ProbabilityMeasure F := P.map B.continuous.measurable.aemeasurable

@[simp] theorem linearImageProbabilityMeasure_coe (B : E →L[ℝ] F) (P : ProbabilityMeasure E) :
    (linearImageProbabilityMeasure B P : Measure F) = (P : Measure E).map B := rfl

private theorem integrable_id_of_normSecondMoment_ne_top
    (P : ProbabilityMeasure E)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞) :
    Integrable (fun x : E => x) (P : Measure E) := by
  have h2 := (normSecondMoment_ne_top_iff_integrable P).mp hP2
  apply ((integrable_const (μ := (P : Measure E)) (1 : ℝ)).add h2).mono' (by fun_prop)
  filter_upwards [] with x
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ - 1 / 2)]

/-- The norm-square moment of a linear image is exactly the weighted
`ofReal` integral of the source norm. -/
theorem linearImageProbabilityMeasure_normSecondMoment_eq_lintegral
    (B : E →L[ℝ] F) (P : ProbabilityMeasure E) :
    probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B P) =
      ∫⁻ x : E, ENNReal.ofReal (‖B x‖ ^ 2) ∂(P : Measure E) := by
  unfold probabilityMeasureNormSecondMoment
  rw [linearImageProbabilityMeasure_coe,
    lintegral_map (by fun_prop) B.continuous.measurable]

/-- A linear image commutes with the actual independent-sum construction. -/
theorem linearImageProbabilityMeasure_additiveOutput (B : E →L[ℝ] F)
    (P Q : ProbabilityMeasure E) :
    linearImageProbabilityMeasure B (additiveOutputProbabilityMeasure P Q) =
      additiveOutputProbabilityMeasure (linearImageProbabilityMeasure B P)
        (linearImageProbabilityMeasure B Q) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [linearImageProbabilityMeasure_coe, additiveOutputProbabilityMeasure_coe,
    ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact B.map_add z.1 z.2

/-- Quadratic moment of a linear image is controlled by the operator norm. -/
theorem linearImageProbabilityMeasure_normSecondMoment_le (B : E →L[ℝ] F)
    (P : ProbabilityMeasure E) :
    probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B P) ≤
      ENNReal.ofReal (‖B‖ ^ 2) * probabilityMeasureNormSecondMoment P := by
  unfold probabilityMeasureNormSecondMoment
  rw [linearImageProbabilityMeasure_coe, lintegral_map (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖B x‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (B.le_opNorm x)
    _ = ‖B‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _

/-- Finite second moments are preserved by every continuous linear map. -/
theorem linearImageProbabilityMeasure_normSecondMoment_ne_top (B : E →L[ℝ] F)
    (P : ProbabilityMeasure E) (hP : probabilityMeasureNormSecondMoment P ≠ ∞) :
    probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B P) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP)
    (linearImageProbabilityMeasure_normSecondMoment_le B P)

/-- Applying a linear equivalence and its inverse recovers the same probability law. -/
theorem linearImageProbabilityMeasure_symm (B : E ≃L[ℝ] F) (P : ProbabilityMeasure E) :
    linearImageProbabilityMeasure B.symm.toContinuousLinearMap
      (linearImageProbabilityMeasure B.toContinuousLinearMap P) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [linearImageProbabilityMeasure_coe]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (B.symm.toContinuousLinearMap : F → E) ∘ B.toContinuousLinearMap = id := by
    funext x
    exact B.symm_apply_apply x
  rw [he, Measure.map_id]

/-- A positive definite quadratic norm controls the original norm through the inverse map. -/
theorem linearEquivImage_normSecondMoment_ne_top_iff (B : E ≃L[ℝ] F)
    (P : ProbabilityMeasure E) :
    probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure B.toContinuousLinearMap P) ≠ ∞ ↔
      probabilityMeasureNormSecondMoment P ≠ ∞ := by
  constructor
  · intro h
    have hh := linearImageProbabilityMeasure_normSecondMoment_ne_top B.symm.toContinuousLinearMap _ h
    rwa [linearImageProbabilityMeasure_symm] at hh
  · exact linearImageProbabilityMeasure_normSecondMoment_ne_top B.toContinuousLinearMap P

section CenteredSource

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The actual law obtained by subtracting the Bochner mean of a source law. -/
def normMeanCenteredProbabilityMeasure (P : ProbabilityMeasure E) :
    ProbabilityMeasure E :=
  P.map (show AEMeasurable
      (fun x : E => x - ∫ z : E, z ∂(P : Measure E))
      (P : Measure E) by fun_prop)

@[simp] theorem normMeanCenteredProbabilityMeasure_coe (P : ProbabilityMeasure E) :
    (normMeanCenteredProbabilityMeasure P : Measure E) =
      (P : Measure E).map (fun x : E => x - ∫ z : E, z ∂(P : Measure E)) := rfl

theorem normMeanCenteredProbabilityMeasure_integral_id
    (P : ProbabilityMeasure E)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞) :
    (∫ x : E, x ∂(normMeanCenteredProbabilityMeasure P : Measure E)) = 0 := by
  have hP := integrable_id_of_normSecondMoment_ne_top P hP2
  rw [normMeanCenteredProbabilityMeasure_coe,
    integral_map (by fun_prop) (by fun_prop)]
  rw [integral_sub hP (integrable_const _)]
  simp

end CenteredSource

section HilbertTarget

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- A finite second moment makes the Bochner mean commute with a continuous
linear image, even when the source norm is only the privacy norm. -/
theorem linearImageProbabilityMeasure_integral_id (B : E →L[ℝ] H)
    (P : ProbabilityMeasure E)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞) :
    (∫ y : H, y ∂(linearImageProbabilityMeasure B P : Measure H)) =
      B (∫ x : E, x ∂(P : Measure E)) := by
  have hP := integrable_id_of_normSecondMoment_ne_top P hP2
  rw [linearImageProbabilityMeasure_coe,
    integral_map B.continuous.measurable.aemeasurable (by fun_prop)]
  exact B.integral_comp_comm hP

/-- Centering before or after a linear image gives the same Hilbert-valued law. -/
theorem linearImageProbabilityMeasure_normMeanCentered_eq
    (B : E ≃L[ℝ] H) (P : ProbabilityMeasure E)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞) :
    linearImageProbabilityMeasure B.toContinuousLinearMap
        (normMeanCenteredProbabilityMeasure P) =
      meanCenteredProbabilityMeasure
        (linearImageProbabilityMeasure B.toContinuousLinearMap P) := by
  have hmean := linearImageProbabilityMeasure_integral_id B.toContinuousLinearMap P hP2
  apply ProbabilityMeasure.toMeasure_injective
  simp only [linearImageProbabilityMeasure_coe,
    normMeanCenteredProbabilityMeasure_coe, meanCenteredProbabilityMeasure_coe]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  dsimp
  change B (x - ∫ z : E, z ∂(P : Measure E)) =
    B x - ∫ z : H, z ∂Measure.map B.toContinuousLinearMap (P : Measure E)
  have hmean' :
      (∫ z : H, z ∂Measure.map B.toContinuousLinearMap (P : Measure E)) =
        B (∫ z : E, z ∂(P : Measure E)) := by
    simpa only [linearImageProbabilityMeasure_coe, ContinuousLinearEquiv.coe_coe] using hmean
  rw [hmean']
  simp [map_sub]

/-- Centering a source law cannot increase any quadratic moment measured after
a linear equivalence into a Hilbert space. -/
theorem linearImageProbabilityMeasure_normMeanCentered_normSecondMoment_le
    (B : E ≃L[ℝ] H) (P : ProbabilityMeasure E)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞) :
    probabilityMeasureNormSecondMoment
        (linearImageProbabilityMeasure B.toContinuousLinearMap
          (normMeanCenteredProbabilityMeasure P)) ≤
      probabilityMeasureNormSecondMoment
        (linearImageProbabilityMeasure B.toContinuousLinearMap P) := by
  have hPimage2 := linearImageProbabilityMeasure_normSecondMoment_ne_top
    B.toContinuousLinearMap P hP2
  have hc := meanCenteredProbabilityMeasure_normSecondMoment
    (linearImageProbabilityMeasure B.toContinuousLinearMap P) hPimage2
  rw [linearImageProbabilityMeasure_normMeanCentered_eq B P hP2]
  exact le_of_add_le_left (le_of_eq hc.2)

/-! The preceding inequality also gives the finiteness needed when a centered
    source is used as an admissible profile. -/
theorem normMeanCenteredProbabilityMeasure_normSecondMoment_ne_top
    (B : E ≃L[ℝ] H) (P : ProbabilityMeasure E)
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞) :
    probabilityMeasureNormSecondMoment
        (normMeanCenteredProbabilityMeasure P) ≠ ∞ := by
  have hImageP2 := linearImageProbabilityMeasure_normSecondMoment_ne_top
    B.toContinuousLinearMap P hP2
  have hCenterImageLe := linearImageProbabilityMeasure_normMeanCentered_normSecondMoment_le
    B P hP2
  have hCenterImage2 :
      probabilityMeasureNormSecondMoment
          (linearImageProbabilityMeasure B.toContinuousLinearMap
            (normMeanCenteredProbabilityMeasure P)) ≠ ∞ :=
    ne_top_of_le_ne_top hImageP2 hCenterImageLe
  exact (linearEquivImage_normSecondMoment_ne_top_iff B
    (normMeanCenteredProbabilityMeasure P)).mp hCenterImage2

private theorem additiveOutputProbabilityMeasure_integrable_norm_sq_left
    (P Q : ProbabilityMeasure H)
    (hQ2 : Integrable (fun x : H => ‖x‖ ^ 2) (Q : Measure H))
    (hS2 : Integrable (fun x : H => ‖x‖ ^ 2)
      (additiveOutputProbabilityMeasure P Q : Measure H)) :
    Integrable (fun x : H => ‖x‖ ^ 2) (P : Measure H) := by
  have hs : Integrable (fun z : H × H => ‖z.1 + z.2‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) :=
    hS2.comp_measurable (by fun_prop : Measurable (fun z : H × H => z.1 + z.2))
  have hq : Integrable (fun z : H × H => ‖z.2‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) := hQ2.comp_snd _
  have hp : Integrable (fun z : H × H => ‖z.1‖ ^ 2)
      ((P : Measure H).prod (Q : Measure H)) := by
    apply ((hs.const_mul 2).add (hq.const_mul 2)).mono' (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    have htri : ‖z.1‖ ≤ ‖z.1 + z.2‖ + ‖z.2‖ := by
      simpa using norm_sub_le (z.1 + z.2) z.2
    nlinarith [sq_nonneg (‖z.1 + z.2‖ - ‖z.2‖), norm_nonneg z.1,
      norm_nonneg (z.1 + z.2), norm_nonneg z.2]
  exact hp.of_comp_fst (by
    intro hzero
    have hu := congrArg (fun m : Measure H => m Set.univ) hzero
    simp at hu)

/-- A finite weighted moment of an independent sum, together with a finite
noise moment, forces the source law to have a finite moment through any
linear-equivalent Hilbert image.  If the source is centered, the weighted
moment of the sum decomposes exactly into source-image and noise moments. -/
theorem linearImageProbabilityMeasure_weighted_additive_normSecondMoment_eq
    (B : E ≃L[ℝ] H) (P : ProbabilityMeasure E) (Q : ProbabilityMeasure H)
    (hQ2 : probabilityMeasureNormSecondMoment Q ≠ ∞)
    (hPmean : ∫ x : E, x ∂(P : Measure E) = 0)
    (hS2 : probabilityMeasureNormSecondMoment
      (additiveOutputProbabilityMeasure
        (linearImageProbabilityMeasure B.toContinuousLinearMap P) Q) ≠ ∞) :
    probabilityMeasureNormSecondMoment P ≠ ∞ ∧
      probabilityMeasureNormSecondMoment
          (additiveOutputProbabilityMeasure
            (linearImageProbabilityMeasure B.toContinuousLinearMap P) Q) =
        probabilityMeasureNormSecondMoment
          (linearImageProbabilityMeasure B.toContinuousLinearMap P) +
          probabilityMeasureNormSecondMoment Q := by
  let R : ProbabilityMeasure H :=
    linearImageProbabilityMeasure B.toContinuousLinearMap P
  have hQ2' := (normSecondMoment_ne_top_iff_integrable Q).mp hQ2
  have hS2' := (normSecondMoment_ne_top_iff_integrable
    (additiveOutputProbabilityMeasure R Q)).mp hS2
  have hRint := additiveOutputProbabilityMeasure_integrable_norm_sq_left R Q hQ2' hS2'
  have hR2 := (normSecondMoment_ne_top_iff_integrable R).mpr hRint
  have hP2 := (linearEquivImage_normSecondMoment_ne_top_iff B P).mp hR2
  have hRmean : (∫ x : H, x ∂(R : Measure H)) = 0 := by
    rw [show R = linearImageProbabilityMeasure B.toContinuousLinearMap P by rfl]
    rw [linearImageProbabilityMeasure_integral_id B.toContinuousLinearMap P hP2,
      hPmean, map_zero]
  have hdecomp := additiveOutputProbabilityMeasure_normSecondMoment_eq_of_finite
    R Q hR2 hQ2 hRmean
  refine ⟨hP2, ?_⟩
  simpa [R] using hdecomp.2

end HilbertTarget

end FormalDP
