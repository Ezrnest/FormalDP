import FormalDP.Probability.CubeTranslation
import FormalDP.PrivateStatistics.ScalarProfileTightness
import FormalDP.PrivateStatistics.Risk.ProfileAverageLimit

/-!
# Finite-dimensional location reduction by cube averaging

The cube laws below are an actual Følner family.  A finite uniform
location-risk bound therefore supplies tightness of the zero fibres, and the
generic translation-average weak-limit engine constructs an additive profile
with the same output norm-square bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FormalDP
namespace ProfileKernel

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [ProperSpace E]

/-- The actual translation average over the transported cube of side
`2 * (n + 1)`. -/
noncomputable def cubeTranslationAverage
    {κ : ℝ} (K : ProfileKernel κ E E)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (n : ℕ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : ProfileKernel κ E E :=
  translationAverage K
    (cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e : Measure E) hκ hκ1

@[simp] theorem cubeTranslationAverage_kernel
    {κ : ℝ} (K : ProfileKernel κ E E)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (n : ℕ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (cubeTranslationAverage K e n hκ hκ1).kernel =
      (translationAverage K
        (cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e : Measure E) hκ hκ1).kernel := rfl

private theorem cubeTranslationAverage_bind_normSecondMoment_le
    {κ : ℝ} (K : ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (n : ℕ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (C : ℝ≥0∞)
    (hRisk : (⨆ t : E, locationRisk K (P : Measure E) t
      (fun z : E => ENNReal.ofReal (‖z‖ ^ 2))) ≤ C) :
    probabilityMeasureNormSecondMoment
      (profileKernelBindProbabilityMeasure
        (cubeTranslationAverage K e n hκ hκ1) P) ≤ C := by
  let loss : E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ 2)
  have hloss : Measurable loss := by
    dsimp [loss]
    fun_prop
  have heq (L : ProfileKernel κ E E) :
      probabilityMeasureNormSecondMoment
          (profileKernelBindProbabilityMeasure L P) =
        locationRisk L (P : Measure E) 0 loss := by
    rw [probabilityMeasureNormSecondMoment,
      profileKernelBindProbabilityMeasure_coe]
    rw [locationRisk_eq_profileRisk L (P : Measure E) 0 loss hloss]
    simp only [zero_add, sub_zero, Measure.map_id']
    dsimp [loss]
    rw [profileRisk_eq_bind L (P : Measure E) loss hloss]
  calc
    probabilityMeasureNormSecondMoment
        (profileKernelBindProbabilityMeasure
          (cubeTranslationAverage K e n hκ hκ1) P) =
        locationRisk (cubeTranslationAverage K e n hκ hκ1)
          (P : Measure E) 0 loss := heq _
    _ ≤ ⨆ t : E, locationRisk (cubeTranslationAverage K e n hκ hκ1)
        (P : Measure E) t loss :=
      le_iSup (fun t : E =>
        locationRisk (cubeTranslationAverage K e n hκ hκ1)
          (P : Measure E) t loss) 0
    _ ≤ ⨆ t : E, locationRisk K (P : Measure E) t loss := by
      exact locationRisk_translationAverage_iSup_le K
        (cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e : Measure E)
        (P : Measure E) hκ hκ1 loss hloss
    _ ≤ C := by simpa only [loss] using hRisk

private theorem cubeTranslationAverage_folner
    {κ : ℝ} (K : ProfileKernel κ E E)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∀ h : E, Tendsto
      (fun n => @probabilityTV E _
        (cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e : Measure E)
        (((cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e : Measure E).map
          (fun a : E => a + h))) inferInstance
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance))
      atTop (𝓝 0) := by
  intro h
  have hT : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hbase := cubeLocationLawMap_probabilityTV_shift_tendsto_zero e h
  have hcomp := hbase.comp hT
  have heq (n : ℕ) :
      (cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e : Measure E).map
          (fun a : E => a + h) =
        (cubeLocationLawMapShift ((n + 1 : ℕ) : ℝ) e h : Measure E) :=
    cubeLocationLawMap_map_add ((n + 1 : ℕ) : ℝ) e h
  change Tendsto (fun n => probabilityTV
      (cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e : Measure E)
      (cubeLocationLawMapShift ((n + 1 : ℕ) : ℝ) e h : Measure E))
      atTop (𝓝 0) at hcomp
  simpa only [heq] using hcomp

/-- A finite uniform norm-square location-risk bound has an actual additive
profile limit along a cube-average subsequence.  The returned subsequence is
the one extracted from the actual zero fibres, and the additive output law
retains the original uniform bound. -/
theorem exists_additiveProfile_of_uniform_normSecondMoment_locationRisk
    {κ : ℝ} (K : ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hRisk : (⨆ t : E, locationRisk K (P : Measure E) t
      (fun z => ENNReal.ofReal (‖z‖ ^ 2))) ≤ C) :
    ∃ (u : ℕ → ℕ) (μ : ProbabilityMeasure E)
      (A : ProfileKernel κ E E), StrictMono u ∧
      Tendsto
        (fun n => profileKernelZeroProbabilityMeasure
          (cubeTranslationAverage K e (u n) hκ hκ1)) atTop (𝓝 μ) ∧
      (∀ x : E, A.kernel x = (μ : Measure E).map (fun z => x + z)) ∧
      probabilityMeasureNormSecondMoment
        (additiveOutputProbabilityMeasure P μ) ≤ C := by
  let π : ℕ → ProbabilityMeasure E := fun n =>
    cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e
  let H : ℕ → ProfileKernel κ E E := fun n =>
    cubeTranslationAverage K e n hκ hκ1
  have h2 : ∀ n, probabilityMeasureNormSecondMoment
      (profileKernelBindProbabilityMeasure (H n) P) ≤ C := by
    intro n
    exact cubeTranslationAverage_bind_normSecondMoment_le K P e n hκ hκ1 C hRisk
  obtain ⟨u, μ, hu, hμ⟩ :=
    profileKernel_zero_exists_subseq_tendsto_of_bind_uniform_normSecondMoment_ennreal
      H P hκ hκ1 hP C hC h2
  have hπshift : ∀ h : E, Tendsto
      (fun n => @probabilityTV E _ (π (u n) : Measure E)
        ((π (u n) : Measure E).map (fun a : E => a + h)) inferInstance
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance))
      atTop (𝓝 0) := by
    intro h
    have hbase := cubeTranslationAverage_folner K e hκ hκ1 h
    have hu_atTop := hu.tendsto_atTop
    have hsub := hbase.comp hu_atTop
    change Tendsto (fun n => @probabilityTV E _
        (cubeLocationLawMap ((u n + 1 : ℕ) : ℝ) e : Measure E)
        ((cubeLocationLawMap ((u n + 1 : ℕ) : ℝ) e : Measure E).map
          (fun a : E => a + h)) inferInstance
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance)) atTop (𝓝 0) at hsub
    simpa only [π] using hsub
  have hμ' : Tendsto (β := ProbabilityMeasure E)
      (fun n =>
        (⟨(H (u n)).kernel 0, inferInstance⟩ : ProbabilityMeasure E))
      atTop (𝓝 μ) := by
    simpa only [profileKernelZeroProbabilityMeasure, H] using hμ
  have hfiber := translationAverage_fiber_tendsto_additive_of_zero
    K hκ hκ1 (fun n => π (u n)) hπshift μ hμ'
  let A := translationAverageAdditiveOfWeakLimit
    (fun n => H (u n)) μ (by
      intro x
      simpa only [H, cubeTranslationAverage] using hfiber x)
  have hA : ∀ x : E, A.kernel x = (μ : Measure E).map (fun z => x + z) := by
    intro x
    exact translationAverageAdditiveOfWeakLimit_kernel_apply _ μ _ x
  have hCout : probabilityMeasureNormSecondMoment
      (additiveOutputProbabilityMeasure P μ) ≤ C := by
    have hlim := translationAverageOutputProbabilityMeasure_loss_le
      K hκ hκ1 (fun n => π (u n)) hπshift μ hμ' P
      (fun z : E => ‖z‖ ^ 2) (by fun_prop) (fun z => sq_nonneg ‖z‖) C (by
        intro n
        exact h2 (u n))
    simpa [probabilityMeasureNormSecondMoment] using hlim
  refine ⟨u, μ, A, hu, ?_, hA, hCout⟩
  simpa only [H] using hμ

private theorem cubeTranslationAverage_bind_loss_le
    {κ : ℝ} (K : ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (n : ℕ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (loss : E → ℝ)
    (hloss : Continuous loss) (C : ℝ≥0∞)
    (hRisk : (⨆ t : E, locationRisk K (P : Measure E) t
      (fun z => ENNReal.ofReal (loss z))) ≤ C) :
    (∫⁻ z, ENNReal.ofReal (loss z) ∂
      (profileKernelBindProbabilityMeasure
        (cubeTranslationAverage K e n hκ hκ1) P : Measure E)) ≤ C := by
  let loss' : E → ℝ≥0∞ := fun z => ENNReal.ofReal (loss z)
  have hloss' : Measurable loss' := by
    dsimp [loss']
    exact (ENNReal.continuous_ofReal.comp hloss).measurable
  have heq (L : ProfileKernel κ E E) :
      (∫⁻ z, ENNReal.ofReal (loss z) ∂
        (profileKernelBindProbabilityMeasure L P : Measure E)) =
        locationRisk L (P : Measure E) 0 loss' := by
    rw [profileKernelBindProbabilityMeasure_coe]
    rw [locationRisk_eq_profileRisk L (P : Measure E) 0 loss' hloss']
    simp only [zero_add, sub_zero, Measure.map_id']
    rw [profileRisk_eq_bind L (P : Measure E) loss' hloss']
  calc
    (∫⁻ z, ENNReal.ofReal (loss z) ∂
        (profileKernelBindProbabilityMeasure
          (cubeTranslationAverage K e n hκ hκ1) P : Measure E)) =
        locationRisk (cubeTranslationAverage K e n hκ hκ1)
          (P : Measure E) 0 loss' := heq _
    _ ≤ ⨆ t : E, locationRisk (cubeTranslationAverage K e n hκ hκ1)
        (P : Measure E) t loss' :=
      le_iSup (fun t : E =>
        locationRisk (cubeTranslationAverage K e n hκ hκ1)
          (P : Measure E) t loss') 0
    _ ≤ ⨆ t : E, locationRisk K (P : Measure E) t loss' := by
      exact locationRisk_translationAverage_iSup_le K
        (cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e : Measure E)
        (P : Measure E) hκ hκ1 loss' hloss'
    _ ≤ C := by simpa only [loss'] using hRisk

/- The same cube subsequence simultaneously transfers an independent
continuous nonnegative loss bound.  The norm-square bound is used only for
zero-fibre compactness. -/
theorem exists_additiveProfile_of_uniform_normSecondMoment_and_loss_locationRisk
    {κ : ℝ} (K : ProfileKernel κ E E) (P : ProbabilityMeasure E)
    (e : (Fin d → ℝ) ≃L[ℝ] E) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (Cnorm : ℝ≥0∞) (hCnorm : Cnorm ≠ ∞)
    (hNorm : (⨆ t : E, locationRisk K (P : Measure E) t
      (fun z => ENNReal.ofReal (‖z‖ ^ 2))) ≤ Cnorm)
    (loss : E → ℝ) (hloss : Continuous loss)
    (hnonneg : ∀ z, 0 ≤ loss z)
    (C : ℝ≥0∞)
    (hRisk : (⨆ t : E, locationRisk K (P : Measure E) t
      (fun z => ENNReal.ofReal (loss z))) ≤ C) :
    ∃ (u : ℕ → ℕ) (μ : ProbabilityMeasure E)
      (A : ProfileKernel κ E E), StrictMono u ∧
      Tendsto
        (fun n => profileKernelZeroProbabilityMeasure
          (cubeTranslationAverage K e (u n) hκ hκ1)) atTop (𝓝 μ) ∧
      (∀ x : E, A.kernel x = (μ : Measure E).map (fun z => x + z)) ∧
      probabilityMeasureNormSecondMoment
        (additiveOutputProbabilityMeasure P μ) ≤ Cnorm ∧
      (∫⁻ z, ENNReal.ofReal (loss z) ∂
        (additiveOutputProbabilityMeasure P μ : Measure E)) ≤ C := by
  obtain ⟨u, μ, A, hu, hμ, hA, hNormLim⟩ :=
    exists_additiveProfile_of_uniform_normSecondMoment_locationRisk
      K P e hκ hκ1 hP Cnorm hCnorm hNorm
  have hπshift : ∀ h : E, Tendsto
      (fun n => @probabilityTV E _
        (cubeLocationLawMap ((u n + 1 : ℕ) : ℝ) e : Measure E)
        ((cubeLocationLawMap ((u n + 1 : ℕ) : ℝ) e : Measure E).map
          (fun a : E => a + h)) inferInstance
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance))
      atTop (𝓝 0) := by
    intro h
    have hbase := cubeTranslationAverage_folner K e hκ hκ1 h
    have hsub := hbase.comp hu.tendsto_atTop
    change Tendsto (fun n => @probabilityTV E _
        (cubeLocationLawMap ((u n + 1 : ℕ) : ℝ) e : Measure E)
        ((cubeLocationLawMap ((u n + 1 : ℕ) : ℝ) e : Measure E).map
          (fun a : E => a + h)) inferInstance
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance)) atTop (𝓝 0) at hsub
    exact hsub
  have hμ' : Tendsto (β := ProbabilityMeasure E)
      (fun n =>
        (⟨(cubeTranslationAverage K e (u n) hκ hκ1).kernel 0,
          inferInstance⟩ : ProbabilityMeasure E))
      atTop (𝓝 μ) := by
    simpa only [profileKernelZeroProbabilityMeasure] using hμ
  have hLossLim :
      (∫⁻ z, ENNReal.ofReal (loss z) ∂
        (additiveOutputProbabilityMeasure P μ : Measure E)) ≤ C := by
    have hlim := translationAverageOutputProbabilityMeasure_loss_le
      K hκ hκ1
      (fun n => cubeLocationLawMap ((u n + 1 : ℕ) : ℝ) e)
      hπshift μ hμ' P loss hloss hnonneg C (by
        intro n
        exact cubeTranslationAverage_bind_loss_le K P e (u n) hκ hκ1
          loss hloss C hRisk)
    exact hlim
  exact ⟨u, μ, A, hu, hμ, hA, hNormLim, hLossLim⟩

/-- Convenience wrapper using the canonical Euclidean coordinate chart. -/
theorem exists_additiveProfile_of_uniform_normSecondMoment_locationRisk_euclidean
    {d : ℕ} {κ : ℝ} (K : ProfileKernel κ (FormalDP.E d) (FormalDP.E d))
    (P : ProbabilityMeasure (FormalDP.E d)) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r →
      0 < (P : Measure (FormalDP.E d)) {x : FormalDP.E d | ‖x‖ ≤ r})
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hRisk : (⨆ t : FormalDP.E d, locationRisk K (P : Measure (FormalDP.E d)) t
      (fun z => ENNReal.ofReal (‖z‖ ^ 2))) ≤ C) :
    ∃ (u : ℕ → ℕ) (μ : ProbabilityMeasure (FormalDP.E d))
      (A : ProfileKernel κ (FormalDP.E d) (FormalDP.E d)), StrictMono u ∧
      Tendsto
        (fun n => profileKernelZeroProbabilityMeasure
          (cubeTranslationAverage K (cubeCoordinateEquiv d) (u n) hκ hκ1))
        atTop (𝓝 μ) ∧
      (∀ x : FormalDP.E d, A.kernel x = (μ : Measure (FormalDP.E d)).map (fun z => x + z)) ∧
      probabilityMeasureNormSecondMoment
        (additiveOutputProbabilityMeasure P μ) ≤ C := by
  exact exists_additiveProfile_of_uniform_normSecondMoment_locationRisk K P
    (cubeCoordinateEquiv d) hκ hκ1 hP C hC hRisk

end ProfileKernel
end FormalDP
