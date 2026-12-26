import FormalDP.PrivateStatistics.Risk.ProfileTranslationAverage
import FormalDP.Privacy.ProfileWeakClosure
import FormalDP.Probability.AdditiveWeakConvergence
import FormalDP.Probability.KernelWeakConvergence
import FormalDP.Probability.WeakConvergence
import FormalDP.Probability.RealMomentCompactness

/-!
# Weak limits of generic translation averages

This file records the weak-limit engine for simultaneous translation averages
on a normed additive group.  The zero fiber determines all fixed fibers,
then the actual bind output converges to the corresponding additive channel.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FormalDP
namespace ProfileKernel

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The actual output law of a translation average at a fixed input law. -/
noncomputable def translationAverageOutputProbabilityMeasure
    {κ : ℝ} (K : ProfileKernel κ E E) (π : Measure E)
    [IsProbabilityMeasure π] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : ProbabilityMeasure E) : ProbabilityMeasure E :=
  kernelOutputProbabilityMeasure (translationAverage K π hκ hκ1).kernel P

@[simp] theorem translationAverageOutputProbabilityMeasure_coe
    {κ : ℝ} (K : ProfileKernel κ E E) (π : Measure E)
    [IsProbabilityMeasure π] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : ProbabilityMeasure E) :
    (translationAverageOutputProbabilityMeasure K π hκ hκ1 P : Measure E) =
      (P : Measure E).bind (translationAverage K π hκ hκ1).kernel := rfl

private theorem translationAverage_fiber_probabilityTV_le_shift
    {κ : ℝ} (K : ProfileKernel κ E E) (π : Measure E)
    [IsProbabilityMeasure π] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E)
    [IsProbabilityMeasure (π.map (fun a : E => a + x))] :
    probabilityTV
        (translatedProbabilityMeasure x
          (⟨(translationAverage K π hκ hκ1).kernel 0, inferInstance⟩ :
            ProbabilityMeasure E) : Measure E)
        ((translationAverage K π hκ hκ1).kernel x) ≤
      probabilityTV π (π.map (fun a : E => a + x)) := by
  have h := translationAverage_probabilityTV_le_shift K π hκ hκ1 x 0
  rw [← translationAverage_translated_eq_shifted K π hκ hκ1 x] at h
  simp only [translatedVector_kernel_apply, zero_add] at h
  have hcentered : IsProbabilityMeasure
      (((translationAverage K π hκ hκ1).kernel x).map (fun z : E => z - x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hh := probabilityTV_map_le
    ((translationAverage K π hκ hκ1).kernel 0)
    (((translationAverage K π hκ hκ1).kernel x).map (fun z : E => z - x))
    (fun z : E => x + z) (by fun_prop)
  simp only [Measure.map_map (show Measurable (fun z : E => x + z) by fun_prop)
    (show Measurable (fun z : E => z - x) by fun_prop),
    show (fun z : E => x + z) ∘ (fun z : E => z - x) = id by
      funext z; simp, Measure.map_id] at hh
  have htranslated : IsProbabilityMeasure
      (((translationAverage K π hκ hκ1).kernel 0).map (fun z : E => x + z)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  change probabilityTV
      (((translationAverage K π hκ hκ1).kernel 0).map (fun z : E => x + z))
      ((translationAverage K π hκ hκ1).kernel x) ≤ _
  exact hh.trans h

/- The zero fiber and translated input law have the same probability-TV
  hypotheses needed by the varying-law weak-convergence bridge. -/
theorem translationAverage_fiber_tendsto_additive_of_zero
    {κ : ℝ} (K : ProfileKernel κ E E) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (π : ℕ → ProbabilityMeasure E)
    (hπshift : ∀ h : E, Tendsto
      (fun n => @probabilityTV E _ (π n : Measure E)
        ((π n : Measure E).map (fun a : E => a + h)) inferInstance
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance))
      atTop (𝓝 0))
    (μ : ProbabilityMeasure E)
    (hμ : Tendsto (β := ProbabilityMeasure E)
      (fun n =>
        (⟨(translationAverage K (π n : Measure E) hκ hκ1).kernel 0,
          inferInstance⟩ : ProbabilityMeasure E))
      atTop (𝓝 μ)) :
    ∀ x : E, Tendsto (β := ProbabilityMeasure E)
      (fun n =>
        (⟨(translationAverage K (π n : Measure E) hκ hκ1).kernel x,
          inferInstance⟩ : ProbabilityMeasure E))
      atTop (𝓝 (translatedProbabilityMeasure x μ)) := by
  intro x
  have htrans := translatedProbabilityMeasure_tendsto x _ μ hμ
  apply probabilityMeasure_tendsto_of_varying_probabilityTV _ _ _ htrans
  have hbound := hπshift x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => bot_le)
  intro n
  have hshifted : IsProbabilityMeasure
      ((π n : Measure E).map (fun a : E => a + x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact translationAverage_fiber_probabilityTV_le_shift K (π n : Measure E)
    hκ hκ1 x

/- The fixed-input bind outputs converge after the zero-fiber weak limit. -/
theorem translationAverageOutputProbabilityMeasure_tendsto
    {κ : ℝ} (K : ProfileKernel κ E E) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (π : ℕ → ProbabilityMeasure E)
    (hπshift : ∀ h : E, Tendsto
      (fun n => @probabilityTV E _ (π n : Measure E)
        ((π n : Measure E).map (fun a : E => a + h)) inferInstance
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance))
      atTop (𝓝 0))
    (μ : ProbabilityMeasure E)
    (hμ : Tendsto (β := ProbabilityMeasure E)
      (fun n =>
        (⟨(translationAverage K (π n : Measure E) hκ hκ1).kernel 0,
          inferInstance⟩ : ProbabilityMeasure E))
      atTop (𝓝 μ))
    (P : ProbabilityMeasure E) :
    Tendsto
      (fun n => translationAverageOutputProbabilityMeasure K
        (π n : Measure E) hκ hκ1 P)
      atTop (𝓝 (additiveOutputProbabilityMeasure P μ)) := by
  rw [← additiveNoiseBindProbabilityMeasure_eq_output P μ]
  refine kernelOutputProbabilityMeasure_tendsto_of_fiberwise
    (fun n => (translationAverage K (π n : Measure E) hκ hκ1).kernel)
    (additiveNoiseKernel μ) P (Eventually.of_forall fun x => ?_)
  rw [show (⟨additiveNoiseKernel μ x, inferInstance⟩ : ProbabilityMeasure E) =
    translatedProbabilityMeasure x μ from Subtype.ext (additiveNoiseKernel_apply μ x)]
  exact translationAverage_fiber_tendsto_additive_of_zero K hκ hκ1 π hπshift μ hμ x

/- A continuous nonnegative loss bound passes to the additive weak limit. -/
theorem translationAverageOutputProbabilityMeasure_loss_le
    {κ : ℝ} (K : ProfileKernel κ E E) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (π : ℕ → ProbabilityMeasure E)
    (hπshift : ∀ h : E, Tendsto
      (fun n => @probabilityTV E _ (π n : Measure E)
        ((π n : Measure E).map (fun a : E => a + h)) inferInstance
        ((Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance))
      atTop (𝓝 0))
    (μ : ProbabilityMeasure E)
    (hμ : Tendsto (β := ProbabilityMeasure E)
      (fun n =>
        (⟨(translationAverage K (π n : Measure E) hκ hκ1).kernel 0,
          inferInstance⟩ : ProbabilityMeasure E))
      atTop (𝓝 μ))
    (P : ProbabilityMeasure E) (loss : E → ℝ)
    (hloss : Continuous loss) (hnonneg : ∀ z, 0 ≤ loss z)
    (C : ℝ≥0∞)
    (hC : ∀ n, (∫⁻ z, ENNReal.ofReal (loss z) ∂
      (translationAverageOutputProbabilityMeasure K (π n : Measure E)
        hκ hκ1 P : Measure E)) ≤ C) :
    (∫⁻ z, ENNReal.ofReal (loss z) ∂
      (additiveOutputProbabilityMeasure P μ : Measure E)) ≤ C := by
  have hweak := translationAverageOutputProbabilityMeasure_tendsto K hκ hκ1
    π hπshift μ hμ P
  have hopen : ∀ G : Set E, IsOpen G →
      (additiveOutputProbabilityMeasure P μ : Measure E) G ≤
        liminf (fun n =>
          (translationAverageOutputProbabilityMeasure K (π n : Measure E)
            hκ hκ1 P : Measure E) G) atTop := by
    intro G hG
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG
  have hlsc := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := loss) hloss (fun z => hnonneg z) hopen
  exact hlsc.trans (liminf_le_of_frequently_le'
    (Filter.Frequently.of_forall hC))

/- Construct the actual additive profile kernel from the common fiber limit. -/
noncomputable def translationAverageAdditiveOfWeakLimit
    {κ : ℝ} (K : ℕ → ProfileKernel κ E E)
    (μ : ProbabilityMeasure E)
    (h : ∀ x, Tendsto (β := ProbabilityMeasure E)
      (fun n => (⟨(K n).kernel x, inferInstance⟩ : ProbabilityMeasure E))
      atTop (𝓝 (translatedProbabilityMeasure x μ))) :
    ProfileKernel κ E E :=
  ProfileKernel.ofPointwiseWeakLimit K (additiveNoiseKernel μ) (fun x => by
    convert h x using 1
    apply congrArg
    apply Subtype.ext
    exact additiveNoiseKernel_apply μ x)

@[simp] theorem translationAverageAdditiveOfWeakLimit_kernel_apply
    {κ : ℝ} (K : ℕ → ProfileKernel κ E E)
    (μ : ProbabilityMeasure E)
    (h : ∀ x, Tendsto (β := ProbabilityMeasure E)
      (fun n => (⟨(K n).kernel x, inferInstance⟩ : ProbabilityMeasure E))
      atTop (𝓝 (translatedProbabilityMeasure x μ))) (x : E) :
    (translationAverageAdditiveOfWeakLimit K μ h).kernel x =
      (μ : Measure E).map (fun z : E => x + z) :=
  additiveNoiseKernel_apply μ x

end ProfileKernel
end FormalDP
