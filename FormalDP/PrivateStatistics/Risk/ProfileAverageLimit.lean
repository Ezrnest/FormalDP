import FormalDP.PrivateStatistics.Risk.ProfileTranslationAverage
import FormalDP.Privacy.ProfileWeakClosure
import FormalDP.Probability.AdditiveWeakConvergence
import FormalDP.Probability.WeakConvergence
import FormalDP.Probability.RealMomentCompactness

/-!
# Weak limits of generic translation averages

This file records the weak-limit engine for simultaneous translation averages
on a normed additive group.  The zero fiber determines all fixed fibers,
then the actual bind output converges to the corresponding additive channel.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped Topology ENNReal BoundedContinuousFunction

namespace FormalDP
namespace ProfileKernel

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The actual output law of a translation average at a fixed input law. -/
noncomputable def translationAverageOutputProbabilityMeasure
    {κ : ℝ} (K : ProfileKernel κ E E) (π : Measure E)
    [IsProbabilityMeasure π] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(P : Measure E).bind (translationAverage K π hκ hκ1).kernel,
    isProbabilityMeasure_bind
      (translationAverage K π hκ hκ1).kernel.aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)⟩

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
  letI : IsProbabilityMeasure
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
  letI : IsProbabilityMeasure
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
  letI : IsProbabilityMeasure
      ((π n : Measure E).map (fun a : E => a + x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact translationAverage_fiber_probabilityTV_le_shift K (π n : Measure E)
    hκ hκ1 x

private theorem translationAverage_limit_lift_measurable
    (F : E →ᵇ ℝ) (μ : ProbabilityMeasure E) :
    Measurable (fun x : E => ∫ z, F z ∂additiveNoiseKernel μ x) := by
  have hstrong : StronglyMeasurable (Function.uncurry (fun x z : E => F z)) := by
    exact F.continuous.stronglyMeasurable.comp_measurable measurable_snd
  exact hstrong.integral_kernel_prod_right.measurable

private theorem translationAverage_limit_lift_eq_translated
    (F : E →ᵇ ℝ) (μ : ProbabilityMeasure E) (x : E) :
    (∫ z, F z ∂additiveNoiseKernel μ x) =
      ∫ z, F z ∂(translatedProbabilityMeasure x μ : Measure E) := by
  rw [additiveNoiseKernel_apply]
  rw [← translatedProbabilityMeasure_coe]

private theorem translationAverage_integral_bind_eq_integral_kernel
    (P : ProbabilityMeasure E) (L : Kernel E E) [IsMarkovKernel L]
    (F : E →ᵇ ℝ) :
    (∫ z, F z ∂(P : Measure E).bind L) =
      ∫ x, (∫ z, F z ∂L x) ∂(P : Measure E) := by
  let H : E → ℝ := fun z => F z + ‖F‖
  have hHmeas : Measurable H := by
    dsimp [H]
    fun_prop
  have hHnonneg : ∀ z, 0 ≤ H z := by
    intro z
    dsimp [H]
    have hFabs : |F z| ≤ ‖F‖ := by
      simpa [Real.norm_eq_abs] using F.norm_coe_le_norm z
    have hFlower : -‖F‖ ≤ F z :=
      (neg_le_neg hFabs).trans (neg_abs_le (F z))
    linarith
  have hHbound : ∀ z, ‖H z‖ ≤ 2 * ‖F‖ := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (hHnonneg z)]
    dsimp [H]
    have hFle : F z ≤ ‖F‖ := by
      calc
        F z ≤ |F z| := le_abs_self (F z)
        _ = ‖F z‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖F‖ := F.norm_coe_le_norm z
    linarith
  have hHint (R : Measure E) [IsProbabilityMeasure R] : Integrable H R := by
    exact Integrable.of_bound hHmeas.aestronglyMeasurable (2 * ‖F‖)
      (Filter.Eventually.of_forall hHbound)
  let g : E → ℝ := fun x => ∫ z, H z ∂L x
  let gF : E → ℝ := fun x => ∫ z, F z ∂L x
  have hstrong : StronglyMeasurable (Function.uncurry (fun x z : E => H z)) := by
    have hstrongF : StronglyMeasurable (Function.uncurry (fun x z : E => F z)) := by
      exact F.continuous.stronglyMeasurable.comp_measurable measurable_snd
    have hconst : StronglyMeasurable
        (Function.uncurry (fun _ _ : E => ‖F‖)) := stronglyMeasurable_const
    convert hstrongF.add hconst using 1
    funext p
    rfl
  have hgmeas : Measurable g := by
    exact hstrong.integral_kernel_prod_right.measurable
  have hgbound : ∀ x, ‖g x‖ ≤ 2 * ‖F‖ := by
    intro x
    simpa using (norm_integral_le_of_norm_le_const
      (μ := L x) (Filter.Eventually.of_forall hHbound))
  have hgint : Integrable g (P : Measure E) := by
    exact Integrable.of_bound hgmeas.aestronglyMeasurable (2 * ‖F‖)
      (Filter.Eventually.of_forall hgbound)
  have hgnonneg : ∀ x, 0 ≤ g x := by
    intro x
    exact integral_nonneg (fun z => hHnonneg z)
  have houterH :
      ENNReal.ofReal (∫ x, g x ∂(P : Measure E)) =
        ∫⁻ x, ∫⁻ z, ENNReal.ofReal (H z) ∂L x ∂(P : Measure E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgint
      (Filter.Eventually.of_forall hgnonneg)]
    apply lintegral_congr
    intro x
    exact ofReal_integral_eq_lintegral_ofReal (hHint (L x))
      (Filter.Eventually.of_forall hHnonneg)
  have houtH :
      ENNReal.ofReal (∫ z, H z ∂(P : Measure E).bind L) =
        ∫⁻ z, ENNReal.ofReal (H z) ∂(P : Measure E).bind L :=
    ofReal_integral_eq_lintegral_ofReal (hHint ((P : Measure E).bind L))
      (Filter.Eventually.of_forall hHnonneg)
  rw [Measure.lintegral_bind L.aemeasurable hHmeas.ennreal_ofReal.aemeasurable] at houtH
  have hH_eq :
      (∫ z, H z ∂(P : Measure E).bind L) = ∫ x, g x ∂(P : Measure E) := by
    have heq : ENNReal.ofReal (∫ z, H z ∂(P : Measure E).bind L) =
        ENNReal.ofReal (∫ x, g x ∂(P : Measure E)) := houtH.trans houterH.symm
    have hleft : 0 ≤ ∫ z, H z ∂(P : Measure E).bind L :=
      integral_nonneg (fun z => hHnonneg z)
    have hright : 0 ≤ ∫ x, g x ∂(P : Measure E) :=
      integral_nonneg (fun x => hgnonneg x)
    have htoReal := congrArg ENNReal.toReal heq
    simpa [ENNReal.toReal_ofReal hleft, ENNReal.toReal_ofReal hright] using htoReal
  have hFint (R : Measure E) [IsProbabilityMeasure R] : Integrable (F : E → ℝ) R :=
    F.integrable R
  have hHout' :
      (∫ z, H z ∂(P : Measure E).bind L) =
        (∫ z, F z ∂(P : Measure E).bind L) + ‖F‖ := by
    have h := integral_add (hFint ((P : Measure E).bind L))
      (integrable_const ‖F‖)
    simpa [H, integral_const] using h
  have hinner_add (x : E) : g x = gF x + ‖F‖ := by
    dsimp [g, gF, H]
    rw [integral_add (hFint (L x)) (integrable_const ‖F‖), integral_const]
    simp
  have hgFmeas : Measurable gF := by
    have hs : StronglyMeasurable (Function.uncurry (fun x z : E => F z)) := by
      exact F.continuous.stronglyMeasurable.comp_measurable measurable_snd
    exact hs.integral_kernel_prod_right.measurable
  have hgFint : Integrable gF (P : Measure E) := by
    apply Integrable.of_bound hgFmeas.aestronglyMeasurable ‖F‖
    exact Filter.Eventually.of_forall fun x => by
      have h := norm_integral_le_of_norm_le_const
        (μ := L x) (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm z)
      simpa [Measure.real, IsProbabilityMeasure.measure_univ] using h
  have hHouter' :
      (∫ x, g x ∂(P : Measure E)) =
        (∫ x, gF x ∂(P : Measure E)) + ‖F‖ := by
    have h := integral_congr_ae (μ := (P : Measure E))
      (Filter.Eventually.of_forall hinner_add)
    rw [h, integral_add hgFint (integrable_const ‖F‖), integral_const]
    simp
  linarith [hH_eq, hHout', hHouter']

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
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let g : E → ℝ := fun x => ∫ z, F z ∂additiveNoiseKernel μ x
  have hgmeas : Measurable g := by
    dsimp [g]
    exact translationAverage_limit_lift_measurable F μ
  have hgbound : ∀ x, ‖g x‖ ≤ ‖F‖ := by
    intro x
    have h := norm_integral_le_of_norm_le_const
      (μ := additiveNoiseKernel μ x)
      (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm z)
    have huniv : (additiveNoiseKernel μ x).real Set.univ = 1 := by
      rw [Measure.real, IsProbabilityMeasure.measure_univ]
      norm_num
    rw [huniv] at h
    simpa only [g, mul_one] using h
  have hfn_meas : ∀ n, Measurable (fun x : E =>
      ∫ z, F z ∂(translationAverage K (π n : Measure E) hκ hκ1).kernel x) := by
    intro n
    have hs : StronglyMeasurable (Function.uncurry (fun x z : E => F z)) := by
      exact F.continuous.stronglyMeasurable.comp_measurable measurable_snd
    exact hs.integral_kernel_prod_right.measurable
  have hfn_bound : ∀ n x, ‖∫ z, F z ∂
      (translationAverage K (π n : Measure E) hκ hκ1).kernel x‖ ≤ ‖F‖ := by
    intro n x
    have h := norm_integral_le_of_norm_le_const
      (μ := (translationAverage K (π n : Measure E) hκ hκ1).kernel x)
      (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm z)
    simpa [Measure.real, IsProbabilityMeasure.measure_univ] using h
  have hpoint : ∀ x, Tendsto
      (fun n => ∫ z, F z ∂
        (translationAverage K (π n : Measure E) hκ hκ1).kernel x)
      atTop (𝓝 (g x)) := by
    intro x
    have hfiber := translationAverage_fiber_tendsto_additive_of_zero
      K hκ hκ1 π hπshift μ hμ x
    have htest :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfiber) F
    dsimp [g]
    rw [translationAverage_limit_lift_eq_translated F μ x]
    exact htest
  have houter : Tendsto
      (fun n => ∫ x, (∫ z, F z ∂
          (translationAverage K (π n : Measure E) hκ hκ1).kernel x)
        ∂(P : Measure E))
      atTop (𝓝 (∫ x, g x ∂(P : Measure E))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : E => ‖F‖)
    · intro n
      exact (hfn_meas n).aestronglyMeasurable
    · exact integrable_const ‖F‖
    · intro n
      exact Filter.Eventually.of_forall (hfn_bound n)
    · exact Filter.Eventually.of_forall hpoint
  have hsource (n : ℕ) :
      (∫ z, F z ∂
        (translationAverageOutputProbabilityMeasure K (π n : Measure E)
          hκ hκ1 P : Measure E)) =
        ∫ x, (∫ z, F z ∂
          (translationAverage K (π n : Measure E) hκ hκ1).kernel x)
          ∂(P : Measure E) := by
    rw [translationAverageOutputProbabilityMeasure_coe]
    exact translationAverage_integral_bind_eq_integral_kernel P
      (translationAverage K (π n : Measure E) hκ hκ1).kernel F
  have htarget :
      (∫ z, F z ∂(additiveOutputProbabilityMeasure P μ : Measure E)) =
        ∫ x, g x ∂(P : Measure E) := by
    calc
      (∫ z, F z ∂(additiveOutputProbabilityMeasure P μ : Measure E)) =
          ∫ z, F z ∂(additiveNoiseBindProbabilityMeasure P μ : Measure E) := by
            rw [additiveNoiseBindProbabilityMeasure_eq_output_measure]
      _ = ∫ x, g x ∂(P : Measure E) := by
        rw [additiveNoiseBindProbabilityMeasure_coe]
        simpa only [g] using
          (translationAverage_integral_bind_eq_integral_kernel P
            (additiveNoiseKernel μ) F)
  rw [htarget]
  exact houter.congr' (Filter.Eventually.of_forall fun n => (hsource n).symm)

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
