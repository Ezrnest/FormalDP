import FormalDP.PrivateStatistics.Risk.ScalarProfileFolner
import FormalDP.Probability.AdditiveWeakConvergence

/-!
# Weak limits of actual scalar Følner mixtures

The zero-input Følner limit controls every fixed-input fiber.  Integrating
those fiber limits against a fixed input law gives the weak limit of the
actual bind output.  The same output convergence yields the lower
semicontinuity statement for the extended quadratic moment.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped Topology ENNReal BoundedContinuousFunction

namespace FormalDP
namespace ProfileKernel

/-- The actual output probability law of a scalar Følner average at a fixed
input law. -/
noncomputable def scalarFolnerOutputProbabilityMeasure
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (T : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(P : Measure ℝ).bind (scalarFolnerAverage K T hκ hκ1).kernel,
    isProbabilityMeasure_bind
      (scalarFolnerAverage K T hκ hκ1).kernel.aemeasurable
      (Filter.Eventually.of_forall fun _ => inferInstance)⟩

@[simp] theorem scalarFolnerOutputProbabilityMeasure_coe
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (T : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : ProbabilityMeasure ℝ) :
    (scalarFolnerOutputProbabilityMeasure K T hκ hκ1 P : Measure ℝ) =
      (P : Measure ℝ).bind (scalarFolnerAverage K T hκ hκ1).kernel := rfl

private theorem scalarFolner_limit_lift_measurable
    (F : ℝ →ᵇ ℝ) (μ : ProbabilityMeasure ℝ) :
    Measurable (fun x : ℝ =>
      ∫ z, F z ∂additiveNoiseKernel μ x) := by
  have hstrong : StronglyMeasurable (Function.uncurry (fun x z : ℝ => F z)) := by
    exact F.continuous.stronglyMeasurable.comp_measurable measurable_snd
  exact hstrong.integral_kernel_prod_right.measurable

private theorem scalarFolner_limit_lift_eq_translated
    (F : ℝ →ᵇ ℝ) (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    (∫ z, F z ∂additiveNoiseKernel μ x) =
      ∫ z, F z ∂(translatedProbabilityMeasure x μ : Measure ℝ) := by
  rw [additiveNoiseKernel_apply]
  rw [← translatedProbabilityMeasure_coe]

private theorem scalarFolner_integral_bind_eq_integral_kernel
    (P : ProbabilityMeasure ℝ) (L : Kernel ℝ ℝ) [IsMarkovKernel L]
    (F : ℝ →ᵇ ℝ) :
    (∫ z, F z ∂(P : Measure ℝ).bind L) =
      ∫ x, (∫ z, F z ∂L x) ∂(P : Measure ℝ) := by
  let H : ℝ → ℝ := fun z => F z + ‖F‖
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
  have hHint (R : Measure ℝ) [IsProbabilityMeasure R] : Integrable H R := by
    exact Integrable.of_bound hHmeas.aestronglyMeasurable (2 * ‖F‖)
      (Filter.Eventually.of_forall hHbound)
  let g : ℝ → ℝ := fun x => ∫ z, H z ∂L x
  let gF : ℝ → ℝ := fun x => ∫ z, F z ∂L x
  have hstrong : StronglyMeasurable (Function.uncurry (fun x z : ℝ => H z)) := by
    have hstrongF : StronglyMeasurable (Function.uncurry (fun x z : ℝ => F z)) := by
      exact F.continuous.stronglyMeasurable.comp_measurable measurable_snd
    have hconst : StronglyMeasurable
        (Function.uncurry (fun _ _ : ℝ => ‖F‖)) := stronglyMeasurable_const
    convert hstrongF.add hconst using 1
    funext p
    rfl
  have hgmeas : Measurable g := by
    exact hstrong.integral_kernel_prod_right.measurable
  have hgbound : ∀ x, ‖g x‖ ≤ 2 * ‖F‖ := by
    intro x
    simpa using (norm_integral_le_of_norm_le_const
      (μ := L x) (Filter.Eventually.of_forall hHbound))
  have hgint : Integrable g (P : Measure ℝ) := by
    exact Integrable.of_bound hgmeas.aestronglyMeasurable (2 * ‖F‖)
      (Filter.Eventually.of_forall hgbound)
  have hgnonneg : ∀ x, 0 ≤ g x := by
    intro x
    exact integral_nonneg (fun z => hHnonneg z)
  have houterH :
      ENNReal.ofReal (∫ x, g x ∂(P : Measure ℝ)) =
        ∫⁻ x, ∫⁻ z, ENNReal.ofReal (H z) ∂L x ∂(P : Measure ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgint
      (Filter.Eventually.of_forall hgnonneg)]
    apply lintegral_congr
    intro x
    exact ofReal_integral_eq_lintegral_ofReal (hHint (L x))
      (Filter.Eventually.of_forall hHnonneg)
  have houtH :
      ENNReal.ofReal (∫ z, H z ∂(P : Measure ℝ).bind L) =
        ∫⁻ z, ENNReal.ofReal (H z) ∂(P : Measure ℝ).bind L :=
    ofReal_integral_eq_lintegral_ofReal (hHint ((P : Measure ℝ).bind L))
      (Filter.Eventually.of_forall hHnonneg)
  rw [Measure.lintegral_bind L.aemeasurable hHmeas.ennreal_ofReal.aemeasurable] at houtH
  have hH_eq :
      (∫ z, H z ∂(P : Measure ℝ).bind L) = ∫ x, g x ∂(P : Measure ℝ) := by
    have heq : ENNReal.ofReal (∫ z, H z ∂(P : Measure ℝ).bind L) =
        ENNReal.ofReal (∫ x, g x ∂(P : Measure ℝ)) := houtH.trans houterH.symm
    have hleft : 0 ≤ ∫ z, H z ∂(P : Measure ℝ).bind L :=
      integral_nonneg (fun z => hHnonneg z)
    have hright : 0 ≤ ∫ x, g x ∂(P : Measure ℝ) :=
      integral_nonneg (fun x => hgnonneg x)
    have := congrArg ENNReal.toReal heq
    simpa [ENNReal.toReal_ofReal hleft, ENNReal.toReal_ofReal hright] using this
  have hFint (R : Measure ℝ) [IsProbabilityMeasure R] : Integrable (F : ℝ → ℝ) R :=
    F.integrable R
  have hHout' :
      (∫ z, H z ∂(P : Measure ℝ).bind L) =
        (∫ z, F z ∂(P : Measure ℝ).bind L) + ‖F‖ := by
    have h := integral_add (hFint ((P : Measure ℝ).bind L))
      (integrable_const ‖F‖)
    simpa [H, integral_const] using h
  have hinner_add (x : ℝ) : g x = gF x + ‖F‖ := by
    dsimp [g, gF, H]
    rw [integral_add (hFint (L x)) (integrable_const ‖F‖), integral_const]
    simp
  have hgFmeas : Measurable gF := by
    have hs : StronglyMeasurable (Function.uncurry (fun x z : ℝ => F z)) := by
      exact F.continuous.stronglyMeasurable.comp_measurable measurable_snd
    exact hs.integral_kernel_prod_right.measurable
  have hgFint : Integrable gF (P : Measure ℝ) := by
    apply Integrable.of_bound hgFmeas.aestronglyMeasurable ‖F‖
    exact Filter.Eventually.of_forall fun x =>
      by
        have h := norm_integral_le_of_norm_le_const
          (μ := L x) (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm z)
        simpa [Measure.real, IsProbabilityMeasure.measure_univ] using h
  have hHouter' :
      (∫ x, g x ∂(P : Measure ℝ)) =
        (∫ x, gF x ∂(P : Measure ℝ)) + ‖F‖ := by
    have h := integral_congr_ae (μ := (P : Measure ℝ))
      (Filter.Eventually.of_forall hinner_add)
    rw [h, integral_add hgFint (integrable_const ‖F‖), integral_const]
    simp
  linarith [hH_eq, hHout', hHouter']

/- The fixed-input output laws converge to the independent sum of the input
law and the additive profile obtained from the zero fiber. -/
theorem scalarFolnerOutputProbabilityMeasure_tendsto
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto (fun n => scalarFolnerZeroLaw K (T n) hκ hκ1)
      atTop (𝓝 μ)) (P : ProbabilityMeasure ℝ) :
    Tendsto
      (fun n => scalarFolnerOutputProbabilityMeasure K (T n) hκ hκ1 P)
      atTop (𝓝 (additiveOutputProbabilityMeasure P μ)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let g : ℝ → ℝ := fun x => ∫ z, F z ∂additiveNoiseKernel μ x
  have hgmeas : Measurable g := by
    dsimp [g]
    exact scalarFolner_limit_lift_measurable F μ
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
  have hfn_meas : ∀ n, Measurable (fun x : ℝ =>
      ∫ z, F z ∂(scalarFolnerAverage K (T n) hκ hκ1).kernel x) := by
    intro n
    have hs : StronglyMeasurable (Function.uncurry (fun x z : ℝ => F z)) := by
      exact F.continuous.stronglyMeasurable.comp_measurable measurable_snd
    exact hs.integral_kernel_prod_right.measurable
  have hfn_bound : ∀ n x, ‖∫ z, F z ∂(scalarFolnerAverage K (T n) hκ hκ1).kernel x‖ ≤
      ‖F‖ := by
    intro n x
    have h := norm_integral_le_of_norm_le_const
      (μ := (scalarFolnerAverage K (T n) hκ hκ1).kernel x)
      (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm z)
    simpa [Measure.real, IsProbabilityMeasure.measure_univ] using h
  have hpoint : ∀ x, Tendsto
      (fun n => ∫ z, F z ∂(scalarFolnerAverage K (T n) hκ hκ1).kernel x)
      atTop (𝓝 (g x)) := by
    intro x
    have hfiber := scalarFolnerAverage_tendsto_additive_of_zero K hκ hκ1
      T hT μ hμ x
    have htest :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfiber) F
    dsimp [g]
    rw [scalarFolner_limit_lift_eq_translated F μ x]
    exact htest
  have houter : Tendsto
      (fun n => ∫ x, (∫ z, F z ∂(scalarFolnerAverage K (T n) hκ hκ1).kernel x)
        ∂(P : Measure ℝ))
      atTop (𝓝 (∫ x, g x ∂(P : Measure ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => ‖F‖)
    · intro n
      exact (hfn_meas n).aestronglyMeasurable
    · exact integrable_const ‖F‖
    · intro n
      exact Filter.Eventually.of_forall (hfn_bound n)
    · exact Filter.Eventually.of_forall hpoint
  have hsource (n : ℕ) :
      (∫ z, F z ∂(scalarFolnerOutputProbabilityMeasure K (T n) hκ hκ1 P : Measure ℝ)) =
        ∫ x, (∫ z, F z ∂(scalarFolnerAverage K (T n) hκ hκ1).kernel x)
          ∂(P : Measure ℝ) := by
    rw [scalarFolnerOutputProbabilityMeasure_coe]
    exact scalarFolner_integral_bind_eq_integral_kernel P
      (scalarFolnerAverage K (T n) hκ hκ1).kernel F
  have htarget :
      (∫ z, F z ∂(additiveOutputProbabilityMeasure P μ : Measure ℝ)) =
        ∫ x, g x ∂(P : Measure ℝ) := by
    calc
      (∫ z, F z ∂(additiveOutputProbabilityMeasure P μ : Measure ℝ)) =
          ∫ z, F z ∂(additiveNoiseBindProbabilityMeasure P μ : Measure ℝ) := by
            rw [additiveNoiseBindProbabilityMeasure_eq_output_measure]
      _ = ∫ x, g x ∂(P : Measure ℝ) := by
        rw [additiveNoiseBindProbabilityMeasure_coe]
        simpa only [g] using
          (scalarFolner_integral_bind_eq_integral_kernel P (additiveNoiseKernel μ) F)
  rw [htarget]
  exact houter.congr' (Filter.Eventually.of_forall fun n => (hsource n).symm)

/- A uniform extended quadratic-moment bound passes to the actual additive
limit.  The conclusion is meaningful also when the bound is infinite. -/
theorem scalarFolnerOutputProbabilityMeasure_secondMoment_le
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto (fun n => scalarFolnerZeroLaw K (T n) hκ hκ1)
      atTop (𝓝 μ)) (P : ProbabilityMeasure ℝ) (C : ℝ≥0∞)
    (hC : ∀ n, (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
      (scalarFolnerOutputProbabilityMeasure K (T n) hκ hκ1 P : Measure ℝ)) ≤ C) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂
      (additiveOutputProbabilityMeasure P μ : Measure ℝ)) ≤ C := by
  have hweak := scalarFolnerOutputProbabilityMeasure_tendsto K hκ hκ1
    T hT μ hμ P
  have hlsc := real_secondMoment_le_liminf_of_weak_tendsto
    (fun n => scalarFolnerOutputProbabilityMeasure K (T n) hκ hκ1 P)
    (additiveOutputProbabilityMeasure P μ) hweak
  exact hlsc.trans (liminf_le_of_frequently_le'
    (Filter.Frequently.of_forall hC))

end ProfileKernel
end FormalDP
