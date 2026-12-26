import FormalDP.PrivateStatistics.Risk.ScalarProfileReflection
import FormalDP.PrivateStatistics.ProfileRisk
import Mathlib.Probability.UniformOn

/-!
# Finite translation averages of scalar profile kernels

The scalar Følner argument starts with finite averages of simultaneous
translations.  This file records the two-point instance in a form that is
fully measurable and profile preserving.  It proves the exact half-half
mixture formula and the resulting upper bound for the extended centred
second-moment supremum.  No infinite average, Følner limit, tightness, or
minimax assertion is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FormalDP

namespace ProfileKernel

/- A Boolean-indexed family makes the finite mixing variable explicit. -/
def twoTranslationFamily
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) : Kernel (Bool × ℝ) ℝ := by
  classical
  exact Kernel.piecewise
    (MeasurableSet.preimage
      (measurableSet_singleton true : MeasurableSet ({true} : Set Bool)) measurable_fst)
    (Kernel.prodMkLeft Bool (K.translated a₁).kernel)
    (Kernel.prodMkLeft Bool (K.translated a₂).kernel)

instance twoTranslationFamily_markov
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) :
    IsMarkovKernel (twoTranslationFamily K a₁ a₂) := by
  classical
  unfold twoTranslationFamily
  infer_instance

@[simp] theorem twoTranslationFamily_apply
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) (b : Bool) (x : ℝ) :
    twoTranslationFamily K a₁ a₂ (b, x) =
      if b then (K.translated a₁).kernel x else (K.translated a₂).kernel x := by
  classical
  unfold twoTranslationFamily
  rw [Kernel.piecewise_apply]
  cases b <;> simp

theorem twoTranslationFamily_profile
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ)
    (b : Bool) (x y : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    twoTranslationFamily K a₁ a₂ (b, x) A ≤
      profileFactor κ (dist x y) * twoTranslationFamily K a₁ a₂ (b, y) A +
        profileDefect κ (dist x y) := by
  classical
  cases b with
  | false =>
      simpa [twoTranslationFamily_apply] using
        (K.translated a₂).profile x y A hA
  | true =>
      simpa [twoTranslationFamily_apply] using
        (K.translated a₁).profile x y A hA

/- The equal-weight finite translation average. -/
def twoTranslationAverage
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel κ ℝ ℝ :=
  ProfileKernel.commonMixture (twoTranslationFamily K a₁ a₂)
    scalarReflectionMeasure hκ hκ1 (twoTranslationFamily_profile K a₁ a₂)

private theorem scalarReflectionMeasure_true :
    scalarReflectionMeasure {true} = (1 / 2 : ℝ≥0∞) := by
  rw [scalarReflectionMeasure,
    ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
  change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞)
  rw [show (1 / 2 : ℝ≥0) = (2 : ℝ≥0)⁻¹ by norm_num,
    ENNReal.coe_inv_two]
  rw [div_eq_mul_inv]
  simp

private theorem scalarReflectionMeasure_false :
    scalarReflectionMeasure {false} = (1 / 2 : ℝ≥0∞) := by
  rw [scalarReflectionMeasure,
    ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton false)]
  simp [Set.mem_singleton_iff]
  have hpsNN : unitInterval.toNNReal (unitInterval.symm scalarReflectionParameter) =
      (1 / 2 : ℝ≥0) := by
    apply NNReal.eq
    change 1 - (1 / 2 : ℝ) = 1 / 2
    norm_num
  rw [hpsNN]
  rw [show (1 / 2 : ℝ≥0) = (2 : ℝ≥0)⁻¹ by norm_num,
    ENNReal.coe_inv_two]

theorem twoTranslationAverage_kernel_apply
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    (twoTranslationAverage K a₁ a₂ hκ hκ1).kernel x A =
      (1 / 2 : ℝ≥0∞) * (K.translated a₁).kernel x A +
        (1 / 2 : ℝ≥0∞) * (K.translated a₂).kernel x A := by
  rw [twoTranslationAverage]
  rw [ProfileKernel.commonMixture_apply (twoTranslationFamily K a₁ a₂)
    scalarReflectionMeasure hκ hκ1 (twoTranslationFamily_profile K a₁ a₂) x hA]
  rw [MeasureTheory.lintegral_fintype]
  simp only [twoTranslationFamily_apply]
  simp [scalarReflectionMeasure_true, scalarReflectionMeasure_false]
  ring

/- The finite average remains a profile kernel, hence the profile inequality is
   available directly at the averaged kernel. -/
theorem twoTranslationAverage_profile_event
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x y : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    (twoTranslationAverage K a₁ a₂ hκ hκ1).kernel x A ≤
      profileFactor κ (dist x y) *
          (twoTranslationAverage K a₁ a₂ hκ hκ1).kernel y A +
        profileDefect κ (dist x y) :=
  (twoTranslationAverage K a₁ a₂ hκ hκ1).profile x y A hA

/- A useful moment functional written with a nonnegative integral.  This
   avoids hidden integrability assumptions when taking an extended supremum. -/
def scalarCenteredSecondMoment
    (K : ProfileKernel κ ℝ ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ, ENNReal.ofReal ((z - x) ^ 2) ∂K.kernel x

theorem scalarCenteredSecondMoment_translated
    (K : ProfileKernel κ ℝ ℝ) (a x : ℝ) :
    scalarCenteredSecondMoment (K.translated a) x =
      scalarCenteredSecondMoment K (x + a) := by
  unfold scalarCenteredSecondMoment
  rw [K.translated_kernel_apply]
  rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  apply MeasureTheory.lintegral_congr
  intro z
  congr 1
  ring

theorem scalarCenteredSecondMoment_twoTranslationAverage
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : ℝ) :
    scalarCenteredSecondMoment (twoTranslationAverage K a₁ a₂ hκ hκ1) x =
      (1 / 2 : ℝ≥0∞) * scalarCenteredSecondMoment (K.translated a₁) x +
        (1 / 2 : ℝ≥0∞) * scalarCenteredSecondMoment (K.translated a₂) x := by
  unfold scalarCenteredSecondMoment
  have hmeasure :
      (twoTranslationAverage K a₁ a₂ hκ hκ1).kernel x =
        (1 / 2 : ℝ≥0∞) • (K.translated a₁).kernel x +
          (1 / 2 : ℝ≥0∞) • (K.translated a₂).kernel x := by
    ext A hA
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    exact twoTranslationAverage_kernel_apply K a₁ a₂ hκ hκ1 x A hA
  rw [hmeasure]
  rw [MeasureTheory.lintegral_add_measure]
  rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_smul_measure]
  simp only [smul_eq_mul]

theorem scalarCenteredSecondMoment_twoTranslationAverage_eq
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : ℝ) :
    scalarCenteredSecondMoment (twoTranslationAverage K a₁ a₂ hκ hκ1) x =
      (1 / 2 : ℝ≥0∞) * scalarCenteredSecondMoment K (x + a₁) +
        (1 / 2 : ℝ≥0∞) * scalarCenteredSecondMoment K (x + a₂) := by
  rw [scalarCenteredSecondMoment_twoTranslationAverage,
    scalarCenteredSecondMoment_translated,
    scalarCenteredSecondMoment_translated]

theorem scalarCenteredSecondMoment_twoTranslationAverage_iSup_le
    (K : ProfileKernel κ ℝ ℝ) (a₁ a₂ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (⨆ x : ℝ, scalarCenteredSecondMoment
      (twoTranslationAverage K a₁ a₂ hκ hκ1) x) ≤
      ⨆ x : ℝ, scalarCenteredSecondMoment K x := by
  let f : ℝ → ℝ≥0∞ := scalarCenteredSecondMoment K
  let C : ℝ≥0∞ := ⨆ x : ℝ, f x
  apply iSup_le
  intro x
  rw [scalarCenteredSecondMoment_twoTranslationAverage_eq]
  have h₁ : f (x + a₁) ≤ C := le_iSup f (x + a₁)
  have h₂ : f (x + a₂) ≤ C := le_iSup f (x + a₂)
  calc
    (1 / 2 : ℝ≥0∞) * f (x + a₁) +
        (1 / 2 : ℝ≥0∞) * f (x + a₂) ≤
    (1 / 2 : ℝ≥0∞) * C + (1 / 2 : ℝ≥0∞) * C :=
        add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)
    _ = C := by
      rw [← add_mul]
      rw [show (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 by
        rw [div_eq_mul_inv, one_mul, ENNReal.inv_two_add_inv_two]]
      simp

/- Reflection preserves the extended centred moment after reflecting the
   input.  This is the nonnegative-integral form of the real integral
   identity in `ScalarProfileReflection`, and is the form needed by risk
   envelopes and extended suprema. -/
theorem scalarCenteredSecondMoment_reflected
    (K : ProfileKernel κ ℝ ℝ) (x : ℝ) :
    scalarCenteredSecondMoment K.reflected x =
      scalarCenteredSecondMoment K (-x) := by
  unfold scalarCenteredSecondMoment
  rw [K.reflected_kernel_apply]
  rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  apply MeasureTheory.lintegral_congr
  intro z
  congr 1
  ring

/- The half-half reflection mixture has the exact average of the two
   reflected input moments. -/
theorem scalarCenteredSecondMoment_reflectionAverage
    (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (x : ℝ) :
    scalarCenteredSecondMoment (reflectionAverage K hκ hκ1) x =
      (1 / 2 : ℝ≥0∞) * scalarCenteredSecondMoment K x +
        (1 / 2 : ℝ≥0∞) * scalarCenteredSecondMoment K (-x) := by
  unfold scalarCenteredSecondMoment
  have hmeasure :
      (reflectionAverage K hκ hκ1).kernel x =
        (1 / 2 : ℝ≥0∞) • K.kernel x +
          (1 / 2 : ℝ≥0∞) • K.reflected.kernel x := by
    ext A hA
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    exact reflectionAverage_kernel_apply K hκ hκ1 x A hA
  rw [hmeasure]
  rw [MeasureTheory.lintegral_add_measure]
  rw [MeasureTheory.lintegral_smul_measure,
    MeasureTheory.lintegral_smul_measure]
  simp only [smul_eq_mul]
  have href :
      (∫⁻ z : ℝ, ENNReal.ofReal ((z - x) ^ 2) ∂K.reflected.kernel x) =
        ∫⁻ z : ℝ, ENNReal.ofReal ((z - (-x)) ^ 2) ∂K.kernel (-x) := by
    simpa [scalarCenteredSecondMoment] using
      (scalarCenteredSecondMoment_reflected K x)
  rw [href]

/- Averaging with the reflected copy cannot increase the worst-case centred
   second-moment envelope. -/
theorem scalarCenteredSecondMoment_reflectionAverage_iSup_le
    (K : ProfileKernel κ ℝ ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (⨆ x : ℝ, scalarCenteredSecondMoment
      (reflectionAverage K hκ hκ1) x) ≤
      ⨆ x : ℝ, scalarCenteredSecondMoment K x := by
  let f : ℝ → ℝ≥0∞ := scalarCenteredSecondMoment K
  let C : ℝ≥0∞ := ⨆ x : ℝ, f x
  apply iSup_le
  intro x
  rw [scalarCenteredSecondMoment_reflectionAverage]
  have h₁ : f x ≤ C := le_iSup f x
  have h₂ : f (-x) ≤ C := le_iSup f (-x)
  calc
    (1 / 2 : ℝ≥0∞) * f x + (1 / 2 : ℝ≥0∞) * f (-x) ≤
        (1 / 2 : ℝ≥0∞) * C + (1 / 2 : ℝ≥0∞) * C :=
      add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)
    _ = C := by
      rw [← add_mul]
      rw [show (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 by
        rw [div_eq_mul_inv, one_mul, ENNReal.inv_two_add_inv_two]]
      simp

/-! ### Uniform finite translation averages

The two-point construction above is useful for explicit symmetrisation.  For
the translation reduction it is more convenient to expose an arbitrary
nonempty finite list of shifts.  The index is `Fin n`, and the averaging law
is the uniform probability measure on that finite index set.  The positivity
assumption on `n` is intentional: an empty average is not a probability
mixture. -/

def finiteTranslationMeasure (n : ℕ) (hn : 0 < n) : Measure (Fin n) :=
  uniformOn (Set.univ : Set (Fin n))

instance finiteTranslationMeasure_probability (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (finiteTranslationMeasure n hn) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold finiteTranslationMeasure
  infer_instance

/- The product with a deterministic copy of the finite index carries the
   index through the output map, so the shift can depend on the index while
   the resulting object remains a genuinely jointly measurable kernel. -/
def finiteTranslationFamily
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) : Kernel (Fin n × ℝ) ℝ :=
  ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
    K.kernel.comap (fun p : Fin n × ℝ => p.2 + a p.1) (by fun_prop)).map
      (fun p : Fin n × ℝ => p.2 - a p.1)

instance finiteTranslationFamily_markov
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) :
    IsMarkovKernel (finiteTranslationFamily K a) := by
  unfold finiteTranslationFamily
  exact Kernel.IsMarkovKernel.map
    ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
      K.kernel.comap (fun p : Fin n × ℝ => p.2 + a p.1) (by fun_prop))
      (by fun_prop)

@[simp] theorem finiteTranslationFamily_apply
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    finiteTranslationFamily K a (i, x) = (K.translated (a i)).kernel x := by
  rw [finiteTranslationFamily, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply]
  rw [Kernel.deterministic_apply measurable_fst, Kernel.comap_apply]
  rw [Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  ext z
  simp [Function.comp_def]

theorem finiteTranslationFamily_profile
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ)
    (i : Fin n) (x y : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    finiteTranslationFamily K a (i, x) A ≤
      profileFactor κ (dist x y) * finiteTranslationFamily K a (i, y) A +
        profileDefect κ (dist x y) := by
  simpa using (K.translated (a i)).profile x y A hA

noncomputable def finiteTranslationAverage
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) (hn : 0 < n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : ProfileKernel κ ℝ ℝ :=
  ProfileKernel.commonMixture (finiteTranslationFamily K a)
    (finiteTranslationMeasure n hn) hκ hκ1 (finiteTranslationFamily_profile K a)

theorem finiteTranslationAverage_kernel_apply
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) (hn : 0 < n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    (finiteTranslationAverage K a hn hκ hκ1).kernel x A =
      ∫⁻ i : Fin n, (K.translated (a i)).kernel x A ∂finiteTranslationMeasure n hn := by
  rw [finiteTranslationAverage]
  rw [ProfileKernel.commonMixture_apply (finiteTranslationFamily K a)
    (finiteTranslationMeasure n hn) hκ hκ1 (finiteTranslationFamily_profile K a) x hA]
  apply lintegral_congr
  intro i
  rw [finiteTranslationFamily_apply]

/- A reusable integral form of `commonMixture_apply`.  Unlike the event-level
   statement, this keeps the mixture law available for nonnegative loss
   functions, including extended-valued ones. -/
theorem commonMixture_lintegral_apply
    {I D Z : Type*} [MeasurableSpace I] [MeasurableSpace D] [MeasurableSpace Z]
    (π : Measure I) (K : Kernel (I × D) Z)
    [IsProbabilityMeasure π] [IsMarkovKernel K]
    (x : D) (g : Z → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂commonMixtureKernel π K x =
      ∫⁻ i, (∫⁻ z, g z ∂K (i, x)) ∂π := by
  have hm := hg.lintegral_kernel (κ := K)
  rw [commonMixtureKernel, Kernel.lintegral_comp _ _ _ hg, Kernel.lintegral_prod _ _ _ hm,
    Kernel.const_apply, Kernel.id_apply]
  apply lintegral_congr
  intro i
  exact lintegral_dirac' x (hm.comp (measurable_prodMk_left (x := i)))

theorem finiteTranslationAverage_lintegral
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) (hn : 0 < n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(finiteTranslationAverage K a hn hκ hκ1).kernel x =
      ∫⁻ i : Fin n, (∫⁻ z, g z ∂(K.translated (a i)).kernel x)
        ∂finiteTranslationMeasure n hn := by
  calc
    ∫⁻ z, g z ∂(finiteTranslationAverage K a hn hκ hκ1).kernel x =
        ∫⁻ z, g z ∂commonMixtureKernel
          (finiteTranslationMeasure n hn) (finiteTranslationFamily K a) x := by
      rfl
    _ = ∫⁻ i : Fin n, (∫⁻ z, g z ∂finiteTranslationFamily K a (i, x))
          ∂finiteTranslationMeasure n hn :=
      commonMixture_lintegral_apply
        (π := finiteTranslationMeasure n hn)
        (K := finiteTranslationFamily K a) x g hg
    _ = ∫⁻ i : Fin n, (∫⁻ z, g z ∂(K.translated (a i)).kernel x)
          ∂finiteTranslationMeasure n hn := by
      apply lintegral_congr
      intro i
      rw [finiteTranslationFamily_apply]

/- The pointwise mixture identity also lifts through any probability input
   law.  The finite index law stays outside the risk integral, so later
   finite averaging arguments can use this identity without introducing a
   limit or a uniformity assumption. -/
theorem profileRisk_finiteTranslationAverage
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) (hn : 0 < n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : Measure ℝ) [IsProbabilityMeasure P]
    (loss : ℝ → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk (finiteTranslationAverage K a hn hκ hκ1) P loss =
      ∫⁻ i : Fin n, profileRisk (K.translated (a i)) P loss
        ∂finiteTranslationMeasure n hn := by
  let f : ℝ → Fin n → ℝ≥0∞ := fun x i =>
    ∫⁻ z, loss z ∂(K.translated (a i)).kernel x
  have hg : Measurable (fun q : Fin n × ℝ =>
      ∫⁻ z, loss z ∂finiteTranslationFamily K a q) := by
    have hh : Measurable (fun q : (Fin n × ℝ) × ℝ => loss q.2) := by
      fun_prop
    exact hh.lintegral_kernel_prod_right' (κ := finiteTranslationFamily K a)
  have hf : Measurable (Function.uncurry f) := by
    have hfg : Function.uncurry f =
        (fun q : Fin n × ℝ =>
          ∫⁻ z, loss z ∂finiteTranslationFamily K a q) ∘ Prod.swap := by
      funext q
      rcases q with ⟨x, i⟩
      simp [f, finiteTranslationFamily_apply]
    rw [hfg]
    exact hg.comp measurable_swap
  unfold profileRisk
  calc
    (∫⁻ x, ∫⁻ z, loss z ∂(finiteTranslationAverage K a hn hκ hκ1).kernel x ∂P) =
        ∫⁻ x, ∫⁻ i : Fin n, ∫⁻ z, loss z ∂(K.translated (a i)).kernel x
          ∂finiteTranslationMeasure n hn ∂P := by
      apply lintegral_congr
      intro x
      exact finiteTranslationAverage_lintegral K a hn hκ hκ1 x loss hloss
    _ = ∫⁻ i : Fin n, ∫⁻ x, ∫⁻ z, loss z ∂(K.translated (a i)).kernel x ∂P
          ∂finiteTranslationMeasure n hn := by
      exact lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ i : Fin n, profileRisk (K.translated (a i)) P loss
          ∂finiteTranslationMeasure n hn := by
      rfl

/- The finite-average identity also gives a direct finite-stage risk bound.
   This is the form needed when a later construction controls every shifted
   kernel by a common profile-risk envelope. -/
theorem profileRisk_finiteTranslationAverage_le_iSup
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) (hn : 0 < n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : Measure ℝ) [IsProbabilityMeasure P]
    (loss : ℝ → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk (finiteTranslationAverage K a hn hκ hκ1) P loss ≤
      ⨆ i : Fin n, profileRisk (K.translated (a i)) P loss := by
  rw [profileRisk_finiteTranslationAverage K a hn hκ hκ1 P loss hloss]
  let C : ℝ≥0∞ := ⨆ i : Fin n, profileRisk (K.translated (a i)) P loss
  calc
    (∫⁻ i : Fin n, profileRisk (K.translated (a i)) P loss
        ∂finiteTranslationMeasure n hn) ≤
        ∫⁻ _ : Fin n, C ∂finiteTranslationMeasure n hn := by
      apply lintegral_mono
      intro i
      exact le_iSup (fun j : Fin n => profileRisk (K.translated (a j)) P loss) i
    _ = C := by
      rw [lintegral_const, measure_univ]
      simp [C]

/- The finite-average identity also gives a sequence-level risk closure.  It
   is useful when the shifts and the averaging cardinality vary with the
   sample size: a common upper envelope for every shifted member transfers to
   the average before taking a `limsup`. -/
theorem profileRisk_finiteTranslationAverage_limsup_le_of_shiftwise
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (a : ∀ n, Fin (N n) → ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (P n)]
    (loss : ℝ → ℝ≥0∞) (hloss : Measurable loss)
    (upper : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hRisk : ∀ n i,
      profileRisk (K.translated (a n i)) (P n) loss ≤ upper n)
    (hupper : Tendsto upper atTop (𝓝 C)) :
    limsup (fun n => profileRisk
      (finiteTranslationAverage K (a n) (hN n) hκ hκ1) (P n) loss) atTop ≤ C := by
  have hAvg : ∀ n, profileRisk
      (finiteTranslationAverage K (a n) (hN n) hκ hκ1) (P n) loss ≤ upper n := by
    intro n
    rw [profileRisk_finiteTranslationAverage K (a n) (hN n) hκ hκ1
      (P n) loss hloss]
    calc
      (∫⁻ i : Fin (N n), profileRisk (K.translated (a n i)) (P n) loss
          ∂finiteTranslationMeasure (N n) (hN n)) ≤
          ∫⁻ _ : Fin (N n), upper n
            ∂finiteTranslationMeasure (N n) (hN n) := by
        apply lintegral_mono
        intro i
        exact hRisk n i
      _ = upper n := by
        rw [lintegral_const, measure_univ]
        simp
  apply (limsup_le_limsup (Filter.Eventually.of_forall hAvg)
    (by isBoundedDefault) (by isBoundedDefault)).trans
  exact le_of_eq hupper.limsup_eq

theorem scalarCenteredSecondMoment_finiteTranslationAverage_eq
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) (hn : 0 < n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ) :
    scalarCenteredSecondMoment (finiteTranslationAverage K a hn hκ hκ1) x =
      ∫⁻ i : Fin n, scalarCenteredSecondMoment (K.translated (a i)) x
        ∂finiteTranslationMeasure n hn := by
  unfold scalarCenteredSecondMoment
  exact finiteTranslationAverage_lintegral K a hn hκ hκ1 x _ (by fun_prop)

theorem scalarCenteredSecondMoment_finiteTranslationAverage_iSup_le
    (K : ProfileKernel κ ℝ ℝ) (a : Fin n → ℝ) (hn : 0 < n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (⨆ x : ℝ, scalarCenteredSecondMoment
      (finiteTranslationAverage K a hn hκ hκ1) x) ≤
      ⨆ x : ℝ, scalarCenteredSecondMoment K x := by
  let f : ℝ → ℝ≥0∞ := scalarCenteredSecondMoment K
  let C : ℝ≥0∞ := ⨆ x : ℝ, f x
  apply iSup_le
  intro x
  rw [scalarCenteredSecondMoment_finiteTranslationAverage_eq]
  have hpoint : ∀ i : Fin n,
      scalarCenteredSecondMoment (K.translated (a i)) x ≤ C := by
    intro i
    calc
      scalarCenteredSecondMoment (K.translated (a i)) x =
          scalarCenteredSecondMoment K (x + a i) :=
        scalarCenteredSecondMoment_translated K (a i) x
      _ ≤ C := le_iSup f (x + a i)
  calc
    (∫⁻ i : Fin n, scalarCenteredSecondMoment (K.translated (a i)) x
        ∂finiteTranslationMeasure n hn) ≤
        ∫⁻ _ : Fin n, C ∂finiteTranslationMeasure n hn := lintegral_mono hpoint
    _ = C := by
      rw [lintegral_const, measure_univ]
      simp

end ProfileKernel

end FormalDP
