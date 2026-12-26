import FormalDP.Privacy.Profile
import FormalDP.Probability.TotalVariation
import FormalDP.PrivateStatistics.ProfileRisk

/-!
# Translation averages of vector profile kernels

This file gives the actual jointly measurable simultaneous-translation family
and its probability-law average for a normed additive group.  The profile
inequality is preserved by each translation and then by `ProfileKernel`
`commonMixture`; the risk and total-variation identities retain the shift law
explicitly.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FormalDP

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

namespace ProfileKernel

/-- Simultaneous translation of a vector profile kernel: the input is shifted
by `a` and the output is shifted back by `a`. -/
def translatedVector (K : ProfileKernel κ E E) (a : E) : ProfileKernel κ E E where
  kernel := (K.kernel.comap (fun x : E => x + a) (by fun_prop)).map
    (fun z : E => z - a)
  markov := Kernel.IsMarkovKernel.map _ (by fun_prop)
  profile := by
    intro x y A hA
    have hsub : Measurable (fun z : E => z - a) := by fun_prop
    rw [Kernel.map_apply' _ hsub x hA, Kernel.map_apply' _ hsub y hA,
      Kernel.comap_apply, Kernel.comap_apply]
    have h := K.profile (x + a) (y + a)
      ((fun z : E => z - a) ⁻¹' A) (hsub hA)
    simpa only [dist_add_right] using h

omit [SecondCountableTopology E] in
@[simp] theorem translatedVector_kernel_apply
    (K : ProfileKernel κ E E) (a x : E) :
    (K.translatedVector a).kernel x =
      (K.kernel (x + a)).map (fun z : E => z - a) := by
  rw [translatedVector, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]

omit [SecondCountableTopology E] in
theorem translatedVector_profile_event
    (K : ProfileKernel κ E E) (a x y : E) (A : Set E)
    (hA : MeasurableSet A) :
    (K.translatedVector a).kernel x A ≤
      profileFactor κ (dist x y) * (K.translatedVector a).kernel y A +
        profileDefect κ (dist x y) :=
  K.translatedVector a |>.profile x y A hA

/-- Jointly measurable family of all simultaneous translations. -/
def translationAverageFamily (K : ProfileKernel κ E E) : Kernel (E × E) E :=
  ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
    K.kernel.comap (fun p : E × E => p.2 + p.1) (by fun_prop)).map
      (fun p : E × E => p.2 - p.1)

instance translationAverageFamily_markov
    (K : ProfileKernel κ E E) :
    IsMarkovKernel (translationAverageFamily K) := by
  unfold translationAverageFamily
  exact Kernel.IsMarkovKernel.map
    ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
      K.kernel.comap (fun p : E × E => p.2 + p.1) (by fun_prop))
      (by fun_prop)

@[simp] theorem translationAverageFamily_apply
    (K : ProfileKernel κ E E) (a x : E) :
    translationAverageFamily K (a, x) =
      (K.translatedVector a).kernel x := by
  rw [translationAverageFamily, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply]
  rw [Kernel.deterministic_apply measurable_fst, Kernel.comap_apply]
  rw [Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  ext z
  simp [Function.comp_def]

theorem translationAverageFamily_profile
    (K : ProfileKernel κ E E) (a x y : E) (A : Set E)
    (hA : MeasurableSet A) :
    translationAverageFamily K (a, x) A ≤
      profileFactor κ (dist x y) * translationAverageFamily K (a, y) A +
        profileDefect κ (dist x y) := by
  simpa using (K.translatedVector a).profile x y A hA

/-- Actual average of simultaneous vector translations under a probability law. -/
noncomputable def translationAverage
    (K : ProfileKernel κ E E) (π : Measure E)
    [IsProbabilityMeasure π] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel κ E E :=
  ProfileKernel.commonMixture (translationAverageFamily K) π hκ hκ1
    (translationAverageFamily_profile K)

theorem translationAverage_kernel_apply
    (K : ProfileKernel κ E E) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E) (A : Set E)
    (hA : MeasurableSet A) :
    (translationAverage K π hκ hκ1).kernel x A =
      ∫⁻ a : E, (K.translatedVector a).kernel x A ∂π := by
  rw [translationAverage]
  rw [ProfileKernel.commonMixture_apply (translationAverageFamily K)
    π hκ hκ1 (translationAverageFamily_profile K) x hA]
  apply lintegral_congr
  intro a
  rw [translationAverageFamily_apply]

private theorem translationAverage_commonMixture_lintegral_apply
    {I D Z : Type*} [MeasurableSpace I] [MeasurableSpace D]
    [MeasurableSpace Z] (π : Measure I) (L : Kernel (I × D) Z)
    [IsProbabilityMeasure π] [IsMarkovKernel L] (x : D)
    (g : Z → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂commonMixtureKernel π L x =
      ∫⁻ i, (∫⁻ z, g z ∂L (i, x)) ∂π := by
  have hm := hg.lintegral_kernel (κ := L)
  rw [commonMixtureKernel, Kernel.lintegral_comp _ _ _ hg, Kernel.lintegral_prod _ _ _ hm,
    Kernel.const_apply, Kernel.id_apply]
  apply lintegral_congr
  intro i
  exact lintegral_dirac' x (hm.comp (measurable_prodMk_left (x := i)))

/- A reusable extended-integral identity for the vector average. -/
theorem translationAverage_lintegral
    (K : ProfileKernel κ E E) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(translationAverage K π hκ hκ1).kernel x =
      ∫⁻ a : E, (∫⁻ z, g z ∂(K.translatedVector a).kernel x) ∂π := by
  calc
    ∫⁻ z, g z ∂(translationAverage K π hκ hκ1).kernel x =
        ∫⁻ z, g z ∂commonMixtureKernel π
          (translationAverageFamily K) x := by rfl
    _ = ∫⁻ a : E, (∫⁻ z, g z ∂translationAverageFamily K (a, x)) ∂π :=
      translationAverage_commonMixture_lintegral_apply
        (π := π) (L := translationAverageFamily K) x g hg
    _ = ∫⁻ a : E, (∫⁻ z, g z ∂(K.translatedVector a).kernel x) ∂π := by
      apply lintegral_congr
      intro a
      rw [translationAverageFamily_apply]

/-- Location risk for a nonnegative loss of the output displacement from `t`. -/
def locationRisk (K : ProfileKernel κ E E)
    (P : Measure E) (t : E) (loss : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, loss (z - t) ∂K.kernel (t + x) ∂P

omit [SecondCountableTopology E] in
theorem locationRisk_translated
    (K : ProfileKernel κ E E) (P : Measure E) (a t : E)
    (loss : E → ℝ≥0∞) (hloss : Measurable loss) :
    locationRisk (K.translatedVector a) P t loss =
      locationRisk K P (t + a) loss := by
  unfold locationRisk
  apply lintegral_congr
  intro x
  rw [translatedVector_kernel_apply]
  have hinput : t + x + a = t + a + x := by abel
  rw [hinput]
  have hloss' : Measurable (fun z : E => loss (z - t)) :=
    hloss.comp (by fun_prop)
  rw [lintegral_map hloss' (by fun_prop)]
  apply lintegral_congr
  intro z
  congr 1
  abel

omit [SecondCountableTopology E] in
theorem locationRisk_eq_profileRisk
    (K : ProfileKernel κ E E) (P : Measure E) (t : E)
    (loss : E → ℝ≥0∞) (hloss : Measurable loss) :
    locationRisk K P t loss =
      profileRisk K (P.map (fun x : E => t + x))
        (fun z => loss (z - t)) := by
  unfold locationRisk profileRisk
  rw [lintegral_map _ (by fun_prop)]
  have hm : Measurable (fun q : E × E => loss (q.2 - t)) := by
    exact hloss.comp (by fun_prop)
  exact hm.lintegral_kernel_prod_right' (κ := K.kernel)

theorem translationAverage_profileRisk
    (K : ProfileKernel κ E E) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : Measure E) [IsProbabilityMeasure P]
    (loss : E → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk (translationAverage K π hκ hκ1) P loss =
      ∫⁻ a : E, profileRisk (K.translatedVector a) P loss ∂π := by
  let f : E → E → ℝ≥0∞ := fun x a =>
    ∫⁻ z, loss z ∂translationAverageFamily K (a, x)
  have hg : Measurable (fun q : (E × E) =>
      ∫⁻ z, loss z ∂translationAverageFamily K q) := by
    have hh : Measurable (fun q : (E × E) × E => loss q.2) := by
      fun_prop
    exact hh.lintegral_kernel_prod_right' (κ := translationAverageFamily K)
  have hf : Measurable (Function.uncurry f) := by
    have hfg : Function.uncurry f =
        (fun q : E × E =>
          ∫⁻ z, loss z ∂translationAverageFamily K q) ∘ Prod.swap := by
      funext q
      rcases q with ⟨x, a⟩
      rfl
    rw [hfg]
    exact hg.comp measurable_swap
  unfold profileRisk
  calc
    (∫⁻ x, ∫⁻ z, loss z ∂(translationAverage K π hκ hκ1).kernel x ∂P) =
        ∫⁻ x, ∫⁻ a : E, ∫⁻ z, loss z ∂translationAverageFamily K (a, x)
          ∂π ∂P := by
      apply lintegral_congr
      intro x
      calc
        ∫⁻ z, loss z ∂(translationAverage K π hκ hκ1).kernel x =
            ∫⁻ a : E, ∫⁻ z, loss z ∂(K.translatedVector a).kernel x ∂π :=
          translationAverage_lintegral K π hκ hκ1 x loss hloss
        _ = ∫⁻ a : E, ∫⁻ z, loss z ∂translationAverageFamily K (a, x) ∂π := by
          apply lintegral_congr
          intro a
          rw [translationAverageFamily_apply]
    _ = ∫⁻ a : E, ∫⁻ x, ∫⁻ z, loss z ∂translationAverageFamily K (a, x)
          ∂P ∂π := by
      exact lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ a : E, profileRisk (K.translatedVector a) P loss ∂π := by
      apply lintegral_congr
      intro a
      unfold profileRisk
      apply lintegral_congr
      intro x
      rw [translationAverageFamily_apply]

/-- Averaging simultaneous translations averages the location risks. -/
theorem locationRisk_translationAverage
    (K : ProfileKernel κ E E) (π P : Measure E)
    [IsProbabilityMeasure π] [IsProbabilityMeasure P]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (t : E)
    (loss : E → ℝ≥0∞) (hloss : Measurable loss) :
    locationRisk (translationAverage K π hκ hκ1) P t loss =
      ∫⁻ a : E, locationRisk K P (t + a) loss ∂π := by
  letI : IsProbabilityMeasure (P.map (fun x : E => t + x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [locationRisk_eq_profileRisk (translationAverage K π hκ hκ1) P t loss hloss,
    translationAverage_profileRisk K π hκ hκ1
      (P.map (fun x : E => t + x))
      (fun z => loss (z - t)) (hloss.comp (by fun_prop))]
  apply lintegral_congr
  intro a
  rw [← locationRisk_eq_profileRisk (K.translatedVector a) P t loss hloss]
  exact locationRisk_translated K P a t loss hloss

/-- Translation averaging cannot increase the full location-risk supremum. -/
theorem locationRisk_translationAverage_iSup_le
    (K : ProfileKernel κ E E) (π P : Measure E)
    [IsProbabilityMeasure π] [IsProbabilityMeasure P]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (loss : E → ℝ≥0∞) (hloss : Measurable loss) :
    (⨆ t : E, locationRisk (translationAverage K π hκ hκ1) P t loss) ≤
      ⨆ t : E, locationRisk K P t loss := by
  apply iSup_le
  intro t
  rw [locationRisk_translationAverage K π P hκ hκ1 t loss hloss]
  calc
    (∫⁻ _ : E, locationRisk K P (t + _) loss ∂π) ≤
        ∫⁻ _ : E, (⨆ t : E, locationRisk K P t loss) ∂π :=
      lintegral_mono (fun a => le_iSup (locationRisk K P · loss) (t + a))
    _ = _ := by simp

/-! ### Translation covariance and TV contraction. -/

private theorem translationAverage_translated_fiber_eq_shifted
    (K : ProfileKernel κ E E) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (h : E)
    [IsProbabilityMeasure (π.map (fun a : E => a + h))]
    (x : E) (A : Set E) (hA : MeasurableSet A) :
    ((translationAverage K π hκ hκ1).translatedVector h).kernel x A =
      (translationAverage K (π.map (fun a : E => a + h)) hκ hκ1).kernel x A := by
  have hAh : MeasurableSet ((fun z : E => z - h) ⁻¹' A) :=
    hA.preimage (by fun_prop)
  rw [translatedVector_kernel_apply]
  rw [Measure.map_apply (by fun_prop) hA]
  rw [translationAverage_kernel_apply K π hκ hκ1 (x + h)
    ((fun z : E => z - h) ⁻¹' A) hAh]
  rw [translationAverage_kernel_apply K (π.map (fun a : E => a + h))
    hκ hκ1 x A hA]
  have hmeas : Measurable (fun a : E =>
      (K.translatedVector a).kernel x A) := by
    have hfamily : Measurable (fun a : E =>
        translationAverageFamily K (a, x) A) := by
      exact (translationAverageFamily K).measurable_coe hA |>.comp (by fun_prop)
    simpa only [translationAverageFamily_apply] using hfamily
  have hmap :
      (∫⁻ a : E, (K.translatedVector a).kernel x A ∂
        (π.map (fun a : E => a + h))) =
        ∫⁻ a : E, (K.translatedVector (a + h)).kernel x A ∂π := by
    exact MeasureTheory.lintegral_map hmeas (by fun_prop)
  rw [hmap]
  apply lintegral_congr
  intro a
  have hleft :
      (K.translatedVector a).kernel (x + h)
          ((fun z : E => z - h) ⁻¹' A) =
        (K.translatedVector (a + h)).kernel x A := by
    rw [translatedVector_kernel_apply, Measure.map_apply (by fun_prop) hAh]
    rw [translatedVector_kernel_apply, Measure.map_apply (by fun_prop) hA]
    have hset :
        (fun z : E => z - a) ⁻¹' ((fun z : E => z - h) ⁻¹' A) =
          (fun z : E => z - (a + h)) ⁻¹' A := by
      ext z
      change ((z - a) - h ∈ A) ↔ z - (a + h) ∈ A
      rw [show (z - a) - h = z - (a + h) by abel]
    rw [hset]
    congr 1
    congr 1
    abel
  rw [hleft]

theorem translationAverage_translated_eq_shifted
    (K : ProfileKernel κ E E) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (h : E)
    [IsProbabilityMeasure (π.map (fun a : E => a + h))] :
    (translationAverage K π hκ hκ1).translatedVector h =
      translationAverage K (π.map (fun a : E => a + h)) hκ hκ1 := by
  have hk :
      ((translationAverage K π hκ hκ1).translatedVector h).kernel =
        (translationAverage K (π.map (fun a : E => a + h)) hκ hκ1).kernel := by
    apply Kernel.ext
    intro x
    ext A hA
    exact translationAverage_translated_fiber_eq_shifted K π hκ hκ1 h x A hA
  have hstruct : ∀ (L R : ProfileKernel κ E E), L.kernel = R.kernel → L = R := by
    intro L R hLR
    cases L with
    | mk lk lm lp =>
      cases R with
      | mk rk rm rp =>
        cases hLR
        rfl
  exact hstruct _ _ hk

private theorem translationAverage_kernel_eq_bind
    (K : ProfileKernel κ E E) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E) :
    (translationAverage K π hκ hκ1).kernel x =
      (π.prod (Measure.dirac x)).bind (translationAverageFamily K) := by
  ext A hA
  rw [Measure.bind_apply hA (translationAverageFamily K).aemeasurable]
  change commonMixtureKernel π (translationAverageFamily K) x A = _
  rw [commonMixtureKernel_apply π (translationAverageFamily K) x hA]
  rw [MeasureTheory.lintegral_prod _
    (((translationAverageFamily K).measurable_coe hA).aemeasurable)]
  rw [MeasureTheory.lintegral_congr]
  intro a
  have hf : Measurable (fun y : E => translationAverageFamily K (a, y) A) :=
    (translationAverageFamily K).measurable_coe hA |>.comp (by fun_prop)
  rw [MeasureTheory.lintegral_dirac' x hf]

theorem translationAverage_probabilityTV_le
    (K : ProfileKernel κ E E) (π ρ : Measure E)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E) :
    probabilityTV ((translationAverage K π hκ hκ1).kernel x)
      ((translationAverage K ρ hκ hκ1).kernel x) ≤ probabilityTV π ρ := by
  have hπ :
      (translationAverage K π hκ hκ1).kernel x =
        (π.prod (Measure.dirac x)).bind (translationAverageFamily K) :=
    translationAverage_kernel_eq_bind K π hκ hκ1 x
  have hρ :
      (translationAverage K ρ hκ hκ1).kernel x =
        (ρ.prod (Measure.dirac x)).bind (translationAverageFamily K) :=
    translationAverage_kernel_eq_bind K ρ hκ hκ1 x
  calc
    probabilityTV ((translationAverage K π hκ hκ1).kernel x)
        ((translationAverage K ρ hκ hκ1).kernel x) =
        probabilityTV ((π.prod (Measure.dirac x)).bind (translationAverageFamily K))
          ((ρ.prod (Measure.dirac x)).bind (translationAverageFamily K)) := by
            simp only [hπ, hρ]
    _ ≤ probabilityTV (π.prod (Measure.dirac x))
          (ρ.prod (Measure.dirac x)) := by
      exact probabilityTV_bind_le _ _ (translationAverageFamily K)
    _ ≤ probabilityTV π ρ := by
      exact probabilityTV_prod_left_le π ρ (Measure.dirac x)

theorem translationAverage_probabilityTV_le_shift
    (K : ProfileKernel κ E E) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (h : E) (x : E)
    [IsProbabilityMeasure (π.map (fun a : E => a + h))] :
    probabilityTV ((translationAverage K π hκ hκ1).kernel x)
      ((translationAverage K (π.map (fun a : E => a + h)) hκ hκ1).kernel x) ≤
      probabilityTV π (π.map (fun a : E => a + h)) := by
  exact translationAverage_probabilityTV_le K π (π.map (fun a : E => a + h))
    hκ hκ1 x

end ProfileKernel
end FormalDP
