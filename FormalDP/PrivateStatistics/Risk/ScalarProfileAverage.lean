import FormalDP.PrivateStatistics.Risk.ScalarProfileFiniteAverage

/-!
# Arbitrary translation averages of scalar profile kernels

The simultaneous translation family is averaged against an arbitrary
probability law on the shift.  The construction is a genuine jointly
measurable Markov kernel, so the profile inequality and the extended
lintegral identities are inherited from `ProfileKernel.commonMixture`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FormalDP

namespace ProfileKernel

/-- Jointly measurable simultaneous translations of a scalar profile kernel. -/
def scalarProfileAverageFamily
    (K : ProfileKernel κ ℝ ℝ) : Kernel (ℝ × ℝ) ℝ :=
  ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
    K.kernel.comap (fun p : ℝ × ℝ => p.2 + p.1) (by fun_prop)).map
      (fun p : ℝ × ℝ => p.2 - p.1)

instance scalarProfileAverageFamily_markov
    (K : ProfileKernel κ ℝ ℝ) :
    IsMarkovKernel (scalarProfileAverageFamily K) := by
  unfold scalarProfileAverageFamily
  exact Kernel.IsMarkovKernel.map
    ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
      K.kernel.comap (fun p : ℝ × ℝ => p.2 + p.1) (by fun_prop))
      (by fun_prop)

@[simp] theorem scalarProfileAverageFamily_apply
    (K : ProfileKernel κ ℝ ℝ) (a x : ℝ) :
    scalarProfileAverageFamily K (a, x) =
      (K.translated a).kernel x := by
  rw [scalarProfileAverageFamily, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply]
  rw [Kernel.deterministic_apply measurable_fst, Kernel.comap_apply]
  rw [Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  ext z
  simp [Function.comp_def]

theorem scalarProfileAverageFamily_profile
    (K : ProfileKernel κ ℝ ℝ) (a x y : ℝ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    scalarProfileAverageFamily K (a, x) A ≤
      profileFactor κ (dist x y) * scalarProfileAverageFamily K (a, y) A +
        profileDefect κ (dist x y) := by
  simpa using (K.translated a).profile x y A hA

/-- The actual average of simultaneous translations under an arbitrary shift
probability law. -/
noncomputable def scalarProfileAverage
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ)
    [IsProbabilityMeasure π] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel κ ℝ ℝ :=
  ProfileKernel.commonMixture (scalarProfileAverageFamily K) π hκ hκ1
    (scalarProfileAverageFamily_profile K)

theorem scalarProfileAverage_kernel_apply
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    (scalarProfileAverage K π hκ hκ1).kernel x A =
      ∫⁻ a : ℝ, (K.translated a).kernel x A ∂π := by
  rw [scalarProfileAverage]
  rw [ProfileKernel.commonMixture_apply (scalarProfileAverageFamily K)
    π hκ hκ1 (scalarProfileAverageFamily_profile K) x hA]
  apply lintegral_congr
  intro a
  rw [scalarProfileAverageFamily_apply]

/- A reusable extended-integral form of the kernel identity. -/
theorem scalarProfileAverage_lintegral
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(scalarProfileAverage K π hκ hκ1).kernel x =
      ∫⁻ a : ℝ, (∫⁻ z, g z ∂(K.translated a).kernel x) ∂π := by
  calc
    ∫⁻ z, g z ∂(scalarProfileAverage K π hκ hκ1).kernel x =
        ∫⁻ z, g z ∂commonMixtureKernel π
          (scalarProfileAverageFamily K) x := by rfl
    _ = ∫⁻ a : ℝ, (∫⁻ z, g z ∂scalarProfileAverageFamily K (a, x)) ∂π :=
      commonMixture_lintegral_apply
        (π := π) (K := scalarProfileAverageFamily K) x g hg
    _ = ∫⁻ a : ℝ, (∫⁻ z, g z ∂(K.translated a).kernel x) ∂π := by
      apply lintegral_congr
      intro a
      rw [scalarProfileAverageFamily_apply]

/-- General extended profile risk is exactly the shift-law average of the
translated profile risks. -/
theorem profileRisk_scalarProfileAverage
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (P : Measure ℝ) [IsProbabilityMeasure P]
    (loss : ℝ → ℝ≥0∞) (hloss : Measurable loss) :
    profileRisk (scalarProfileAverage K π hκ hκ1) P loss =
      ∫⁻ a : ℝ, profileRisk (K.translated a) P loss ∂π := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun x a =>
    ∫⁻ z, loss z ∂scalarProfileAverageFamily K (a, x)
  have hg : Measurable (fun q : ℝ × ℝ =>
      ∫⁻ z, loss z ∂scalarProfileAverageFamily K q) := by
    have hh : Measurable (fun q : (ℝ × ℝ) × ℝ => loss q.2) := by
      fun_prop
    exact hh.lintegral_kernel_prod_right' (κ := scalarProfileAverageFamily K)
  have hf : Measurable (Function.uncurry f) := by
    have hfg : Function.uncurry f =
        (fun q : ℝ × ℝ =>
          ∫⁻ z, loss z ∂scalarProfileAverageFamily K q) ∘ Prod.swap := by
      funext q
      rcases q with ⟨x, a⟩
      rfl
    rw [hfg]
    exact hg.comp measurable_swap
  unfold profileRisk
  calc
    (∫⁻ x, ∫⁻ z, loss z ∂(scalarProfileAverage K π hκ hκ1).kernel x ∂P) =
        ∫⁻ x, ∫⁻ a : ℝ, ∫⁻ z, loss z ∂scalarProfileAverageFamily K (a, x)
          ∂π ∂P := by
      apply lintegral_congr
      intro x
      calc
        ∫⁻ z, loss z ∂(scalarProfileAverage K π hκ hκ1).kernel x =
            ∫⁻ a : ℝ, ∫⁻ z, loss z ∂(K.translated a).kernel x ∂π :=
          scalarProfileAverage_lintegral K π hκ hκ1 x loss hloss
        _ = ∫⁻ a : ℝ, ∫⁻ z, loss z ∂scalarProfileAverageFamily K (a, x) ∂π := by
          apply lintegral_congr
          intro a
          rw [scalarProfileAverageFamily_apply]
    _ = ∫⁻ a : ℝ, ∫⁻ x, ∫⁻ z, loss z ∂scalarProfileAverageFamily K (a, x)
          ∂P ∂π := by
      exact lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ a : ℝ, profileRisk (K.translated a) P loss ∂π := by
      apply lintegral_congr
      intro a
      unfold profileRisk
      apply lintegral_congr
      intro x
      rw [scalarProfileAverageFamily_apply]

/-- The full extended centred squared moment of the average is the π-average
of the translated moments. -/
theorem scalarCenteredSecondMoment_scalarProfileAverage_eq
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ) :
    scalarCenteredSecondMoment (scalarProfileAverage K π hκ hκ1) x =
      ∫⁻ a : ℝ, scalarCenteredSecondMoment (K.translated a) x ∂π := by
  unfold scalarCenteredSecondMoment
  exact scalarProfileAverage_lintegral K π hκ hκ1 x
    (fun z => ENNReal.ofReal ((z - x) ^ 2)) (by fun_prop)

/-- After changing variables in each translated fibre, the centred moment is
the π-average of the original centred risks at `x+a`. -/
theorem scalarCenteredSecondMoment_scalarProfileAverage_eq_shift
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ) :
    scalarCenteredSecondMoment (scalarProfileAverage K π hκ hκ1) x =
      ∫⁻ a : ℝ, scalarCenteredSecondMoment K (x + a) ∂π := by
  rw [scalarCenteredSecondMoment_scalarProfileAverage_eq]
  apply lintegral_congr
  intro a
  exact scalarCenteredSecondMoment_translated K a x

/-- Arbitrary simultaneous translation averaging cannot increase the worst
extended centred quadratic risk. -/
theorem scalarCenteredSecondMoment_scalarProfileAverage_iSup_le
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (⨆ x : ℝ, scalarCenteredSecondMoment
      (scalarProfileAverage K π hκ hκ1) x) ≤
      ⨆ x : ℝ, scalarCenteredSecondMoment K x := by
  let f : ℝ → ℝ≥0∞ := scalarCenteredSecondMoment K
  let C : ℝ≥0∞ := ⨆ x : ℝ, f x
  apply iSup_le
  intro x
  rw [scalarCenteredSecondMoment_scalarProfileAverage_eq_shift]
  have hpoint : ∀ a : ℝ, f (x + a) ≤ C := by
    intro a
    exact le_iSup f (x + a)
  calc
    (∫⁻ a : ℝ, f (x + a) ∂π) ≤ ∫⁻ _ : ℝ, C ∂π :=
      lintegral_mono hpoint
    _ = C := by
      rw [lintegral_const, measure_univ]
      simp [C]

/-! ### Translation covariance and total-variation contraction -/

private theorem scalarProfileAverage_translated_fiber_eq_shifted
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (h : ℝ)
    [IsProbabilityMeasure (π.map (fun a : ℝ => a + h))]
    (x : ℝ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    ((scalarProfileAverage K π hκ hκ1).translated h).kernel x A =
      (scalarProfileAverage K (π.map (fun a : ℝ => a + h)) hκ hκ1).kernel x A := by
  have hAh : MeasurableSet ((fun z : ℝ => z - h) ⁻¹' A) := by
    exact hA.preimage (by fun_prop)
  rw [ProfileKernel.translated_kernel_apply]
  rw [Measure.map_apply (by fun_prop) hA]
  rw [scalarProfileAverage_kernel_apply K π hκ hκ1 (x + h)
    ((fun z : ℝ => z - h) ⁻¹' A) hAh]
  rw [scalarProfileAverage_kernel_apply K (π.map (fun a : ℝ => a + h))
    hκ hκ1 x A hA]
  have hmeas : Measurable (fun a : ℝ => (K.translated a).kernel x A) := by
    have hfamily : Measurable (fun a : ℝ =>
        scalarProfileAverageFamily K (a, x) A) := by
      exact (scalarProfileAverageFamily K).measurable_coe hA |>.comp (by fun_prop)
    simpa only [scalarProfileAverageFamily_apply] using hfamily
  have hmap :
      (∫⁻ a : ℝ, (K.translated a).kernel x A ∂(π.map (fun a : ℝ => a + h))) =
        ∫⁻ a : ℝ, (K.translated (a + h)).kernel x A ∂π := by
    exact MeasureTheory.lintegral_map hmeas (by fun_prop)
  rw [hmap]
  apply lintegral_congr
  intro a
  have hleft :
      (K.translated a).kernel (x + h) ((fun z : ℝ => z - h) ⁻¹' A) =
        (K.translated (a + h)).kernel x A := by
    rw [ProfileKernel.translated_kernel_apply, Measure.map_apply (by fun_prop) hAh]
    rw [ProfileKernel.translated_kernel_apply, Measure.map_apply (by fun_prop) hA]
    have hset :
        (fun z : ℝ => z - a) ⁻¹' ((fun z : ℝ => z - h) ⁻¹' A) =
          (fun z : ℝ => z - (a + h)) ⁻¹' A := by
      ext z
      change ((z - a) - h ∈ A) ↔ z - (a + h) ∈ A
      rw [show (z - a) - h = z - (a + h) by ring]
    rw [hset]
    congr 1
    congr 1
    ring
  rw [hleft]

theorem scalarProfileAverage_translated_eq_shifted
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (h : ℝ)
    [IsProbabilityMeasure (π.map (fun a : ℝ => a + h))] :
    (scalarProfileAverage K π hκ hκ1).translated h =
      scalarProfileAverage K (π.map (fun a : ℝ => a + h)) hκ hκ1 := by
  have hk :
      ((scalarProfileAverage K π hκ hκ1).translated h).kernel =
        (scalarProfileAverage K (π.map (fun a : ℝ => a + h)) hκ hκ1).kernel := by
    apply Kernel.ext
    intro x
    ext A hA
    exact scalarProfileAverage_translated_fiber_eq_shifted K π hκ hκ1 h x A hA
  have hstruct : ∀ (L R : ProfileKernel κ ℝ ℝ), L.kernel = R.kernel → L = R := by
    intro L R hLR
    cases L with
    | mk lk lm lp =>
      cases R with
      | mk rk rm rp =>
        cases hLR
        rfl
  exact hstruct _ _ hk

private theorem scalarProfileAverage_kernel_eq_bind
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ) :
    (scalarProfileAverage K π hκ hκ1).kernel x =
      (π.prod (Measure.dirac x)).bind (scalarProfileAverageFamily K) := by
  ext A hA
  rw [Measure.bind_apply hA (scalarProfileAverageFamily K).aemeasurable]
  change commonMixtureKernel π (scalarProfileAverageFamily K) x A = _
  rw [commonMixtureKernel_apply π (scalarProfileAverageFamily K) x hA]
  rw [MeasureTheory.lintegral_prod _
    (((scalarProfileAverageFamily K).measurable_coe hA).aemeasurable)]
  rw [MeasureTheory.lintegral_congr]
  intro a
  have hf : Measurable (fun y : ℝ => scalarProfileAverageFamily K (a, y) A) :=
    (scalarProfileAverageFamily K).measurable_coe hA |>.comp (by fun_prop)
  rw [MeasureTheory.lintegral_dirac' x hf]

theorem scalarProfileAverage_probabilityTV_le
    (K : ProfileKernel κ ℝ ℝ) (π ρ : Measure ℝ) [IsProbabilityMeasure π]
    [IsProbabilityMeasure ρ] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : ℝ) :
    probabilityTV ((scalarProfileAverage K π hκ hκ1).kernel x)
      ((scalarProfileAverage K ρ hκ hκ1).kernel x) ≤ probabilityTV π ρ := by
  have hπ :
      (scalarProfileAverage K π hκ hκ1).kernel x =
        (π.prod (Measure.dirac x)).bind (scalarProfileAverageFamily K) :=
    scalarProfileAverage_kernel_eq_bind K π hκ hκ1 x
  have hρ :
      (scalarProfileAverage K ρ hκ hκ1).kernel x =
        (ρ.prod (Measure.dirac x)).bind (scalarProfileAverageFamily K) :=
    scalarProfileAverage_kernel_eq_bind K ρ hκ hκ1 x
  calc
    probabilityTV ((scalarProfileAverage K π hκ hκ1).kernel x)
        ((scalarProfileAverage K ρ hκ hκ1).kernel x) =
        probabilityTV ((π.prod (Measure.dirac x)).bind (scalarProfileAverageFamily K))
          ((ρ.prod (Measure.dirac x)).bind (scalarProfileAverageFamily K)) := by
            simp only [hπ, hρ]
    _ ≤ probabilityTV (π.prod (Measure.dirac x)) (ρ.prod (Measure.dirac x)) :=
      probabilityTV_bind_le _ _ (scalarProfileAverageFamily K)
    _ ≤ probabilityTV π ρ := by
      exact probabilityTV_prod_left_le π ρ (Measure.dirac x)

theorem scalarProfileAverage_probabilityTV_le_shift
    (K : ProfileKernel κ ℝ ℝ) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (h : ℝ) (x : ℝ)
    [IsProbabilityMeasure (π.map (fun a : ℝ => a + h))] :
    probabilityTV ((scalarProfileAverage K π hκ hκ1).kernel x)
      ((scalarProfileAverage K (π.map (fun a : ℝ => a + h)) hκ hκ1).kernel x) ≤
    probabilityTV π (π.map (fun a : ℝ => a + h)) := by
  exact scalarProfileAverage_probabilityTV_le K π (π.map (fun a : ℝ => a + h))
    hκ hκ1 x

end ProfileKernel

end FormalDP
