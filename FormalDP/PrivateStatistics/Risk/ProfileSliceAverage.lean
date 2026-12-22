import FormalDP.PrivateStatistics.Risk.ScalarProfileFiniteAverage
import FormalDP.Probability.IntervalTranslation
import FormalDP.Probability.WeakConvergence
import FormalDP.Probability.AdditiveWeakConvergence

/-!
# Translation averaging along a scalar model slice

A scalar parameter can act along a proper line of a larger private input
space. Averaging translates that full input by B a and translates the scalar
output back by a. The full input-space profile is retained throughout.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace FormalDP
namespace ProfileKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Simultaneous model-input translation and scalar-output translation. -/
def sliceTranslated (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (a : ℝ) :
    ProfileKernel κ E ℝ where
  kernel := (K.kernel.comap (fun x : E => x+B a) (by fun_prop)).map (fun z : ℝ => z-a)
  markov := Kernel.IsMarkovKernel.map _ (by fun_prop)
  profile := by
    intro x y A hA
    rw [Kernel.map_apply' _ (by fun_prop) x hA,
      Kernel.map_apply' _ (by fun_prop) y hA, Kernel.comap_apply, Kernel.comap_apply]
    simpa only [dist_add_right] using K.profile (x+B a) (y+B a)
      ((fun z : ℝ => z-a) ⁻¹' A) (hA.preimage (by fun_prop))

omit [SecondCountableTopology E] in
@[simp] theorem sliceTranslated_kernel_apply
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (a : ℝ) (x : E) :
    (sliceTranslated K B a).kernel x = (K.kernel (x+B a)).map (fun z : ℝ => z-a) := by
  rw [sliceTranslated, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]

/-- All slice translations form one jointly measurable Markov kernel. -/
def sliceAverageFamily (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) : Kernel (ℝ × E) ℝ :=
  ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
    K.kernel.comap (fun p : ℝ × E => p.2+B p.1) (by fun_prop)).map
      (fun p : ℝ × ℝ => p.2-p.1)

instance sliceAverageFamily_markov (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) :
    IsMarkovKernel (sliceAverageFamily K B) := by
  unfold sliceAverageFamily
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] theorem sliceAverageFamily_apply
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (a : ℝ) (x : E) :
    sliceAverageFamily K B (a,x) = (sliceTranslated K B a).kernel x := by
  rw [sliceAverageFamily, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply measurable_fst, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop), sliceTranslated_kernel_apply]
  rfl

/-- Actual averaging under a probability law on scalar shifts. -/
def sliceAverage (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E)
    (π : Measure ℝ) [IsProbabilityMeasure π] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel κ E ℝ :=
  ProfileKernel.commonMixture (sliceAverageFamily K B) π hκ hκ1 (by
    intro a x y A hA
    simpa using (sliceTranslated K B a).profile x y A hA)

theorem sliceAverage_kernel_apply
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E) (A : Set ℝ) (hA : MeasurableSet A) :
    (sliceAverage K B π hκ hκ1).kernel x A =
      ∫⁻ a : ℝ, (sliceTranslated K B a).kernel x A ∂π := by
  rw [sliceAverage, commonMixture_apply _ _ _ _ _ _ hA]
  simp only [sliceAverageFamily_apply]

theorem sliceAverage_lintegral
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(sliceAverage K B π hκ hκ1).kernel x =
      ∫⁻ a : ℝ, ∫⁻ z, g z ∂(sliceTranslated K B a).kernel x ∂π := by
  change (∫⁻ z, g z ∂commonMixtureKernel π (sliceAverageFamily K B) x) = _
  rw [commonMixture_lintegral_apply π (sliceAverageFamily K B) x g hg]
  simp only [sliceAverageFamily_apply]

/-- Location risk on the model slice, with the entire noise vector observed. -/
def sliceLocationRisk (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E)
    (P : Measure E) (t : ℝ) (loss : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, loss (z-t) ∂K.kernel (B t+x) ∂P

omit [SecondCountableTopology E] in
theorem sliceLocationRisk_translated
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (P : Measure E) (a t : ℝ)
    (loss : ℝ → ℝ≥0∞) (hloss : Measurable loss) :
    sliceLocationRisk (sliceTranslated K B a) B P t loss =
      sliceLocationRisk K B P (t+a) loss := by
  unfold sliceLocationRisk
  apply lintegral_congr
  intro x
  have hl : Measurable (fun z : ℝ => loss (z-t)) := hloss.comp (by fun_prop)
  rw [sliceTranslated_kernel_apply, lintegral_map hl (by fun_prop)]
  have hb : B t+x+B a = B (t+a)+x := by rw [map_add]; abel
  rw [hb]
  apply lintegral_congr
  intro z
  congr 1
  ring

/-- The risk of the average is exactly the average of the shifted risks. -/
theorem sliceLocationRisk_average
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (π : Measure ℝ) (P : Measure E)
    [IsProbabilityMeasure π] [IsProbabilityMeasure P]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (t : ℝ)
    (loss : ℝ → ℝ≥0∞) (hloss : Measurable loss) :
    sliceLocationRisk (sliceAverage K B π hκ hκ1) B P t loss =
      ∫⁻ a : ℝ, sliceLocationRisk K B P (t+a) loss ∂π := by
  have hl : Measurable (fun z : ℝ => loss (z-t)) := hloss.comp (by fun_prop)
  have hg : Measurable (fun q : ℝ × E =>
      ∫⁻ z, loss (z-t) ∂sliceAverageFamily K B q) :=
    Measurable.lintegral_kernel hl
  have hf : Measurable (fun q : E × ℝ =>
      ∫⁻ z, loss (z-t) ∂sliceAverageFamily K B (q.2,B t+q.1)) :=
    hg.comp (by fun_prop)
  change (∫⁻ x, ∫⁻ z, loss (z-t)
    ∂(sliceAverage K B π hκ hκ1).kernel (B t+x) ∂P) = _
  simp_rw [sliceAverage_lintegral K B π hκ hκ1 _ _ hl,
    ← sliceAverageFamily_apply]
  rw [lintegral_lintegral_swap hf.aemeasurable]
  apply lintegral_congr
  intro a
  simp only [sliceAverageFamily_apply]
  exact sliceLocationRisk_translated K B P a t loss hloss

/-- The full worst-case risk cannot increase under slice averaging. -/
theorem sliceLocationRisk_average_iSup_le
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (π : Measure ℝ) (P : Measure E)
    [IsProbabilityMeasure π] [IsProbabilityMeasure P]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (loss : ℝ → ℝ≥0∞) (hloss : Measurable loss) :
    (⨆ t : ℝ, sliceLocationRisk (sliceAverage K B π hκ hκ1) B P t loss) ≤
      ⨆ t : ℝ, sliceLocationRisk K B P t loss := by
  apply iSup_le
  intro t
  rw [sliceLocationRisk_average K B π P hκ hκ1 t loss hloss]
  calc
    _ ≤ ∫⁻ _ : ℝ, (⨆ t : ℝ, sliceLocationRisk K B P t loss) ∂π :=
      lintegral_mono (fun a => le_iSup (fun t => sliceLocationRisk K B P t loss) (t+a))
    _ = _ := by simp

/-- Translating an average is equivalent to translating its averaging law. -/
theorem sliceAverage_translated_kernel
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (a : ℝ)
    [IsProbabilityMeasure (π.map (fun s : ℝ => s+a))] (x : E) :
    (sliceTranslated (sliceAverage K B π hκ hκ1) B a).kernel x =
      (sliceAverage K B (π.map (fun s : ℝ => s+a)) hκ hκ1).kernel x := by
  ext A hA
  have hAa := hA.preimage (show Measurable (fun z : ℝ => z-a) by fun_prop)
  rw [sliceTranslated_kernel_apply, Measure.map_apply (by fun_prop) hA,
    sliceAverage_kernel_apply _ _ _ _ _ _ _ hAa, sliceAverage_kernel_apply _ _ _ _ _ _ _ hA]
  have hm : Measurable (fun s : ℝ => (sliceTranslated K B s).kernel x A) := by
    simpa only [Function.comp_def, sliceAverageFamily_apply] using
      ((sliceAverageFamily K B).measurable_coe hA).comp
        (show Measurable (fun s : ℝ => (s,x)) by fun_prop)
  rw [lintegral_map hm (by fun_prop)]
  apply lintegral_congr
  intro s
  rw [sliceTranslated_kernel_apply, sliceTranslated_kernel_apply,
    Measure.map_apply (by fun_prop) hAa, Measure.map_apply (by fun_prop) hA]
  have hb : x+B a+B s = x+B (s+a) := by rw [map_add]; abel
  have hs : (fun z : ℝ => z-s) ⁻¹' ((fun z : ℝ => z-a) ⁻¹' A) =
      (fun z : ℝ => z-(s+a)) ⁻¹' A := by
    ext z
    change (z-s-a ∈ A) ↔ z-(s+a) ∈ A
    rw [show z-s-a = z-(s+a) by ring]
  rw [hb, hs]

private theorem sliceAverage_kernel_bind
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (π : Measure ℝ) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E) :
    (sliceAverage K B π hκ hκ1).kernel x =
      π.bind ((sliceAverageFamily K B).comap (fun a : ℝ => (a,x)) (by fun_prop)) := by
  ext A hA
  rw [Measure.bind_apply hA (by fun_prop), sliceAverage_kernel_apply _ _ _ _ _ _ _ hA]
  simp only [Kernel.comap_apply, sliceAverageFamily_apply]

/-- TV changes by at most the change in the shift law, uniformly in the full input. -/
theorem sliceAverage_probabilityTV_le
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (π ρ : Measure ℝ)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E) :
    probabilityTV ((sliceAverage K B π hκ hκ1).kernel x)
      ((sliceAverage K B ρ hκ hκ1).kernel x) ≤ probabilityTV π ρ := by
  simpa only [sliceAverage_kernel_bind] using
    probabilityTV_bind_le π ρ
      ((sliceAverageFamily K B).comap (fun a : ℝ => (a,x)) (by fun_prop))

/-- Actual interval average over [-T,T], including the library's degenerate
interval convention at nonpositive T. Asymptotic use takes T to infinity. -/
def sliceFolnerAverage (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (T : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : ProfileKernel κ E ℝ :=
  sliceAverage K B (uniformLocationLaw 0 (2*T)) hκ hκ1

/-- Every translated interval-average fibre is close to the corresponding
translated output fibre, at any point of the full input space. -/
theorem sliceFolnerAverage_probabilityTV_le
    (K : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E) (T a : ℝ) (x : E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    probabilityTV
      (translatedProbabilityMeasure a
        (⟨(sliceFolnerAverage K B T hκ hκ1).kernel x, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((sliceFolnerAverage K B T hκ hκ1).kernel (x+B a)) ≤
        probabilityTV (uniformLocationLaw 0 (2*T)) (uniformLocationLaw a (2*T)) := by
  let π := uniformLocationLaw 0 (2*T)
  letI : IsProbabilityMeasure (π.map (fun s : ℝ => s+a)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have ht := sliceAverage_probabilityTV_le K B π (π.map (fun s : ℝ => s+a)) hκ hκ1 x
  simp only [← sliceAverage_translated_kernel K B π hκ hκ1 a x,
    sliceTranslated_kernel_apply] at ht
  letI : IsProbabilityMeasure
      (((sliceAverage K B π hκ hκ1).kernel (x+B a)).map (fun z : ℝ => z-a)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hh := probabilityTV_map_le
    ((sliceAverage K B π hκ hκ1).kernel x)
    (((sliceAverage K B π hκ hκ1).kernel (x+B a)).map (fun z : ℝ => z-a))
    (fun z : ℝ => a+z) (by fun_prop)
  simp only [Measure.map_map (show Measurable (fun z : ℝ => a+z) by fun_prop)
    (show Measurable (fun z : ℝ => z-a) by fun_prop),
    show (fun z : ℝ => a+z) ∘ (fun z : ℝ => z-a) = id by funext z; simp,
    Measure.map_id] at hh
  have he : π.map (fun s : ℝ => s+a) = uniformLocationLaw a (2*T) :=
    uniformLocationLaw_shift_map_add T a
  simpa only [π, sliceFolnerAverage, translatedProbabilityMeasure_coe,
    ProbabilityMeasure.coe_mk, he] using hh.trans ht

private def sliceFiberLaw (K : ProfileKernel κ E ℝ) (x : E) : ProbabilityMeasure ℝ :=
  ⟨K.kernel x, inferInstance⟩

set_option maxHeartbeats 800000 in
/-- Any common pointwise weak limit of expanding slice averages is exactly
equivariant along the model direction. Compactness must supply that limit. -/
theorem sliceFolnerAverage_limit_equivariant
    (K A : ProfileKernel κ E ℝ) (B : ℝ →L[ℝ] E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hweak : ∀ x : E, Tendsto (β := ProbabilityMeasure ℝ)
      (fun n => (⟨(sliceFolnerAverage K B (T n) hκ hκ1).kernel x, inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 (⟨A.kernel x, inferInstance⟩ : ProbabilityMeasure ℝ))) :
    ∀ (x : E) (a : ℝ), A.kernel (x+B a) = (A.kernel x).map (fun z : ℝ => a+z) := by
  intro x a
  let μ : ProbabilityMeasure ℝ := ⟨A.kernel x, inferInstance⟩
  let laws : ℕ → ProbabilityMeasure ℝ := fun n =>
    sliceFiberLaw (sliceFolnerAverage K B (T n) hκ hκ1) x
  let shifted : ℕ → ProbabilityMeasure ℝ := fun n =>
    sliceFiberLaw (sliceFolnerAverage K B (T n) hκ hκ1) (x+B a)
  have hm : Tendsto (fun n => translatedProbabilityMeasure a (laws n)) atTop
      (𝓝 (translatedProbabilityMeasure a μ)) :=
    translatedProbabilityMeasure_tendsto a laws μ (hweak x)
  have hclose : Tendsto (fun n => probabilityTV
      (translatedProbabilityMeasure a
        (⟨(sliceFolnerAverage K B (T n) hκ hκ1).kernel x, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ)
      ((sliceFolnerAverage K B (T n) hκ hκ1).kernel (x+B a))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((uniformLocationLaw_probabilityTV_shift_tendsto_zero a).comp hT) (fun _ => bot_le)
    intro n
    exact sliceFolnerAverage_probabilityTV_le K B (T n) a x hκ hκ1
  have hlim : Tendsto shifted atTop (𝓝 (translatedProbabilityMeasure a μ)) :=
    probabilityMeasure_tendsto_of_varying_probabilityTV
      (fun n => translatedProbabilityMeasure a (laws n)) shifted
      (translatedProbabilityMeasure a μ) hm hclose
  have he := tendsto_nhds_unique (hweak (x+B a)) hlim
  exact congrArg (fun P : ProbabilityMeasure ℝ => (P : Measure ℝ)) he

end ProfileKernel
end FormalDP
