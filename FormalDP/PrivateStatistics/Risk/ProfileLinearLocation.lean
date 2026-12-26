import FormalDP.PrivateStatistics.Risk.ScalarProfileFiniteAverage
import FormalDP.PrivateStatistics.ScalarProfileTightness
import FormalDP.Probability.CubeTranslation
import FormalDP.Probability.HilbertAdditiveMoments
import FormalDP.Probability.GaussianSmallBall
import FormalDP.LinearAlgebra.Factorization
import FormalDP.Probability.LinearImageMoments
import FormalDP.Privacy.ProfileWeakClosure

/-! Translation averaging for a linear target in a finite-dimensional location experiment. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP
namespace ProfileKernel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {κ : ℝ}

/-- Risk for target `D t` when the profile kernel observes `t + G`. -/
def linearLocationRisk (K : ProfileKernel κ E H) (D : E →L[ℝ] H)
    (P : Measure E) (t : E) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, ENNReal.ofReal (‖z - D t‖ ^ 2) ∂K.kernel (t + x) ∂P

private def linearTranslated (K : ProfileKernel κ E H) (D : E →L[ℝ] H)
    (a : E) : ProfileKernel κ E H where
  kernel := (K.kernel.comap (fun x : E => x + a) (by fun_prop)).map (fun z : H => z - D a)
  markov := Kernel.IsMarkovKernel.map _ (by fun_prop)
  profile := by
    intro x y A hA
    rw [Kernel.map_apply' _ (by fun_prop) x hA, Kernel.map_apply' _ (by fun_prop) y hA,
      Kernel.comap_apply, Kernel.comap_apply]
    simpa only [dist_add_right] using K.profile (x + a) (y + a)
      ((fun z : H => z - D a) ⁻¹' A) (hA.preimage (by fun_prop))

omit [SecondCountableTopology E] [SecondCountableTopology H] in
private theorem linearTranslated_apply (K : ProfileKernel κ E H) (D : E →L[ℝ] H)
    (a x : E) : (linearTranslated K D a).kernel x =
    (K.kernel (x + a)).map (fun z : H => z - D a) := by
  rw [linearTranslated, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]

private def linearTranslationFamily (K : ProfileKernel κ E H) (D : E →L[ℝ] H) :
    Kernel (E × E) H :=
  ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ
    K.kernel.comap (fun p : E × E => p.2 + p.1) (by fun_prop)).map
      (fun p : E × H => p.2 - D p.1)

private instance (K : ProfileKernel κ E H) (D : E →L[ℝ] H) :
    IsMarkovKernel (linearTranslationFamily K D) := by
  unfold linearTranslationFamily
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private theorem linearTranslationFamily_apply
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (a x : E) :
    linearTranslationFamily K D (a, x) = (linearTranslated K D a).kernel x := by
  rw [linearTranslationFamily, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply measurable_fst, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop), linearTranslated_apply]
  rfl

private def linearTranslationAverage (K : ProfileKernel κ E H) (D : E →L[ℝ] H)
    (π : Measure E) [IsProbabilityMeasure π] (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel κ E H :=
  ProfileKernel.commonMixture (linearTranslationFamily K D) π hκ hκ1 (by
    intro a x y A hA
    simpa only [linearTranslationFamily_apply] using (linearTranslated K D a).profile x y A hA)

private theorem linearTranslationAverage_apply
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E) (A : Set H) (hA : MeasurableSet A) :
    (linearTranslationAverage K D π hκ hκ1).kernel x A =
      ∫⁻ a : E, (linearTranslated K D a).kernel x A ∂π := by
  rw [linearTranslationAverage, commonMixture_apply _ _ _ _ _ _ hA]
  simp only [linearTranslationFamily_apply]

omit [SecondCountableTopology E] [SecondCountableTopology H] in
private theorem linearLocationRisk_translated
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (P : Measure E) (a t : E) :
    linearLocationRisk (linearTranslated K D a) D P t =
      linearLocationRisk K D P (t + a) := by
  unfold linearLocationRisk
  apply lintegral_congr
  intro x
  have hl : Measurable (fun z : H => ENNReal.ofReal (‖z - D t‖ ^ 2)) := by fun_prop
  rw [linearTranslated_apply, lintegral_map hl (by fun_prop),
    show t + x + a = t + a + x by abel]
  apply lintegral_congr
  intro z
  rw [map_add, show z - D a - D t = z - (D t + D a) by abel]

private theorem linearLocationRisk_average
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (π P : Measure E)
    [IsProbabilityMeasure π] [IsProbabilityMeasure P]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (t : E) :
    linearLocationRisk (linearTranslationAverage K D π hκ hκ1) D P t =
      ∫⁻ a : E, linearLocationRisk K D P (t + a) ∂π := by
  let loss : H → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z - D t‖ ^ 2)
  have hl : Measurable loss := by dsimp [loss]; fun_prop
  have hg : Measurable (fun q : E × E => ∫⁻ z, loss z ∂linearTranslationFamily K D q) :=
    Measurable.lintegral_kernel hl
  have hf : Measurable (fun q : E × E =>
      ∫⁻ z, loss z ∂linearTranslationFamily K D (q.2, t + q.1)) :=
    hg.comp (by fun_prop)
  change (∫⁻ x, ∫⁻ z, loss z ∂commonMixtureKernel π (linearTranslationFamily K D) (t + x)
    ∂P) = _
  simp_rw [commonMixture_lintegral_apply π (linearTranslationFamily K D) _ loss hl]
  rw [lintegral_lintegral_swap hf.aemeasurable]
  apply lintegral_congr
  intro a
  simp only [linearTranslationFamily_apply]
  exact linearLocationRisk_translated K D P a t

private theorem linearTranslationAverage_translated
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (a x : E)
    [IsProbabilityMeasure (π.map (fun s : E => s + a))] :
    (linearTranslated (linearTranslationAverage K D π hκ hκ1) D a).kernel x =
      (linearTranslationAverage K D (π.map (fun s : E => s + a)) hκ hκ1).kernel x := by
  ext A hA
  have hAa := hA.preimage (show Measurable (fun z : H => z - D a) by fun_prop)
  rw [linearTranslated_apply, Measure.map_apply (by fun_prop) hA,
    linearTranslationAverage_apply _ _ _ _ _ _ _ hAa,
    linearTranslationAverage_apply _ _ _ _ _ _ _ hA]
  have hm : Measurable (fun s : E => (linearTranslated K D s).kernel x A) := by
    simpa only [Function.comp_def, linearTranslationFamily_apply] using
      ((linearTranslationFamily K D).measurable_coe hA).comp
        (show Measurable (fun s : E => (s, x)) by fun_prop)
  rw [lintegral_map hm (by fun_prop)]
  apply lintegral_congr
  intro s
  rw [linearTranslated_apply, linearTranslated_apply, Measure.map_apply (by fun_prop) hAa,
    Measure.map_apply (by fun_prop) hA, show x + a + s = x + (s + a) by abel]
  congr 1
  ext z
  change (z - D s - D a ∈ A) ↔ z - D (s + a) ∈ A
  rw [map_add, show z - D s - D a = z - (D s + D a) by abel]

private theorem linearTranslationAverage_bind
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E) :
    (linearTranslationAverage K D π hκ hκ1).kernel x =
      π.bind ((linearTranslationFamily K D).comap (fun a : E => (a, x)) (by fun_prop)) := by
  ext A hA
  rw [Measure.bind_apply hA (by fun_prop), linearTranslationAverage_apply _ _ _ _ _ _ _ hA]
  simp only [Kernel.comap_apply, linearTranslationFamily_apply]

private theorem linearTranslationAverage_tv
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (π : Measure E) [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : E)
    [IsProbabilityMeasure (π.map (fun s : E => s + x))] :
    probabilityTV
      (translatedProbabilityMeasure (D x)
        (⟨(linearTranslationAverage K D π hκ hκ1).kernel 0, inferInstance⟩ :
          ProbabilityMeasure H) : Measure H)
      ((linearTranslationAverage K D π hκ hκ1).kernel x) ≤
      probabilityTV π (π.map (fun s : E => s + x)) := by
  let L := linearTranslationAverage K D π hκ hκ1
  let ρ := π.map (fun s : E => s + x)
  have hv : probabilityTV (L.kernel 0)
      ((linearTranslationAverage K D ρ hκ hκ1).kernel 0) ≤ probabilityTV π ρ := by
    simpa only [L, linearTranslationAverage_bind] using probabilityTV_bind_le π ρ
      ((linearTranslationFamily K D).comap (fun a : E => (a, (0 : E))) (by fun_prop))
  have he := linearTranslationAverage_translated K D π hκ hκ1 x 0
  simp only [linearTranslated_apply, zero_add] at he
  letI : IsProbabilityMeasure ((L.kernel x).map (fun z : H => z - D x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hv' : probabilityTV (L.kernel 0) ((L.kernel x).map (fun z : H => z - D x)) ≤
      probabilityTV π ρ := by simpa only [L, ρ, he] using hv
  have hm := probabilityTV_map_le (L.kernel 0) ((L.kernel x).map (fun z : H => z - D x))
    (fun z : H => D x + z) (by fun_prop)
  simp only [Measure.map_map (show Measurable (fun z : H => D x + z) by fun_prop)
    (show Measurable (fun z : H => z - D x) by fun_prop),
    show (fun z : H => D x + z) ∘ (fun z : H => z - D x) = id by
      funext z; simp, Measure.map_id] at hm
  exact hm.trans hv'

private def linearAdditiveKernel (D : E →L[ℝ] H) (Q : ProbabilityMeasure H) : Kernel E H :=
  (additiveNoiseKernel Q).comap D D.continuous.measurable

private instance (D : E →L[ℝ] H) (Q : ProbabilityMeasure H) :
    IsMarkovKernel (linearAdditiveKernel D Q) := by
  unfold linearAdditiveKernel
  infer_instance

omit [SecondCountableTopology E] in
private theorem linearAdditiveKernel_apply (D : E →L[ℝ] H) (Q : ProbabilityMeasure H)
    (x : E) : linearAdditiveKernel D Q x = (Q : Measure H).map (fun z : H => D x + z) := by
  simp only [linearAdditiveKernel, Kernel.comap_apply, additiveNoiseKernel_apply]

private theorem linearLocationRisk_additive
    (D : E →L[ℝ] H) (P : ProbabilityMeasure E) (Q : ProbabilityMeasure H)
    (A : ProfileKernel κ E H)
    (hA : ∀ x, A.kernel x = (Q : Measure H).map (fun z : H => D x + z))
    (t : E) :
    linearLocationRisk A D (P : Measure E) t =
      probabilityMeasureNormSecondMoment (additiveOutputProbabilityMeasure
        (linearImageProbabilityMeasure D P) Q) := by
  rw [linearLocationRisk, probabilityMeasureNormSecondMoment,
    ← additiveNoiseBindProbabilityMeasure_eq_output_measure, additiveNoiseBindProbabilityMeasure_coe,
    Measure.lintegral_bind (additiveNoiseKernel Q).aemeasurable (by fun_prop),
    linearImageProbabilityMeasure_coe]
  rw [lintegral_map
    (Measurable.lintegral_kernel (κ := additiveNoiseKernel Q)
      (show Measurable (fun z : H => ENNReal.ofReal (‖z‖ ^ 2)) by fun_prop))
    D.continuous.measurable]
  apply lintegral_congr
  intro x
  rw [hA, additiveNoiseKernel_apply, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro z
  rw [map_add, show D t + D x + z - D t = D x + z by abel]

/-- A kernel with finite worst-case risk has an additive profile competitor for the
same linear target, with no larger quadratic risk. The linear target may have a kernel
and may map into a larger space. -/
theorem exists_linearAdditive_of_finite_locationRisk
    [ProperSpace H] {d : ℕ} (e : (Fin d → ℝ) ≃L[ℝ] E)
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (P : ProbabilityMeasure E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r → 0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hRisk : (⨆ t : E, linearLocationRisk K D (P : Measure E) t) ≤ C) :
    ∃ (Q : ProbabilityMeasure H) (A : ProfileKernel κ E H),
      (∀ x, A.kernel x = (Q : Measure H).map (fun z : H => D x + z)) ∧
      probabilityMeasureNormSecondMoment
        (additiveOutputProbabilityMeasure (linearImageProbabilityMeasure D P) Q) ≤ C := by
  let π : ℕ → ProbabilityMeasure E := fun n => cubeLocationLawMap ((n + 1 : ℕ) : ℝ) e
  let L : ℕ → ProfileKernel κ E H := fun n =>
    linearTranslationAverage K D (π n : Measure E) hκ hκ1
  have hrisk (n : ℕ) : linearLocationRisk (L n) D (P : Measure E) 0 ≤ C := by
    dsimp only [L]
    rw [linearLocationRisk_average K D _ _ hκ hκ1]
    calc
      _ ≤ ∫⁻ _ : E, C ∂(π n : Measure E) := lintegral_mono fun a =>
        (le_iSup (fun t => linearLocationRisk K D (P : Measure E) t) (0 + a)).trans hRisk
      _ = C := by simp
  have hmix (n : ℕ) : probabilityMeasureNormSecondMoment
      (profileKernelBindProbabilityMeasure (L n) P) ≤ ENNReal.ofReal C.toReal := by
    rw [ENNReal.ofReal_toReal hC, probabilityMeasureNormSecondMoment,
      profileKernelBindProbabilityMeasure_coe,
      Measure.lintegral_bind (L n).kernel.aemeasurable (by fun_prop)]
    simpa only [linearLocationRisk, map_zero, sub_zero, zero_add] using hrisk n
  have hout : IsTightMeasureSet {R : Measure H | ∃ n, (P : Measure E).bind (L n).kernel = R} := by
    simpa only [profileKernelBindProbabilityMeasure_coe] using
      norm_secondMoment_tight (fun n => profileKernelBindProbabilityMeasure (L n) P) C.toReal hmix
  have hzero : IsTightMeasureSet {R : Measure H | ∃ n, (L n).kernel 0 = R} := by
    apply profileKernel_fiber_isTight_of_bind_isTight L P 0 hκ hκ1 _ hout
    intro r hr
    simpa only [dist_zero_left] using hP r hr
  let zeros : ℕ → ProbabilityMeasure H := fun n => ⟨(L n).kernel 0, inferInstance⟩
  have hc : IsCompact (closure (Set.range zeros)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hzero using 1
    ext m
    constructor
    · rintro ⟨q, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨zeros n, ⟨n, rfl⟩, rfl⟩
  obtain ⟨Q, _, u, hu, hQ⟩ := hc.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  have hfiber (x : E) : Tendsto (β := ProbabilityMeasure H)
      (fun n => (⟨(L (u n)).kernel x, inferInstance⟩ : ProbabilityMeasure H))
      atTop (𝓝 (translatedProbabilityMeasure (D x) Q)) := by
    apply probabilityMeasure_tendsto_of_varying_probabilityTV _ _ _
      (translatedProbabilityMeasure_tendsto (D x) (zeros ∘ u) Q hQ)
    have hT : Tendsto (fun n => ((u n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hu.tendsto_atTop)
    have hshift (n : ℕ) : ((π (u n) : Measure E).map (fun a : E => a + x)) =
      (cubeLocationLawMapShift ((u n + 1 : ℕ) : ℝ) e x : Measure E) :=
      cubeLocationLawMap_map_add _ e x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((cubeLocationLawMap_probabilityTV_shift_tendsto_zero e x).comp hT) (fun _ => bot_le)
    intro n
    letI : IsProbabilityMeasure ((π (u n) : Measure E).map (fun a : E => a + x)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    change probabilityTV (translatedProbabilityMeasure (D x) (zeros (u n)) : Measure H)
      ((L (u n)).kernel x) ≤
      probabilityTV (π (u n) : Measure E)
        (cubeLocationLawMapShift ((u n + 1 : ℕ) : ℝ) e x : Measure E)
    simpa only [hshift, zeros, L] using linearTranslationAverage_tv K D (π (u n) : Measure E) hκ hκ1 x
  have hweak (x : E) : Tendsto (β := ProbabilityMeasure H)
      (fun n => (⟨(L (u n)).kernel x, inferInstance⟩ : ProbabilityMeasure H))
      atTop (𝓝 (⟨linearAdditiveKernel D Q x, inferInstance⟩ : ProbabilityMeasure H)) := by
    have he : (⟨linearAdditiveKernel D Q x, inferInstance⟩ : ProbabilityMeasure H) =
        translatedProbabilityMeasure (D x) Q := by
      apply Subtype.ext
      exact linearAdditiveKernel_apply D Q x
    simpa only [he] using hfiber x
  let A := ProfileKernel.ofPointwiseWeakLimit (fun n => L (u n)) (linearAdditiveKernel D Q) hweak
  have hA (x : E) : A.kernel x = (Q : Measure H).map (fun z : H => D x + z) :=
    linearAdditiveKernel_apply D Q x
  refine ⟨Q, A, hA, ?_⟩
  rw [← linearLocationRisk_additive D P Q A hA 0]
  have hpoint (x : E) : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂A.kernel x) ≤
      liminf (fun n => ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂(L (u n)).kernel x) atTop := by
    apply lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (f := fun z : H => ‖z‖ ^ 2) (by fun_prop) (fun z => sq_nonneg ‖z‖)
    intro G hG
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hweak x) hG
  simpa only [linearLocationRisk, map_zero, sub_zero, zero_add] using
    (lintegral_mono hpoint).trans ((lintegral_liminf_le (fun n =>
      Measurable.lintegral_kernel (κ := (L (u n)).kernel)
        (show Measurable (fun z : H => ENNReal.ofReal (‖z‖ ^ 2)) by fun_prop))).trans
      (liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => by
        simpa only [linearLocationRisk, map_zero, sub_zero, zero_add] using hrisk (u n))))

end ProfileKernel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {κ : ℝ}

/-- A centered additive profile competitor for a possibly noninvertible linear query. -/
structure CenteredLinearAdditiveProfile (κ : ℝ) (D : E →L[ℝ] H) where
  noise : ProbabilityMeasure H
  kernel : ProfileKernel κ E H
  additive : ∀ x, kernel.kernel x = (noise : Measure H).map (fun z : H => D x + z)
  moment : probabilityMeasureNormSecondMoment noise ≠ ∞
  centered : (∫ z : H, z ∂(noise : Measure H)) = 0

/-- Minimal quadratic noise risk among centered additive laws for the query. -/
def centeredLinearAdditiveValue (κ : ℝ) (D : E →L[ℝ] H) : ℝ≥0∞ :=
  ⨅ A : CenteredLinearAdditiveProfile κ D, probabilityMeasureNormSecondMoment A.noise

variable [FiniteDimensional ℝ E] [CompleteSpace H] [ProperSpace H]

/-- A centered additive competitor certifies the sharp sampling-plus-noise lower bound. -/
theorem exists_centeredLinearAdditive_of_finite_locationRisk
    (K : ProfileKernel κ E H) (D : E →L[ℝ] H) (P : ProbabilityMeasure E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r → 0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hPmean : (∫ x : E, x ∂(P : Measure E)) = 0)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hRisk : (⨆ t : E, K.linearLocationRisk D (P : Measure E) t) ≤ C) :
    ∃ A : CenteredLinearAdditiveProfile κ D,
      probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure D P) +
        probabilityMeasureNormSecondMoment A.noise ≤ C := by
  let e := (Module.finBasis ℝ E).equivFunL.symm
  obtain ⟨Q, L, hL, hQ⟩ :=
    ProfileKernel.exists_linearAdditive_of_finite_locationRisk e K D P hκ hκ1 hP C hC hRisk
  have hP' := linearImageProbabilityMeasure_normSecondMoment_ne_top D P hP2
  have hmean : (∫ y : H, y ∂(linearImageProbabilityMeasure D P : Measure H)) = 0 := by
    rw [linearImageProbabilityMeasure_integral_id D P hP2, hPmean, map_zero]
  obtain ⟨hQ', hadd⟩ := additiveOutputProbabilityMeasure_normSecondMoment_eq
    (linearImageProbabilityMeasure D P) Q hP' hmean (ne_top_of_le_ne_top hC hQ)
  obtain ⟨hc, hm⟩ := meanCenteredProbabilityMeasure_normSecondMoment Q hQ'
  let m : H := ∫ z : H, z ∂(Q : Measure H)
  let A : CenteredLinearAdditiveProfile κ D :=
    { noise := meanCenteredProbabilityMeasure Q
      kernel := L.postprocess (fun z : H => z - m) (by fun_prop)
      additive := fun x => by
        rw [ProfileKernel.postprocess, Kernel.map_apply _ (by fun_prop), hL,
          meanCenteredProbabilityMeasure_coe,
          Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        funext z
        change D x + z - m = D x + (z - m)
        abel
      moment := hc
      centered := meanCenteredProbabilityMeasure_integral_id Q
        ((normSecondMoment_ne_top_iff_integrable Q).mp hQ') }
  refine ⟨A, ?_⟩
  calc
    _ ≤ probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure D P) +
        probabilityMeasureNormSecondMoment Q := by
      gcongr
      exact le_self_add.trans_eq hm
    _ = _ := hadd.symm
    _ ≤ C := hQ

/-- S1.5 for squared norm and a possibly noninvertible linear target.
The infimum is over all profile kernels on the full input space. -/
theorem profileLinearLocationMinimaxRisk_eq
    (D : E →L[ℝ] H) (P : ProbabilityMeasure E)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hP : ∀ r : ℝ, 0 < r → 0 < (P : Measure E) {x : E | ‖x‖ ≤ r})
    (hP2 : probabilityMeasureNormSecondMoment P ≠ ∞)
    (hPmean : (∫ x : E, x ∂(P : Measure E)) = 0) :
    (⨅ K : ProfileKernel κ E H, ⨆ t : E, K.linearLocationRisk D (P : Measure E) t) =
      probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure D P) +
        centeredLinearAdditiveValue κ D := by
  let M := probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure D P)
  apply le_antisymm
  · unfold centeredLinearAdditiveValue
    rw [ENNReal.add_iInf]
    apply le_iInf
    intro A
    refine (iInf_le _ A.kernel).trans (iSup_le fun t => ?_)
    rw [ProfileKernel.linearLocationRisk_additive D P A.noise A.kernel A.additive t]
    have hP' := linearImageProbabilityMeasure_normSecondMoment_ne_top D P hP2
    have hmean : (∫ y : H, y ∂(linearImageProbabilityMeasure D P : Measure H)) = 0 := by
      rw [linearImageProbabilityMeasure_integral_id D P hP2, hPmean, map_zero]
    exact (additiveOutputProbabilityMeasure_normSecondMoment_eq_of_finite
      (linearImageProbabilityMeasure D P) A.noise hP' A.moment hmean).2.le
  · apply le_iInf
    intro K
    let C := ⨆ t : E, K.linearLocationRisk D (P : Measure E) t
    change M + centeredLinearAdditiveValue κ D ≤ C
    by_cases hC : C = ∞
    · rw [hC]; exact le_top
    obtain ⟨A, hA⟩ := exists_centeredLinearAdditive_of_finite_locationRisk
      K D P hκ hκ1 hP hP2 hPmean C hC le_rfl
    have hle : centeredLinearAdditiveValue κ D ≤ probabilityMeasureNormSecondMoment A.noise :=
      iInf_le _ A
    exact (add_le_add (le_refl M) hle).trans hA

private def CenteredLinearAdditiveProfile.mapOutput {d : ℕ} {D : E →L[ℝ] FormalDP.E d}
    (A : CenteredLinearAdditiveProfile κ D) (B : FormalDP.E d ≃L[ℝ] FormalDP.E d) :
    CenteredLinearAdditiveProfile κ (B.toContinuousLinearMap.comp D) where
  noise := linearImageProbabilityMeasure B.toContinuousLinearMap A.noise
  kernel := A.kernel.postprocess B B.continuous.measurable
  additive := fun x => by
    rw [ProfileKernel.postprocess, Kernel.map_apply _ B.continuous.measurable,
      A.additive, linearImageProbabilityMeasure_coe]
    simp only [ContinuousLinearEquiv.coe_coe]
    rw [Measure.map_map B.continuous.measurable (by fun_prop),
      Measure.map_map (by fun_prop) B.continuous.measurable]
    congr 1
    funext z
    exact B.map_add (D x) z
  moment := linearImageProbabilityMeasure_normSecondMoment_ne_top _ _ A.moment
  centered := by
    rw [linearImageProbabilityMeasure_integral_id _ _ A.moment, A.centered, map_zero]

omit [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E] in
private theorem weightedLinearLocationRisk_transport {d : ℕ}
    (K : ProfileKernel κ E (FormalDP.E d)) (D : E →L[ℝ] FormalDP.E d) (P : ProbabilityMeasure E)
    (B : FormalDP.E d ≃L[ℝ] FormalDP.E d) :
    (⨆ t : E, (K.postprocess B B.continuous.measurable).linearLocationRisk
        (B.toContinuousLinearMap.comp D) (P : Measure E) t) =
      ⨆ t : E, ∫⁻ x, ∫⁻ z, ENNReal.ofReal (‖B (z - D t)‖ ^ 2)
        ∂K.kernel (t + x) ∂(P : Measure E) := by
  congr 1
  funext t
  unfold ProfileKernel.linearLocationRisk
  apply lintegral_congr
  intro x
  rw [ProfileKernel.postprocess, Kernel.map_apply _ B.continuous.measurable,
    lintegral_map (by fun_prop) B.continuous.measurable]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub]

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E] in
private theorem linearPostprocess_inverse {d : ℕ}
    (K : ProfileKernel κ E (FormalDP.E d)) (B : FormalDP.E d ≃L[ℝ] FormalDP.E d) :
    (K.postprocess B.symm B.symm.continuous.measurable).postprocess B B.continuous.measurable = K := by
  have hext {L R : ProfileKernel κ E (FormalDP.E d)} (he : L.kernel = R.kernel) : L = R := by
    cases L
    cases R
    cases he
    rfl
  apply hext
  apply Kernel.ext
  intro x
  rw [ProfileKernel.postprocess, Kernel.map_apply _ B.continuous.measurable,
    ProfileKernel.postprocess, Kernel.map_apply _ B.symm.continuous.measurable,
    Measure.map_map B.continuous.measurable B.symm.continuous.measurable]
  simp [Function.comp_def, Measure.map_id']

/-- The finite-dimensional translation-averaging identity of S1.5, with
an arbitrary linear query, a positive-definite loss, and a possibly
degenerate centered Gaussian input. -/
theorem gaussianProfileLinearLocationMinimaxRisk_positiveDefinite_eq
    {d : ℕ} (D : E →L[ℝ] FormalDP.E d) (P : ProbabilityMeasure E) [IsGaussian (P : Measure E)]
    (W : FormalDP.E d →L[ℝ] FormalDP.E d) (hW : PositiveDefinite W)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hPmean : (∫ x : E, x ∂(P : Measure E)) = 0) :
    (⨅ K : ProfileKernel κ E (FormalDP.E d), ⨆ t : E,
        ∫⁻ x, ∫⁻ z, ENNReal.ofReal (⟪z - D t, W (z - D t)⟫)
          ∂K.kernel (t + x) ∂(P : Measure E)) =
      (∫⁻ x, ENNReal.ofReal (⟪D x, W (D x)⟫) ∂(P : Measure E)) +
        ⨅ A : CenteredLinearAdditiveProfile κ D,
          ∫⁻ z, ENNReal.ofReal (⟪z, W z⟫) ∂(A.noise : Measure (FormalDP.E d)) := by
  obtain ⟨B, hB⟩ := positiveDefinite_exists_linearEquiv_norm_sq hW
  let D' : E →L[ℝ] FormalDP.E d := B.toContinuousLinearMap.comp D
  have hD : B.symm.toContinuousLinearMap.comp D' = D := by
    ext x : 1
    exact B.symm_apply_apply (D x)
  have hL :
      (⨅ K : ProfileKernel κ E (FormalDP.E d), ⨆ t : E,
        ∫⁻ x, ∫⁻ z, ENNReal.ofReal (‖B (z - D t)‖ ^ 2)
          ∂K.kernel (t + x) ∂(P : Measure E)) =
      ⨅ K : ProfileKernel κ E (FormalDP.E d), ⨆ t : E, K.linearLocationRisk D' (P : Measure E) t := by
    apply le_antisymm
    · apply le_iInf
      intro K
      refine (iInf_le _ (K.postprocess B.symm B.symm.continuous.measurable)).trans ?_
      rw [← weightedLinearLocationRisk_transport _ D P B, linearPostprocess_inverse]
    · apply le_iInf
      intro K
      refine (iInf_le _ (K.postprocess B B.continuous.measurable)).trans ?_
      rw [weightedLinearLocationRisk_transport K D P B]
  have hV : centeredLinearAdditiveValue κ D' =
      ⨅ A : CenteredLinearAdditiveProfile κ D,
        ∫⁻ z, ENNReal.ofReal (‖B z‖ ^ 2) ∂(A.noise : Measure (FormalDP.E d)) := by
    unfold centeredLinearAdditiveValue
    apply le_antisymm
    · apply le_iInf
      intro A
      refine (iInf_le _ (A.mapOutput B)).trans ?_
      rw [show (A.mapOutput B).noise = linearImageProbabilityMeasure B.toContinuousLinearMap A.noise
        from rfl, linearImageProbabilityMeasure_normSecondMoment_eq_lintegral]
      exact le_rfl
    · apply le_iInf
      intro A
      let back : CenteredLinearAdditiveProfile κ D :=
        hD ▸ (A.mapOutput B.symm)
      refine (iInf_le _ back).trans ?_
      have noise_cast {D₁ D₂ : E →L[ℝ] FormalDP.E d} (he : D₁ = D₂)
          (S : CenteredLinearAdditiveProfile κ D₁) : (he ▸ S).noise = S.noise := by
        subst D₂
        rfl
      have hb : back.noise = linearImageProbabilityMeasure B.symm.toContinuousLinearMap A.noise :=
        noise_cast hD (A.mapOutput B.symm)
      rw [hb, linearImageProbabilityMeasure_coe]
      simp only [ContinuousLinearEquiv.coe_coe]
      rw [lintegral_map (show Measurable (fun z : FormalDP.E d =>
        ENNReal.ofReal (‖B z‖ ^ 2)) by fun_prop) B.symm.continuous.measurable]
      simp only [B.apply_symm_apply, probabilityMeasureNormSecondMoment, le_refl]
  have hnorm := profileLinearLocationMinimaxRisk_eq D' P hκ hκ1
    (fun r hr => centeredGaussian_closedNormBall_pos hPmean hr)
    (gaussian_normSecondMoment_ne_top (μ := (P : Measure E))) hPmean
  rw [← hL, hV, linearImageProbabilityMeasure_normSecondMoment_eq_lintegral] at hnorm
  simpa only [D', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hB] using hnorm

end FormalDP
