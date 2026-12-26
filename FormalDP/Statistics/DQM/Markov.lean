import FormalDP.Statistics.DQM.Basic
import FormalDP.Statistics.Scores.Transport.ConditionalScore
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import FormalDP.Statistics.DQM.Experiments.ProductKernel
import FormalDP.Analysis.Lp
import FormalDP.Statistics.DQM.ObservedScore
import FormalDP.Statistics.Scores.Conditional
import FormalDP.Statistics.DQM.ReferenceMeasure

/-!
# Statistics / DQM / Markov

Output scores characterize the contraction of Fisher information under a Markov channel.
-/

section

/-! Local actual probability laws determine DQM scores and Fisher information,
even when the two models use different dominating measures. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {p : ℕ}
  {U V : Set (E p)} (M : DQMDensityModel μ U) (N : DQMDensityModel ν V)
  (θ : U) (hθ : θ.val ∈ V)
  (hl : ∀ η ∈ U ∩ V, μ.withDensity (fun x => M.density η x) =
    ν.withDensity (fun x => N.density η x))

include hl

/-- Equality of actual laws near the parameter identifies every bounded score pairing. -/
theorem boundedTest_score_eq_of_law (φ : X → ℝ) (hφ : StronglyMeasurable φ)
    (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (a : E p) :
    (∫ x, φ x * ⟪(M.score θ).toFun x, a⟫ ∂μ.withDensity (fun x => M.density θ.val x)) =
      ∫ x, φ x * ⟪(N.score ⟨θ.val, hθ⟩).toFun x, a⟫
        ∂ν.withDensity (fun x => N.density θ.val x) := by
  have hm := M.boundedExpectation_hasFDerivAt φ hφ.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC) θ
  have hn := N.boundedExpectation_hasFDerivAt φ hφ.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC) ⟨θ.val, hθ⟩
  have he : (fun η => ∫ x, φ x ∂μ.withDensity (fun x => M.density η x)) =ᶠ[nhds θ.val]
      (fun η => ∫ x, φ x ∂ν.withDensity (fun x => N.density η x)) := by
    filter_upwards [(M.open_domain.inter N.open_domain).mem_nhds ⟨θ.property, hθ⟩] with η hη
    rw [hl η hη]
  have hd := (hm.congr_of_eventuallyEq he.symm).unique hn
  have ha := congrArg (fun D : E p →L[ℝ] ℝ => D a) hd
  simpa only [M.boundedTest_derivative_eq, N.boundedTest_derivative_eq] using ha

/-- The actual score is unique almost surely; positivity of the density is unnecessary. -/
theorem score_ae_eq_of_law :
    (M.score θ).toFun =ᵐ[μ.withDensity (fun x => M.density θ.val x)]
      (N.score ⟨θ.val, hθ⟩).toFun := by
  have he := hl θ.val ⟨θ.property, hθ⟩
  have hi (j : Fin p) :
      (fun x => (M.score θ).toFun x j) =ᵐ[μ.withDensity (fun x => M.density θ.val x)]
        (fun x => (N.score ⟨θ.val, hθ⟩).toFun x j) := by
    have hm := ((M.score θ).memLp.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j)).integrable (by norm_num)
    have hn := ((N.score ⟨θ.val, hθ⟩).memLp.inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ j)).integrable (by norm_num)
    simp only [EuclideanSpace.inner_basisFun_real] at hm hn
    have hn' : Integrable (fun x => (N.score ⟨θ.val, hθ⟩).toFun x j)
        (μ.withDensity (fun x => M.density θ.val x)) := he.symm ▸ hn
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => hm.integrableOn) (fun _ _ _ => hn'.integrableOn)
    intro A hA _
    have h := M.boundedTest_score_eq_of_law N θ hθ hl (A.indicator (fun _ => (1 : ℝ)))
      (stronglyMeasurable_const.indicator hA) 1
      (fun x => by by_cases hx : x ∈ A <;> simp [hx]) (EuclideanSpace.basisFun (Fin p) ℝ j)
    have hind (g : X → ℝ) : (fun x => A.indicator (fun _ => (1 : ℝ)) x * g x) =
        A.indicator g := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    simp only [EuclideanSpace.inner_basisFun_real, hind, integral_indicator hA] at h
    exact h.trans (congrArg (fun P : Measure X =>
      ∫ x in A, (N.score ⟨θ.val, hθ⟩).toFun x j ∂P) he.symm)
  filter_upwards [Filter.eventually_all.mpr hi] with x hx
  exact PiLp.ext fun j => hx j

/-- Fisher information is intrinsic to the local DQM probability family. -/
theorem fisher_eq_of_law :
    fisherInformation (M.score θ) = fisherInformation (N.score ⟨θ.val, hθ⟩) := by
  have he := hl θ.val ⟨θ.property, hθ⟩
  apply fisherInformation_eq_of_pairings _ _ he
  intro a g hg
  calc
    _ = ∫ y, ⟪(N.score ⟨θ.val, hθ⟩).toFun y, a⟫ * g y
        ∂μ.withDensity (fun x => M.density θ.val x) := by
      apply integral_congr_ae
      filter_upwards [M.score_ae_eq_of_law N θ hθ hl] with x hx
      rw [hx]
    _ = _ := congrArg (fun P : Measure X =>
      ∫ y, ⟪(N.score ⟨θ.val, hθ⟩).toFun y, a⟫ * g y ∂P) he

end FormalDP.DQMDensityModel
end

end

section

/-! Joint score versions constructed from the actual square-root DQM tangents. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [IsSeparable μ] {U : Set (E p)} (M : DQMDensityModel μ U)

/-- A finite separable dominating reference admits a jointly measurable score version.
Agreement holds under the actual probability law at every parameter, not merely for
almost every parameter under a selected prior. No density positivity assumption is used. -/
theorem exists_joint_score_representative :
    ∃ r : U → X → E p, Measurable (fun z : U × X => r z.1 z.2) ∧
      ∀ θ : U, r θ =ᵐ[μ.withDensity (fun x => (M.density θ.val x : ℝ≥0∞))]
        (M.score θ).toFun := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsqrt : StronglyMeasurable (fun θ : U => M.sqrtDensityMap θ.val) := by
    apply Continuous.stronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (M.continuousAt_sqrtDensity θ).comp continuousAt_subtype_val
  obtain ⟨q, hq, hqeq⟩ := l2Family_exists_joint_representative _ hsqrt
  have hd (i : Fin p) : StronglyMeasurable
      (fun θ : U => M.derivative θ (EuclideanSpace.basisFun (Fin p) ℝ i)) := by
    borelize ↥(Lp ℝ 2 μ)
    have h : Measurable (fun θ : U => fderiv ℝ M.sqrtDensityMap θ.val
        (EuclideanSpace.basisFun (Fin p) ℝ i)) :=
      (measurable_fderiv_apply_const ℝ M.sqrtDensityMap
      (EuclideanSpace.basisFun (Fin p) ℝ i)).comp measurable_subtypeVal
    simpa only [M.fderiv_eq] using h.stronglyMeasurable
  choose d hdmeas hdeq using fun i : Fin p => l2Family_exists_joint_representative _ (hd i)
  let r : U → X → E p := fun θ x => WithLp.toLp 2 (fun i => 2 * d i θ x / q θ x)
  refine ⟨r, ?_, ?_⟩
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).measurable.comp
    apply Measurable.of_eval
    intro i
    exact (measurable_const.mul (hdmeas i)).div hq
  · intro θ
    apply (ae_withDensity_iff' (M.measurable_density θ).coe_nnreal_ennreal).mpr
    have hq' := (hqeq θ).trans (M.sqrtDensityMap_eq θ)
    have hd' : ∀ᵐ x ∂μ, ∀ i : Fin p, d i θ x =
        (1 / 2 : ℝ) * ((M.score θ).toFun x i) * Real.sqrt (M.density θ.val x : ℝ) := by
      apply ae_all_iff.mpr
      intro i
      exact ((hdeq i θ).trans (M.derivative_eq θ
        (EuclideanSpace.basisFun (Fin p) ℝ i))).mono fun x hx => by
          simpa only [EuclideanSpace.inner_basisFun_real] using hx
    filter_upwards [hq', hd'] with x hx hdx
    intro hpos
    have hn : (M.density θ.val x : ℝ) ≠ 0 := by exact_mod_cast hpos
    have hroot : Real.sqrt (M.density θ.val x : ℝ) ≠ 0 :=
      (Real.sqrt_pos.2 (lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hn))).ne'
    ext i
    change 2 * d i θ x / q θ x = _
    rw [hx, hdx i]
    field_simp

omit [IsFiniteMeasure μ] [IsSeparable μ] in
/-- Replacing scores by probability-almost-everywhere equal representatives preserves the
actual densities, square-root map and its DQM derivatives, including density-zero sets. -/
def withScoreRepresentative (r : U → X → E p)
    (hr : ∀ θ : U, r θ =ᵐ[μ.withDensity (fun x => (M.density θ.val x : ℝ≥0∞))]
      (M.score θ).toFun) : DQMDensityModel μ U :=
  { M with
    score := fun θ => {
      toFun := r θ
      memLp := (memLp_congr_ae (hr θ)).mpr (M.score θ).memLp
      centered := (integral_congr_ae (hr θ)).trans (M.score θ).centered }
    derivative_eq := by
      intro θ h
      have he := (ae_withDensity_iff' (M.measurable_density θ).coe_nnreal_ennreal).mp (hr θ)
      filter_upwards [M.derivative_eq θ h, he] with x hx hxr
      by_cases hz : (M.density θ.val x : ℝ≥0∞) = 0
      · have hz' : (M.density θ.val x : ℝ) = 0 := by exact_mod_cast hz
        simpa [hz'] using hx
      · simpa only [hxr hz] using hx }

/-- One replacement model has jointly measurable scores and preserves the actual laws
and Fisher information at every parameter. -/
theorem exists_jointScore_model :
    ∃ N : DQMDensityModel μ U, N.density = M.density ∧
      Measurable (fun z : U × X => (N.score z.1).toFun z.2) ∧
      ∀ θ : U, fisherInformation (N.score θ) = fisherInformation (M.score θ) := by
  obtain ⟨r, hm, he⟩ := M.exists_joint_score_representative
  refine ⟨M.withScoreRepresentative r he, rfl, hm, ?_⟩
  intro θ
  rw [(M.withScoreRepresentative r he).fisherInformation_eq_derivative_gram,
    M.fisherInformation_eq_derivative_gram]
  rfl
end FormalDP.DQMDensityModel
end

end

section

/-! The complete observed DQM model under a probability dominating measure. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- A finite nonnegative density represented by the squared output root. -/
def observedDensity {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) (y : Y) : NNReal :=
  ⟨observedRoot hT f y ^ 2, sq_nonneg _⟩

omit [IsProbabilityMeasure μ] in
theorem observedDensity_measurable {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    Measurable (observedDensity hT f) :=
  measurable_coe_nnreal_real_iff.mp
    ((Lp.stronglyMeasurable (observedRoot hT f)).measurable.pow_const 2)

omit [IsProbabilityMeasure μ] in
theorem observedDensity_coe {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) (y : Y) :
    (observedDensity hT f y : ENNReal) = ENNReal.ofReal (observedRoot hT f y ^ 2) :=
  ENNReal.ofReal_coe_nnreal.symm

omit [IsProbabilityMeasure μ] in
theorem observedDensity_sqrt {T : X → Y} (hT : Measurable T) (f : Lp ℝ 2 μ) :
    observedRoot hT f =ᵐ[μ.map T] fun y => Real.sqrt (observedDensity hT f y : ℝ) := by
  filter_upwards [observedRoot_nonneg hT f] with y hy
  exact (Real.sqrt_sq hy).symm

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

theorem observedDensity_law {T : X → Y} (hT : Measurable T) (θ : U) :
    (μ.map T).withDensity (fun y => (observedDensity hT (M.sqrtDensityMap θ.val) y : ENNReal)) =
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T := by
  simp only [observedDensity_coe]
  exact M.observed_squared_density_law hT θ

/-- Parameter-independent measurable observations preserve the full dominated DQM model. -/
def observed {T : X → Y} (hT : Measurable T) : DQMDensityModel (μ.map T) U where
  open_domain := M.open_domain
  density v := observedDensity hT (M.sqrtDensityMap v)
  measurable_density θ := (observedDensity_measurable hT _).aemeasurable
  probability θ := by
    rw [M.observedDensity_law hT θ]
    exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  score θ := {
    toFun := (M.observedVectorScore hT θ).toFun
    memLp := by
      rw [M.observedDensity_law hT θ]
      exact (M.observedVectorScore hT θ).memLp
    centered := by
      rw [M.observedDensity_law hT θ]
      exact (M.observedVectorScore hT θ).centered }
  sqrtDensityMap v := observedRoot hT (M.sqrtDensityMap v)
  sqrtDensityMap_eq θ := observedDensity_sqrt hT _
  derivative θ := (observedRootTangentCLM hT (M.sqrtDensityMap θ.val)).comp (M.derivative θ)
  dqm θ := M.observed_hasFDerivAt hT θ
  derivative_eq θ h := by
    filter_upwards [M.observed_derivative_eq hT θ h,
      observedDensity_sqrt hT (M.sqrtDensityMap θ.val)] with y hd hr
    rw [hd, hr]

/-- The constructed observed model has exactly the pushed-forward original law. -/
theorem observed_law {T : X → Y} (hT : Measurable T) (θ : U) :
    (μ.map T).withDensity (fun y => ((M.observed hT).density θ.val y : ENNReal)) =
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T :=
  M.observedDensity_law hT θ

theorem observed_dqm {T : X → Y} (hT : Measurable T) (θ : U) :
    HasFDerivAt (M.observed hT).sqrtDensityMap ((M.observed hT).derivative θ) θ.val :=
  (M.observed hT).dqm θ

/-- Model assembly preserves the constructed output score pointwise. -/
theorem observed_score {T : X → Y} (hT : Measurable T) (θ : U) :
    ((M.observed hT).score θ).toFun = (M.observedVectorScore hT θ).toFun := rfl

end DQMDensityModel
end FormalDP
end

end

section

/-! Complete Markov-output DQM models under probability domination. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)
  (K : Kernel X Y) [IsMarkovKernel K]

/-- Add parameter-independent randomization, then discard the input coordinate. -/
def kernelOutput : DQMDensityModel ((μ ⊗ₘ K).map Prod.snd) U :=
  (M.joint K).observed measurable_snd

/-- The dominating output measure is the kernel applied to the dominating input measure. -/
theorem kernelOutput_base_measure : (μ ⊗ₘ K).map Prod.snd = K ∘ₘ μ :=
  Measure.snd_compProd μ K

/-- The complete model's law is exactly the original model law released through the kernel. -/
theorem kernelOutput_law (θ : U) :
    ((μ ⊗ₘ K).map Prod.snd).withDensity
      (fun y => ((M.kernelOutput K).density θ.val y : ENNReal)) =
      K ∘ₘ (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) := by
  change ((μ ⊗ₘ K).map Prod.snd).withDensity
    (fun y => (((M.joint K).observed measurable_snd).density θ.val y : ENNReal)) = _
  rw [(M.joint K).observed_law measurable_snd θ, M.joint_law K θ]
  exact Measure.snd_compProd _ K

/-- DQM is preserved by a general parameter-independent Markov kernel. -/
theorem kernelOutput_dqm (θ : U) :
    HasFDerivAt (M.kernelOutput K).sqrtDensityMap ((M.kernelOutput K).derivative θ) θ.val :=
  (M.kernelOutput K).dqm θ

/-- The output score is the observed score of the joint randomized experiment. -/
theorem kernelOutput_score (θ : U) :
    ((M.kernelOutput K).score θ).toFun =
      ((M.joint K).observedVectorScore measurable_snd θ).toFun := rfl

/-- The assembled kernel-output derivative satisfies the exact model score formula. -/
theorem kernelOutput_derivative_eq (θ : U) (h : E p) :
    (M.kernelOutput K).derivative θ h =ᵐ[(μ ⊗ₘ K).map Prod.snd]
      fun y => (1 / 2 : ℝ) * inner ℝ (((M.kernelOutput K).score θ).toFun y) h *
        Real.sqrt ((M.kernelOutput K).density θ.val y : ℝ) :=
  (M.kernelOutput K).derivative_eq θ h

end DQMDensityModel
end FormalDP
end

end

section

/-! Conditional-expectation identification of observed directional scores. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {P : Measure X} [IsProbabilityMeasure P]

/-- Output event integrals characterize the conditional expectation after pullback. -/
theorem observation_eq_condExp_of_setIntegral {T : X → Y} (hT : Measurable T)
    {f : X → ℝ} {g : Y → ℝ} (hf : Integrable f P) (hg : Measurable g)
    (hgi : Integrable g (P.map T))
    (he : ∀ s, MeasurableSet s → (∫ y in s, g y ∂P.map T) = ∫ x in T ⁻¹' s, f x ∂P) :
    (fun x => g (T x)) =ᵐ[P] P[f | mY.comap T] := by
  have hcomp : Integrable (fun x => g (T x)) P :=
    (integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).mp hgi
  apply ae_eq_condExp_of_forall_setIntegral_eq hT.comap_le hf
  · intro s hs hfin
    exact hcomp.integrableOn
  · rintro s ⟨u, hu, rfl⟩ hfin
    rw [← setIntegral_map hu hg.aestronglyMeasurable hT.aemeasurable]
    exact he u hu
  · exact (hg.stronglyMeasurable.comp_measurable (comap_measurable T)).aestronglyMeasurable

variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- Under the actual model law, the pulled-back output directional score is the conditional input score. -/
theorem DQMDensityModel.observedDirectionalScore_condExp {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) (h : E p) :
    (fun x => observedDirectionalScore hT (M.sqrtDensityMap θ.val) (M.derivative θ h) (T x))
      =ᵐ[μ.withDensity (fun x => (M.density θ.val x : ENNReal))]
      MeasureTheory.condExp (mY.comap T)
        (μ.withDensity (fun x => (M.density θ.val x : ENNReal)))
        (fun x => ⟪(M.score θ).toFun x, h⟫) := by
  letI : IsProbabilityMeasure
      ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  apply observation_eq_condExp_of_setIntegral hT
    (((M.score θ).memLp.inner_const h).integrable (by norm_num))
    (observedDirectionalScore_measurable hT _ _)
    ((M.observedDirectionalScore_memLp hT θ h).integrable (by norm_num))
  intro s hs
  exact M.observedDirectionalScore_setIntegral hT θ h hs

/-- The constructed output vector score pulls back to the conditional input vector score. -/
theorem DQMDensityModel.observedVectorScore_conditional {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) :
    (fun x => (M.observedVectorScore hT θ).toFun (T x)) =ᵐ[
      μ.withDensity (fun x => (M.density θ.val x : ENNReal))]
      (conditionalScore (M.score θ) hT.comap_le).toFun := by
  have hd := fun i : Fin p => M.observedDirectionalScore_condExp hT θ
    (EuclideanSpace.basisFun (Fin p) ℝ i)
  have hc := fun i : Fin p => conditionalScore_inner (M.score θ) hT.comap_le
    (EuclideanSpace.basisFun (Fin p) ℝ i)
  filter_upwards [ae_all_iff.mpr hd, ae_all_iff.mpr hc] with x hx hy
  apply PiLp.ext
  intro i
  rw [M.observedVectorScore_apply, hx i, ← hy i]
  simp only [EuclideanSpace.inner_basisFun_real]

/-- The complete observed model satisfies the conditional-score identity. -/
theorem DQMDensityModel.observed_score_conditional {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) {T : X → Y} (hT : Measurable T) (θ : U) :
    (fun x => ((M.observed hT).score θ).toFun (T x)) =ᵐ[
      μ.withDensity (fun x => (M.density θ.val x : ENNReal))]
      (conditionalScore (M.score θ) hT.comap_le).toFun :=
  M.observedVectorScore_conditional hT θ

/-- The Markov output score is the conditional score of the joint randomized model. -/
theorem DQMDensityModel.kernelOutput_score_conditional {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (K : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel K] (θ : U) :
    (fun z : X × Y => ((M.kernelOutput K).score θ).toFun z.2) =ᵐ[
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) ⊗ₘ K]
      (conditionalScore ((M.joint K).score θ) measurable_snd.comap_le).toFun := by
  have he := (M.joint K).observed_score_conditional measurable_snd θ
  exact he.filter_mono (by rw [M.joint_law K θ])

end FormalDP
end

end

section

/-! Sigma-finite dominated Markov-output DQM and its conditional score.
Manuscript: `lem:markov-dqm`, `eq:output-cond-score`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [mY : MeasurableSpace Y]
  {μ : Measure X} [SigmaFinite μ] {p : ℕ}
namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)
  (K : Kernel X Y) [IsMarkovKernel K]

/-- A probability-reference output model for a nonzero sigma-finite dominating measure. -/
def sigmaFiniteKernelOutput [NeZero μ] :
    DQMDensityModel ((μ.toFinite ⊗ₘ K).map Prod.snd) U :=
  M.reference.kernelOutput K

theorem sigmaFiniteKernelOutput_law [NeZero μ] (θ : U) :
    ((μ.toFinite ⊗ₘ K).map Prod.snd).withDensity
      (fun y => ((M.sigmaFiniteKernelOutput K).density θ.val y : ENNReal)) =
      K ∘ₘ (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) := by
  rw [sigmaFiniteKernelOutput, M.reference.kernelOutput_law K θ, M.reference_law θ]

theorem sigmaFiniteKernelOutput_dqm [NeZero μ] (θ : U) :
    HasFDerivAt (M.sigmaFiniteKernelOutput K).sqrtDensityMap
      ((M.sigmaFiniteKernelOutput K).derivative θ) θ.val :=
  (M.sigmaFiniteKernelOutput K).dqm θ

/-- The actual original joint law conditions the original input score. -/
theorem sigmaFiniteKernelOutput_score_condExp [NeZero μ] (θ : U) :
    (fun z : X × Y => ((M.sigmaFiniteKernelOutput K).score θ).toFun z.2) =ᵐ[
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) ⊗ₘ K]
      MeasureTheory.condExp (mY.comap Prod.snd)
        ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))) ⊗ₘ K)
        (fun z : X × Y => (M.score θ).toFun z.1) := by
  have he := M.reference.kernelOutput_score_conditional K θ
  change (fun z : X × Y => ((M.sigmaFiniteKernelOutput K).score θ).toFun z.2) =ᵐ[_]
    MeasureTheory.condExp (mY.comap Prod.snd) _
      (fun z : X × Y => (M.reference.score θ).toFun z.1) at he
  simp only [M.reference_score θ] at he
  rw [M.reference.joint_law K θ, M.reference_law θ] at he
  exact he

/-- At any model parameter the output model exists without a separate nonzero assumption. -/
theorem exists_sigmaFiniteKernelOutput (θ : U) :
    ∃ N : DQMDensityModel ((μ.toFinite ⊗ₘ K).map Prod.snd) U,
      (∀ η : U, ((μ.toFinite ⊗ₘ K).map Prod.snd).withDensity
        (fun y => (N.density η.val y : ENNReal)) =
        K ∘ₘ (μ.withDensity (fun x => (M.density η.val x : ENNReal)))) ∧
      HasFDerivAt N.sqrtDensityMap (N.derivative θ) θ.val ∧
      (fun z : X × Y => (N.score θ).toFun z.2) =ᵐ[
        (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) ⊗ₘ K]
        MeasureTheory.condExp (mY.comap Prod.snd)
          ((μ.withDensity (fun x => (M.density θ.val x : ENNReal))) ⊗ₘ K)
          (fun z : X × Y => (M.score θ).toFun z.1) := by
  letI : NeZero μ := ⟨M.dominating_ne_zero θ⟩
  exact ⟨M.sigmaFiniteKernelOutput K, M.sigmaFiniteKernelOutput_law K,
    M.sigmaFiniteKernelOutput_dqm K θ, M.sigmaFiniteKernelOutput_score_condExp K θ⟩

/-- Finite iid data released through any parameter-independent Markov kernel remain DQM,
with the conditional sum score, including the zero-sample endpoint. -/
theorem exists_iidKernelOutput (n : ℕ) (L : Kernel (Fin n → X) Y)
    [IsMarkovKernel L] (θ : U) :
    ∃ N : DQMDensityModel (((iidLaw μ n).toFinite ⊗ₘ L).map Prod.snd) U,
      (∀ η : U, (((iidLaw μ n).toFinite ⊗ₘ L).map Prod.snd).withDensity
        (fun y => (N.density η.val y : ENNReal)) =
        L ∘ₘ iidLaw (μ.withDensity (fun x => (M.density η.val x : ENNReal))) n) ∧
      HasFDerivAt N.sqrtDensityMap (N.derivative θ) θ.val ∧
      (fun z : (Fin n → X) × Y => (N.score θ).toFun z.2) =ᵐ[
        iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n ⊗ₘ L]
        MeasureTheory.condExp (mY.comap Prod.snd)
          (iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n ⊗ₘ L)
          (fun z : (Fin n → X) × Y => ∑ i, (M.score θ).toFun (z.1 i)) := by
  obtain ⟨N, hl, hd, hs⟩ := (M.iid n).exists_sigmaFiniteKernelOutput L θ
  refine ⟨N, ?_, hd, ?_⟩
  · intro η
    simpa only [M.iid_law] using hl η
  · change (fun z : (Fin n → X) × Y => (N.score θ).toFun z.2) =ᵐ[_]
      MeasureTheory.condExp (mY.comap Prod.snd) _
        (fun z : (Fin n → X) × Y => ((M.iid n).score θ).toFun z.1) at hs
    simpa only [M.iid_score, M.iid_law] using hs

end DQMDensityModel
end FormalDP
end

end

section

/-! Actual finite observations of a sigma-finite dominated DQM model.
The cell probabilities vary with the original parameter; no positivity of the
original density is assumed. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X C : Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
  [MeasurableSingletonClass C] {μ : Measure X} [SigmaFinite μ] [NeZero μ]
  {p : ℕ} {U : Set (E p)}
namespace DQMDensityModel
variable (M : DQMDensityModel μ U) {f : X → C} (hf : Measurable f)

/-- Express the actual cell experiment over the finite probability reference. -/
def finiteObserved : DQMDensityModel (μ.toFinite.map f) U := M.reference.observed hf

omit [Fintype C] [MeasurableSingletonClass C] in
/-- The model realizes the cell probabilities at every parameter, not just the center. -/
theorem finiteObserved_law (θ : U) :
    (μ.toFinite.map f).withDensity (fun c => ((M.finiteObserved hf).density θ.val c : ENNReal)) =
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map f := by
  rw [finiteObserved, M.reference.observed_law hf, M.reference_law]

omit [Fintype C] [MeasurableSingletonClass C] in
/-- The true DQM cell score pulls back to the conditional original score. -/
theorem finiteObserved_score_conditional (θ : U) :
    (fun x => ((M.finiteObserved hf).score θ).toFun (f x)) =ᵐ[
      μ.withDensity (fun x => (M.density θ.val x : ENNReal))]
      (conditionalScore (M.score θ) hf.comap_le).toFun := by
  have h := M.reference.observed_score_conditional hf θ
  change (fun x => ((M.finiteObserved hf).score θ).toFun (f x)) =ᵐ[_]
    MeasureTheory.condExp _ _ (M.reference.score θ).toFun at h
  rw [M.reference_score θ, M.reference_law θ] at h
  exact h

/-- The model derivative score is the fixed-distribution observed cell score almost surely. -/
theorem finiteObserved_score_ae (θ : U) :
    ((M.finiteObserved hf).score θ).toFun =ᵐ[
      (μ.withDensity (fun x => (M.density θ.val x : ENNReal))).map f]
      (observedScore (M.score θ) hf).toFun := by
  apply (ae_map_iff hf.aemeasurable (measurableSet_eq_fun
    (measurable_of_finite _) (measurable_of_finite _))).mpr
  filter_upwards [M.finiteObserved_score_conditional hf θ] with x hx
  exact hx.trans (congrFun (observedScore_comp (M.score θ) hf) x).symm

end DQMDensityModel
end FormalDP
end

end

section

/-! Actual output-law Fisher covariance and Markov information contraction.
Manuscript: `lem:markov-dqm`, including its Fisher consequence. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p : ℕ}

/-- A change in the name of a score's probability law preserves its second moment formula. -/
theorem fisherInformation_apply_of_measure_eq (s : Score ν p) {η : Measure Y}
    (he : ν = η) (h : E p) :
    fisherInformation s h = ∫ y, ⟪s.toFun y, h⟫ • s.toFun y ∂η := by
  rw [fisherInformation, scoreOperator_apply]
  exact congrArg (fun ξ : Measure Y => ∫ y, ⟪s.toFun y, h⟫ • s.toFun y ∂ξ) he

theorem fisherInformation_quadratic_of_measure_eq (s : Score ν p) {η : Measure Y}
    (he : ν = η) (h : E p) :
    ⟪h, fisherInformation s h⟫ = ∫ y, ⟪s.toFun y, h⟫ ^ 2 ∂η := by
  rw [fisherInformation_quadratic]
  exact congrArg (fun ξ : Measure Y => ∫ y, ⟪s.toFun y, h⟫ ^ 2 ∂ξ) he

/-- Any score with the actual kernel law and conditional-score identity has the
same Fisher operator as the fixed-distribution kernel score. -/
theorem fisherInformation_eq_kernelScore [IsProbabilityMeasure μ]
    (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K] (t : Score ν p)
    (hl : ν = K ∘ₘ μ)
    (hc : (fun z : X × Y => t.toFun z.2) =ᵐ[μ ⊗ₘ K]
      (conditionalScore (jointScore s K) measurable_snd.comap_le).toFun) :
    fisherInformation t = fisherInformation (kernelScore s K) := by
  subst ν
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (fisherInformation_selfAdjoint _)
  intro h
  rw [kernelScore_fisher_quadratic, fisherInformation_quadratic,
    fisherInformation_quadratic]
  have hi := integral_map (μ := μ ⊗ₘ K) measurable_snd.aemeasurable
    (by rw [← Measure.snd, Measure.snd_compProd]; exact
      (t.memLp.inner_const h).integrable_sq.aestronglyMeasurable)
  rw [← Measure.snd, Measure.snd_compProd] at hi
  rw [hi]
  apply integral_congr_ae
  filter_upwards [hc] with z hz
  rw [hz]

namespace DQMDensityModel
variable [SigmaFinite μ] {U : Set (E p)} (M : DQMDensityModel μ U)
  (K : Kernel X Y) [IsMarkovKernel K] [NeZero μ]

/-- The actual released-law second moment is the output Fisher covariance operator. -/
theorem sigmaFiniteKernelOutput_fisher_apply (θ : U) (h : E p) :
    fisherInformation ((M.sigmaFiniteKernelOutput K).score θ) h =
      ∫ y, ⟪((M.sigmaFiniteKernelOutput K).score θ).toFun y, h⟫ •
        ((M.sigmaFiniteKernelOutput K).score θ).toFun y
        ∂(K ∘ₘ (μ.withDensity (fun x => (M.density θ.val x : ENNReal)))) :=
  fisherInformation_apply_of_measure_eq _ (M.sigmaFiniteKernelOutput_law K θ) h

theorem sigmaFiniteKernelOutput_fisher (θ : U) :
    fisherInformation ((M.sigmaFiniteKernelOutput K).score θ) =
      fisherInformation (kernelScore (M.score θ) K) :=
  fisherInformation_eq_kernelScore (M.score θ) K _ (M.sigmaFiniteKernelOutput_law K θ)
    (M.sigmaFiniteKernelOutput_score_condExp K θ)

/-- Complete DQM models inherit the fixed-distribution Fisher contraction. -/
theorem sigmaFiniteKernelOutput_fisher_le (θ : U) :
    LoewnerLE (fisherInformation ((M.sigmaFiniteKernelOutput K).score θ))
      (fisherInformation (M.score θ)) := by
  rw [M.sigmaFiniteKernelOutput_fisher K θ]
  exact kernelScore_fisher_le (M.score θ) K

omit [NeZero μ] [SigmaFinite μ] in
/-- Any iid output model satisfying the actual law and conditional sum-score identity
has Fisher information at most n times the one-observation information. -/
theorem iid_output_fisher_le (n : ℕ) (L : Kernel (Fin n → X) Y)
    [IsMarkovKernel L] (N : DQMDensityModel ν U) (θ : U)
    (hl : ν.withDensity (fun y => (N.density θ.val y : ENNReal)) =
      L ∘ₘ iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n)
    (hc : (fun z : (Fin n → X) × Y => (N.score θ).toFun z.2) =ᵐ[
      iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n ⊗ₘ L]
      MeasureTheory.condExp ((inferInstance : MeasurableSpace Y).comap Prod.snd)
        (iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n ⊗ₘ L)
        (fun z : (Fin n → X) × Y => ∑ i, (M.score θ).toFun (z.1 i))) :
    LoewnerLE (fisherInformation (N.score θ)) ((n : ℝ) • fisherInformation (M.score θ)) := by
  have he := fisherInformation_eq_kernelScore (iidScore (M.score θ) n) L (N.score θ) hl hc
  rw [he, ← iidScore_fisher (M.score θ) n]
  exact kernelScore_fisher_le (iidScore (M.score θ) n) L

end DQMDensityModel
end FormalDP
end

end

section

/-! One actual iid output model with Fisher identification at every parameter. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [SigmaFinite μ] {p n : ℕ} {U : Set (E p)}
namespace DQMDensityModel

/-- A single output DQM model realizes the kernel law and Fisher identity at all parameters.
The supplied parameter only establishes nonzero reference measure; it does not localize the claim. -/
theorem exists_iidKernelOutput_fisher (M : DQMDensityModel μ U)
    (K : Kernel (Fin n → X) Y) [IsMarkovKernel K] (θ₀ : U) :
    ∃ N : DQMDensityModel (((iidLaw μ n).toFinite ⊗ₘ K).map Prod.snd) U,
      (∀ θ : U, (((iidLaw μ n).toFinite ⊗ₘ K).map Prod.snd).withDensity
        (fun y => (N.density θ.val y : ENNReal)) =
          K ∘ₘ iidLaw (μ.withDensity (fun x => (M.density θ.val x : ENNReal))) n) ∧
      (∀ θ : U, fisherInformation (N.score θ) =
        fisherInformation (kernelScore (iidScore (M.score θ) n) K)) := by
  letI : NeZero (iidLaw μ n) := ⟨(M.iid n).dominating_ne_zero θ₀⟩
  let N := (M.iid n).sigmaFiniteKernelOutput K
  refine ⟨N, ?_, ?_⟩
  · intro θ
    simpa only [M.iid_law] using (M.iid n).sigmaFiniteKernelOutput_law K θ
  · intro θ
    apply fisherInformation_eq_kernelScore (iidScore (M.score θ) n) K (N.score θ)
    · simpa only [M.iid_law] using (M.iid n).sigmaFiniteKernelOutput_law K θ
    · have hc := (M.iid n).sigmaFiniteKernelOutput_score_condExp K θ
      change (fun z : (Fin n → X) × Y => (N.score θ).toFun z.2) =ᵐ[_]
        MeasureTheory.condExp ((inferInstance : MeasurableSpace Y).comap Prod.snd) _
          (fun z : (Fin n → X) × Y => ((M.iid n).score θ).toFun z.1) at hc
      simpa only [M.iid_score, M.iid_law, conditionalScore, jointScore, iidScore,
        Function.comp_def] using hc
end DQMDensityModel
end FormalDP
end

end
