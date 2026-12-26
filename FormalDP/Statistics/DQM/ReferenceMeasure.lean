import FormalDP.Statistics.DQM.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import FormalDP.Probability.ConditionalRoot

/-!
# Statistics / DQM / ReferenceMeasure

Isometries of square-root densities transport DQM models between reference measures.
-/

section

/-! Equivalent probability references for sigma-finite dominated models. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Finite-valued Radon–Nikodym weight for the equivalent finite reference. -/
def probabilityReferenceWeight (μ : Measure X) [SigmaFinite μ] : X → NNReal :=
  fun x => (μ.rnDeriv μ.toFinite x).toNNReal

theorem probabilityReferenceWeight_measurable : Measurable (probabilityReferenceWeight μ) :=
  (Measure.measurable_rnDeriv μ μ.toFinite).ennreal_toNNReal

theorem probabilityReferenceWeight_coe :
    (fun x => (probabilityReferenceWeight μ x : ENNReal)) =ᵐ[μ.toFinite] μ.rnDeriv μ.toFinite := by
  filter_upwards [Measure.rnDeriv_lt_top μ μ.toFinite] with x hx
  exact ENNReal.coe_toNNReal hx.ne

/-- Reweighting the finite reference reconstructs the original sigma-finite measure. -/
theorem probabilityReferenceWeight_law :
    μ.toFinite.withDensity (fun x => (probabilityReferenceWeight μ x : ENNReal)) = μ := by
  rw [withDensity_congr_ae probabilityReferenceWeight_coe]
  exact Measure.withDensity_rnDeriv_eq μ μ.toFinite (absolutelyContinuous_toFinite μ)

/-- The reference weight is strictly positive off a null set shared by both measures. -/
theorem probabilityReferenceWeight_pos :
    ∀ᵐ x ∂μ.toFinite, 0 < (probabilityReferenceWeight μ x : ℝ) := by
  have hp := (toFinite_absolutelyContinuous μ).ae_le
    (Measure.rnDeriv_pos (absolutelyContinuous_toFinite μ))
  filter_upwards [hp, Measure.rnDeriv_lt_top μ μ.toFinite] with x hx ht
  exact ENNReal.toReal_pos hx.ne' ht.ne

omit [SigmaFinite μ] in
/-- A normalized model at one parameter rules out a zero dominating measure. -/
theorem DQMDensityModel.dominating_ne_zero {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ : U) : μ ≠ 0 := by
  intro hz
  have hp := M.probability θ
  have he := hp.measure_univ
  simp [hz] at he

/-- Every nonempty sigma-finite dominated model has an equivalent probability reference. -/
theorem DQMDensityModel.probability_reference {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ : U) :
    IsProbabilityMeasure μ.toFinite ∧ MeasureTheory.ae μ.toFinite = MeasureTheory.ae μ ∧
      μ.toFinite.withDensity (fun x => (probabilityReferenceWeight μ x : ENNReal)) = μ := by
  letI : NeZero μ := ⟨M.dominating_ne_zero θ⟩
  exact ⟨inferInstance, ae_toFinite, probabilityReferenceWeight_law⟩

/-- Multiplying an original finite density by the reference weight preserves its measure. -/
theorem probabilityReference_density_law {f : X → NNReal} (hf : AEMeasurable f μ) :
    μ.toFinite.withDensity (fun x => ((probabilityReferenceWeight μ x * f x : NNReal) : ENNReal)) =
      μ.withDensity (fun x => (f x : ENNReal)) := by
  have hfm : AEMeasurable (fun x => (f x : ENNReal)) μ.toFinite :=
    hf.coe_nnreal_ennreal.mono_ac (toFinite_absolutelyContinuous μ)
  have hw : AEMeasurable (fun x => (probabilityReferenceWeight μ x : ENNReal)) μ.toFinite :=
    probabilityReferenceWeight_measurable.coe_nnreal_ennreal.aemeasurable
  simp only [ENNReal.coe_mul]
  change μ.toFinite.withDensity ((fun x => (probabilityReferenceWeight μ x : ENNReal)) *
    (fun x => (f x : ENNReal))) = _
  rw [withDensity_mul₀ hw hfm, probabilityReferenceWeight_law]

/-- Every parameter law has a finite density with respect to the common equivalent reference. -/
theorem DQMDensityModel.probability_reference_density_law {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ : U) :
    μ.toFinite.withDensity (fun x => ((probabilityReferenceWeight μ x * M.density θ.val x : NNReal) : ENNReal)) =
      μ.withDensity (fun x => (M.density θ.val x : ENNReal)) :=
  probabilityReference_density_law (M.measurable_density θ)

end FormalDP
end

end

section

/-! Square-root reweighting as an L² linear isometry. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

theorem probabilityReference_sqrt_mul_memLp (f : Lp ℝ 2 μ) :
    MemLp (fun x => Real.sqrt (probabilityReferenceWeight μ x : ℝ) * f x) 2 μ.toFinite := by
  apply (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.measurable.comp probabilityReferenceWeight_measurable.coe_nnreal_real).fun_mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable).mpr
  have hi := (Lp.memLp f).integrable_sq
  have hi' : Integrable (fun x => f x ^ 2)
      (μ.toFinite.withDensity (fun x => (probabilityReferenceWeight μ x : ENNReal))) := by
    rw [probabilityReferenceWeight_law]
    exact hi
  have hh := (integrable_withDensity_iff_integrable_smul probabilityReferenceWeight_measurable).mp hi'
  simpa only [Function.comp_def, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _), NNReal.smul_def, smul_eq_mul] using hh

def probabilityReferenceL2 (f : Lp ℝ 2 μ) : Lp ℝ 2 μ.toFinite :=
  (probabilityReference_sqrt_mul_memLp f).toLp _

theorem probabilityReferenceL2_coe (f : Lp ℝ 2 μ) :
    probabilityReferenceL2 f =ᵐ[μ.toFinite]
      fun x => Real.sqrt (probabilityReferenceWeight μ x : ℝ) * f x :=
  (probabilityReference_sqrt_mul_memLp f).coeFn_toLp

theorem probabilityReferenceL2_norm (f : Lp ℝ 2 μ) : ‖probabilityReferenceL2 f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [real_l2_norm_sq, real_l2_norm_sq]
  calc
    _ = ∫ x, (probabilityReferenceWeight μ x : ℝ) * f x ^ 2 ∂μ.toFinite := by
      apply integral_congr_ae
      filter_upwards [probabilityReferenceL2_coe f] with x hx
      rw [hx, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
    _ = _ := by
      have he := integral_withDensity_eq_integral_smul
        (μ := μ.toFinite) (probabilityReferenceWeight_measurable (μ := μ)) (fun x => f x ^ 2)
      rw [probabilityReferenceWeight_law] at he
      exact he.symm

theorem probabilityReferenceL2_add (f g : Lp ℝ 2 μ) :
    probabilityReferenceL2 (f + g) = probabilityReferenceL2 f + probabilityReferenceL2 g := by
  apply Lp.ext
  have ha : (f + g : Lp ℝ 2 μ) =ᵐ[μ.toFinite] (f : X → ℝ) + g := by
    simpa only [ae_toFinite] using Lp.coeFn_add f g
  filter_upwards [probabilityReferenceL2_coe (f + g), probabilityReferenceL2_coe f,
    probabilityReferenceL2_coe g, Lp.coeFn_add (probabilityReferenceL2 f) (probabilityReferenceL2 g), ha]
    with x h1 h2 h3 h4 h5
  simp only [h1, h4, Pi.add_apply, h2, h3, h5]
  ring

theorem probabilityReferenceL2_smul (f : Lp ℝ 2 μ) (r : ℝ) :
    probabilityReferenceL2 (r • f) = r • probabilityReferenceL2 f := by
  apply Lp.ext
  have ha : (r • f : Lp ℝ 2 μ) =ᵐ[μ.toFinite] r • (f : X → ℝ) := by
    simpa only [ae_toFinite] using Lp.coeFn_smul r f
  filter_upwards [probabilityReferenceL2_coe (r • f), probabilityReferenceL2_coe f,
    Lp.coeFn_smul r (probabilityReferenceL2 f), ha] with x h1 h2 h3 h4
  simp only [h1, h3, Pi.smul_apply, smul_eq_mul, h2, h4]
  ring

/-- Multiplication by the square-root reference weight preserves the entire L² geometry. -/
def probabilityReferenceL2Isometry : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ.toFinite where
  toFun := probabilityReferenceL2
  map_add' := probabilityReferenceL2_add
  map_smul' := fun r f => by simpa using probabilityReferenceL2_smul f r
  norm_map' := probabilityReferenceL2_norm

/-- The reference-space square-root map inherits the complete DQM derivative by a linear isometry. -/
theorem DQMDensityModel.probabilityReference_dqm {p : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ : U) :
    HasFDerivAt (fun v => probabilityReferenceL2Isometry (M.sqrtDensityMap v))
      (probabilityReferenceL2Isometry.toContinuousLinearMap.comp (M.derivative θ)) θ.val :=
  probabilityReferenceL2Isometry.toContinuousLinearMap.hasFDerivAt.comp θ.val (M.dqm θ)

end FormalDP
end

end

section

/-! Full DQM change of dominating measure to the equivalent finite reference.
Manuscript: `lem:markov-dqm`, sigma-finite dominating-measure bridge. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {p : ℕ}
namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Reweighted square roots represent the reweighted finite density. -/
theorem reference_sqrt_eq (θ : U) :
    probabilityReferenceL2 (M.sqrtDensityMap θ.val) =ᵐ[μ.toFinite]
      fun x => Real.sqrt ((probabilityReferenceWeight μ x * M.density θ.val x : NNReal) : ℝ) := by
  have hs : M.sqrtDensityMap θ.val =ᵐ[μ.toFinite]
      fun x => Real.sqrt (M.density θ.val x : ℝ) := by
    simpa only [ae_toFinite] using M.sqrtDensityMap_eq θ
  filter_upwards [probabilityReferenceL2_coe (M.sqrtDensityMap θ.val), hs] with x hx hy
  rw [hx, hy, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _)]

/-- The square-root reference isometry preserves the exact score derivative formula. -/
theorem reference_derivative_eq (θ : U) (h : E p) :
    probabilityReferenceL2 (M.derivative θ h) =ᵐ[μ.toFinite]
      fun x => (1 / 2 : ℝ) * ⟪(M.score θ).toFun x, h⟫ *
        Real.sqrt ((probabilityReferenceWeight μ x * M.density θ.val x : NNReal) : ℝ) := by
  have hd : M.derivative θ h =ᵐ[μ.toFinite]
      fun x => (1 / 2 : ℝ) * ⟪(M.score θ).toFun x, h⟫ * Real.sqrt (M.density θ.val x : ℝ) := by
    simpa only [ae_toFinite] using M.derivative_eq θ h
  filter_upwards [probabilityReferenceL2_coe (M.derivative θ h), hd] with x hx hy
  rw [hx, hy, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _)]
  ring

/-- Probability normalization after reference reweighting. -/
theorem reference_probability (θ : U) :
    IsProbabilityMeasure (μ.toFinite.withDensity
      (fun x => ((probabilityReferenceWeight μ x * M.density θ.val x : NNReal) : ENNReal))) := by
  rw [M.probability_reference_density_law θ]
  exact M.probability θ

theorem reference_score_memLp (θ : U) :
    MemLp (M.score θ).toFun 2 (μ.toFinite.withDensity
      (fun x => ((probabilityReferenceWeight μ x * M.density θ.val x : NNReal) : ENNReal))) := by
  rw [M.probability_reference_density_law θ]
  exact (M.score θ).memLp

theorem reference_score_centered (θ : U) :
    ∫ x, (M.score θ).toFun x ∂(μ.toFinite.withDensity
      (fun x => ((probabilityReferenceWeight μ x * M.density θ.val x : NNReal) : ENNReal))) = 0 := by
  rw [M.probability_reference_density_law θ]
  exact (M.score θ).centered

/-- The original score over the identical parameter law on the new reference. -/
def referenceScore (θ : U) : Score
    (μ.toFinite.withDensity
      (fun x => ((probabilityReferenceWeight μ x * M.density θ.val x : NNReal) : ENNReal))) p where
  toFun := (M.score θ).toFun
  memLp := M.reference_score_memLp θ
  centered := M.reference_score_centered θ

/-- The same statistical model expressed over its equivalent finite reference.
The reference is a probability measure whenever the original measure is nonzero. -/
def reference : DQMDensityModel μ.toFinite U where
  open_domain := M.open_domain
  density v x := probabilityReferenceWeight μ x * M.density v x
  measurable_density θ := probabilityReferenceWeight_measurable.aemeasurable.mul
    ((M.measurable_density θ).mono_ac (toFinite_absolutelyContinuous μ))
  probability θ := M.reference_probability θ
  score θ := M.referenceScore θ
  sqrtDensityMap v := probabilityReferenceL2Isometry (M.sqrtDensityMap v)
  sqrtDensityMap_eq θ := M.reference_sqrt_eq θ
  derivative θ := probabilityReferenceL2Isometry.toContinuousLinearMap.comp (M.derivative θ)
  dqm θ := M.probabilityReference_dqm θ
  derivative_eq θ h := M.reference_derivative_eq θ h

theorem reference_law (θ : U) :
    μ.toFinite.withDensity (fun x => ((M.reference).density θ.val x : ENNReal)) =
      μ.withDensity (fun x => (M.density θ.val x : ENNReal)) :=
  M.probability_reference_density_law θ

theorem reference_score (θ : U) : ((M.reference).score θ).toFun = (M.score θ).toFun := by
  change (M.referenceScore θ).toFun = (M.score θ).toFun
  exact congrArg (fun s => s.toFun) (show M.referenceScore θ =
    ⟨(M.score θ).toFun, M.reference_score_memLp θ, M.reference_score_centered θ⟩ from rfl)

theorem reference_dqm (θ : U) :
    HasFDerivAt M.reference.sqrtDensityMap (M.reference.derivative θ) θ.val :=
  M.reference.dqm θ

end DQMDensityModel
end FormalDP
end

end

/-! Common sigma-finite support for an open-domain DQM family.
Restriction preserves the actual laws, scores and Fisher information. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
  {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Restrict the reference measure on a set that preserves every domain law.
The sample space and pointwise density and score functions are unchanged. -/
def restrictReference (s : Set X)
    (hlaw : ∀ θ : U, (μ.restrict s).withDensity (fun x => M.density θ.val x) =
      μ.withDensity (fun x => M.density θ.val x)) : DQMDensityModel (μ.restrict s) U where
  open_domain := M.open_domain
  density := M.density
  measurable_density := fun θ => (M.measurable_density θ).restrict
  probability := fun θ => by rw [hlaw θ]; exact M.probability θ
  score := fun θ => {
    toFun := (M.score θ).toFun
    memLp := by rw [hlaw θ]; exact (M.score θ).memLp
    centered := by rw [hlaw θ]; exact (M.score θ).centered }
  sqrtDensityMap := fun θ => lpRestrict s (M.sqrtDensityMap θ)
  sqrtDensityMap_eq := fun θ =>
    (lpRestrict_coe s (M.sqrtDensityMap θ.val)).trans
      (ae_restrict_of_ae (M.sqrtDensityMap_eq θ))
  derivative := fun θ => (lpRestrict s).comp (M.derivative θ)
  dqm := fun θ => (lpRestrict s).hasFDerivAt.comp θ.val (M.dqm θ)
  derivative_eq := fun θ h =>
    (lpRestrict_coe s (M.derivative θ h)).trans (ae_restrict_of_ae (M.derivative_eq θ h))

/-- The same score and identical probability law give exactly the same Fisher
operator at every original parameter. -/
theorem restrictReference_fisher (s : Set X)
    (hlaw : ∀ θ : U, (μ.restrict s).withDensity (fun x => M.density θ.val x) =
      μ.withDensity (fun x => M.density θ.val x)) (θ : U) :
    fisherInformation ((M.restrictReference s hlaw).score θ) =
      fisherInformation (M.score θ) := by
  apply ContinuousLinearMap.ext
  intro h
  simp only [fisherInformation, scoreOperator_apply]
  change (∫ x, ⟪(M.score θ).toFun x, h⟫ • (M.score θ).toFun x
    ∂(μ.restrict s).withDensity (fun x => M.density θ.val x)) = _
  rw [hlaw θ]
/-- An open-domain DQM model has a common sigma-finite reference support.
The continuity used here is required at every parameter of this auxiliary
model; the theorem does not assert the same for a merely central DQM family. -/
theorem exists_sigmaFinite_restriction (θ₀ : U) :
    ∃ s : Set X, MeasurableSet s ∧ SigmaFinite (μ.restrict s) ∧
      ∀ θ : U, (μ.restrict s).withDensity (fun x => M.density θ.val x) =
        μ.withDensity (fun x => M.density θ.val x) := by
  letI : Nonempty U := ⟨θ₀⟩
  have hc : Continuous (fun θ : U => M.sqrtDensityMap θ.val) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (M.continuousAt_sqrtDensity θ).comp continuous_subtypeVal.continuousAt
  obtain ⟨s, hs, hσ, hz⟩ := continuousLpFamily_exists_sigmaFinite_support
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun θ : U => M.sqrtDensityMap θ.val) hc
  refine ⟨s, hs, hσ, fun θ => ?_⟩
  have hzero : (fun x => M.density θ.val x) =ᵐ[μ.restrict sᶜ] 0 := by
    filter_upwards [hz θ, ae_restrict_of_ae (M.sqrtDensityMap_eq θ)] with x hx he
    have he0 : Real.sqrt (M.density θ.val x : ℝ) = 0 := he.symm.trans hx
    apply NNReal.coe_injective
    exact (Real.sqrt_eq_zero (M.density θ.val x).coe_nonneg).mp he0
  have hz' : ∀ᵐ x ∂μ, x ∉ s → M.density θ.val x = 0 :=
    (ae_restrict_iff' hs.compl).mp hzero
  rw [← withDensity_indicator hs]
  apply withDensity_congr_ae
  filter_upwards [hz'] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs]
  · simp [hxs, hx hxs]

end FormalDP.DQMDensityModel
