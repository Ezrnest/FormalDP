import FormalDP.Statistics.DQM.Basic
import FormalDP.Analysis.Lp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import FormalDP.Statistics.Scores.Conditional
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Statistics / DQM / Experiments / ProductKernel

Product scores and parameter-independent randomization preserve quadratic mean differentiability.
-/

section

/-! Binary products of dominated DQM models, for `lem:markov-dqm`.
Both component models have the same parameter and open domain. -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p : ℕ}

/-- The sum of independent component scores, without a density assumption. -/
def productScore {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (s : Score P p) (t : Score Q p) : Score (P.prod Q) p where
  toFun := fun z => s.toFun z.1 + t.toFun z.2
  memLp := (s.memLp.comp_fst Q).add (t.memLp.comp_snd P)
  centered := by
    rw [integral_add ((s.memLp.comp_fst Q).integrable (by norm_num))
      ((t.memLp.comp_snd P).integrable (by norm_num))]
    rw [integral_prod _ ((s.memLp.comp_fst Q).integrable (by norm_num)),
      integral_prod _ ((t.memLp.comp_snd P).integrable (by norm_num))]
    simp [s.centered, t.centered]

namespace DQMDensityModel
variable [SFinite μ] [SFinite ν] {U : Set (E p)}
  (M : DQMDensityModel μ U) (N : DQMDensityModel ν U)

omit [SFinite μ] in
theorem product_density_law (θ : U) :
    (μ.withDensity fun x => M.density θ.val x).prod (ν.withDensity fun y => N.density θ.val y) =
      (μ.prod ν).withDensity (fun z => (M.density θ.val z.1 * N.density θ.val z.2 : ℝ≥0)) := by
  simpa only [ENNReal.coe_mul] using
    prod_withDensity₀ (M.measurable_density θ).coe_nnreal_ennreal
      (N.measurable_density θ).coe_nnreal_ennreal

def productDerivative (θ : U) : E p →L[ℝ] Lp ℝ 2 (μ.prod ν) :=
  l2ProductCLM.precompR (E p) (M.sqrtDensityMap θ.val) (N.derivative θ) +
    l2ProductCLM.precompL (E p) (M.derivative θ) (N.sqrtDensityMap θ.val)

omit [SFinite μ] [SFinite ν] in
theorem product_sqrt_eq (θ : U) :
    l2Product (M.sqrtDensityMap θ.val) (N.sqrtDensityMap θ.val) =ᵐ[μ.prod ν]
      fun z => Real.sqrt (M.density θ.val z.1 * N.density θ.val z.2 : ℝ≥0) := by
  filter_upwards [l2Product_coe (M.sqrtDensityMap θ.val) (N.sqrtDensityMap θ.val),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (M.sqrtDensityMap_eq θ),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (N.sqrtDensityMap_eq θ)]
      with z hz hm hn
  rw [hz, hm, hn, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _)]

theorem product_derivative_eq (θ : U) (h : E p) :
    M.productDerivative N θ h =ᵐ[μ.prod ν] fun z =>
      (1 / 2 : ℝ) * ⟪(M.score θ).toFun z.1 + (N.score θ).toFun z.2, h⟫ *
        Real.sqrt (M.density θ.val z.1 * N.density θ.val z.2 : ℝ≥0) := by
  change (l2Product (M.sqrtDensityMap θ.val) (N.derivative θ h) +
    l2Product (M.derivative θ h) (N.sqrtDensityMap θ.val) : Lp ℝ 2 (μ.prod ν)) =ᵐ[μ.prod ν] _
  filter_upwards [Lp.coeFn_add
    (l2Product (M.sqrtDensityMap θ.val) (N.derivative θ h))
    (l2Product (M.derivative θ h) (N.sqrtDensityMap θ.val)),
    l2Product_coe (M.sqrtDensityMap θ.val) (N.derivative θ h),
    l2Product_coe (M.derivative θ h) (N.sqrtDensityMap θ.val),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (M.sqrtDensityMap_eq θ),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (N.sqrtDensityMap_eq θ),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (M.derivative_eq θ h),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (N.derivative_eq θ h)]
      with z hz h1 h2 hm hn hd he
  simp only [Pi.add_apply] at hz
  rw [hz, h1, h2, hm, hn, hd, he, inner_add_left, NNReal.coe_mul,
    Real.sqrt_mul (NNReal.coe_nonneg _)]
  ring

/-- Binary product preserves the dominated open-domain DQM model interface. -/
def prod : DQMDensityModel (μ.prod ν) U where
  open_domain := M.open_domain
  density := fun θ z => M.density θ z.1 * N.density θ z.2
  measurable_density := fun θ => (M.measurable_density θ).comp_fst.mul
    (N.measurable_density θ).comp_snd
  probability := fun θ => by
    rw [← M.product_density_law N θ]
    infer_instance
  score := fun θ => {
    toFun := fun z => (M.score θ).toFun z.1 + (N.score θ).toFun z.2
    memLp := by
      rw [← M.product_density_law N θ]
      exact (productScore (M.score θ) (N.score θ)).memLp
    centered := by
      rw [← M.product_density_law N θ]
      exact (productScore (M.score θ) (N.score θ)).centered }
  sqrtDensityMap := fun θ => l2Product (M.sqrtDensityMap θ) (N.sqrtDensityMap θ)
  sqrtDensityMap_eq := M.product_sqrt_eq N
  derivative := M.productDerivative N
  dqm := fun θ => l2Product_hasFDerivAt (M.dqm θ) (N.dqm θ)
  derivative_eq := M.product_derivative_eq N

/-- The product model retains the original component scores with their exact sum. -/
theorem prod_score_apply (θ : U) (z : X × Y) :
    ((M.prod N).score θ).toFun z = (M.score θ).toFun z.1 + (N.score θ).toFun z.2 := rfl

/-- Model-level binary DQM preservation, with the constructed product tangent. -/
theorem prod_dqm (θ : U) :
    HasFDerivAt (fun t => l2Product (M.sqrtDensityMap t) (N.sqrtDensityMap t))
      (M.productDerivative N θ) θ.val :=
  (M.prod N).dqm θ

/-- The information carried by the product tangent is that of the actual sum-score model. -/
theorem prod_derivative_norm_sq (θ : U) (h : E p) :
    ‖M.productDerivative N θ h‖ ^ 2 =
      (1 / 4 : ℝ) * ⟪h, fisherInformation ((M.prod N).score θ) h⟫ :=
  (M.prod N).derivative_norm_sq θ h

end DQMDensityModel
end FormalDP
end

end

section

/-! Adjoining parameter-independent Markov randomization preserves dominated DQM.
Discarding the original input is a separate step in `lem:markov-dqm`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [SFinite μ] {p : ℕ}

/-- Input density weighting commutes with adjoining a Markov kernel. -/
theorem withDensity_compProd_input (K : Kernel X Y) [IsMarkovKernel K]
    (f : X → ℝ≥0) (hf : Measurable f) :
    (μ.withDensity (fun x => f x)) ⊗ₘ K =
      (μ ⊗ₘ K).withDensity (fun z => f z.1) := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [Measure.lintegral_compProd hφ,
    lintegral_withDensity_eq_lintegral_mul₀ hf.coe_nnreal_ennreal.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀
      (show AEMeasurable (fun z : X × Y => (f z.1 : ℝ≥0∞)) (μ ⊗ₘ K) from by fun_prop)
      hφ.aemeasurable,
    Measure.lintegral_compProd (by fun_prop)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul'' _ (by fun_prop)]
  exact hφ.lintegral_kernel_prod_right'.aemeasurable

/-- The same identity accepts only almost-everywhere measurable density representatives. -/
theorem withDensity_compProd_input_ae (K : Kernel X Y) [IsMarkovKernel K]
    (f : X → ℝ≥0) (hf : AEMeasurable f μ) :
    (μ.withDensity (fun x => f x)) ⊗ₘ K =
      (μ ⊗ₘ K).withDensity (fun z => f z.1) := by
  have he : MeasurePreserving Prod.fst (μ ⊗ₘ K) μ :=
    ⟨measurable_fst, Measure.fst_compProd μ K⟩
  have h1 : μ.withDensity (fun x => f x) = μ.withDensity (fun x => (hf.mk f x : ℝ≥0)) :=
    withDensity_congr_ae (hf.ae_eq_mk.fun_comp fun t : ℝ≥0 => (t : ℝ≥0∞))
  have h2 : (μ ⊗ₘ K).withDensity (fun z => f z.1) =
      (μ ⊗ₘ K).withDensity (fun z => (hf.mk f z.1 : ℝ≥0)) :=
    withDensity_congr_ae (he.quasiMeasurePreserving.ae
      (hf.ae_eq_mk.fun_comp fun t : ℝ≥0 => (t : ℝ≥0∞)))
  rw [h1, h2]
  exact withDensity_compProd_input K (hf.mk f) hf.measurable_mk

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)
  (K : Kernel X Y) [IsMarkovKernel K]

def jointL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ ⊗ₘ K) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
    ⟨measurable_fst, Measure.fst_compProd μ K⟩).toContinuousLinearMap

set_option maxHeartbeats 400000 in
/-- A complete model on input/output pairs with the original input score. -/
def joint : DQMDensityModel (μ ⊗ₘ K) U where
  open_domain := M.open_domain
  density := fun θ z => M.density θ z.1
  measurable_density := fun θ => (M.measurable_density θ).comp_quasiMeasurePreserving
    (show MeasurePreserving Prod.fst (μ ⊗ₘ K) μ from
      ⟨measurable_fst, Measure.fst_compProd μ K⟩).quasiMeasurePreserving
  probability := fun θ => by
    rw [← withDensity_compProd_input_ae K _ (M.measurable_density θ)]
    infer_instance
  score := fun θ => {
    toFun := fun z => (M.score θ).toFun z.1
    memLp := by
      rw [← withDensity_compProd_input_ae K _ (M.measurable_density θ)]
      exact (jointScore (M.score θ) K).memLp
    centered := by
      rw [← withDensity_compProd_input_ae K _ (M.measurable_density θ)]
      exact (jointScore (M.score θ) K).centered }
  sqrtDensityMap := fun θ => jointL2 K (M.sqrtDensityMap θ)
  sqrtDensityMap_eq := fun θ => by
    have he : MeasurePreserving Prod.fst (μ ⊗ₘ K) μ :=
      ⟨measurable_fst, Measure.fst_compProd μ K⟩
    exact (Lp.coeFn_compMeasurePreserving (M.sqrtDensityMap θ.val) he).trans
      (he.quasiMeasurePreserving.ae_eq_comp (M.sqrtDensityMap_eq θ))
  derivative := fun θ => (jointL2 K).comp (M.derivative θ)
  dqm := fun θ => (jointL2 K).hasFDerivAt.comp θ.val (M.dqm θ)
  derivative_eq := fun θ h => by
    have he : MeasurePreserving Prod.fst (μ ⊗ₘ K) μ :=
      ⟨measurable_fst, Measure.fst_compProd μ K⟩
    exact (Lp.coeFn_compMeasurePreserving (M.derivative θ h) he).trans
      (he.quasiMeasurePreserving.ae_eq_comp (M.derivative_eq θ h))

theorem joint_law (θ : U) :
    (μ ⊗ₘ K).withDensity (fun z => (M.joint K).density θ.val z) =
      (μ.withDensity (fun x => M.density θ.val x)) ⊗ₘ K :=
  (withDensity_compProd_input_ae K _ (M.measurable_density θ)).symm

theorem joint_score (θ : U) (z : X × Y) :
    ((M.joint K).score θ).toFun z = (M.score θ).toFun z.1 := rfl

theorem joint_dqm (θ : U) :
    HasFDerivAt (fun t => jointL2 K (M.sqrtDensityMap t))
      ((jointL2 K).comp (M.derivative θ)) θ.val :=
  (M.joint K).dqm θ

theorem joint_fisher (θ : U) :
    fisherInformation ((M.joint K).score θ) = fisherInformation (M.score θ) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (fisherInformation_selfAdjoint _)
  intro h
  rw [fisherInformation_quadratic, fisherInformation_quadratic]
  simp_rw [M.joint_score]
  rw [M.joint_law]
  simpa only [fisherInformation_quadratic, jointScore, Function.comp_apply] using
    jointScore_fisher_quadratic (M.score θ) K h

end DQMDensityModel
end FormalDP
end

end

section

/-! The open-domain DQM probability laws form a Markov kernel automatically.
A measurable parameter retraction then extends the experiment and its score family
without placing differentiability requirements outside the original domain. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace FormalDP
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set (E p)}

/-- Send parameters outside a measurable domain to a fixed valid parameter. -/
def domainRetraction (U : Set (E p)) (θ₀ : U) (θ : E p) : U := by
  classical
  exact if h : θ ∈ U then ⟨θ, h⟩ else θ₀

theorem domainRetraction_measurable (hU : MeasurableSet U) (θ₀ : U) :
    Measurable (domainRetraction U θ₀) := by
  classical
  exact measurable_id.dite measurable_const hU

theorem domainRetraction_coe (θ₀ θ : U) : domainRetraction U θ₀ θ.val = θ := by
  simp [domainRetraction, θ.property]

/-- Any kernel on a measurable parameter domain admits a global anchor extension.
This construction does not require DQM anywhere. -/
def extendDomainKernel (hU : MeasurableSet U) (K : Kernel U X) (θ₀ : U) : Kernel (E p) X where
  toFun θ := K (domainRetraction U θ₀ θ)
  measurable' := K.measurable.comp (domainRetraction_measurable hU θ₀)

instance extendDomainKernel_isMarkovKernel (hU : MeasurableSet U) (K : Kernel U X)
    [IsMarkovKernel K] (θ₀ : U) : IsMarkovKernel (extendDomainKernel hU K θ₀) :=
  ⟨fun θ => inferInstanceAs (IsProbabilityMeasure (K (domainRetraction U θ₀ θ)))⟩

theorem extendDomainKernel_coe (hU : MeasurableSet U) (K : Kernel U X) (θ₀ θ : U) :
    extendDomainKernel hU K θ₀ θ.val = K θ := by
  change K (domainRetraction U θ₀ θ.val) = K θ
  rw [domainRetraction_coe]

/-- Extend a centered conditional score family using the same parameter retraction. -/
def extendDomainScore (hU : MeasurableSet U) (K : Kernel U X)
    (s : ∀ θ, Score (K θ) p) (θ₀ : U) (θ : E p) : Score (extendDomainKernel hU K θ₀ θ) p :=
  s (domainRetraction U θ₀ θ)

theorem extendDomainScore_coe (hU : MeasurableSet U) (K : Kernel U X)
    (s : ∀ θ, Score (K θ) p) (θ₀ θ : U) :
    (extendDomainScore hU K s θ₀ θ.val).toFun = (s θ).toFun :=
  congrArg (fun t : U => (s t).toFun) (domainRetraction_coe θ₀ θ)

theorem extendDomainScore_measurable (hU : MeasurableSet U) (K : Kernel U X)
    (s : ∀ θ, Score (K θ) p) (θ₀ : U)
    (hs : Measurable (fun z : U × X => (s z.1).toFun z.2)) :
    Measurable (fun z : E p × X => (extendDomainScore hU K s θ₀ z.1).toFun z.2) :=
  hs.comp (((domainRetraction_measurable hU θ₀).comp measurable_fst).prodMk measurable_snd)

namespace DQMDensityModel
variable (M : DQMDensityModel μ U)

/-- DQM gives measurable event probabilities on the parameter subtype. -/
theorem probabilityLaw_measurable :
    Measurable (fun θ : U => μ.withDensity (fun x => M.density θ.val x)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let φ : X → ℝ := A.indicator 1
  have hφ : Measurable φ := measurable_const.indicator hA
  have hbound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    dsimp [φ]
    by_cases hx : x ∈ A <;> simp [hx]
  have hF := (M.boundedExpectation_continuousOn φ hφ.aestronglyMeasurable 1 hbound).restrict
  have he : (fun θ : U => μ.withDensity (fun x => M.density θ.val x) A) =
      (fun θ : U => ENNReal.ofReal (∫ x, φ x ∂μ.withDensity (fun x => M.density θ.val x))) := by
    funext θ
    simp only [φ, integral_indicator_one hA, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [he]
  exact ENNReal.measurable_ofReal.comp hF.measurable

/-- The actual DQM experiment is a Markov kernel on its open parameter domain. -/
def domainKernel : Kernel U X where
  toFun θ := μ.withDensity (fun x => M.density θ.val x)
  measurable' := M.probabilityLaw_measurable

instance domainKernel_isMarkovKernel : IsMarkovKernel M.domainKernel :=
  ⟨fun θ => M.probability θ⟩

/-- Extend the experiment by a fixed valid law outside the domain. -/
def extendedKernel (θ₀ : U) : Kernel (E p) X :=
  extendDomainKernel M.open_domain.measurableSet M.domainKernel θ₀

instance extendedKernel_isMarkovKernel (θ₀ : U) : IsMarkovKernel (M.extendedKernel θ₀) :=
  ⟨fun θ => M.probability (domainRetraction U θ₀ θ)⟩

/-- The extension agrees exactly with every original probability law. -/
theorem extendedKernel_law (θ₀ θ : U) :
    M.extendedKernel θ₀ θ.val = μ.withDensity (fun x => M.density θ.val x) := by
  change M.domainKernel (domainRetraction U θ₀ θ.val) = _
  rw [domainRetraction_coe]
  rfl

/-- The original centered L² scores also extend without any new moment hypothesis. -/
def extendedScore (θ₀ : U) (θ : E p) : Score (M.extendedKernel θ₀ θ) p :=
  M.score (domainRetraction U θ₀ θ)

/-- Inside the domain even the selected score representatives agree exactly. -/
theorem extendedScore_eq (θ₀ θ : U) :
    (M.extendedScore θ₀ θ.val).toFun = (M.score θ).toFun := by
  exact congrArg (fun t : U => (M.score t).toFun) (domainRetraction_coe θ₀ θ)

/-- Jointly measurable original score representatives yield jointly measurable extended scores. -/
theorem extendedScore_measurable (θ₀ : U)
    (hs : Measurable (fun z : U × X => (M.score z.1).toFun z.2)) :
    Measurable (fun z : E p × X => (M.extendedScore θ₀ z.1).toFun z.2) :=
  hs.comp (((domainRetraction_measurable M.open_domain.measurableSet θ₀).comp measurable_fst).prodMk
    measurable_snd)
/-- Actual model Fisher matrices on the domain, extended by zero for prior integration. -/
def domainFisherMatrix (θ : E p) : Matrix (Fin p) (Fin p) ℝ := by
  classical
  exact if h : θ ∈ U then operatorMatrix p (fisherInformation (M.score ⟨θ, h⟩)) else 0

theorem domainFisherMatrix_coe (θ : U) :
    M.domainFisherMatrix θ.val = operatorMatrix p (fisherInformation (M.score θ)) := by
  simp [domainFisherMatrix, θ.property]

theorem extendedScore_fisher (θ₀ θ : U) :
    operatorMatrix p (fisherInformation (M.extendedScore θ₀ θ.val)) = M.domainFisherMatrix θ.val := by
  rw [M.domainFisherMatrix_coe]
  exact congrArg (fun t : U => operatorMatrix p (fisherInformation (M.score t)))
    (domainRetraction_coe θ₀ θ)
end DQMDensityModel
end FormalDP
end

end

section

/-! Finite iid dominated DQM models on actual datasets, including zero samples,
for the product-score part of `lem:markov-dqm`. -/
noncomputable section
open MeasureTheory
open scoped NNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

/-- A parameter-independent probability experiment has zero score and derivative. -/
def constantDQMModel (P : Measure X) [IsProbabilityMeasure P]
    (U : Set (E p)) (hU : IsOpen U) : DQMDensityModel P U where
  open_domain := hU
  density := fun _ _ => 1
  measurable_density := fun _ => aemeasurable_const
  probability := fun _ => by simpa using (inferInstance : IsProbabilityMeasure P)
  score := fun _ => {
    toFun := fun _ => 0
    memLp := by simp
    centered := integral_zero _ _ }
  sqrtDensityMap := fun _ => (memLp_const (1 : ℝ)).toLp (fun _ : X => 1)
  sqrtDensityMap_eq := fun _ => by simpa using (memLp_const (1 : ℝ) (μ := P) (p := 2)).coeFn_toLp
  derivative := fun _ => 0
  dqm := fun _ => hasFDerivAt_const _ _
  derivative_eq := fun _ h => by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with x hx
    simp

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The empty-data experiment uses the empty product measure, independent of the parameter. -/
def iidZero : DQMDensityModel (iidLaw μ 0) U := by
  letI : IsProbabilityMeasure (iidLaw μ 0) := by rw [iidLaw_zero]; infer_instance
  exact constantDQMModel (iidLaw μ 0) U M.open_domain

variable [SigmaFinite μ]

/-- The full iid model, represented on `Fin n → X` at every sample size. -/
def iid : (n : ℕ) → DQMDensityModel (iidLaw μ n) U
  | 0 => M.iidZero
  | n + 1 => (M.prod (iid n)).reindex
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0)
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)

theorem iid_density (n : ℕ) (θ : E p) (S : Dataset X n) :
    (M.iid n).density θ S = ∏ i, M.density θ (S i) := by
  induction n with
  | zero => simp [iid, iidZero, constantDQMModel]
  | succ n ih =>
    simp only [iid, reindex, prod]
    rw [Fin.prod_univ_succ]
    change M.density θ (S 0) * (M.iid n).density θ (fun i => S i.succ) = _
    rw [ih]

theorem iid_score (n : ℕ) (θ : U) (S : Dataset X n) :
    ((M.iid n).score θ).toFun S = ∑ i, (M.score θ).toFun (S i) := by
  induction n with
  | zero => simp [iid, iidZero, constantDQMModel]
  | succ n ih =>
    simp only [iid, reindex_score, prod_score_apply]
    rw [Fin.sum_univ_succ]
    change (M.score θ).toFun (S 0) + ((M.iid n).score θ).toFun (fun i => S i.succ) = _
    rw [ih]

/-- Model-level DQM at every finite sample size, including the empty sample. -/
theorem iid_dqm (n : ℕ) (θ : U) :
    HasFDerivAt (M.iid n).sqrtDensityMap ((M.iid n).derivative θ) θ.val :=
  (M.iid n).dqm θ

/-- The DQM tangent has the exact one-half iid sum-score representation. -/
theorem iid_derivative_eq (n : ℕ) (θ : U) (h : E p) :
    (M.iid n).derivative θ h =ᵐ[iidLaw μ n] fun S =>
      (1 / 2 : ℝ) * ⟪∑ i, (M.score θ).toFun (S i), h⟫ *
        Real.sqrt (∏ i, M.density θ.val (S i) : ℝ≥0) := by
  simpa only [M.iid_score, M.iid_density] using (M.iid n).derivative_eq θ h

/-- The constructed model law is exactly the iid product of the one-observation law. -/
theorem iid_law (n : ℕ) (θ : U) :
    (iidLaw μ n).withDensity (fun S => (M.iid n).density θ.val S) =
      iidLaw (μ.withDensity (fun x => M.density θ.val x)) n := by
  induction n with
  | zero => simp [iid, iidZero, constantDQMModel, iidLaw_zero]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    apply e.measurableEmbedding.map_injective
    have hl := (M.prod (M.iid n)).reindex_law e
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0) θ
    change ((iidLaw μ (n + 1)).withDensity (fun S => (M.iid (n + 1)).density θ.val S)).map e = _ at hl
    rw [hl]
    change (μ.prod (iidLaw μ n)).withDensity
      (fun z => (M.density θ.val z.1 * (M.iid n).density θ.val z.2 : ℝ≥0)) = _
    rw [← M.product_density_law (M.iid n) θ, ih]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => μ.withDensity (fun x => M.density θ.val x)) 0).map_eq.symm

/-- The actual iid DQM model has n times the one-observation Fisher information. -/
theorem iid_fisher (n : ℕ) (θ : U) :
    fisherInformation ((M.iid n).score θ) = (n : ℝ) • fisherInformation (M.score θ) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp [fisherInformation_selfAdjoint])
  intro h
  rw [fisherInformation_quadratic]
  simp_rw [M.iid_score]
  rw [M.iid_law]
  have hi := iidScore_fisher_quadratic (M.score θ) n h
  rw [fisherInformation_quadratic] at hi
  simpa only [iidScore, smul_apply, inner_smul_right] using hi

end DQMDensityModel
end FormalDP
end

end

section

/-! Pointwise DQM of the actual kernel law. This interface requires no DQM at
other parameters and is suitable for prior-support-only van Trees assumptions. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace FormalDP
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The nonnegative density obtained by squaring an L² representative. -/
def l2SquareDensity (f : Lp ℝ 2 μ) (x : X) : ℝ≥0 := ⟨(f x)^2, sq_nonneg _⟩

theorem l2SquareDensity_aemeasurable (f : Lp ℝ 2 μ) : AEMeasurable (l2SquareDensity f) μ :=
  aemeasurable_coe_nnreal_real_iff.mp ((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2)

/-- DQM at one parameter, tied to local actual probability laws and the given score.
Square-root representatives are nonnegative locally. No derivative is requested at
any parameter other than θ. -/
structure KernelDQMAt (μ : Measure X) (K : Kernel (E p) X) (g : X → E p) (θ : E p) where
  sqrtMap : E p → Lp ℝ 2 μ
  derivative : E p →L[ℝ] Lp ℝ 2 μ
  law : ∀ᶠ t in 𝓝 θ, K t = μ.withDensity (fun x => (l2SquareDensity (sqrtMap t) x : ℝ≥0∞))
  nonnegative : ∀ᶠ t in 𝓝 θ, ∀ᵐ x ∂μ, 0 ≤ sqrtMap t x
  dqm : HasFDerivAt sqrtMap derivative θ
  derivative_eq : ∀ h, derivative h =ᵐ[μ] fun x => (1 / 2 : ℝ) * ⟪g x, h⟫ * sqrtMap θ x

/-- Integrating a bounded test under the squared-root law is its L¹ pairing. -/
theorem boundedTest_l2SquareDensity (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (f : Lp ℝ 2 μ) :
    boundedTestL1 φ hφ C hC (l2MultiplyL1 f f) =
      ∫ x, φ x ∂μ.withDensity (fun x => (l2SquareDensity f x : ℝ≥0∞)) := by
  rw [boundedTestL1_apply, integral_withDensity_eq_integral_smul₀ (l2SquareDensity_aemeasurable f)]
  apply integral_congr_ae
  filter_upwards [l2MultiplyL1_coe f f] with x hx
  change φ x * l2MultiplyL1 f f x = (f x)^2 * φ x
  rw [hx]
  ring

namespace KernelDQMAt
variable {K : Kernel (E p) X} {g : X → E p} {θ : E p}
    (D : KernelDQMAt μ K g θ)

/-- Pointwise DQM depends only on the kernel in a neighborhood of its basepoint. -/
def congrKernel {K' : Kernel (E p) X} (hK : K' =ᶠ[𝓝 θ] K) : KernelDQMAt μ K' g θ where
  sqrtMap := D.sqrtMap
  derivative := D.derivative
  law := by
    filter_upwards [hK, D.law] with t ht hl
    exact ht.trans hl
  nonnegative := D.nonnegative
  dqm := D.dqm
  derivative_eq := D.derivative_eq

/-- Arbitrary changes away from a neighborhood preserve the existential DQM witness. -/
theorem nonempty_congrKernel {K' : Kernel (E p) X} (hK : K' =ᶠ[𝓝 θ] K) :
    Nonempty (KernelDQMAt μ K' g θ) ↔ Nonempty (KernelDQMAt μ K g θ) := by
  constructor
  · rintro ⟨D'⟩
    exact ⟨D'.congrKernel hK.symm⟩
  · rintro ⟨D'⟩
    exact ⟨D'.congrKernel hK⟩

include D

/-- The pointwise witness has the usual little-o L² square-root remainder. -/
theorem remainder_isLittleO :
    (fun h => D.sqrtMap (θ + h) - D.sqrtMap θ - D.derivative h) =o[𝓝 0]
      (fun h : E p => h) :=
  hasFDerivAt_iff_isLittleO_nhds_zero.mp D.dqm

/-- Pointwise DQM also supplies continuity of bounded expectations at the same point. -/
theorem boundedExpectation_continuousAt
    (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    ContinuousAt (fun t => ∫ x, φ x ∂K t) θ := by
  have hd := l2MultiplyL1.hasFDerivAt_of_bilinear D.dqm D.dqm
  apply ((boundedTestL1 φ hφ C hC).hasFDerivAt.comp θ hd).continuousAt.congr_of_eventuallyEq
  filter_upwards [D.law] with t ht
  rw [ht]
  exact (boundedTest_l2SquareDensity φ hφ C hC (D.sqrtMap t)).symm

/-- Bounded test expectations have the actual score derivative under pointwise DQM. -/
theorem boundedExpectation_hasLineDerivAt
    (φ : X → ℝ) (hφ : AEStronglyMeasurable φ μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)
    (b : E p) : HasLineDerivAt ℝ (fun t => ∫ x, φ x ∂K t)
      (∫ x, φ x * ⟪g x, b⟫ ∂K θ) θ b := by
  let L := boundedTestL1 φ hφ C hC
  have hd := l2MultiplyL1.hasFDerivAt_of_bilinear D.dqm D.dqm
  have he := (L.hasFDerivAt.comp θ hd).hasLineDerivAt b
  have hf : (fun t => ∫ x, φ x ∂K t) =ᶠ[𝓝 θ]
      (fun t => L (l2MultiplyL1 (D.sqrtMap t) (D.sqrtMap t))) := by
    filter_upwards [D.law] with t ht
    rw [ht]
    exact (boundedTest_l2SquareDensity φ hφ C hC (D.sqrtMap t)).symm
  have he' := he.congr_of_eventuallyEq hf
  convert! he' using 1
  change (∫ x, φ x * ⟪g x, b⟫ ∂K θ) = boundedTestL1 φ hφ C hC
    (l2MultiplyL1 (D.sqrtMap θ) (D.derivative b) +
      l2MultiplyL1 (D.derivative b) (D.sqrtMap θ))
  rw [D.law.self_of_nhds, integral_withDensity_eq_integral_smul₀
    (l2SquareDensity_aemeasurable (D.sqrtMap θ)), boundedTestL1_apply]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (l2MultiplyL1 (D.sqrtMap θ) (D.derivative b))
      (l2MultiplyL1 (D.derivative b) (D.sqrtMap θ)),
    l2MultiplyL1_coe (D.sqrtMap θ) (D.derivative b),
    l2MultiplyL1_coe (D.derivative b) (D.sqrtMap θ), D.derivative_eq b] with x hadd hp hq hd
  change (D.sqrtMap θ x)^2 * (φ x * ⟪g x, b⟫) = φ x *
    (l2MultiplyL1 (D.sqrtMap θ) (D.derivative b) +
      l2MultiplyL1 (D.derivative b) (D.sqrtMap θ) : Lp ℝ 1 μ) x
  rw [hadd]
  simp only [Pi.add_apply, hp, hq, hd]
  ring
end KernelDQMAt
end FormalDP
end

end

section

/-! Intrinsic measurability of DQM Fisher information, independent of score versions.
Manuscript: measurable normalized information in `subsec:matrix-local-lower`. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Actual Fisher information is four times the Gram operator of the square-root tangent. -/
theorem fisherInformation_eq_derivative_gram (θ : U) :
    fisherInformation (M.score θ) = (4 : ℝ) • gram (M.derivative θ) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp [gram_selfAdjoint])
  intro h
  simp only [smul_apply, inner_smul_right, gram_inner,
    real_inner_self_eq_norm_sq, M.derivative_norm_sq]
  ring

/-- Directional Fisher information is measurable without any continuity of the derivative
or joint measurability assumption on the chosen score representatives. -/
theorem fisherInformation_quadratic_measurable (h : E p) :
    Measurable (fun θ : U => ⟪h, fisherInformation (M.score θ) h⟫) := by
  borelize ↥(Lp ℝ 2 μ)
  have hm := (measurable_fderiv_apply_const ℝ M.sqrtDensityMap h).norm.pow_const 2
  have he (θ : U) : ⟪h, fisherInformation (M.score θ) h⟫ =
      4 * ‖fderiv ℝ M.sqrtDensityMap θ.val h‖^2 := by
    rw [M.fderiv_eq θ, M.derivative_norm_sq]
    ring
  simp_rw [he]
  exact measurable_const.mul (hm.comp measurable_subtypeVal)

/-- Polarization recovers every measurable Fisher matrix coordinate from directional forms. -/
theorem fisherInformation_matrix_measurable (i j : Fin p) :
    Measurable (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)) i j) := by
  let a := EuclideanSpace.basisFun (Fin p) ℝ i
  let b := EuclideanSpace.basisFun (Fin p) ℝ j
  have he (θ : U) : operatorMatrix p (fisherInformation (M.score θ)) i j =
      (⟪a + b, fisherInformation (M.score θ) (a + b)⟫ -
        ⟪a, fisherInformation (M.score θ) a⟫ -
        ⟪b, fisherInformation (M.score θ) b⟫) / 2 := by
    have hsym : ⟪b, fisherInformation (M.score θ) a⟫ =
        ⟪a, fisherInformation (M.score θ) b⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, fisherInformation_selfAdjoint, real_inner_comm]
    rw [operatorMatrix_apply]
    change ⟪a, fisherInformation (M.score θ) b⟫ = _
    simp only [map_add, inner_add_left, inner_add_right, hsym]
    ring
  simp_rw [he]
  exact (((M.fisherInformation_quadratic_measurable (a + b)).sub
    (M.fisherInformation_quadratic_measurable a)).sub
    (M.fisherInformation_quadratic_measurable b)).div_const 2

/-- Every open-domain DQM model has a strongly measurable actual Fisher operator field. -/
theorem fisherInformation_stronglyMeasurable :
    StronglyMeasurable (fun θ : U => fisherInformation (M.score θ)) := by
  borelize (E p →L[ℝ] E p)
  letI : MeasurableSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (MeasurableSpace (Fin p → Fin p → ℝ))
  letI : BorelSpace (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (BorelSpace (Fin p → Fin p → ℝ))
  have hm : Measurable (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      M.fisherInformation_matrix_measurable i j
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    ((operatorMatrix p).symm.continuous.measurable.comp hm).stronglyMeasurable

/-- Anchor extension preserves intrinsic Fisher measurability, even for nonmeasurable
choices of the original jointly indexed score representatives. -/
theorem extendedScore_fisher_stronglyMeasurable (θ₀ : U) :
    StronglyMeasurable (fun θ => fisherInformation (M.extendedScore θ₀ θ)) :=
  M.fisherInformation_stronglyMeasurable.comp_measurable
    (domainRetraction_measurable M.open_domain.measurableSet θ₀)
end FormalDP.DQMDensityModel
end

end
