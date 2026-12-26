import FormalDP.Statistics.VanTrees.Moments
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Fisher information from the log-density gradient

Assumption 1 uses the second moment of the log score. The internal
construction uses the gradient energy of the density. These agree also
when the density can vanish. Use a constant evaluation point for a
likelihood and the identity evaluation point for a prior.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter
variable {p : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Finiteness of the diagonal entries of a second moment. -/
def FiniteFisher (μ : Measure Y) (s : Y → E p) : Prop :=
  ∀ i, Integrable (fun y => (s y i)^2) μ

/-- The information operator given by the actual componentwise moments.
Used on parameter sets where the diagonal entries are finite. -/
def scoreInformation (μ : Measure Y) (s : Y → E p) : E p →L[ℝ] E p :=
  (operatorMatrix p).symm (fun i j => ∫ y, s y i * s y j ∂μ)

theorem scoreInformation_apply (μ : Measure Y) (s : Y → E p) (i j : Fin p) :
    operatorMatrix p (scoreInformation μ s) i j = ∫ y, s y i * s y j ∂μ := by
  exact congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i j)
    ((operatorMatrix p).apply_symm_apply (fun i j => ∫ y, s y i * s y j ∂μ))

theorem fisher_eq_scoreInformation {μ : Measure Y} (s : Score μ p) {f : Y → E p}
    (h : s.toFun =ᵐ[μ] f) : fisherInformation s = scoreInformation μ f := by
  apply (operatorMatrix p).injective
  ext i j
  rw [← secondMoment_score, secondMoment_matrix_apply, scoreInformation_apply]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- Conditional score projections can be stated on any realization
of the observed law. The observation map need not be injective. -/
theorem fisher_eq_scoreInformation_of_measurePreserving
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure Y} (s : Score μ p) {g : Ω → Y} (hg : MeasurePreserving g P μ)
    {u : Ω → E p} (he : s.toFun ∘ g =ᵐ[P] u) :
    fisherInformation s = scoreInformation P u := by
  rw [← secondMoment_score, ← secondMoment_comp_measurePreserving _ _ _ hg]
  apply (operatorMatrix p).injective
  ext i j
  rw [secondMoment_matrix_apply, scoreInformation_apply]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

/-- The score projection identity identifies a version on the output
space itself. The proposed version need only be measurable up to a
null set, and its moment conditions follow from the identity. -/
theorem kernelScore_eq_of_ae_projection
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K]
    {t : Y → E p} (ht : AEMeasurable t (μ.bind K))
    (he : let R := μ ⊗ₘ K
          t ∘ Prod.snd =ᵐ[R] R[s.toFun ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]) :
    t =ᵐ[μ.bind K] (kernelScore s K).toFun := by
  let R := μ ⊗ₘ K
  have hm : R.map Prod.snd = μ.bind K := Measure.snd_compProd _ _
  have hh : t =ᵐ[R.map Prod.snd] ht.mk t := by rw [hm]; exact ht.ae_eq_mk
  rw (occs := .pos [1]) [← hm]
  refine hh.trans ?_
  apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun
    ht.measurable_mk (kernelScore_stronglyMeasurable s K).measurable)).mpr
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hh, he] with z hz htz
  exact hz.symm.trans (htz.trans (congrFun (kernelScore_comp_snd s K) z).symm)

/-- Pull a channel score back to any joint sample with the same
input-output law. This is the original conditional expectation formula. -/
theorem kernelScore_joint_information
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K]
    (x : Ω → X) (g : Ω → Y)
    (h : MeasurePreserving (fun w => (x w, g w)) P (μ ⊗ₘ K)) :
    fisherInformation (kernelScore s K) =
      scoreInformation P (P[s.toFun ∘ x | MeasurableSpace.comap g ‹MeasurableSpace Y›]) := by
  have hg : MeasurePreserving g P (K ∘ₘ μ) :=
    (show MeasurePreserving Prod.snd (μ ⊗ₘ K) (K ∘ₘ μ) from
      ⟨measurable_snd, Measure.snd_compProd _ _⟩).comp h
  apply fisher_eq_scoreInformation_of_measurePreserving _ hg
  have he := condExp_comp_measurePreserving h measurable_snd.comap_le
    ((jointScore s K).memLp.integrable (by norm_num))
  rw [MeasurableSpace.comap_comp] at he
  refine Filter.EventuallyEq.trans ?_ he
  exact Filter.Eventually.of_forall fun w => congrFun (kernelScore_comp_snd s K) (x w, g w)

/-- The input and output coordinates themselves are a realization. -/
theorem kernelScore_information
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K] :
    fisherInformation (kernelScore s K) =
      scoreInformation (μ ⊗ₘ K) ((μ ⊗ₘ K)[s.toFun ∘ Prod.fst |
        MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›]) :=
  kernelScore_joint_information s K Prod.fst Prod.snd (MeasurePreserving.id _)

/-- Relabeling the output of a channel preserves its Fisher information
if the old label is recoverable almost surely under the output law. -/
theorem kernelScore_fisher_of_readout_ae
    {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (s : Score μ p) (K : Kernel X Y) [IsMarkovKernel K]
    (L : Kernel X V) [IsMarkovKernel L]
    (r : Y → V) (hr : Measurable r) (t : V → Y) (ht : Measurable t)
    (hl : L = K.map r) (h : ∀ᵐ y ∂μ.bind K, t (r y) = y) :
    fisherInformation (kernelScore s L) = fisherInformation (kernelScore s K) := by
  let R := μ ⊗ₘ K
  have hm : MeasurePreserving (Prod.map id r) R (μ ⊗ₘ L) := by
    refine ⟨measurable_id.prodMap hr, ?_⟩
    rw [hl, Measure.compProd_map hr]
  have he : (Prod.snd : X × Y → Y) =ᵐ[R] t ∘ r ∘ Prod.snd := by
    have hh : ∀ᵐ y ∂R.map Prod.snd, t (r y) = y := by
      rwa [show R.map Prod.snd = μ.bind K from Measure.snd_compProd _ _]
    exact (ae_of_ae_map measurable_snd.aemeasurable hh).mono fun _ hy => hy.symm
  have hc := conditionalScore_eq_of_observation_equiv_ae
    (jointScore s K) measurable_snd (hr.comp measurable_snd) hr ht rfl he
  rw [kernelScore_joint_information (P := R) s L Prod.fst (r ∘ Prod.snd) hm,
    kernelScore_information]
  exact (fisher_eq_scoreInformation
    (conditionalScore (jointScore s K) measurable_snd.comap_le) hc.symm).symm.trans
      (fisher_eq_scoreInformation _ EventuallyEq.rfl)

theorem FiniteFisher.integrable_norm_sq {μ : Measure Y} {s : Y → E p} (h : FiniteFisher μ s) :
    Integrable (fun y => ‖s y‖^2) μ := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact integrable_finsetSum _ fun i _ => h i

variable (ν : Measure Y) (f : Y → E p → ℝ≥0) (t : Y → E p)
    (hm : Measurable (fun y => f y (t y)))
    (hd : ∀ᵐ y ∂ν, DifferentiableAt ℝ (fun x => (f y x : ℝ)) (t y))
local notation "μf" => ν.withDensity (fun y => (f y (t y) : ℝ≥0∞))
local notation "Zf" => fun y => gradient (fun x => Real.log (f y x : ℝ)) (t y)
include hm hd

/-- The gradient quotient version only needs to agree at observations
where the density is positive. -/
theorem density_log_score_ae :
    (fun y => priorLogScore (f y) (t y)) =ᵐ[μf] Zf := by
  apply (ae_withDensity_iff hm.coe_nnreal_ennreal).mpr
  filter_upwards [hd] with y hy hz
  have hn : (f y (t y) : ℝ) ≠ 0 := by exact_mod_cast hz
  have hg : HasGradientAt (fun x => Real.log (f y x : ℝ)) (priorLogScore (f y) (t y)) (t y) := by
    change HasFDerivAt _ (InnerProductSpace.toDual ℝ (E p) (priorLogScore (f y) (t y))) _
    simp only [priorLogScore, map_smulₛₗ, conj_trivial]
    exact hy.hasGradientAt.hasFDerivAt.log hn
  exact hg.gradient.symm

theorem density_log_energy_iff :
    Integrable (fun y => ‖(Zf) y‖^2) μf ↔ Integrable (fun y =>
      ‖gradient (fun x => (f y x : ℝ)) (t y)‖^2 / (f y (t y) : ℝ)) ν := by
  have he : (fun y => ‖priorLogScore (f y) (t y)‖^2) =ᵐ[μf] fun y => ‖(Zf) y‖^2 := by
    filter_upwards [density_log_score_ae ν f t hm hd] with y hy
    rw [hy]
  rw [← integrable_congr he, integrable_withDensity_iff_integrable_coe_smul₀ hm.aemeasurable]
  simp only [smul_eq_mul, priorLogScore_energy]

theorem density_energy_of_finiteFisher (h : FiniteFisher μf (Zf)) :
    Integrable (fun y => ‖gradient (fun x => (f y x : ℝ)) (t y)‖^2 / (f y (t y) : ℝ)) ν :=
  (density_log_energy_iff ν f t hm hd).mp h.integrable_norm_sq

omit hm hd
variable (q : E p → ℝ≥0) (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
include hc

theorem prior_energy_of_finiteFisher (h : FiniteFisher πq (gradient (fun x => Real.log (q x : ℝ)))) :
    Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume :=
  density_energy_of_finiteFisher volume (fun _ => q) id
    (measurable_coe_nnreal_real_iff.mp hc.continuous.measurable)
    (Eventually.of_forall (hc.differentiable (by norm_num))) h

variable [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)

/-- The literal prior information matrix of Assumption 1(vi). -/
theorem c1PriorScore_log_fisher :
    fisherInformation (c1PriorScore q hc hI) =
      scoreInformation πq (gradient (fun x => Real.log (q x : ℝ))) :=
  fisher_eq_scoreInformation _ (density_log_score_ae volume (fun _ => q) id
    (measurable_coe_nnreal_real_iff.mp hc.continuous.measurable)
    (Eventually.of_forall (hc.differentiable (by norm_num))))

end FormalDP
end
