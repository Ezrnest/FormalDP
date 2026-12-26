import FormalDP.Statistics.DensityModels.SmoothExperiment
import FormalDP.Statistics.DensityModels.RegularSubmodel

/-!
# Integrable envelopes for likelihoods and their derivatives

Control the sum of the density and derivative norms on each bounded
parameter set. This estimate passes to products without a common
reference measure or uniform constants across the records. It also
passes to the conditional reference laws outside a single null set,
independent of the parameter.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open Filter
open scoped Topology

variable {p : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {f : E p → X → ℝ}

/-- Integrable local control of a continuously differentiable density.
The reference measure can be infinite. -/
structure HasC1Envelope (ν : Measure X) (f : E p → X → ℝ) : Prop where
  measurable : Measurable (fun z : E p × X => f z.1 z.2)
  smooth : ∀ x, ContDiff ℝ 1 (fun t => f t x)
  bounded : ∀ n : ℕ, ∃ g : X → ℝ, Integrable g ν ∧
    ∀ x, ∀ t : E p, ‖t‖ ≤ n → ‖f t x‖ + ‖fderiv ℝ (fun w => f w x) t‖ ≤ g x

namespace HasC1Envelope

private theorem product_bound {u v : E p → ℝ} {a b : ℝ} {t : E p}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t)
    (ha : ‖u t‖ + ‖fderiv ℝ u t‖ ≤ a) (hb : ‖v t‖ + ‖fderiv ℝ v t‖ ≤ b) :
    ‖u t * v t‖ + ‖fderiv ℝ (fun w => u w * v w) t‖ ≤ a * b := by
  change ‖u t * v t‖ + ‖fderiv ℝ (u*v) t‖ ≤ a * b
  rw [norm_mul, fderiv_mul hu hv]
  refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
  rw [norm_smul, norm_smul]
  refine le_trans ?_ (mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha))
  nlinarith [mul_nonneg (norm_nonneg (fderiv ℝ u t)) (norm_nonneg (fderiv ℝ v t))]

theorem independent {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    {μ : ∀ i, Measure (D i)} [∀ i, SigmaFinite (μ i)] {u : ∀ i, E p → D i → ℝ}
    (h : ∀ i, HasC1Envelope (μ i) (u i)) :
    HasC1Envelope (Measure.pi μ) (fun t x => ∏ i, u i t (x i)) := by
  classical
  have hc (x : ∀ i, D i) (I : Finset ι) :
      ContDiff ℝ 1 (fun t => ∏ i ∈ I, u i t (x i)) := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert i I hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((h i).smooth _).mul ih
  refine ⟨?_,fun x => hc x _,fun n => ?_⟩
  · exact Finset.measurable_prod _ fun i _ => (h i).measurable.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  choose g hi hb using fun i => (h i).bounded n
  refine ⟨fun x => ∏ i, g i (x i), Integrable.fintype_prod_dep hi, fun x t ht => ?_⟩
  suffices hh : ∀ I : Finset ι, ‖∏ i ∈ I, u i t (x i)‖ +
      ‖fderiv ℝ (fun w => ∏ i ∈ I, u i w (x i)) t‖ ≤ ∏ i ∈ I, g i (x i) from hh _
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hI ih =>
    simp only [Finset.prod_insert hI]
    exact product_bound (((h i).smooth _).differentiable one_ne_zero t)
      ((hc x I).differentiable one_ne_zero t) (hb i _ t ht) ih

variable (h : HasC1Envelope ν f)
include h

theorem reweight {μ : Measure X} {c : X → ℝ≥0} (hm : Measurable c)
    (he : μ.withDensity (fun x => (c x : ℝ≥0∞)) = ν) :
    HasC1Envelope μ (fun t x => (c x : ℝ) * f t x) := by
  refine ⟨(hm.coe_nnreal_real.comp measurable_snd).mul h.measurable,
    fun x => contDiff_const.mul (h.smooth x), fun n => ?_⟩
  obtain ⟨g,hi,hb⟩ := h.bounded n
  rw [← he] at hi
  refine ⟨_,(integrable_withDensity_iff_integrable_smul hm).mp hi, fun x t ht => ?_⟩
  rw [norm_mul, fderiv_const_mul ((h.smooth x).differentiable one_ne_zero t),
    norm_smul, Real.norm_of_nonneg (c x).coe_nonneg, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hb x t ht) (c x).coe_nonneg

theorem measurable_derivative (t : E p) :
    Measurable fun x => fderiv ℝ (fun w => f w x) t := by
  have hm := measurable_parameter_gradient f h.measurable (fun _ => t) id
    measurable_const measurable_id (fun x => (h.smooth x).differentiable one_ne_zero t)
  simpa only [Function.comp_def, id_eq, gradient, LinearIsometryEquiv.apply_symm_apply] using!
    (InnerProductSpace.toDual ℝ (E p)).continuous.measurable.comp hm


theorem integral_derivative (t : E p) :
    HasFDerivAt (fun w => ∫ x, f w x ∂ν) (∫ x, fderiv ℝ (fun w => f w x) t ∂ν) t := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖t‖
  obtain ⟨g,hi,hb⟩ := h.bounded n
  have hn' : {w : E p | ‖w‖ < (n : ℝ)} ∈ 𝓝 t :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hn
  have hm (w) : Measurable (f w) := h.measurable.comp measurable_prodMk_left
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun t x => fderiv ℝ (fun w => f w x) t) (bound := g) hn'
  · exact Eventually.of_forall fun w => (hm w).aestronglyMeasurable
  · exact hi.mono' (hm t).aestronglyMeasurable (Eventually.of_forall fun x =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hb x t hn.le))
  · exact (h.measurable_derivative t).aestronglyMeasurable
  · exact Eventually.of_forall fun x w hw =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hb x w (le_of_lt hw))
  · exact hi
  · exact Eventually.of_forall fun x w _ =>
      ((h.smooth x).differentiable one_ne_zero w).hasFDerivAt

theorem integral_smooth : ContDiff ℝ 1 (fun t => ∫ x, f t x ∂ν) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun t => (h.integral_derivative t).differentiableAt,?_⟩
  rw [show fderiv ℝ (fun t => ∫ x, f t x ∂ν) =
    fun t => ∫ x, fderiv ℝ (fun w => f w x) t ∂ν from funext fun t => (h.integral_derivative t).fderiv]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt ‖t‖
  obtain ⟨g,hi,hb⟩ := h.bounded n
  apply continuousAt_of_dominated (bound := g) (μ := ν)
    (F := fun t x => fderiv ℝ (fun w => f w x) t)
  · exact Eventually.of_forall fun w => (h.measurable_derivative w).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with w hw
    exact Eventually.of_forall fun x =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hb x w (le_of_lt hw))
  · exact hi
  · exact Eventually.of_forall fun x => (contDiff_one_iff_fderiv.mp
      (h.smooth x)).2.continuousAt

theorem posterior [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure ν]
    (K : Kernel X Y) [IsMarkovKernel K] :
    ∀ᵐ y ∂ν.bind K, HasC1Envelope ((K†ν) y) f := by
  choose g hi hb using h.bounded
  filter_upwards [ae_all_iff.mpr (fun n => integrable_posterior_ae ν K (hi n))] with y hy
  exact ⟨h.measurable, h.smooth, fun n => ⟨g n, hy n, hb n⟩⟩

theorem integral_gradient (t : E p) :
    HasGradientAt (fun w => ∫ x, f w x ∂ν) (∫ x, gradient (fun w => f w x) t ∂ν) t := by
  let L : StrongDual ℝ (E p) ≃L[ℝ] E p :=
    (InnerProductSpace.toDual ℝ (E p)).symm.toContinuousLinearEquiv
  change HasGradientAt _ (∫ x, L (fderiv ℝ (fun w => f w x) t) ∂ν) t
  rw [L.integral_comp_comm]
  exact (h.integral_derivative t).hasGradientAt

/-- The envelope of a parameterized integral is the integral of the
envelope. The same bound controls the derivative. -/
theorem integral_bound (t : E p) {g : X → ℝ} (hi : Integrable g ν)
    (hb : ∀ x, ‖f t x‖ + ‖fderiv ℝ (fun w => f w x) t‖ ≤ g x) :
    ‖∫ x, f t x ∂ν‖ + ‖fderiv ℝ (fun w => ∫ x, f w x ∂ν) t‖ ≤ ∫ x, g x ∂ν := by
  rw [(h.integral_derivative t).fderiv]
  have hm : Measurable (f t) := h.measurable.comp measurable_prodMk_left
  have hf := hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hb x))
  have hd := hi.mono' (h.measurable_derivative t).aestronglyMeasurable
    (Eventually.of_forall fun x => (le_add_of_nonneg_left (norm_nonneg _)).trans (hb x))
  refine (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)).trans ?_
  rw [← integral_add hf.norm hd.norm]
  exact integral_mono (hf.norm.add hd.norm) hi hb

theorem pullback {μ : Measure Y} {a : Y → X} (ha : MeasurePreserving a μ ν) :
    HasC1Envelope μ (fun t y => f t (a y)) := by
  refine ⟨h.measurable.comp (measurable_fst.prodMk (ha.measurable.comp measurable_snd)),
    fun y => h.smooth (a y),fun n => ?_⟩
  obtain ⟨g,hi,hb⟩ := h.bounded n
  exact ⟨g ∘ a,ha.integrable_comp_of_integrable hi,fun y => hb (a y)⟩

theorem linear {d : ℕ} (L : E d →L[ℝ] E p) :
    HasC1Envelope ν (fun t x => f (L t) x) := by
  refine ⟨h.measurable.comp
    ((L.continuous.measurable.comp measurable_fst).prodMk measurable_snd),
    fun x => (h.smooth x).comp L.contDiff, fun n => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_ge (‖L‖ * (n:ℝ))
  obtain ⟨g,hi,hb⟩ := h.bounded m
  refine ⟨_,hi.mul_const (1+‖L‖),fun x t ht => ?_⟩
  have hu := hb x (L t) ((L.le_opNorm t).trans
    ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans hm))
  have hd := (((h.smooth x).differentiable one_ne_zero (L t)).hasFDerivAt.comp
    t L.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  refine (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1 + ‖L‖))
  nlinarith [mul_nonneg (norm_nonneg (f (L t) x)) (norm_nonneg L),
    norm_nonneg (fderiv ℝ (fun w => f w x) (L t))]

end HasC1Envelope

namespace RegularExperiment
variable {U : Set (E p)} (M : RegularExperiment U X)

def Enveloped : Prop := HasC1Envelope M.ref (fun t x => (M.density t x : ℝ))

theorem independent_enveloped {ι : Type*} [Fintype ι] {D : ι → Type*}
    [∀ i, MeasurableSpace (D i)] (F : ∀ i, RegularExperiment U (D i))
    (hf : ∀ i, (F i).Enveloped) : (independent F).Enveloped := by
  simp only [Enveloped, independent, NNReal.coe_prod]
  exact HasC1Envelope.independent hf

variable {M}

theorem Enveloped.smooth (h : M.Enveloped) : M.Smooth := fun _ _ x =>
  (HasC1Envelope.smooth h x).contDiffAt

theorem Enveloped.normalized (h : M.Enveloped) :
    HasC1Envelope M.ref.toFinite (fun t x => (M.normalized t x : ℝ)) := by
  simp only [RegularExperiment.normalized, NNReal.coe_mul]
  exact HasC1Envelope.reweight h probabilityReferenceWeight_measurable probabilityReferenceWeight_law

theorem Enveloped.withSeed (h : M.Enveloped) (R : Measure Y) [IsProbabilityMeasure R] :
    (M.withSeed R).Enveloped :=
  HasC1Envelope.pullback h (measurePreserving_fst (ν := R))

theorem Enveloped.submodel (h : M.Enveloped) {d : ℕ} {V : Set (E d)}
    (L : E d →L[ℝ] E p) (hL : Set.MapsTo L V U) :
    (M.submodel L hL).Enveloped :=
  HasC1Envelope.linear h L

variable [StandardBorelSpace X]

/-- Assumption 1(vii) from a bound on raw densities and derivatives.
There is one reference and a jointly measurable version, continuously
differentiable for every output on the entire parameter space. The
score projection holds for each parameter of the original set. -/
theorem enveloped_density (h : M.Enveloped) (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ (ν : Measure Y) (q : E p → Y → ℝ≥0),
      IsProbabilityMeasure ν ∧ Measurable (fun z : E p × Y => q z.1 z.2) ∧
      HasC1Envelope ν (fun t y => (q t y : ℝ)) ∧
      ∀ θ ∈ U, ν.withDensity (fun y => (q θ y : ℝ≥0∞)) = (M.law θ).bind K ∧
        (fun z : X × Y => gradient (fun t => Real.log (q t z.2 : ℝ)) θ)
          =ᵐ[M.law θ ⊗ₘ K] (M.law θ ⊗ₘ K)[(M.score θ).toFun ∘ Prod.fst |
            MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›] := by
  classical
  let A := M.samplingDensity h.smooth
  letI : Nonempty X := nonempty_of_isProbabilityMeasure A.ref
  have he : HasC1Envelope A.ref (fun t x => (A.density t x : ℝ)) := h.normalized
  choose g hi hb using he.bounded
  have hh := ae_all_iff.mpr (fun n => integrable_posterior_ae A.ref K (hi n))
  obtain ⟨s,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  let q (t : E p) (y : Y) := if y ∈ s then (0 : ℝ≥0) else A.outputDensity K t y
  have ha : ∀ᵐ y ∂A.ref.bind K, y ∉ s := by simpa [ae_iff] using hz
  have hp (y : Y) (hy : y ∉ s) : ∀ n, Integrable (g n) ((K†A.ref) y) :=
    by_contra fun hh => hy (hs hh)
  have hc (y : Y) (hy : y ∉ s) :
      HasC1Envelope ((K†A.ref) y) (fun t x => (A.density t x : ℝ)) :=
    ⟨he.measurable, he.smooth, fun n => ⟨g n, hp y hy n, hb n⟩⟩
  have hq : Measurable (fun z : E p × Y => q z.1 z.2) :=
    Measurable.ite (measurable_snd hm) measurable_const (A.measurable_outputDensity K)
  refine ⟨A.ref.bind K,q,inferInstance,hq,
    ⟨hq.coe_nnreal_real,?_,?_⟩,fun θ hθ => ⟨?_,?_⟩⟩
  · intro y
    by_cases hys : y ∈ s
    · simp only [q,ite_eq_left hys]; exact contDiff_const
    simp only [q,ite_eq_right hys, A.outputDensity_coe]
    exact (hc y hys).integral_smooth
  · intro n
    refine ⟨_,(integrable_posterior_integral A.ref K (hi n)).norm,fun y t ht => ?_⟩
    by_cases hy : y ∈ s
    · simp [q,hy]
    simp only [q,ite_eq_right hy, A.outputDensity_coe]
    exact ((hc y hy).integral_bound t (hp y hy n) (fun x => hb n x t ht)).trans
      (le_abs_self _)
  · refine (withDensity_congr_ae ?_).trans (A.output_law K hθ)
    filter_upwards [ha] with y hy
    simp [q,hy]
  have hi := (M.score θ).memLp.integrable (by norm_num)
  have hd : A.OutputInterchange K θ := by
    apply (A.output_ac K hθ).ae_le
    filter_upwards [he.posterior K] with y hy
    exact hy.integral_gradient θ
  apply (eq_posterior_iff (M.law θ) K hi
    (fun y => gradient (fun t => Real.log (q t y : ℝ)) θ)).mp
  filter_upwards [(A.output_ac K hθ).ae_le ha,
    A.hasGradientAt_log_output_of_score K hθ hi (M.normalized_gradient h.smooth θ hθ) hd]
    with y hy hh
  simp only [q, ite_eq_right hy]
  exact hh.gradient

/-- The output density is globally continuously differentiable,
including at the boundary of the given parameter set. -/
theorem enveloped_likelihood (h : M.Enveloped) (K : Kernel X Y) [IsMarkovKernel K] :
    ∃ (ν : Measure Y) (q : E p → Y → ℝ≥0),
      IsProbabilityMeasure ν ∧ Measurable (fun z : E p × Y => q z.1 z.2) ∧
      (∀ y, ContDiff ℝ 1 (fun t => (q t y : ℝ))) ∧
      ∀ θ ∈ U, ν.withDensity (fun y => (q θ y : ℝ≥0∞)) = (M.law θ).bind K ∧
        (fun z : X × Y => gradient (fun t => Real.log (q t z.2 : ℝ)) θ)
          =ᵐ[M.law θ ⊗ₘ K] (M.law θ ⊗ₘ K)[(M.score θ).toFun ∘ Prod.fst |
            MeasurableSpace.comap Prod.snd ‹MeasurableSpace Y›] := by
  obtain ⟨ν,q,hν,hm,he,hs⟩ := enveloped_density h K
  exact ⟨ν,q,hν,hm,he.smooth,hs⟩

end RegularExperiment
end FormalDP
end
