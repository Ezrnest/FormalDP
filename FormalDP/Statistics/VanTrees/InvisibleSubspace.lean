import FormalDP.Statistics.VanTrees.Integration
import FormalDP.Statistics.VanTrees.CosineProduct

/-!
# Directions invisible to an experiment

A kernel invariant under translation along a subspace has a Bayes
risk contribution from each missing direction. No derivative in the
remaining directions is needed. This permits conditioning on arbitrary
random designs and even on all the additive noise.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace InvisibleSubspace

variable {p : ℕ} {Y : Type*} [MeasurableSpace Y]
    (K : Kernel (E p) Y) [IsMarkovKernel K] (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
local notation "πq" => Measure.withDensity volume (fun θ => (q θ : ℝ≥0∞))
local notation "rπ" => c1PriorScore q hc hI

/-- A directional integration by parts identity for arbitrary square
integrable observation tests, including non-dominated observations. -/
theorem orthogonal {b : E p} (h : ∀ θ (t : ℝ), K (θ + t • b) = K θ)
    (φ : Y → ℝ) (hi : MemLp (fun z : E p × Y => φ z.2) 2 (πq ⊗ₘ K)) :
    (∫ z, φ z.2 * ⟪(rπ).toFun z.1,b⟫ ∂(πq ⊗ₘ K)) = 0 := by
  let F (θ : E p) := ∫ y, φ y ∂K θ
  let G (θ : E p) := F θ * ⟪(rπ).toFun θ,b⟫
  have hq := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have hr : MemLp (fun z : E p × Y => ⟪(rπ).toFun z.1,b⟫) 2 (πq ⊗ₘ K) :=
    ((rπ).memLp.inner_const b).comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hj := integrable_product_of_memLp_two hi hr
  have hF : Integrable F πq := (hi.integrable (by norm_num)).integral_compProd
  have hG : Integrable G πq := by
    have hz : Integrable (fun θ => ∫ y, φ y * ⟪(rπ).toFun θ,b⟫ ∂K θ) πq :=
      hj.integral_compProd
    simp_rw [integral_mul_const] at hz
    exact hz
  have hw : Integrable (fun θ => (q θ : ℝ) * F θ) :=
    (integrable_withDensity_iff_integrable_coe_smul₀ hq.aemeasurable).mp hF
  have hd : Integrable (fun θ => (q θ : ℝ) * G θ) :=
    (integrable_withDensity_iff_integrable_coe_smul₀ hq.aemeasurable).mp hG
  have hder (θ) : HasLineDerivAt ℝ (fun x => (q x : ℝ) * F x)
      ((q θ : ℝ) * G θ) θ b := by
    have hu : HasLineDerivAt ℝ (fun x => (q x : ℝ)) ((q θ : ℝ) * ⟪(rπ).toFun θ,b⟫) θ b :=
      prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc) θ b
    unfold HasLineDerivAt at *
    have hv (t : ℝ) : F (θ + t • b) = F θ := by unfold F; rw [h]
    simp_rw [hv]
    convert! hu.mul_const (F θ) using 1
    unfold G
    ring
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (E p))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ => 1) (f' := fun _ => 0) (v := b)
    (g := fun θ => (q θ : ℝ) * F θ) (g' := fun θ => (q θ : ℝ) * G θ)
    (hw.const_mul 0) (hd.const_mul 1) (hw.const_mul 1)
    (fun θ _ => hasDerivAt_const _ _) (fun θ _ => hder θ)
  rw [Measure.integral_compProd hj, integral_withDensity_eq_integral_smul₀ hq.aemeasurable]
  simp_rw [integral_mul_const]
  change (∫ θ, (q θ : ℝ) * G θ) = 0
  change (∫ θ, 1 * ((q θ : ℝ) * G θ)) = - ∫ θ, 0 * ((q θ : ℝ) * F θ) at he
  simpa only [one_mul, zero_mul, integral_zero, neg_zero] using he

theorem error_pairing {b : E p} (h : ∀ θ (t : ℝ), K (θ + t • b) = K θ)
    (hcompact : HasCompactSupport (fun θ => (q θ : ℝ)))
    (T : Y → E p) (hi : MemLp (fun z : E p × Y => T z.2 - z.1) 2 (πq ⊗ₘ K)) :
    (∫ z, ⟪T z.2 - z.1,b⟫ * ⟪(rπ).toFun z.1,b⟫ ∂(πq ⊗ₘ K)) = ‖b‖^2 := by
  have hq := measurable_coe_nnreal_real_iff.mp hc.continuous.measurable
  have hp := compactPrior_parameter_memLp q hq hcompact
  have hp' : MemLp (fun z : E p × Y => z.1) 2 (πq ⊗ₘ K) :=
    hp.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hu : MemLp (fun z : E p × Y => T z.2) 2 (πq ⊗ₘ K) := by
    simpa [Pi.add_def] using hi.add hp'
  have hr : MemLp (fun z : E p × Y => ⟪(rπ).toFun z.1,b⟫) 2 (πq ⊗ₘ K) :=
    ((rπ).memLp.inner_const b).comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hw := integrable_product_of_memLp_two (hp'.neg.inner_const (𝕜 := ℝ) b) hr
  simp only [Pi.neg_apply] at hw
  simp_rw [sub_eq_add_neg,inner_add_left,add_mul]
  rw [integral_add (integrable_product_of_memLp_two (hu.inner_const b) hr) hw,
    orthogonal K q hc hI h (fun y => ⟪T y,b⟫) (hu.inner_const b),zero_add,
    Measure.integral_compProd hw]
  simp only [integral_const,probReal_univ,one_smul]
  exact (prior_neg_parameter_score_moment q hq (rπ) hp
    (prior_gradient_lineDeriv q _ (priorLogScore_hasGradient q hc)) b b).trans
    (real_inner_self_eq_norm_sq _)

private theorem score_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {J : ℝ} (hJ : 0 < J)
    (hu : (∫ x, f x * g x ∂μ) = 1) (hv : (∫ x, (g x)^2 ∂μ) ≤ J) :
    1 / J ≤ ∫ x, (f x)^2 ∂μ := by
  have hw : (∫ x, 2 * (f x * g x) - J⁻¹ * (g x)^2 ∂μ) ≤
      ∫ x, J * (f x)^2 ∂μ := by
    refine integral_mono (((integrable_product_of_memLp_two hf hg).const_mul _).sub
      (hg.integrable_sq.const_mul _)) (hf.integrable_sq.const_mul _) ?_
    intro x
    dsimp
    rw [← div_eq_inv_mul,sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hJ]
    nlinarith [sq_nonneg (J * f x - g x)]
  rw [integral_sub ((integrable_product_of_memLp_two hf hg).const_mul _) (hg.integrable_sq.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,hu] at hw
  have hx := mul_le_mul_of_nonneg_left hv (inv_pos.mpr hJ).le
  rw [inv_mul_cancel₀ hJ.ne'] at hx
  rw [div_le_iff₀ hJ]
  linarith

theorem direction {b : E p} (hb : ‖b‖ = 1) (h : ∀ θ (t : ℝ), K (θ + t • b) = K θ)
    (hcompact : HasCompactSupport (fun θ => (q θ : ℝ))) {J : ℝ} (hJ : 0 < J)
    (hv : ⟪b, fisherInformation (rπ) b⟫ ≤ J)
    (T : Y → E p) (hi : MemLp (fun z : E p × Y => T z.2 - z.1) 2 (πq ⊗ₘ K)) :
    1 / J ≤ ∫ z, ⟪T z.2 - z.1,b⟫^2 ∂(πq ⊗ₘ K) := by
  have hr : MemLp (fun z : E p × Y => ⟪(rπ).toFun z.1,b⟫) 2 (πq ⊗ₘ K) :=
    ((rπ).memLp.inner_const b).comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd _ _⟩
  apply score_bound (hi.inner_const b) hr hJ
  · rw [error_pairing K q hc hI h hcompact T hi,hb,one_pow]
  · rw [Measure.integral_compProd hr.integrable_sq]
    simpa only [integral_const,probReal_univ,one_smul,← fisherInformation_quadratic] using hv

/-- Bayes risk under any compact prior with information bounded by J
in the directions that leave all observations unchanged. -/
theorem subspace (V : Submodule ℝ (E p)) (h : ∀ θ, ∀ b ∈ V, K (θ + b) = K θ)
    (hcompact : HasCompactSupport (fun θ => (q θ : ℝ))) {J : ℝ} (hJ : 0 < J)
    (hv : ∀ b ∈ V, ‖b‖ = 1 → ⟪b, fisherInformation (rπ) b⟫ ≤ J)
    (T : Y → E p) (hT : Measurable T) :
    ENNReal.ofReal ((Module.finrank ℝ V : ℝ) / J) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂K θ ∂πq := by
  let e (z : E p × Y) := T z.2 - z.1
  have he : Measurable e := (hT.comp measurable_snd).sub measurable_fst
  rw [← Measure.lintegral_compProd (he.norm.pow_const 2).ennreal_ofReal]
  by_cases hi : MemLp e 2 (πq ⊗ₘ K)
  · let u := stdOrthonormalBasis ℝ V
    let B := V.subtypeₗᵢ ∘ u
    have hu : Orthonormal ℝ B := u.orthonormal.comp_linearIsometry _
    rw [← ofReal_integral_eq_lintegral_ofReal hi.norm.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ∑ _ : Fin (Module.finrank ℝ V), 1/J := by simp [div_eq_mul_inv]
      _ ≤ ∑ i, ∫ z, ⟪e z,B i⟫^2 ∂(πq ⊗ₘ K) :=
        Finset.sum_le_sum fun i _ => direction K q hc hI (hu.1 i)
          (fun θ t => h θ _ (V.smul_mem t (u i).property)) hcompact hJ
          (hv _ (u i).property (hu.1 i)) T hi
      _ ≤ _ := by
        have hsq i := (hi.inner_const (𝕜 := ℝ) (B i)).integrable_sq
        rw [← integral_finsetSum _ (fun i _ => hsq i)]
        refine integral_mono (integrable_finsetSum _ (fun i _ => hsq i)) hi.norm.integrable_sq ?_
        intro z
        simpa [Real.norm_eq_abs,sq_abs,real_inner_comm (e z)] using
          hu.sum_inner_products_le (s := Finset.univ) (e z)
  · have hinf : (∫⁻ z, ENNReal.ofReal (‖e z‖^2) ∂(πq ⊗ₘ K)) = ∞ := by
      by_contra hh
      apply hi
      exact (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr
        ((lintegral_ofReal_ne_top_iff_integrable (he.aestronglyMeasurable.norm.pow 2)
          (Filter.Eventually.of_forall fun z => sq_nonneg ‖e z‖)).mp hh)
    rw [hinf]
    exact le_top

/-- One common prior for every invisible subspace of a given dimension. -/
theorem cube (V : Submodule ℝ (E p)) (h : ∀ θ, ∀ b ∈ V, K (θ + b) = K θ)
    {a : ℝ} (ha : 0 < a) (T : Y → E p) (hT : Measurable T) :
    ENNReal.ofReal ((Module.finrank ℝ V : ℝ) / CosinePrior.information a) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂K θ ∂CosinePrior.prior p a := by
  haveI := CosinePrior.probability p ha
  apply subspace K _ (CosinePrior.density_c1 p ha) (CosinePrior.energy p ha) V h
    (CosinePrior.compact p ha) (CosinePrior.information_pos ha) _ T hT
  intro b _ hb
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  have hx := CosinePrior.fisher p ha
  rw [← hid,← map_smul] at hx
  rw [(operatorMatrix p).injective hx,smul_apply,
    ContinuousLinearMap.id_apply,real_inner_smul_right,real_inner_self_eq_norm_sq,hb,one_pow,mul_one]

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) (f : E p → Ω → X)
    (hf : Measurable (Function.uncurry f))
    (L : Kernel X Y) [IsMarkovKernel L] (T : Y → E p) (hT : Measurable T)

include ha hf hT

set_option maxHeartbeats 1200000 in
/-- Average the conditional bounds before taking the worst parameter.
The invisible subspace can depend on the seed. No measurable choice
of bases is needed. -/
theorem mixture (V : Ω → Submodule ℝ (E p))
    (h : ∀ᵐ ω ∂μ, ∀ θ, ∀ b ∈ V ω, f (θ + b) ω = f θ ω) :
    (∫⁻ ω, ENNReal.ofReal ((Module.finrank ℝ (V ω) : ℝ) / CosinePrior.information a) ∂μ) ≤
      ⨆ θ ∈ CosinePrior.cube p a, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂(μ.map (f θ)).bind L := by
  let R (θ : E p) (x : X) := ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂L x
  have hm : Measurable (Function.uncurry R) := by
    let H (z : E p × X) (y : Y) := ENNReal.ofReal (‖T y - z.1‖^2)
    have hu : Measurable (Function.uncurry H) := by unfold H Function.uncurry; fun_prop
    unfold Function.uncurry R
    simpa only [H, Kernel.comap_apply] using
      hu.lintegral_kernel_prod_right (κ := L.comap Prod.snd measurable_snd)
  let G (θ : E p) (ω : Ω) := R θ (f θ ω)
  have hg : Measurable (Function.uncurry G) := by
    unfold Function.uncurry G
    simpa only [Function.comp_def, Function.uncurry] using hm.comp (measurable_fst.prodMk hf)
  haveI := CosinePrior.probability p ha
  refine le_trans (b := ∫⁻ ω, ∫⁻ θ, G θ ω ∂CosinePrior.prior p a ∂μ) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [h] with ω hω
    have hfω : Measurable (fun θ => f θ ω) := by
      simpa only [Function.comp_def, Function.uncurry] using
        hf.comp (measurable_prodMk_right (y := ω) (α := E p))
    let Kω := L.comap (fun θ => f θ ω) hfω
    haveI : IsMarkovKernel Kω := Kernel.IsMarkovKernel.comap L hfω
    have hK : ∀ θ, ∀ b ∈ V ω, Kω (θ + b) = Kω θ := by
      intro θ b hb
      exact congrArg (fun x => L x) (hω θ b hb)
    exact cube Kω (V ω) hK ha T hT
  rw [← lintegral_lintegral_swap hg.aemeasurable]
  refine le_trans (lintegral_mono_ae (g := fun _ => ⨆ θ ∈ CosinePrior.cube p a,
    ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂(μ.map (f θ)).bind L) ?_) (by simp)
  filter_upwards [prior_ae_mem_of_tsupport_subset _ (CosinePrior.measurable_density p ha)
    (CosinePrior.support p ha)] with θ hθ
  refine le_iSup_of_le θ (le_iSup_of_le hθ ?_)
  rw [Measure.lintegral_bind L.aemeasurable (by fun_prop)]
  change _ ≤ ∫⁻ x, R θ x ∂μ.map (f θ)
  have hm' : Measurable (R θ) := by
    simpa only [Function.uncurry, Function.comp_def] using hm.comp (measurable_prodMk_left (x := θ) (β := X))
  rw [lintegral_map hm' (show Measurable (f θ) from hf.comp (measurable_prodMk_left (x := θ)))]

/-- At most n scalar linear measurements in any fixed seed leave at
least p − n dimensions unobserved, even with no measurement noise. -/
theorem measurements {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (A : Ω → E p →ₗ[ℝ] F) (h : ∀ᵐ ω ∂μ, ∀ θ b, A ω b = 0 → f (θ + b) ω = f θ ω) :
    ENNReal.ofReal (((p - Module.finrank ℝ F : ℕ) : ℝ) / CosinePrior.information a) ≤
      ⨆ θ ∈ CosinePrior.cube p a, ∫⁻ y, ENNReal.ofReal (‖T y - θ‖^2) ∂(μ.map (f θ)).bind L := by
  refine le_trans ?_ (mixture μ ha f hf L T hT (fun ω => LinearMap.ker (A ω)) h)
  conv_lhs => rw [← mul_one (ENNReal.ofReal _),← measure_univ (μ := μ),← lintegral_const]
  apply lintegral_mono
  intro ω
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (CosinePrior.information_pos ha).le
  apply Nat.cast_le.mpr
  have he := (A ω).finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace,Fintype.card_fin] at he
  have hu := (LinearMap.range (A ω)).finrank_le
  omega

end InvisibleSubspace
end FormalDP
end
