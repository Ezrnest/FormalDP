import FormalDP.Statistics.DQM.Comparison.HellingerComparison
import FormalDP.Statistics.DQM.Experiments.ProductKernel
import FormalDP.Statistics.DQM.Basic

/-!
# Statistics / DQM / Comparison / SmoothComparison

Bounded scores generate smooth comparison models that approximate a DQM experiment.
-/

section

/-! Actual scores of bounded affine square-root experiments on their open
positivity domain. This connects the constructed sampling comparison family
to the existing DQM and Fisher interfaces. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology NNReal ENNReal
namespace FormalDP
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Actual score candidate, including the derivative of the normalization. -/
def affineScoreVector (A : E p →L[ℝ] H) (t : X → E p) (θ : E p) (x : X) : E p :=
  (1 + (1 / 2 : ℝ) * ⟪t x, θ⟫)⁻¹ • t x -
    (2 / (1 + ‖A θ‖ ^ 2)) • A.adjoint (A θ)

theorem affineScoreVector_measurable (A : E p →L[ℝ] H) (t : X → E p)
    (ht : Measurable t) (θ : E p) : Measurable (affineScoreVector A t θ) :=
  (((measurable_const.fun_add (measurable_const.fun_mul
    (ht.inner (𝕜 := ℝ) measurable_const))).fun_inv).fun_smul ht).fun_sub measurable_const

omit [MeasurableSpace X] in
/-- The affine likelihood factor stays uniformly away from zero on the local domain. -/
theorem affineScore_denominator_lower (t : X → E p) (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B)
    (θ : E p) (x : X) :
    1 - (B / 2) * ‖θ‖ ≤ 1 + (1 / 2 : ℝ) * ⟪t x, θ⟫ := by
  have h := (abs_real_inner_le_norm (t x) θ).trans
    (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg θ))
  nlinarith [neg_abs_le ⟪t x, θ⟫]

omit [MeasurableSpace X] in
/-- A finite bound for every observation, so square integrability follows under
any probability law, without a positive lower bound on the base density. -/
theorem affineScoreVector_norm_le (A : E p →L[ℝ] H) (t : X → E p)
    (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B) (θ : affineRootDomain (V := E p) (B / 2)) (x : X) :
    ‖affineScoreVector A t θ.val x‖ ≤
      (1 - (B / 2) * ‖θ.val‖)⁻¹ * B +
        ‖(2 / (1 + ‖A θ.val‖ ^ 2)) • A.adjoint (A θ.val)‖ := by
  have hδ : 0 < 1 - (B / 2) * ‖θ.val‖ := sub_pos.mpr θ.property
  have hl := affineScore_denominator_lower t B hB θ.val x
  have hd : 0 < 1 + (1 / 2 : ℝ) * ⟪t x, θ.val⟫ := hδ.trans_le hl
  apply (norm_sub_le _ _).trans
  apply add_le_add _ le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  exact (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hl) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hB x) (inv_nonneg.mpr hδ.le))

theorem affineScoreVector_memLp (A : E p →L[ℝ] H) (t : X → E p)
    (ht : Measurable t) (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B)
    (θ : affineRootDomain (V := E p) (B / 2)) (P : Measure X) [IsProbabilityMeasure P] :
    MemLp (affineScoreVector A t θ.val) 2 P :=
  MemLp.of_bound (affineScoreVector_measurable A t ht θ.val).aestronglyMeasurable _
    (Eventually.of_forall (affineScoreVector_norm_le A t B hB θ))

omit [CompleteSpace H] in
/-- Unit-sphere normalization forces each derivative to be orthogonal to the root. -/
theorem affineRootDerivative_orthogonal (f : H) (A : E p →L[ℝ] H)
    (hf : ‖f‖ ^ 2 = 1) (hA : ∀ h, ⟪f, A h⟫ = 0) (θ h : E p) :
    ⟪affineRoot f A θ, affineRootDerivative f A θ h⟫ = 0 := by
  have hd := (affineRoot_hasFDerivAt f A θ).norm_sq
  have hc : HasFDerivAt (fun z => ‖affineRoot f A z‖ ^ 2) (0 : E p →L[ℝ] ℝ) θ := by
    have he : (fun z => ‖affineRoot f A z‖ ^ 2) = fun _ => (1 : ℝ) :=
      funext (affineRoot_norm_sq f A hf hA)
    rw [he]
    exact hasFDerivAt_const _ _
  have he := congrArg (fun L : E p →L[ℝ] ℝ => L h) (hd.unique hc)
  simp only [two_smul] at he
  change ⟪affineRoot f A θ, affineRootDerivative f A θ h⟫ +
    ⟪affineRoot f A θ, affineRootDerivative f A θ h⟫ = 0 at he
  linarith

/-- The bounded affine tangent gives the explicit pointwise root derivative
under the same dominating measure, including zero-density observations. -/
theorem affineRootDerivative_score_eq (f : Lp ℝ 2 μ) (t : X → E p)
    (ht : Measurable t) (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B)
    (θ : affineRootDomain (V := E p) (B / 2)) (h : E p) :
    let A := boundedRootTangent f t ht B hB
    ⇑(affineRootDerivative f A θ.val h) =ᵐ[μ] fun x =>
      (1 / 2 : ℝ) * ⟪affineScoreVector A t θ.val x, h⟫ * affineRoot f A θ.val x := by
  let A := boundedRootTangent f t ht B hB
  let r := Real.sqrt (1 + ‖A θ.val‖ ^ 2)
  have hr : r ≠ 0 := (affineRoot_normalizer_pos A θ.val).ne'
  have he : affineRootDerivative f A θ.val h =
      r⁻¹ • A h - (r⁻¹ ^ 3 * ⟪A θ.val, A h⟫) • (f + A θ.val) := by
    simp [affineRootDerivative, r, smul_smul]
  change ⇑(affineRootDerivative f A θ.val h) =ᵐ[μ] _
  rw [he]
  filter_upwards [Lp.coeFn_sub (r⁻¹ • A h) ((r⁻¹ ^ 3 * ⟪A θ.val, A h⟫) • (f + A θ.val)),
    Lp.coeFn_smul r⁻¹ (A h), Lp.coeFn_smul (r⁻¹ ^ 3 * ⟪A θ.val, A h⟫) (f + A θ.val),
    Lp.coeFn_add f (A θ.val), Lp.coeFn_smul r⁻¹ (f + A θ.val),
    boundedRootTangent_coe f t ht B hB h, boundedRootTangent_coe f t ht B hB θ.val]
    with x hsub h1 h2 hadd hroot hah hat
  change A h x = (1 / 2 : ℝ) * ⟪t x, h⟫ * f x at hah
  change A θ.val x = (1 / 2 : ℝ) * ⟪t x, θ.val⟫ * f x at hat
  change _ = (1 / 2 : ℝ) * ⟪affineScoreVector A t θ.val x, h⟫ *
    (r⁻¹ • (f + A θ.val) : Lp ℝ 2 μ) x
  rw [hsub, Pi.sub_apply, h1, h2, hroot]
  simp only [Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, hah, hat,
    affineScoreVector, inner_sub_left, real_inner_smul_left]
  rw [A.adjoint_inner_left]
  have hden : 1 + (1 / 2 : ℝ) * ⟪t x, θ.val⟫ ≠ 0 := ne_of_gt
    ((sub_pos.mpr θ.property).trans_le (affineScore_denominator_lower t B hB θ.val x))
  have hr2 : 1 + ‖A θ.val‖ ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [hr2]
  have hden2 : 2 + ⟪t x, θ.val⟫ ≠ 0 := by intro hz; apply hden; linarith
  field_simp [hr, hden2]

/-- The normalization correction centers the actual score under the actual
squared-root probability law, at every parameter in the positivity domain. -/
theorem affineScoreVector_centered (f : Lp ℝ 2 μ) (t : X → E p)
    (ht : Measurable t) (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B)
    (hf : ‖f‖ ^ 2 = 1) (hA : ∀ h, ⟪f, boundedRootTangent f t ht B hB h⟫ = 0)
    (θ : affineRootDomain (V := E p) (B / 2)) :
    (∫ x, affineScoreVector (boundedRootTangent f t ht B hB) t θ.val x
      ∂μ.withDensity (fun x => (affineRootDensity f (boundedRootTangent f t ht B hB) θ.val x : ℝ≥0∞))) = 0 := by
  let A := boundedRootTangent f t ht B hB
  let P := μ.withDensity (fun x => (affineRootDensity f A θ.val x : ℝ≥0∞))
  letI : IsProbabilityMeasure P := affineRootDensity_probability f A hf hA θ.val
  have hi := affineScoreVector_memLp A t ht B hB θ P
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ (hi.integrable (by norm_num))
  intro h
  rw [integral_withDensity_eq_integral_smul₀ (affineRootDensity_aemeasurable f A θ.val)]
  calc
    _ = 2 * ⟪affineRoot f A θ.val, affineRootDerivative f A θ.val h⟫ := by
      rw [L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [affineRootDerivative_score_eq f t ht B hB θ h] with x hx
      change (affineRoot f A θ.val x)^2 * ⟪h, affineScoreVector A t θ.val x⟫ = _
      have hc : ⟪h, affineScoreVector A t θ.val x⟫ = ⟪affineScoreVector A t θ.val x, h⟫ := real_inner_comm _ _
      change affineRootDerivative f A θ.val h x =
        (1 / 2 : ℝ) * ⟪affineScoreVector A t θ.val x, h⟫ * affineRoot f A θ.val x at hx
      rw [hc, Real.inner_apply, hx]
      ring
    _ = 0 := by rw [affineRootDerivative_orthogonal f A hf hA θ.val h, mul_zero]

/-- Fully verified finite second moment and centering of the constructed score. -/
def affineProbabilityScore (f : Lp ℝ 2 μ) (t : X → E p)
    (ht : Measurable t) (B : ℝ) (hB : ∀ x, ‖t x‖ ≤ B)
    (hf : ‖f‖ ^ 2 = 1) (hA : ∀ h, ⟪f, boundedRootTangent f t ht B hB h⟫ = 0)
    (θ : affineRootDomain (V := E p) (B / 2)) :
    Score (μ.withDensity (fun x => (affineRootDensity f (boundedRootTangent f t ht B hB) θ.val x : ℝ≥0∞))) p := by
  let A := boundedRootTangent f t ht B hB
  let P := μ.withDensity (fun x => (affineRootDensity f A θ.val x : ℝ≥0∞))
  letI : IsProbabilityMeasure P := affineRootDensity_probability f A hf hA θ.val
  exact {
    toFun := affineScoreVector A t θ.val
    memLp := affineScoreVector_memLp A t ht B hB θ P
    centered := affineScoreVector_centered f t ht B hB hf hA θ }

/-- The squared smooth amplitude is C¹ in L¹ via the bounded bilinear product. -/
theorem affineRootDensityMap_contDiff (f : Lp ℝ 2 μ) (A : E p →L[ℝ] Lp ℝ 2 μ) :
    ContDiff ℝ 1 (fun θ => l2MultiplyL1 (affineRoot f A θ) (affineRoot f A θ)) := by
  have hf := affineRoot_contDiff f A 1
  exact (l2MultiplyL1.contDiff.comp hf).clm_apply hf

namespace DQMDensityModel
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- A bounded centered score defines a full actual DQM model on a neighborhood
of the original center, parametrized by displacement. -/
def boundedAffineDQM (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) :
    DQMDensityModel μ (affineRootDomain (V := E p) (B / 2)) where
  open_domain := affineRootDomain_isOpen _
  density := affineRootDensity (M.sqrtDensityMap θ₀.val)
    (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB)
  measurable_density θ := affineRootDensity_aemeasurable _ _ θ.val
  probability θ := M.boundedAffine_probability θ₀ t ht B hB θ.val
  score := affineProbabilityScore (M.sqrtDensityMap θ₀.val) t.toFun ht B hB
    (M.sqrtDensity_norm_sq θ₀) (M.boundedRootTangent_orthogonal θ₀ t ht B hB)
  sqrtDensityMap := affineRoot (M.sqrtDensityMap θ₀.val)
    (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB)
  sqrtDensityMap_eq := M.boundedAffine_local_sqrt θ₀ t ht B hB
  derivative θ := affineRootDerivative (M.sqrtDensityMap θ₀.val)
    (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB) θ.val
  dqm θ := affineRoot_hasFDerivAt _ _ θ.val
  derivative_eq θ h := by
    filter_upwards [affineRootDerivative_score_eq (M.sqrtDensityMap θ₀.val) t.toFun ht B hB θ h,
      M.boundedAffine_local_sqrt θ₀ t ht B hB θ] with x hd hf
    change _ = (1 / 2 : ℝ) * ⟪affineScoreVector
      (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB) t.toFun θ.val x, h⟫ * _
    rw [hd, hf]

/-- The constructed model's Fisher is exactly four times its explicit root Gram. -/
theorem boundedAffineDQM_fisher (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B)
    (θ : affineRootDomain (V := E p) (B / 2)) :
    fisherInformation ((M.boundedAffineDQM θ₀ t ht B hB).score θ) = (4 : ℝ) • gram
      (affineRootDerivative (M.sqrtDensityMap θ₀.val)
        (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB) θ.val) :=
  (M.boundedAffineDQM θ₀ t ht B hB).fisherInformation_eq_derivative_gram θ

/-- Fisher continuity is proved for the constructed comparison model; it is
not assumed of the original model. -/
theorem boundedAffineDQM_fisher_continuous (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) :
    Continuous (fun θ => fisherInformation ((M.boundedAffineDQM θ₀ t ht B hB).score θ)) := by
  simp_rw [M.boundedAffineDQM_fisher θ₀ t ht B hB]
  exact continuous_const.fun_smul (gram_continuous.comp
    ((affineRootDerivative_continuous (M.sqrtDensityMap θ₀.val)
      (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB)).comp continuous_subtypeVal))

/-- The actual comparison density is C¹ in L¹ by squaring its smooth L² root. -/
theorem boundedAffineDQM_density_contDiff (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) :
    ContDiff ℝ 1 (M.boundedAffineDQM θ₀ t ht B hB).densityL1Map := by
  exact affineRootDensityMap_contDiff (M.sqrtDensityMap θ₀.val)
    (boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB)

/-- Central root and derivative agree with the originally constructed amplitude
and bounded tangent, without a change of representative. -/
theorem boundedAffineDQM_center (θ₀ : U)
    (t : Score (μ.withDensity fun x => M.density θ₀.val x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) :
    (M.boundedAffineDQM θ₀ t ht B hB).sqrtDensityMap 0 = M.sqrtDensityMap θ₀.val ∧
    (M.boundedAffineDQM θ₀ t ht B hB).derivative ⟨0, zero_mem_affineRootDomain _⟩ =
      boundedRootTangent (M.sqrtDensityMap θ₀.val) t.toFun ht B hB := by
  constructor
  · exact affineRoot_zero _ _
  · simp [boundedAffineDQM, affineRootDerivative]

end DQMDensityModel

end FormalDP
end

end

section

/-! Full smooth DQM comparison models in the original parameter coordinates,
with actual centered scores and continuous Fisher information. -/
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
  {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Every dominated DQM model admits actual local comparison models whose
central tangent approximates the original in operator norm, with continuous
Fisher and C¹ L¹ densities proved for the comparison model itself. The common
neighborhood is open and contains the original center. -/
theorem exists_smoothDQM_comparison (θ₀ : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U, ∃ hθ : θ₀.val ∈ V,
      ∃ N : DQMDensityModel μ V,
      N.sqrtDensityMap θ₀.val = M.sqrtDensityMap θ₀.val ∧
      ‖N.derivative ⟨θ₀.val, hθ⟩ - M.derivative θ₀‖ ≤ ε ∧
      ContDiff ℝ 1 N.densityL1Map ∧
      Continuous (fun θ : V => fisherInformation (N.score θ)) ∧
      (μ.withDensity fun x => N.density θ₀.val x) =
        μ.withDensity (fun x => M.density θ₀.val x) := by
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp (M.truncatedRootTangent_tendsto θ₀)).eventually
    (gt_mem_nhds hε)).exists
  let t := centeredTruncatedScore (M.score θ₀) n
  let ht := centeredTruncatedScore_measurable (M.score θ₀) n
  let B : ℝ := 2 * ((n : ℝ) + 1)
  let hB := centeredTruncatedScore_norm_le (M.score θ₀) n
  let C₀ := M.boundedAffineDQM θ₀ t ht B hB
  let V : Set (E p) := U ∩ {θ | θ - θ₀.val ∈ affineRootDomain (V := E p) (B / 2)}
  have hV : IsOpen V := M.open_domain.inter (C₀.translate θ₀.val).open_domain
  have hVU : V ⊆ U := Set.inter_subset_left
  have hθ : θ₀.val ∈ V := ⟨θ₀.property, by
    change θ₀.val - θ₀.val ∈ affineRootDomain (B / 2)
    rw [sub_self]
    exact zero_mem_affineRootDomain _⟩
  let N := (C₀.translate θ₀.val).restrict V hV Set.inter_subset_right
  have hroot : N.sqrtDensityMap θ₀.val = M.sqrtDensityMap θ₀.val := by
    change C₀.sqrtDensityMap (θ₀.val - θ₀.val) = _
    rw [sub_self]
    exact (M.boundedAffineDQM_center θ₀ t ht B hB).1
  have hder : N.derivative ⟨θ₀.val, hθ⟩ = M.truncatedRootTangent θ₀ n := by
    change ((C₀.derivative ⟨θ₀.val - θ₀.val, _⟩).comp (ContinuousLinearMap.id ℝ (E p))).comp
      (ContinuousLinearMap.id ℝ (E p)) = _
    simp only [sub_self, ContinuousLinearMap.comp_id]
    exact (M.boundedAffineDQM_center θ₀ t ht B hB).2
  refine ⟨V, hV, hVU, hθ, N, hroot, ?_, ?_, ?_, ?_⟩
  · rw [hder]
    exact hn.le
  · change ContDiff ℝ 1 (fun θ => C₀.densityL1Map (θ - θ₀.val))
    exact (M.boundedAffineDQM_density_contDiff θ₀ t ht B hB).comp (contDiff_id.sub contDiff_const)
  · have he (θ : V) : fisherInformation (N.score θ) =
        fisherInformation (C₀.score ⟨θ.val - θ₀.val, θ.property.2⟩) := by
      rw [N.fisherInformation_eq_derivative_gram, C₀.fisherInformation_eq_derivative_gram]
      change (4 : ℝ) • gram (((C₀.derivative _).comp (ContinuousLinearMap.id ℝ (E p))).comp
        (ContinuousLinearMap.id ℝ (E p))) = _
      simp only [ContinuousLinearMap.comp_id, id_eq]
    simp_rw [he]
    exact (M.boundedAffineDQM_fisher_continuous θ₀ t ht B hB).comp
      ((continuous_subtypeVal.sub continuous_const).subtype_mk (fun θ => θ.property.2))
  · change (μ.withDensity fun x => (C₀.density (θ₀.val - θ₀.val) x : ℝ≥0∞)) = _
    rw [sub_self]
    exact M.boundedAffine_center_law θ₀ t ht B hB

end FormalDP.DQMDensityModel
end

end
