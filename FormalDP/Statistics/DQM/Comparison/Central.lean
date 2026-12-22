import FormalDP.Statistics.DQM.Central
import FormalDP.Statistics.DQM.Comparison.SmoothComparison

/-!
# Experiment comparison under DQM at one center

Actual iid total variation and smooth comparison families require no derivative
of the original density away from its distinguished center.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP.CentralDQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
  {U : Set (E p)} (M : CentralDQMDensityModel μ U)

/-- Freeze a single original law into a constant experiment on the same reference.
This is used only for distributional inequalities; its zero tangent is not
substituted for the original central tangent. -/
def frozenModel (θ : U) : DQMDensityModel μ U where
  open_domain := M.open_domain
  density := fun _ => M.density θ.val
  measurable_density := fun _ => M.measurable_density θ
  probability := fun _ => M.probability θ
  score := fun _ => {
    toFun := fun _ => 0
    memLp := by simp
    centered := integral_zero _ _ }
  sqrtDensityMap := fun _ => M.sqrtDensityMap θ.val
  sqrtDensityMap_eq := fun _ => M.sqrtDensityMap_eq θ
  derivative := fun _ => 0
  dqm := fun _ => hasFDerivAt_const _ _
  derivative_eq := fun _ h => by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with x hx
    simpa using hx

/-- Fisher information is identified by the one central derivative alone. -/
theorem fisherInformation_eq_derivative_gram :
    fisherInformation M.score = (4 : ℝ) • gram M.derivative := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp [gram_selfAdjoint])
  intro h
  simp only [smul_apply, inner_smul_right, gram_inner,
    real_inner_self_eq_norm_sq, M.derivative_norm_sq]
  ring

/-- Restrict the actual family to an open neighborhood of the same center. -/
def restrict (V : Set (E p)) (hV : IsOpen V) (hVU : V ⊆ U) (hcenter : M.center ∈ V) :
    CentralDQMDensityModel μ V where
  center := M.center
  center_mem := hcenter
  open_domain := hV
  density := M.density
  measurable_density := fun θ => M.measurable_density ⟨θ.val, hVU θ.property⟩
  probability := fun θ => M.probability ⟨θ.val, hVU θ.property⟩
  score := M.score
  sqrtDensityMap := M.sqrtDensityMap
  sqrtDensityMap_eq := fun θ => M.sqrtDensityMap_eq ⟨θ.val, hVU θ.property⟩
  derivative := M.derivative
  dqm := M.dqm
  derivative_eq := M.derivative_eq

/-- One-record probability TV needs the actual roots, not off-center DQM. -/
theorem probabilityTV_le_sqrtDensity_distance (N : CentralDQMDensityModel μ U) (θ η : U) :
    probabilityTV (μ.withDensity fun x => M.density θ.val x)
      (μ.withDensity fun x => N.density η.val x) ≤
        ENNReal.ofReal ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap η.val‖ :=
  (M.frozenModel θ).probabilityTV_le_sqrtDensity_distance (N.frozenModel η) θ η

/-- The √n iid comparison is a law identity and imposes no neighborhood regularity. -/
theorem iid_probabilityTV_le_sqrtDensity_distance
    (N : CentralDQMDensityModel μ U) (n : ℕ) (θ η : U) :
    probabilityTV (iidLaw (μ.withDensity fun x => M.density θ.val x) n)
      (iidLaw (μ.withDensity fun x => N.density η.val x) n) ≤
        ENNReal.ofReal (Real.sqrt (n : ℝ) *
          ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap η.val‖) := by
  exact iid_probabilityTV_withDensity_le_sqrtDensity_distance
    (M.density θ.val) (N.density η.val) (M.measurable_density θ) (N.measurable_density η)
    (M.sqrtDensityMap θ.val) (N.sqrtDensityMap η.val)
    (M.sqrtDensityMap_eq θ) (N.sqrtDensityMap_eq η) n

/-- Subtract the actual central derivatives after aligning the centers. -/
theorem difference_remainder_isLittleO (N : CentralDQMDensityModel μ U)
    (hcenter : N.center = M.center)
    (hroot : M.sqrtDensityMap M.center = N.sqrtDensityMap M.center) :
    (fun h => M.sqrtDensityMap (M.center + h) - N.sqrtDensityMap (M.center + h) -
      (M.derivative - N.derivative) h) =o[𝓝 0] (fun h : E p => h) := by
  have hn := N.remainder_isLittleO
  rw [hcenter] at hn
  have h := M.remainder_isLittleO.sub hn
  exact h.congr_left fun h => by rw [hroot]; simp only [sub_apply]; abel

section

theorem iid_probabilityTV_eventually_le_of_commonCenter (N : CentralDQMDensityModel μ U)
    (hcenter : N.center = M.center)
    (hroot : M.sqrtDensityMap M.center = N.sqrtDensityMap M.center)
    (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ) →
      probabilityTV (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
        (iidLaw (μ.withDensity (fun x => N.density θ.val x)) n) ≤
          ENNReal.ofReal (‖M.derivative - N.derivative‖ * R + ε) := by
  have hc : 0 < ε / (R + 1) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp
    ((M.difference_remainder_isLittleO N hcenter hroot).bound hc)
  have hn : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_gt_atTop (R / δ + 1)] with n hn
  have hs : 0 < Real.sqrt (n : ℝ) := by
    have : 0 ≤ R / δ := div_nonneg hR hδ.le
    linarith
  intro θ hθ
  have hd : dist (θ.val - M.center) 0 < δ := by
    rw [dist_zero_right]
    apply hθ.trans_lt
    apply (div_lt_iff₀ hs).mpr
    have := (div_lt_iff₀ hδ).mp (show R / δ < Real.sqrt (n : ℝ) by linarith)
    simpa [mul_comm] using this
  have he := hbound hd
  rw [add_sub_cancel] at he
  have herr : ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap θ.val‖ ≤
      (‖M.derivative - N.derivative‖ + ε / (R + 1)) * ‖θ.val - M.center‖ := by
    calc
      _ ≤ ‖M.sqrtDensityMap θ.val - N.sqrtDensityMap θ.val -
          (M.derivative - N.derivative) (θ.val - M.center)‖ +
          ‖(M.derivative - N.derivative) (θ.val - M.center)‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / (R + 1) * ‖θ.val - M.center‖ +
          ‖M.derivative - N.derivative‖ * ‖θ.val - M.center‖ :=
        add_le_add he ((M.derivative - N.derivative).le_opNorm _)
      _ = _ := by ring
  have hb := M.iid_probabilityTV_le_sqrtDensity_distance N n θ θ
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcR : ε / (R + 1) * R ≤ ε := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith : 0 < R + 1)).mpr
    nlinarith
  calc
    _ ≤ Real.sqrt (n : ℝ) *
        ((‖M.derivative - N.derivative‖ + ε / (R + 1)) * ‖θ.val - M.center‖) :=
      mul_le_mul_of_nonneg_left herr hs.le
    _ = (‖M.derivative - N.derivative‖ + ε / (R + 1)) *
        (Real.sqrt (n : ℝ) * ‖θ.val - M.center‖) := by ring
    _ ≤ (‖M.derivative - N.derivative‖ + ε / (R + 1)) * R :=
      mul_le_mul_of_nonneg_left
        (by simpa only [mul_comm] using (le_div_iff₀ hs).mp hθ)
        (add_nonneg (norm_nonneg _) hc.le)
    _ ≤ _ := by nlinarith

/-- On every fixed root-n local window, actual iid experiments with the same
central square root and tangent are uniformly close in probability TV. -/
theorem iid_probabilityTV_eventually_le_of_sameTangent (N : CentralDQMDensityModel μ U)
    (hcenter : N.center = M.center)
    (hroot : M.sqrtDensityMap M.center = N.sqrtDensityMap M.center)
    (hder : M.derivative = N.derivative)
    (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : U,
      ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ) →
      probabilityTV (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
        (iidLaw (μ.withDensity (fun x => N.density θ.val x)) n) ≤ ENNReal.ofReal ε := by
  simpa only [hder, sub_self, norm_zero, zero_mul, zero_add] using
    M.iid_probabilityTV_eventually_le_of_commonCenter N hcenter hroot R hR ε hε

/-- Uniform total-variation convergence on a fixed root-n local window.
The supremum ranges over all parameters in the window, not a selected sequence. -/
theorem iid_probabilityTV_uniform_tendsto_of_sameTangent (N : CentralDQMDensityModel μ U)
    (hcenter : N.center = M.center)
    (hroot : M.sqrtDensityMap M.center = N.sqrtDensityMap M.center)
    (hder : M.derivative = N.derivative)
    (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ⨆ (θ : U)
      (_ : ‖θ.val - M.center‖ ≤ R / Real.sqrt (n : ℝ)),
      probabilityTV (iidLaw (μ.withDensity (fun x => M.density θ.val x)) n)
        (iidLaw (μ.withDensity (fun x => N.density θ.val x)) n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · simp [htop]
  have he : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  filter_upwards [M.iid_probabilityTV_eventually_le_of_sameTangent N hcenter
    hroot hder R hR ε.toReal he] with n hn
  apply iSup_le
  intro θ
  apply iSup_le
  intro hθ
  simpa only [ENNReal.ofReal_toReal htop] using hn θ hθ

end

theorem boundedRootTangent_error_sq
    (t : Score (μ.withDensity fun x => M.density M.center x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) (h : E p) :
    ‖boundedRootTangent (M.sqrtDensityMap M.center) t.toFun ht B hB h - M.derivative h‖ ^ 2 =
      (1 / 4 : ℝ) * ∫ x, ⟪t.toFun x - M.score.toFun x, h⟫ ^ 2
        ∂μ.withDensity (fun x => M.density M.center x) := by
  rw [real_l2_norm_sq, integral_withDensity_eq_integral_smul₀ (M.measurable_density ⟨M.center, M.center_mem⟩),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
      (boundedRootTangent (M.sqrtDensityMap M.center) t.toFun ht B hB h) (M.derivative h),
    boundedRootTangent_coe (M.sqrtDensityMap M.center) t.toFun ht B hB h,
    M.derivative_eq h, M.sqrtDensityMap_eq ⟨M.center, M.center_mem⟩] with x hsub ha hd hf
  rw [hsub, Pi.sub_apply, ha, hd, hf, inner_sub_left]
  simp only [NNReal.smul_def, smul_eq_mul]
  have hs := Real.sq_sqrt (NNReal.coe_nonneg (M.density M.center x))
  linear_combination (1 / 4 * (⟪t.toFun x, h⟫ - ⟪M.score.toFun x, h⟫)^2) * hs

/-- Mean-square score approximation controls the complete L² derivative in
operator norm, uniformly over all directions. -/
theorem boundedRootTangent_error_le
    (t : Score (μ.withDensity fun x => M.density M.center x) p)
    (ht : Measurable t.toFun) (B : ℝ) (hB : ∀ x, ‖t.toFun x‖ ≤ B) :
    ‖boundedRootTangent (M.sqrtDensityMap M.center) t.toFun ht B hB - M.derivative‖ ≤
      (1 / 2 : ℝ) * Real.sqrt (∫ x, ‖t.toFun x - M.score.toFun x‖ ^ 2
        ∂μ.withDensity (fun x => M.density M.center x)) := by
  let P := μ.withDensity (fun x => (M.density M.center x : ℝ≥0∞))
  let e := ∫ x, ‖t.toFun x - M.score.toFun x‖ ^ 2 ∂P
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hb : (∫ x, ⟪t.toFun x - M.score.toFun x, h⟫ ^ 2 ∂P) ≤ ‖h‖ ^ 2 * e := by
    have hi := (t.memLp.sub M.score.memLp).norm.integrable_sq
    rw [show ‖h‖ ^ 2 * e = ∫ x, ‖h‖ ^ 2 * ‖t.toFun x - M.score.toFun x‖ ^ 2 ∂P by
      rw [integral_const_mul]]
    apply integral_mono ((t.memLp.sub M.score.memLp).inner_const h).integrable_sq (hi.const_mul _)
    intro x
    dsimp only [Pi.sub_apply]
    have hh := abs_real_inner_le_norm (t.toFun x - M.score.toFun x) h
    have hs := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hh
    simpa only [sq_abs, mul_pow, mul_comm] using hs
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖boundedRootTangent _ _ ht B hB h - M.derivative h‖ ^ 2 ≤ _
  rw [M.boundedRootTangent_error_sq t ht B hB h]
  change (1 / 4 : ℝ) * _ ≤ ((1 / 2 : ℝ) * Real.sqrt e * ‖h‖) ^ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt he]
  nlinarith

def truncatedRootTangent (n : ℕ) : E p →L[ℝ] Lp ℝ 2 μ :=
  boundedRootTangent (M.sqrtDensityMap M.center) (centeredTruncatedScore M.score n).toFun
    (centeredTruncatedScore_measurable _ _) (2 * ((n : ℝ) + 1)) (centeredTruncatedScore_norm_le _ _)

/-- The constructed tangents converge in operator norm, not just along selected directions. -/
theorem truncatedRootTangent_tendsto :
    Tendsto (M.truncatedRootTangent) atTop (𝓝 (M.derivative)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb := fun n => M.boundedRootTangent_error_le (centeredTruncatedScore M.score n)
    (centeredTruncatedScore_measurable _ _) (2 * ((n : ℝ) + 1)) (centeredTruncatedScore_norm_le _ _)
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.sqrt
      (∫ x, ‖(centeredTruncatedScore M.score n).toFun x - M.score.toFun x‖ ^ 2
        ∂μ.withDensity (fun x => M.density M.center x))) atTop (𝓝 0) := by
    simpa using ((centeredTruncatedScore_error_sq_tendsto_zero M.score).sqrt).const_mul (1 / 2 : ℝ)
  exact squeeze_zero (fun n => norm_nonneg _) hb ht

/-- The constructed central tangent information converges to the original
Fisher operator. Identifying the off-center Gram with a packaged model's Fisher
still requires its actual score construction. -/
theorem truncatedRootInformation_tendsto :
    Tendsto (fun n : ℕ => (4 : ℝ) • gram (M.truncatedRootTangent n)) atTop
      (𝓝 (fisherInformation M.score)) := by
  rw [M.fisherInformation_eq_derivative_gram]
  exact ((gram_continuous.tendsto _).comp (M.truncatedRootTangent_tendsto)).const_smul 4


/-- Central DQM alone admits smooth comparison experiments with arbitrarily
accurate central tangent and exactly the same central law. -/
theorem exists_smoothDQM_comparison {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set (E p), ∃ _hV : IsOpen V, ∃ _hVU : V ⊆ U, ∃ hθ : M.center ∈ V,
      ∃ N : DQMDensityModel μ V,
      N.sqrtDensityMap M.center = M.sqrtDensityMap M.center ∧
      ‖N.derivative ⟨M.center, hθ⟩ - M.derivative‖ ≤ ε ∧
      ContDiff ℝ 1 N.densityL1Map ∧
      Continuous (fun θ : V => fisherInformation (N.score θ)) ∧
      (μ.withDensity fun x => N.density M.center x) =
        μ.withDensity (fun x => M.density M.center x) := by
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp (M.truncatedRootTangent_tendsto)).eventually
    (gt_mem_nhds hε)).exists
  let t := centeredTruncatedScore M.score n
  let ht := centeredTruncatedScore_measurable M.score n
  let B : ℝ := 2 * ((n : ℝ) + 1)
  let hB := centeredTruncatedScore_norm_le M.score n
  let F := M.frozenModel M.centerPoint
  let C₀ := F.boundedAffineDQM M.centerPoint t ht B hB
  let V : Set (E p) := U ∩ {θ | θ - M.center ∈ affineRootDomain (V := E p) (B / 2)}
  have hV : IsOpen V := M.open_domain.inter (C₀.translate M.center).open_domain
  have hVU : V ⊆ U := Set.inter_subset_left
  have hθ : M.center ∈ V := ⟨M.center_mem, by
    change M.center - M.center ∈ affineRootDomain (B / 2)
    rw [sub_self]
    exact zero_mem_affineRootDomain _⟩
  let N := (C₀.translate M.center).restrict V hV Set.inter_subset_right
  have hroot : N.sqrtDensityMap M.center = M.sqrtDensityMap M.center := by
    change C₀.sqrtDensityMap (M.center - M.center) = _
    rw [sub_self]
    exact (F.boundedAffineDQM_center M.centerPoint t ht B hB).1
  have hder : N.derivative ⟨M.center, hθ⟩ = M.truncatedRootTangent n := by
    change ((C₀.derivative ⟨M.center - M.center, _⟩).comp (ContinuousLinearMap.id ℝ (E p))).comp
      (ContinuousLinearMap.id ℝ (E p)) = _
    simp only [sub_self, ContinuousLinearMap.comp_id]
    exact (F.boundedAffineDQM_center M.centerPoint t ht B hB).2
  refine ⟨V, hV, hVU, hθ, N, hroot, ?_, ?_, ?_, ?_⟩
  · rw [hder]
    exact hn.le
  · change ContDiff ℝ 1 (fun θ => C₀.densityL1Map (θ - M.center))
    exact (F.boundedAffineDQM_density_contDiff M.centerPoint t ht B hB).comp (contDiff_id.sub contDiff_const)
  · have he (θ : V) : fisherInformation (N.score θ) =
        fisherInformation (C₀.score ⟨θ.val - M.center, θ.property.2⟩) := by
      rw [N.fisherInformation_eq_derivative_gram, C₀.fisherInformation_eq_derivative_gram]
      change (4 : ℝ) • gram (((C₀.derivative _).comp (ContinuousLinearMap.id ℝ (E p))).comp
        (ContinuousLinearMap.id ℝ (E p))) = _
      simp only [ContinuousLinearMap.comp_id, id_eq]
    simp_rw [he]
    exact (F.boundedAffineDQM_fisher_continuous M.centerPoint t ht B hB).comp
      ((continuous_subtype_val.sub continuous_const).subtype_mk (fun θ => θ.property.2))
  · change (μ.withDensity fun x => (C₀.density (M.center - M.center) x : ℝ≥0∞)) = _
    rw [sub_self]
    exact F.boundedAffine_center_law M.centerPoint t ht B hB

end FormalDP.CentralDQMDensityModel
