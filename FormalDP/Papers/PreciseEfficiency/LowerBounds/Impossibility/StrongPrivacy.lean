import FormalDP.Papers.PreciseEfficiency.LowerBounds.Sampling
import FormalDP.Papers.PreciseEfficiency.LowerBounds.PrivacyDominated

/-!
# Nonvanishing risk under bounded total privacy information

Manuscript `prop:strong-privacy-lower`. A fixed smooth prior retains its Fisher
information; no identifiability or positive Fisher assumption is imposed on the
observation model.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
namespace FormalDP
/-- Bounded n²ρ forces the nonnegative budget to vanish, including sequences
with infinitely many zero terms. -/
theorem privacyBudget_tendsto_zero_of_bounded (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {B : ℝ} (hB : ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 * ρ n ≤ B) :
    Tendsto ρ atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => B * ((n : ℝ)⁻¹)^2) atTop (𝓝 0) := by
    simpa using (hi.pow 2).const_mul B
  apply squeeze_zero' (Eventually.of_forall hρ) _ ht
  filter_upwards [hB, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hh : ρ n ≤ B / (n : ℝ)^2 := (le_div_iff₀ (sq_pos_of_pos hn')).mpr
    (by simpa only [mul_comm] using hn)
  simpa only [div_eq_mul_inv, inv_pow] using hh

/-- The all-budget contraction scale stays bounded when n²ρ does. -/
theorem privacyInformationScale_eventually_bounded (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 * ρ n ≤ B) :
    ∀ᶠ n : ℕ in atTop, privacyInformationScale n (ρ n) ≤ 8 * B := by
  have hz := privacyBudget_tendsto_zero_of_bounded ρ hρ hB
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), privacyContractionFactor r < 2 :=
    privacyContractionFactor_tendsto.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have he' := hz.eventually (eventually_nhdsWithin_iff.mp he)
  filter_upwards [hB, he'] with n hn he
  by_cases hzero : ρ n = 0
  · simp [privacyInformationScale, hzero, hB0]
  · have hp : 0 < ρ n := lt_of_le_of_ne (hρ n) (Ne.symm hzero)
    have hδ := he hp
    have hδ0 : 0 ≤ privacyContractionFactor (ρ n) := Real.sqrt_nonneg _
    have hs : privacyContractionFactor (ρ n)^2 ≤ 4 := by nlinarith
    have hc := mul_le_mul hn hs (sq_nonneg _) hB0
    dsimp [privacyInformationScale]
    nlinarith

namespace DQMDensityModel
variable {p : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    {μ : Measure X} [SigmaFinite μ] {U : Set (E p)} (M : DQMDensityModel μ U)

/-- A uniform region norm bound on a fixed prior's support yields a finite
sample Bayes lower bound for every private mechanism, including zero budget.
The bound retains the fixed prior information instead of sending it to zero. -/
theorem private_bayesRisk_lower_of_region_bound (θ₀ : U)
    (π : SmoothPrior p) (hs : tsupport (fun θ => (π.density θ : ℝ)) ⊆ U)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hregion : ∀ θ : U, θ.val ∈ tsupport (fun θ => (π.density θ : ℝ)) →
      ∀ J ∈ diameterInformationRegion (M.score θ), ‖J‖ ≤ C)
    {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hscale : privacyInformationScale n ρ ≤ B)
    (A : Mechanism X Y n) (hA : IsZCDP A ρ)
    (T : Y → E p) (hT : Measurable T) (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation π.score) + (B * C) • 1)) ≤
      ∫⁻ θ, ∫⁻ y, quadraticLoss W θ (T y)
        ∂(A.kernel ∘ₘ iidLaw (μ.withDensity fun x => M.density θ x) n) ∂π.law := by
  obtain ⟨N, hl, _, hm, hinfo⟩ := M.exists_privateIIDOutput_information A θ₀
  have hmem : ∀ᵐ θ ∂π.law, θ ∈ tsupport (fun θ => (π.density θ : ℝ)) :=
    prior_ae_mem_of_tsupport_subset π.density π.measurable (Subset.refl _)
  let I := fun θ => operatorMatrix p (fisherInformation (N.extendedScore θ₀ θ))
  have hbound : ∀ᵐ θ ∂π.law, ((B * C) • 1 - I θ).PosSemidef := by
    filter_upwards [hmem] with θ hθ
    have ht : θ ∈ U := hs hθ
    have he : domainRetraction U θ₀ θ = ⟨θ, ht⟩ := domainRetraction_coe θ₀ ⟨θ, ht⟩
    obtain ⟨J, hJ, hj⟩ := (hinfo ρ hρ hA ⟨θ, ht⟩).1
    have hc : 0 ≤ privacyInformationScale n ρ := by
      unfold privacyInformationScale
      positivity
    have hn : ‖fisherInformation (N.score ⟨θ, ht⟩)‖ ≤ B * C := by
      rw [hj]
      change ‖privacyInformationScale n ρ • J‖ ≤ B * C
      rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul hscale (hregion ⟨θ, ht⟩ hθ J hJ) (norm_nonneg _) hB
    have ho := loewnerLE_add_id_of_norm_sub_le (0 : E p →L[ℝ] E p)
      (fisherInformation (N.score ⟨θ, ht⟩)) (by simp)
      (fisherInformation_positiveSemidefinite _).1 (by simpa using hn)
    have hb := (operatorMatrix_posSemidef_iff _).mpr ho
    change ((B * C) • 1 - operatorMatrix p
      (fisherInformation (N.score (domainRetraction U θ₀ θ)))).PosSemidef
    rw [he]
    have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := by
      change LinearMap.toMatrix _ _ LinearMap.id = _
      exact LinearMap.toMatrix_id _
    simpa only [map_sub, map_add, map_zero, zero_add, map_smul, hid] using hb
  have hav := average_information_le_const π.law I
    ((operatorMatrix p).continuous.comp_stronglyMeasurable
      (N.extendedScore_fisher_stronglyMeasurable θ₀)).aestronglyMeasurable
    ((B * C) • 1) (Eventually.of_forall fun θ =>
      (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite _)) hbound
  have hJ : Integrable (fun θ => fisherInformation (N.extendedScore θ₀ θ)) π.law :=
    ((operatorMatrix p).symm.toContinuousLinearMap.integrable_comp hav.1).congr
      (Eventually.of_forall fun θ => (operatorMatrix p).symm_apply_apply _)
  have ha := averageFisherMatrix_of_ae_scaled (N.extendedKernel θ₀) (N.extendedScore θ₀) hJ 1
    (Eventually.of_forall fun θ => (one_smul ℝ _).symm)
  have havg : averageFisherMatrix (N.extendedKernel θ₀) π.law (N.extendedScore θ₀) =
      ∫ θ, I θ ∂π.law := by
    rw [ha.2, one_smul]
    exact ((operatorMatrix p).toContinuousLinearMap.integral_comp_comm hJ).symm
  have hjoint := (N.extendedScore_measurable θ₀ hm).aestronglyMeasurable
    (μ := π.law ⊗ₘ N.extendedKernel θ₀)
  have hD : ∀ θ ∈ tsupport (fun θ => (π.density θ : ℝ)),
      Nonempty (KernelDQMAt _ (N.extendedKernel θ₀) (N.extendedScore θ₀ θ).toFun θ) :=
    fun θ hθ => N.extendedKernel_dqmAt_exists θ₀ ⟨θ, hs hθ⟩
  have hVT := π.vanTrees_weighted (N.extendedKernel θ₀) (N.extendedScore θ₀)
    hjoint ha.1 hD T hT W hW
  have hup : (operatorMatrix p (fisherInformation π.score) + (B * C) • 1).PosDef :=
    π.fisher_posDef.add_posSemidef (Matrix.PosSemidef.one.smul (mul_nonneg hB hC))
  have horder : ((operatorMatrix p (fisherInformation π.score) + (B * C) • 1) -
      (operatorMatrix p (fisherInformation π.score) +
        averageFisherMatrix (N.extendedKernel θ₀) π.law (N.extendedScore θ₀))).PosSemidef := by
    simpa only [add_sub_add_left_eq_sub, havg] using hav.2
  have hlower := finiteInverseLoss_antitone ((operatorMatrix_posSemidef_iff W).mpr hW)
    (π.totalInformation_posDef _ _ hjoint ha.1) hup horder
  apply (ENNReal.ofReal_le_ofReal hlower).trans
  apply hVT.trans_eq
  apply lintegral_congr_ae
  filter_upwards [hmem] with θ hθ
  rw [N.extendedKernel_law θ₀ ⟨θ, hs hθ⟩, hl ⟨θ, hs hθ⟩]

omit [SigmaFinite μ] in
/-- A fixed legal prior with a uniform bound for every information-region point
is constructed inside the parameter domain from local L¹ score continuity. -/
theorem exists_prior_bounded_information (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) :
    ∃ (π : SmoothPrior p) (C : ℝ), 0 ≤ C ∧
      tsupport (fun θ => (π.density θ : ℝ)) ⊆ U ∧
      ∀ θ : U, θ.val ∈ tsupport (fun θ => (π.density θ : ℝ)) →
        ∀ J ∈ diameterInformationRegion (M.score θ), ‖J‖ ≤ C := by
  let x₀ : X := Classical.choice (nonempty_of_isProbabilityMeasure
    (μ.withDensity fun x => M.density θ₀.val x))
  obtain ⟨δ, hδ, hnear⟩ := density_diameterInformationRegion_closedBall_matching
    (fun θ : U => M.density θ.val) M.measurable_density M.score
    (M.continuous_densityScore_of_C1 hC1).continuousAt x₀ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨π, hs⟩ := exists_smoothPrior_supported
    (inter_mem (Metric.ball_mem_nhds θ₀.val hδ) (M.open_domain.mem_nhds θ₀.property))
  refine ⟨π, scoreNormMean (M.score θ₀)^2 + p, by positivity,
    fun θ hθ => (hs hθ).2, ?_⟩
  intro θ hθ J hJ
  have ht : dist θ θ₀ ≤ δ := (show dist θ.val θ₀.val < δ from (hs hθ).1).le
  obtain ⟨L, hL, hJL⟩ := hnear θ ht J hJ
  have hdiff : ‖J - L‖ ≤ (p : ℝ) :=
    (opNorm_le_dim_mul_hilbertSchmidtNorm (J - L)).trans
      (by simpa using mul_le_mul_of_nonneg_left hJL.le (Nat.cast_nonneg p))
  have hnorm := norm_add_le (J - L) L
  rw [sub_add_cancel] at hnorm
  exact hnorm.trans (by linarith [diameterInformationRegion_norm_le (M.score θ₀) hL])

/-- Bounded total privacy information prevents arbitrarily small global risk.
The positive constant is chosen before n, the budget, or the estimator. -/
theorem privateMinimax_pos_of_informationScale_bound (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (hW0 : W ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (ρ : ℝ), 0 ≤ ρ → privacyInformationScale n ρ ≤ B →
      ENNReal.ofReal c ≤ privateMinimaxRisk
        (fun θ => μ.withDensity (fun x => M.density θ x)) id n ρ W U := by
  obtain ⟨π, C, hC, hs, hregion⟩ := M.exists_prior_bounded_information θ₀ hC1
  let L := operatorMatrix p (fisherInformation π.score) + (B * C) • 1
  have hL : L.PosDef := π.fisher_posDef.add_posSemidef
    (Matrix.PosSemidef.one.smul (mul_nonneg hB hC))
  have hWm := (operatorMatrix_posSemidef_iff W).mpr hW
  have hWm0 : operatorMatrix p W ≠ 0 := by
    intro he
    apply hW0
    exact (operatorMatrix p).injective (by simpa using he)
  refine ⟨finiteInverseLoss (operatorMatrix p W) L, finiteInverseLoss_pos hWm hWm0 hL, ?_⟩
  intro n ρ hρ hb
  apply le_iInf
  intro A
  have hl := M.private_bayesRisk_lower_of_region_bound θ₀ π hs hB hC hregion hρ hb
    A.val A.property id measurable_id W hW
  have hmem : ∀ᵐ θ ∂π.law, θ ∈ U := prior_ae_mem_of_tsupport_subset π.density π.measurable hs
  apply hl.trans
  have hsup := lintegral_le_local_iSup
    (fun θ => iidQuadraticRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id A.val W θ) hmem
  simpa only [worstCaseQuadraticRisk, iidQuadraticRisk_output, iidOutputLaw, id_eq] using hsup

/-- Manuscript strong-privacy inconsistency under an eventual finite bound on
n²ρ. The bound applies to the entire original parameter domain and every
private estimator, with singular nonzero PSD losses permitted. -/
theorem strongPrivacy_minimax_lower (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (hW0 : W ≠ 0)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hb : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 * ρ n ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c ≤ privateMinimaxRisk
      (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W U := by
  obtain ⟨B, hB⟩ := hb
  have hb0 : 0 ≤ max B 0 := le_max_right _ _
  have hb' := hB.mono fun _ hn => hn.trans (le_max_left B 0)
  obtain ⟨c, hc, hmin⟩ := M.privateMinimax_pos_of_informationScale_bound θ₀ hC1 W hW hW0
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hb0)
  refine ⟨c, hc, ?_⟩
  filter_upwards [privacyInformationScale_eventually_bounded ρ hρ hb0 hb'] with n hn
  exact hmin n (ρ n) (hρ n) hn

/-- The original big-O formulation of `prop:strong-privacy-lower`, with the
interior point and fixed prior both constructed internally. -/
theorem strongPrivacy_minimax_lower_of_isBigO
    (hU : (interior U).Nonempty) (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (hW0 : W ≠ 0)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hb : (fun n : ℕ => (n : ℝ)^2 * ρ n) =O[atTop] (fun _ : ℕ => (1 : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c ≤ privateMinimaxRisk
      (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W U := by
  obtain ⟨θ, hθ⟩ := hU
  apply M.strongPrivacy_minimax_lower ⟨θ, interior_subset hθ⟩ hC1 W hW hW0 ρ hρ
  obtain ⟨B, hB⟩ := hb.bound
  refine ⟨B, hB.mono fun n hn => ?_⟩
  simpa only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hρ n)), norm_one, mul_one] using hn

end DQMDensityModel
end FormalDP
end
