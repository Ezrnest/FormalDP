import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.UniformContinuity
import FormalDP.PrivateStatistics.Risk.AffineTarget
import Mathlib.Topology.Order.Compact
import FormalDP.Statistics.MomentMaps

/-! # Efficiency constants: near-optimal statistics, continuity and compact bounds -/

section

/-! `lem:verify-near-optimal` and `lem:unified-near-optimal-stat`:
actual bounded statistics with C¹ mean, nonsingular derivative and near-optimal
inverse-map covariance. This is the statistic construction, not yet an estimator risk bound. -/
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Under the actual DQM/L¹-C¹ model, every β including both endpoints admits
an ε-optimal diameter-one statistic. Its actual mean is C¹ throughout the domain,
and its derivative is the invertible score operator used by the covariance formula. -/
theorem exists_nearOptimal_statistic_of_C1
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : UnitDiameterStatistic X (E p),
      ContDiffOn ℝ 1 (M.statisticMeanMap Φ) U ∧
      HasFDerivAt (M.statisticMeanMap Φ)
        (scoreOperator (M.score θ₀) Φ.toFun (Φ.memLp _ 2)) θ₀.val ∧
      (statisticScoreMatrix (M.score θ₀) Φ).det ≠ 0 ∧
      (mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity (fun x => M.density θ₀.val x))) β).PosDef ∧
      Matrix.trace (W * ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹ *
        mixedCovariance (statisticCovarianceMatrix Φ
          (μ.withDensity (fun x => M.density θ₀.val x))) β *
        (statisticScoreMatrix (M.score θ₀) Φ)⁻¹.conjTranspose)) <
          (unifiedEfficiencyConstant (M.score θ₀) W hβ).toReal + ε := by
  obtain ⟨Φ, hA, hCov, hloss⟩ := exists_nearOptimal_inverse_statistic (M.score θ₀) hW hβ hI hε
  exact ⟨Φ, M.statisticMeanMap_contDiffOn hC1 Φ,
    M.statisticMeanMap_hasFDerivAt Φ θ₀, hA, hCov, hloss⟩
end FormalDP.DQMDensityModel
end

end

section

/-! Parameter semicontinuity for `lem:unified-constant-continuity`.
The upper bound uses one actual near-optimal statistic on a whole neighborhood.
The lower semicontinuity below β=1 is proved from uniform region control in
the continuity results below. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- A statistic chosen at θ remains an additive near-optimal upper bound throughout
one neighborhood. The comparison is with C(θ), not the varying C(t). -/
theorem exists_nearOptimal_statistic_neighborhood
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : UnitDiameterStatistic X (E p), ContDiffOn ℝ 1 (M.statisticMeanMap Φ) U ∧
      ∀ᶠ t in 𝓝 θ, (statisticScoreMatrix (M.score t) Φ).det ≠ 0 ∧
        (mixedCovariance (statisticCovarianceMatrix Φ
          (μ.withDensity (fun x => M.density t.val x))) β).PosDef ∧
        unifiedEfficiencyConstant (M.score t) W hβ ≤
          ENNReal.ofReal (M.statisticInverseRisk Φ W β t) ∧
        M.statisticInverseRisk Φ W β t <
          (unifiedEfficiencyConstant (M.score θ) W hβ).toReal + ε := by
  obtain ⟨Φ, hc, _, hA, hS, hr⟩ := M.exists_nearOptimal_statistic_of_C1 hC1 θ hW hβ hI hε
  have hl : M.statisticInverseRisk Φ W β θ <
      (unifiedEfficiencyConstant (M.score θ) W hβ).toReal + ε := hr
  refine ⟨Φ, hc, ?_⟩
  filter_upwards [M.statisticScoreMatrix_eventually_nonsingular hC1 Φ θ hA,
    M.statisticMixedCovariance_eventually_posDef Φ θ hβ hS,
    (M.statisticInverseRisk_continuousAt hC1 Φ W β θ hA).eventually
      (eventually_lt_nhds hl)] with t htA htS htR
  exact ⟨htA, htS, M.unifiedEfficiencyConstant_le_inverseRisk Φ t hW hβ htA htS, htR⟩

/-- Real efficiency is upper semicontinuous at every point with positive Fisher.
No continuity of Fisher, or positivity at other parameters, is assumed. -/
theorem unifiedEfficiencyConstant_toReal_upperSemicontinuousAt
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    UpperSemicontinuousAt (fun t : U =>
      (unifiedEfficiencyConstant (M.score t) W hβ).toReal) θ := by
  intro r hr
  obtain ⟨Φ, _, hn⟩ := M.exists_nearOptimal_statistic_neighborhood hC1 θ hW hβ hI
    (sub_pos.mpr hr)
  filter_upwards [hn] with t ht
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht.2.2.1
  have hnonneg : 0 ≤ M.statisticInverseRisk Φ W β t := by
    have hs := ht.2.1.posSemidef.conjTranspose_mul_mul_same
      (statisticScoreMatrix (M.score t) Φ)⁻¹.conjTranspose
    simpa only [statisticInverseRisk, Matrix.conjTranspose_conjTranspose] using
      trace_mul_nonneg hW hs
  rw [ENNReal.toReal_ofReal hnonneg] at hb
  exact hb.trans_lt (by linarith [ht.2.2.2])

/-- The extended constant is also upper semicontinuous; no use of the real-valued
convention at infinity is hidden in the conclusion. -/
theorem unifiedEfficiencyConstant_upperSemicontinuousAt
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    UpperSemicontinuousAt (fun t : U => unifiedEfficiencyConstant (M.score t) W hβ) θ := by
  intro r hr
  have hf := unifiedEfficiencyConstant_ne_top (M.score θ) hW hβ hI
  have hc : ContinuousAt (fun ε : ℝ => ENNReal.ofReal
      ((unifiedEfficiencyConstant (M.score θ) W hβ).toReal + ε)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hlt : ENNReal.ofReal ((unifiedEfficiencyConstant (M.score θ) W hβ).toReal + 0) < r := by
    simpa only [add_zero, ENNReal.ofReal_toReal hf] using hr
  have he := hc.eventually (eventually_lt_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεr := hball (show ε ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    dsimp [ε]
    linarith)
  obtain ⟨Φ, _, hn⟩ := M.exists_nearOptimal_statistic_neighborhood hC1 θ hW hβ hI hε
  filter_upwards [hn] with t ht
  exact ht.2.2.1.trans_lt ((ENNReal.ofReal_le_ofReal ht.2.2.2.le).trans_lt hεr)
/-- A continuous PSD loss field preserves upper semicontinuity of the full constant. -/
theorem unifiedEfficiencyConstant_varyingWeight_upperSemicontinuousAt
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    (W : U → Matrix (Fin p) (Fin p) ℝ) (hW : ∀ t, (W t).PosSemidef)
    (hcW : ContinuousAt W θ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    UpperSemicontinuousAt (fun t : U => unifiedEfficiencyConstant (M.score t) (W t) hβ) θ := by
  intro r hr
  have hf := unifiedEfficiencyConstant_ne_top (M.score θ) (hW θ) hβ hI
  have hc : ContinuousAt (fun ε : ℝ => ENNReal.ofReal
      ((unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal + ε)) 0 :=
    ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hlt : ENNReal.ofReal ((unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal + 0) < r := by
    simpa only [add_zero, ENNReal.ofReal_toReal hf] using hr
  have he := hc.eventually (eventually_lt_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεr := hball (show ε ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    dsimp [ε]
    linarith)
  obtain ⟨Φ, _, _, hA, hS, hrisk⟩ := M.exists_nearOptimal_statistic_of_C1
    hC1 θ (hW θ) hβ hI hε
  have hbound : ENNReal.ofReal (M.statisticInverseRisk Φ (W θ) β θ) < r :=
    (ENNReal.ofReal_le_ofReal hrisk.le).trans_lt hεr
  have hcont := ENNReal.continuous_ofReal.continuousAt.comp
    (f := fun t => M.statisticInverseRisk Φ (W t) β t)
    (M.statisticInverseRisk_varyingWeight_continuousAt hC1 Φ W β θ hcW hA)
  filter_upwards [M.statisticScoreMatrix_eventually_nonsingular hC1 Φ θ hA,
    M.statisticMixedCovariance_eventually_posDef Φ θ hβ hS,
    hcont.eventually (eventually_lt_nhds hbound)] with t htA htS htR
  exact (M.unifiedEfficiencyConstant_le_inverseRisk Φ t (hW t) hβ htA htS).trans_lt htR

/-- Positive Fisher and a nonzero PSD weight make every unified constant strictly
positive, even when the weight has a kernel. -/
theorem unifiedEfficiencyConstant_toReal_pos (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    0 < (unifiedEfficiencyConstant (M.score θ) W hβ).toReal := by
  have hb := unifiedEfficiencyConstant_sampling_le (M.score θ) hW hβ hI
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher (M.score θ) hW hI] at hb
  have ht := ENNReal.toReal_mono (unifiedEfficiencyConstant_ne_top (M.score θ) hW hβ hI) hb
  rw [ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW hI)] at ht
  exact (finiteInverseLoss_pos hW hW0 hI).trans_le ht

/-- The real constant is bounded above on compact parameter sets for every β.
L¹-C¹ and pointwise positive Fisher suffice; Fisher continuity is not needed. -/
theorem unifiedEfficiencyConstant_compact_upper
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U}
    (hK : IsCompact K) (hKne : K.Nonempty)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    ∃ θ ∈ K, ∀ t ∈ K, (unifiedEfficiencyConstant (M.score t) W hβ).toReal ≤
      (unifiedEfficiencyConstant (M.score θ) W hβ).toReal := by
  have hu : UpperSemicontinuousOn (fun t : U =>
      (unifiedEfficiencyConstant (M.score t) W hβ).toReal) K :=
    fun θ hθ => (M.unifiedEfficiencyConstant_toReal_upperSemicontinuousAt
      hC1 θ hW hβ (hI θ hθ)).upperSemicontinuousWithinAt K
  exact hu.exists_isMaxOn hKne hK

/-- At β=1 the manuscript's extra Fisher continuity gives full parameter continuity.
The hypothesis is restricted to K, and no L¹-C¹ assumption is needed for this endpoint. -/
theorem samplingEfficiencyConstant_continuousOn {K : Set U}
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K) :
    ContinuousOn (fun θ : U => (unifiedEfficiencyConstant (M.score θ) W
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal) K := by
  have hc : ContinuousOn (fun θ : U => finiteInverseLoss W
      (operatorMatrix p (fisherInformation (M.score θ)))) K := by
    intro θ hθ
    exact (finiteInverseLoss_continuousAt W (hI θ hθ)).comp_continuousWithinAt
      (f := fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) (hF θ hθ)
  apply hc.congr
  intro θ hθ
  dsimp only
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher (M.score θ) hW (hI θ hθ),
    ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW (hI θ hθ))]

/-- The sampling endpoint attains a positive minimum and a finite maximum on K.
Together with the Fisher identity this is the β=1 part of
`lem:unified-constant-continuity`, including nonzero singular PSD weights. -/
theorem samplingEfficiencyConstant_compact_bounds {K : Set U}
    (hK : IsCompact K) (hKne : K.Nonempty)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K) :
    ∃ a ∈ K, ∃ b ∈ K,
      0 < (unifiedEfficiencyConstant (M.score a) W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal ∧
      ∀ θ ∈ K,
        (unifiedEfficiencyConstant (M.score a) W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal ≤
          (unifiedEfficiencyConstant (M.score θ) W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal ∧
        (unifiedEfficiencyConstant (M.score θ) W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal ≤
          (unifiedEfficiencyConstant (M.score b) W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal := by
  have hc := M.samplingEfficiencyConstant_continuousOn hW hI hF
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne hc
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hKne hc
  exact ⟨a, ha, b, hb, M.unifiedEfficiencyConstant_toReal_pos a hW hW0
    (by norm_num) (hI a ha), fun θ hθ => ⟨hmin hθ, hmax hθ⟩⟩
end FormalDP.DQMDensityModel
end

end

section

/-! `lem:unified-constant-continuity`: full parameter continuity and compact bounds.
Below β=1 the full information regions are Hausdorff continuous. At β=1 Fisher
continuity is required exactly as in the manuscript. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal Matrix.Norms.Elementwise
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Compactness of the full region and lower semicontinuity of the singular inverse
loss give lower semicontinuity of its minimum. No positive Fisher assumption is needed. -/
theorem unifiedEfficiencyConstant_lowerSemicontinuousAt
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hb : β < 1) :
    LowerSemicontinuousAt (fun t : U => unifiedEfficiencyConstant (M.score t) W hβ) θ := by
  intro a ha
  let S := unifiedInformationRegion (M.score θ) hβ
  have hS : IsCompact S := unifiedInformationRegion_isCompact (M.score θ) hβ
  have hSn : S.Nonempty := unifiedInformationRegion_nonempty (M.score θ) hβ
  obtain ⟨O, hOo, hO⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.mp
    (extendedInverseLoss_lowerSemicontinuousOn W) a
  have hSO : S ⊆ O := by
    intro J hJ
    have hl : a < extendedInverseLoss W J := ha.trans_le
      (iInf_le (fun H : S => extendedInverseLoss W H.val) ⟨J, hJ⟩)
    have hm : J ∈ {H | H.PosSemidef} ∩ (extendedInverseLoss W) ⁻¹' Ioi a :=
      ⟨unifiedInformationRegion_posSemidef (M.score θ) hβ hJ, hl⟩
    rw [hO] at hm
    exact hm.2
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_thickening_subset_open hOo hSO
  have he := M.unifiedInformationRegion_parameter_hausdorff_tendsto hC1 θ hβ hb
  filter_upwards [he.eventually (eventually_lt_nhds hδ)] with t ht
  obtain ⟨J, hJ, hm⟩ := unifiedInformationRegion_exists_loss_min (M.score t) W hβ
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (unifiedInformationRegion_nonempty (M.score t) hβ) hSn
    (unifiedInformationRegion_isCompact (M.score t) hβ).isBounded hS.isBounded
  have hdist : Metric.infDist J S < δ :=
    (Metric.infDist_le_hausdorffDist_of_mem hJ hfin).trans_lt ht
  have hJO : J ∈ O := hthick ((Metric.mem_thickening_iff_infDist_lt hSn).mpr hdist)
  have hmem : J ∈ {H | H.PosSemidef} ∩ O :=
    ⟨unifiedInformationRegion_posSemidef (M.score t) hβ hJ, hJO⟩
  rw [← hO] at hmem
  rw [unifiedEfficiencyConstant_eq_of_min (M.score t) W hβ hJ hm]
  exact hmem.2

/-- Lower semicontinuity also holds for a continuous field of loss weights,
including singular information and weights. -/
theorem unifiedEfficiencyConstant_varyingWeight_lowerSemicontinuousAt
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    (W : U → Matrix (Fin p) (Fin p) ℝ) (hW : ContinuousAt W θ) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) (hb : β < 1) :
    LowerSemicontinuousAt (fun t : U => unifiedEfficiencyConstant (M.score t) (W t) hβ) θ := by
  intro a ha
  let S := unifiedInformationRegion (M.score θ) hβ
  have hS : IsCompact S := unifiedInformationRegion_isCompact (M.score θ) hβ
  have hSn : S.Nonempty := unifiedInformationRegion_nonempty (M.score θ) hβ
  let K := ({W θ} : Set (Matrix (Fin p) (Fin p) ℝ)) ×ˢ S
  have hK : IsCompact K := isCompact_singleton.prod hS
  obtain ⟨O, hOo, hO⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.mp
    (extendedInverseLoss_joint_lowerSemicontinuousOn (p := p)) a
  have hKO : K ⊆ O := by
    rintro ⟨V,J⟩ ⟨hV,hJ⟩
    have hV' : V = W θ := hV
    subst V
    have hl : a < extendedInverseLoss (W θ) J := ha.trans_le
      (iInf_le (fun H : S => extendedInverseLoss (W θ) H.val) ⟨J,hJ⟩)
    have hm : (W θ,J) ∈ {z | z.2.PosSemidef} ∩
        (fun z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
          extendedInverseLoss z.1 z.2) ⁻¹' Ioi a :=
      ⟨unifiedInformationRegion_posSemidef (M.score θ) hβ hJ, hl⟩
    rw [hO] at hm
    exact hm.2
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_thickening_subset_open hOo hKO
  have he := M.unifiedInformationRegion_parameter_hausdorff_tendsto hC1 θ hβ hb
  filter_upwards [he.eventually (eventually_lt_nhds hδ),
    hW.eventually (Metric.ball_mem_nhds (W θ) hδ)] with t ht hw
  obtain ⟨J,hJ,hm⟩ := unifiedInformationRegion_exists_loss_min (M.score t) (W t) hβ
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (unifiedInformationRegion_nonempty (M.score t) hβ) hSn
    (unifiedInformationRegion_isCompact (M.score t) hβ).isBounded hS.isBounded
  have hdist : Metric.infDist J S < δ :=
    (Metric.infDist_le_hausdorffDist_of_mem hJ hfin).trans_lt ht
  obtain ⟨J',hJ',hd⟩ := Metric.mem_thickening_iff.mp
    ((Metric.mem_thickening_iff_infDist_lt hSn).mpr hdist)
  have hJO : (W t,J) ∈ O := hthick (Metric.mem_thickening_iff.mpr
    ⟨(W θ,J'), ⟨rfl,hJ'⟩, by simpa only [Prod.dist_eq, max_lt_iff] using And.intro hw hd⟩)
  have hmem : (W t,J) ∈ {z | z.2.PosSemidef} ∩ O :=
    ⟨unifiedInformationRegion_posSemidef (M.score t) hβ hJ,hJO⟩
  rw [← hO] at hmem
  rw [unifiedEfficiencyConstant_eq_of_min (M.score t) (W t) hβ hJ hm]
  exact hmem.2

/-- For every β<1 the actual efficiency constant is continuous at positive Fisher,
without an extra Fisher-continuity hypothesis. Singular PSD weights are allowed. -/
theorem unifiedEfficiencyConstant_continuousAt_interior
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hb : β < 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    ContinuousAt (fun t : U => unifiedEfficiencyConstant (M.score t) W hβ) θ :=
  continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨M.unifiedEfficiencyConstant_lowerSemicontinuousAt hC1 θ W hβ hb,
      M.unifiedEfficiencyConstant_upperSemicontinuousAt hC1 θ hW hβ hI⟩

/-- The original real-valued constant is continuous on K for all β, imposing Fisher
continuity only when β=1. The zero weight is allowed in this continuity statement. -/
theorem unifiedEfficiencyConstant_continuousOn
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U}
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K) :
    ContinuousOn (fun θ : U => (unifiedEfficiencyConstant (M.score θ) W hβ).toReal) K := by
  rcases lt_or_eq_of_le hβ.2 with hb | rfl
  · intro θ hθ
    have hc := M.unifiedEfficiencyConstant_continuousAt_interior hC1 θ hW hβ hb (hI θ hθ)
    exact ((ENNReal.continuousAt_toReal (unifiedEfficiencyConstant_ne_top (M.score θ) hW hβ
      (hI θ hθ))).comp (f := fun t : U => unifiedEfficiencyConstant (M.score t) W hβ) hc).continuousWithinAt
  · exact M.samplingEfficiencyConstant_continuousOn hW hI (hF rfl)

/-- Joint parameter/weight continuity below the sampling endpoint. -/
theorem unifiedEfficiencyConstant_varyingWeight_continuousAt_interior
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    (W : U → Matrix (Fin p) (Fin p) ℝ) (hW : ∀ t, (W t).PosSemidef)
    (hcW : ContinuousAt W θ) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) (hb : β < 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    ContinuousAt (fun t : U => unifiedEfficiencyConstant (M.score t) (W t) hβ) θ :=
  continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨M.unifiedEfficiencyConstant_varyingWeight_lowerSemicontinuousAt hC1 θ W hcW hβ hb,
      M.unifiedEfficiencyConstant_varyingWeight_upperSemicontinuousAt hC1 θ W hW hcW hβ hI⟩

/-- Full continuity for a variable loss field. Fisher continuity is needed only
at β=1, and only on the parameter set in question. -/
theorem unifiedEfficiencyConstant_varyingWeight_continuousOn
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U}
    (W : U → Matrix (Fin p) (Fin p) ℝ) (hW : ∀ t, (W t).PosSemidef)
    (hcW : ∀ θ ∈ K, ContinuousAt W θ) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K) :
    ContinuousOn (fun θ : U => (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal) K := by
  rcases lt_or_eq_of_le hβ.2 with hb | rfl
  · intro θ hθ
    have hc := M.unifiedEfficiencyConstant_varyingWeight_continuousAt_interior
      hC1 θ W hW (hcW θ hθ) hβ hb (hI θ hθ)
    exact ((ENNReal.continuousAt_toReal (unifiedEfficiencyConstant_ne_top (M.score θ)
      (hW θ) hβ (hI θ hθ))).comp
      (f := fun t : U => unifiedEfficiencyConstant (M.score t) (W t) hβ) hc).continuousWithinAt
  · have hc : ContinuousOn (fun θ : U => finiteInverseLoss (W θ)
        (operatorMatrix p (fisherInformation (M.score θ)))) K := by
      intro θ hθ
      convert! (finiteInverseLoss_joint_continuousAt (W θ) (hI θ hθ)).comp_continuousWithinAt
        (f := fun t : U => (W t,operatorMatrix p (fisherInformation (M.score t))))
        ((hcW θ hθ).continuousWithinAt.prodMk (hF rfl θ hθ)) using 1
    apply hc.congr
    intro θ hθ
    dsimp only
    rw [unifiedEfficiencyConstant_one_eq_finite_fisher (M.score θ) (hW θ) (hI θ hθ),
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg (hW θ) (hI θ hθ))]

/-- A nonvanishing continuous PSD loss field has a strictly positive minimum
and finite maximum efficiency on a nonempty compact parameter set. -/
theorem unifiedEfficiencyConstant_varyingWeight_compact_bounds
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (W : U → Matrix (Fin p) (Fin p) ℝ) (hW : ∀ t, (W t).PosSemidef)
    (hW0 : ∀ θ ∈ K, W θ ≠ 0) (hcW : ∀ θ ∈ K, ContinuousAt W θ)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K) :
    ∃ a ∈ K, ∃ b ∈ K, 0 < (unifiedEfficiencyConstant (M.score a) (W a) hβ).toReal ∧
      ∀ θ ∈ K,
        (unifiedEfficiencyConstant (M.score a) (W a) hβ).toReal ≤
          (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal ∧
        (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal ≤
          (unifiedEfficiencyConstant (M.score b) (W b) hβ).toReal := by
  have hc := M.unifiedEfficiencyConstant_varyingWeight_continuousOn hC1 W hW hcW hβ hI hF
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hKne hc
  obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn hKne hc
  exact ⟨a,ha,b,hb,M.unifiedEfficiencyConstant_toReal_pos a (hW a) (hW0 a ha) hβ (hI a ha),
    fun θ hθ => ⟨hmin hθ,hmax hθ⟩⟩

/-- Full compact bounds in `lem:unified-constant-continuity`: the positive minimum
and finite maximum are attained at actual parameters. No invertibility of W is required. -/
theorem unifiedEfficiencyConstant_compact_bounds
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U}
    (hK : IsCompact K) (hKne : K.Nonempty)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K) :
    ∃ a ∈ K, ∃ b ∈ K, 0 < (unifiedEfficiencyConstant (M.score a) W hβ).toReal ∧
      ∀ θ ∈ K,
        (unifiedEfficiencyConstant (M.score a) W hβ).toReal ≤
          (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ∧
        (unifiedEfficiencyConstant (M.score θ) W hβ).toReal ≤
          (unifiedEfficiencyConstant (M.score b) W hβ).toReal := by
  have hc := M.unifiedEfficiencyConstant_continuousOn hC1 hW hβ hI hF
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne hc
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hKne hc
  exact ⟨a, ha, b, hb, M.unifiedEfficiencyConstant_toReal_pos a hW hW0 hβ (hI a ha),
    fun θ hθ => ⟨hmin hθ, hmax hθ⟩⟩

end FormalDP.DQMDensityModel
end

end


noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {p m : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

omit [SigmaFinite μ] in
/-- The nonzero derivative condition in the compact target theorem gives a
strictly positive real efficiency constant, even for a rank-deficient derivative. -/
theorem targetEfficiencyConstant_pos (θ : U) {B : E p →L[ℝ] E m} (hB : B ≠ 0)
    {W : E m →L[ℝ] E m} (hW : PositiveDefinite W)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ))).PosDef) :
    0 < (unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight B W)) hβ).toReal := by
  have hWp : PositiveSemidefinite W :=
    (operatorMatrix_posSemidef_iff W).mp (((operatorMatrix_posDef_iff W).mpr hW).posSemidef)
  apply M.unifiedEfficiencyConstant_toReal_pos θ
    ((operatorMatrix_posSemidef_iff _).mpr (pullbackWeight_positiveSemidefinite B hWp)) _ hβ hI
  intro he
  apply hB
  apply (pullbackWeight_eq_zero_iff B hW).mp
  exact (operatorMatrix p).injective (by simpa using he)

omit [SigmaFinite μ] in
/-- Continuous nonzero target derivatives give continuous, uniformly positive
and bounded efficiency constants on compact sets (`thm:differentiable-target-compact`).
This is the constants part of the theorem, before constructing target estimators. -/
theorem targetEfficiencyConstant_compact_bounds
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K : Set U}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (B : U → E p →L[ℝ] E m) (hcB : ∀ θ ∈ K, ContinuousAt B θ)
    (hB : ∀ θ ∈ K, B θ ≠ 0) {W : E m →L[ℝ] E m} (hW : PositiveDefinite W)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hI : ∀ θ ∈ K, (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ))) K) :
    let C := fun θ : U =>
      (unifiedEfficiencyConstant (M.score θ) (operatorMatrix p (pullbackWeight (B θ) W)) hβ).toReal
    ContinuousOn C K ∧ ∃ a ∈ K, ∃ b ∈ K, 0 < C a ∧
      ∀ θ ∈ K, C a ≤ C θ ∧ C θ ≤ C b := by
  let V := fun θ : U => operatorMatrix p (pullbackWeight (B θ) W)
  have hWp : PositiveSemidefinite W :=
    (operatorMatrix_posSemidef_iff W).mp (((operatorMatrix_posDef_iff W).mpr hW).posSemidef)
  have hV : ∀ θ, (V θ).PosSemidef := fun θ =>
    (operatorMatrix_posSemidef_iff _).mpr (pullbackWeight_positiveSemidefinite (B θ) hWp)
  have hV0 : ∀ θ ∈ K, V θ ≠ 0 := by
    intro θ hθ he
    apply hB θ hθ
    apply (pullbackWeight_eq_zero_iff (B θ) hW).mp
    exact (operatorMatrix p).injective (by simpa [V] using he)
  have hcV : ∀ θ ∈ K, ContinuousAt V θ := by
    intro θ hθ
    have hc := continuous_pullbackWeight (p := p) (m := m)
    have hp : ContinuousAt (fun t : U => pullbackWeight (B t) W) θ := by
      convert! hc.continuousAt.comp (f := fun t : U => (B t,W))
        ((hcB θ hθ).prodMk continuousAt_const) using 1
    exact (operatorMatrix p).continuous.continuousAt.comp
      (f := fun t : U => pullbackWeight (B t) W) hp
  exact ⟨M.unifiedEfficiencyConstant_varyingWeight_continuousOn hC1 V hV hcV hβ hI hF,
    M.unifiedEfficiencyConstant_varyingWeight_compact_bounds hC1 hK hKne V hV hV0 hcV hβ hI hF⟩

end FormalDP.DQMDensityModel
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Continuity of the target constant on K uses target regularity only near K. -/
theorem targetEfficiencyConstant_continuousOn
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) {K N : Set (E p)}
    (hN : IsOpen N) (hKN : K ⊆ N) (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (L : E d →L[ℝ] E d) (hL : PositiveSemidefinite L)
    {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hF : β = 1 → ContinuousOn (fun θ : U => operatorMatrix p (fisherInformation (M.score θ)))
      (Subtype.val ⁻¹' K)) :
    ContinuousOn (fun θ : U => (unifiedEfficiencyConstant (M.score θ)
      (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) hβ).toReal)
      (Subtype.val ⁻¹' K) := by
  apply M.unifiedEfficiencyConstant_varyingWeight_continuousOn hC1 _
    (fun θ => (operatorMatrix_posSemidef_iff _).mpr
      (pullbackWeight_positiveSemidefinite (fderiv ℝ ψ θ.val) hL)) _ hβ hI hF
  intro θ hθ
  have hd := ((hψ.continuousOn_fderiv_of_isOpen hN (by norm_num)) θ.val
    (hKN hθ)).continuousAt (hN.mem_nhds (hKN hθ))
  have hB : ContinuousAt (fun t : U => fderiv ℝ ψ t.val) θ :=
    hd.comp (f := Subtype.val) continuous_subtype_val.continuousAt
  have hp : ContinuousAt (fun t : U => pullbackWeight (fderiv ℝ ψ t.val) L) θ := by
    convert! (continuous_pullbackWeight (p := p) (m := d)).continuousAt.comp
      (f := fun t : U => (fderiv ℝ ψ t.val,L)) (hB.prodMk continuousAt_const) using 1
  exact (operatorMatrix p).continuous.continuousAt.comp
    (f := fun t : U => pullbackWeight (fderiv ℝ ψ t.val) L) hp

end FormalDP.DQMDensityModel
end
