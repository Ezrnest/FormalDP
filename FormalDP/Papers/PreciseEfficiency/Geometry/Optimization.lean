import FormalDP.LinearAlgebra.InverseLoss
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.FisherBounds
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Region
import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.RegionContinuity
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation
import Mathlib.Topology.MetricSpace.Sequences
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation
import FormalDP.LinearAlgebra.InverseGeometry
import FormalDP.Papers.PreciseEfficiency.Geometry.Convexity
import FormalDP.LinearAlgebra.GeneralizedInverse

/-!
# Papers / PreciseEfficiency / Geometry / Optimization

Optimization over information regions identifies the efficiency constants and their endpoints.
-/

section

/-! Fixed-distribution efficiency constant, `def:diameter-score-constant`.
The bridge from the manuscript's regular parametric model to `Score` is separate. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {p : ℕ} {X : Type*} [MeasurableSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- The infimum in the diameter-score efficiency constant is attained. -/
theorem diameterMatrixInformationRegion_exists_loss_min (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) :
    ∃ J ∈ diameterMatrixInformationRegion s,
      IsMinOn (extendedInverseLoss W) (diameterMatrixInformationRegion s) J :=
  extendedInverseLoss_exists_min W (diameterMatrixInformationRegion_nonempty s)
    (diameterMatrixInformationRegion_isCompact s) (fun _ hJ => diameterMatrixInformationRegion_posSemidef s hJ)

/-- Positive Fisher information supplies a finite feasible loss and hence a finite minimum. -/
theorem diameterMatrixInformationRegion_exists_finite_loss_min (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : Matrix.PosDef (operatorMatrix p (fisherInformation s))) :
    ∃ J ∈ diameterMatrixInformationRegion s,
      IsMinOn (extendedInverseLoss W) (diameterMatrixInformationRegion s) J ∧
        extendedInverseLoss W J ≠ ⊤ := by
  obtain ⟨A, hA, hp⟩ := (exists_posDef_matrixInformation_iff s).mpr hI
  obtain ⟨J, hJ, hm⟩ := diameterMatrixInformationRegion_exists_loss_min s W
  refine ⟨J, hJ, hm, ?_⟩
  exact ne_top_of_le_ne_top (extendedInverseLoss_ne_top hW hp) (isMinOn_iff.mp hm A hA)

/-- One half of the minimal extended inverse-information loss. -/
def privateEfficiencyConstant (s : Score μ p) (W : Matrix (Fin p) (Fin p) ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ⨅ J : diameterMatrixInformationRegion s, extendedInverseLoss W J

theorem privateEfficiencyConstant_eq_of_min (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J ∈ diameterMatrixInformationRegion s)
    (hm : IsMinOn (extendedInverseLoss W) (diameterMatrixInformationRegion s) J) :
    privateEfficiencyConstant s W = (2 : ℝ≥0∞)⁻¹ * extendedInverseLoss W J := by
  unfold privateEfficiencyConstant
  congr 1
  apply le_antisymm
  · exact iInf_le (fun A : diameterMatrixInformationRegion s => extendedInverseLoss W A) ⟨J, hJ⟩
  · exact le_iInf (fun A => isMinOn_iff.mp hm A A.property)

theorem privateEfficiencyConstant_zero_weight (s : Score μ p) : privateEfficiencyConstant s 0 = 0 := by
  haveI : Nonempty (diameterMatrixInformationRegion s) := (diameterMatrixInformationRegion_nonempty s).to_subtype
  simp [privateEfficiencyConstant, extendedInverseLoss_zero_weight]

theorem privateEfficiencyConstant_ne_top (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : Matrix.PosDef (operatorMatrix p (fisherInformation s))) :
    privateEfficiencyConstant s W ≠ ⊤ := by
  obtain ⟨J, hJ, hm, hf⟩ := diameterMatrixInformationRegion_exists_finite_loss_min s hW hI
  rw [privateEfficiencyConstant_eq_of_min s W hJ hm]
  exact ENNReal.mul_ne_top (by norm_num) hf
end FormalDP
end

end

section

/-! Privacy constant identification in `eq:unified-regime-identities` and
`lem:unified-info-identification`, including singular weights and infinite loss. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- A private minimizer becomes a unified privacy-endpoint minimizer after doubling information. -/
theorem private_minimizer_to_unified_zero (s : Score μ p) (W : Matrix (Fin p) (Fin p) ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J ∈ diameterMatrixInformationRegion s)
    (hm : IsMinOn (extendedInverseLoss W) (diameterMatrixInformationRegion s) J) :
    IsMinOn (extendedInverseLoss W)
      (unifiedInformationRegion s (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1))
      ((2 : ℝ) • J) := by
  rw [unifiedInformationRegion_zero]
  exact extendedInverseLoss_isMinOn_smul W (fun _ hA => diameterMatrixInformationRegion_posSemidef s hA)
    hJ hm (by norm_num)

/-- The full constant identity, without assuming positive Fisher information or finite loss. -/
theorem unifiedEfficiencyConstant_zero (s : Score μ p) (W : Matrix (Fin p) (Fin p) ℝ) :
    unifiedEfficiencyConstant s W
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) = privateEfficiencyConstant s W := by
  obtain ⟨J, hJ, hm⟩ := diameterMatrixInformationRegion_exists_loss_min s W
  have hU : (2 : ℝ) • J ∈ unifiedInformationRegion s
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) := by
    rw [unifiedInformationRegion_zero]
    exact ⟨J, hJ, rfl⟩
  rw [unifiedEfficiencyConstant_eq_of_min s W _ hU (private_minimizer_to_unified_zero s W hJ hm),
    privateEfficiencyConstant_eq_of_min s W hJ hm,
    extendedInverseLoss_smul_information W (diameterMatrixInformationRegion_posSemidef s hJ) (by norm_num)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem unifiedEfficiencyConstant_zero_ne_top (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : Matrix.PosDef (operatorMatrix p (fisherInformation s))) :
    unifiedEfficiencyConstant s W
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) ≠ ⊤ := by
  rw [unifiedEfficiencyConstant_zero]
  exact privateEfficiencyConstant_ne_top s hW hI
end FormalDP
end

end

section

/-! `eq:unified-constant-fisher-limit`: comparison with fixed truncated statistics
before the truncation limit, retaining PSD weights and positive Fisher information. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {d p : ℕ}

/-- Each actual statistic supplies an upper bound for the extended efficiency constant. -/
theorem unifiedEfficiencyConstant_le_statistic (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s W hβ ≤ extendedInverseLoss W (unifiedStatisticInformation s Φ hβ) :=
  iInf_le (fun J : unifiedInformationRegion s hβ => extendedInverseLoss W J)
    ⟨unifiedStatisticInformation s Φ hβ, subset_closure ⟨d, Φ, rfl⟩⟩

/-- Positive information persists locally along a continuous same-statistic path. -/
theorem unifiedStatisticPath_eventually_posDef (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (hV : (statisticCovarianceMatrix Φ μ).PosDef) (β : Set.Icc (0 : ℝ) 1)
    (hH : (unifiedStatisticPath s Φ β).PosDef) :
    ∀ᶠ b in nhds β, (unifiedStatisticPath s Φ b).PosDef := by
  have hd := ((unifiedStatisticPath_continuous_of_covariance_posDef s Φ hV).matrix_det).tendsto β
  filter_upwards [hd.eventually (eventually_gt_nhds hH.det_pos)] with b hb
  exact (unifiedStatisticInformation_posSemidef s Φ b.property).posDef_iff_det_ne_zero.mpr hb.ne'

theorem unifiedStatisticPath_extendedLoss_continuousAt (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hV : (statisticCovarianceMatrix Φ μ).PosDef) (β : Set.Icc (0 : ℝ) 1)
    (hH : (unifiedStatisticPath s Φ β).PosDef) :
    ContinuousAt (fun b => extendedInverseLoss W (unifiedStatisticPath s Φ b)) β := by
  have hc := ENNReal.continuous_ofReal.continuousAt.comp
    (unifiedStatisticPath_loss_continuousAt s Φ W hV β hH)
  apply hc.congr_of_eventuallyEq
  filter_upwards [unifiedStatisticPath_eventually_posDef s Φ hV β hH] with b hb
  exact extendedInverseLoss_eq_finite hW hb

/-- The efficiency constant tends to the Fisher benchmark along the closed beta interval.
In particular this includes the manuscript's left-hand sampling limit. -/
theorem unifiedEfficiencyConstant_tendsto_sampling (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    Filter.Tendsto (fun b : Set.Icc (0 : ℝ) 1 => unifiedEfficiencyConstant s W b.property)
      (nhds (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      (nhds (ENNReal.ofReal (finiteInverseLoss W (operatorMatrix p (fisherInformation s))))) := by
  let e : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Filter.Eventually.of_forall
    intro b
    have hb := unifiedEfficiencyConstant_sampling_le s hW b.property hI
    rw [unifiedEfficiencyConstant_one_eq_finite_fisher s hW hI] at hb
    exact ha.trans_le hb
  · intro c hc
    have hl := ENNReal.tendsto_ofReal (truncatedSamplingLoss_tendsto s W hI)
    obtain ⟨n, hV, hH, hn⟩ := (truncatedStatisticCovariance_eventually_posDef s hI |>.and
      ((truncatedSamplingInformation_eventually_posDef s hI).and
        (hl.eventually (eventually_lt_nhds hc)))).exists
    have hn' : extendedInverseLoss W (unifiedStatisticPath s (truncatedScoreStatistic s n) e) < c := by
      rw [extendedInverseLoss_eq_finite hW hH]
      exact hn
    have hcont := unifiedStatisticPath_extendedLoss_continuousAt s (truncatedScoreStatistic s n)
      hW hV e hH
    filter_upwards [hcont.eventually (eventually_lt_nhds hn')] with b hb
    exact (unifiedEfficiencyConstant_le_statistic s (truncatedScoreStatistic s n) W b.property).trans_lt hb

theorem unifiedEfficiencyConstant_continuousAt_sampling (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    ContinuousAt (fun b : Set.Icc (0 : ℝ) 1 => unifiedEfficiencyConstant s W b.property)
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by
  change Filter.Tendsto _ _ (nhds (unifiedEfficiencyConstant s W _))
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher s hW hI]
  exact unifiedEfficiencyConstant_tendsto_sampling s hW hI

/-- Real-valued trace formulation of the same finite Fisher limit. -/
theorem unifiedEfficiencyConstant_toReal_tendsto_sampling (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    Filter.Tendsto (fun b : Set.Icc (0 : ℝ) 1 => (unifiedEfficiencyConstant s W b.property).toReal)
      (nhds (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      (nhds (Matrix.trace (W * (operatorMatrix p (fisherInformation s))⁻¹))) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (unifiedEfficiencyConstant_tendsto_sampling s hW hI)
  rw [ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW hI)] at ht
  exact ht
end FormalDP
end

end

section

/-! Actual parameter-dimensional near-optimal statistics, including both beta endpoints.
The mean-map regularity and inverse estimator construction are subsequent model steps. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.Elementwise
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Positive definite region points approximate the possibly singular optimizer at every β<1. -/
theorem unifiedInformationRegion_posDef_near_min (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ H ∈ unifiedInformationRegion s hβ, H.PosDef ∧
      finiteInverseLoss W H < (unifiedEfficiencyConstant s W hβ).toReal + ε := by
  obtain ⟨A, hA, hm, hf⟩ := unifiedInformationRegion_exists_finite_loss_min s hW hβ hI
  obtain ⟨B, hB, hBp⟩ := (exists_posDef_unifiedInformation_iff s hβ).mpr hI
  obtain ⟨t, ht0, ht1, hp, hloss⟩ := exists_posDef_near_loss hW
    (unifiedInformationRegion_posSemidef s hβ hA) hBp hf hε
  refine ⟨(1 - t) • A + t • B, ?_, hp, ?_⟩
  · exact unifiedInformationRegion_convex s hβ hlt hA hB
      (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  · rwa [unifiedEfficiencyConstant_eq_of_min s W hβ hA hm]

/-- Every positive region point is approached in inverse loss by actual p-dimensional
statistics whose information is positive definite. -/
theorem exists_statistic_near_posDef_information (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H ∈ unifiedInformationRegion s hβ)
    (hp : H.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : UnitDiameterStatistic X (E p), (unifiedStatisticInformation s Φ hβ).PosDef ∧
      finiteInverseLoss W (unifiedStatisticInformation s Φ hβ) < finiteInverseLoss W H + ε := by
  letI : FirstCountableTopology (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin p → Fin p → ℝ))
  rw [unifiedInformationRegion_fixed_dimension] at hH
  obtain ⟨J, hJ, ht⟩ := mem_closure_iff_seq_limit.mp hH
  have hdet := (continuous_id.matrix_det.tendsto H).comp ht
  have hloss := (finiteInverseLoss_continuousAt W hp).tendsto.comp ht
  obtain ⟨n, hnd, hnl⟩ := ((hdet.eventually (eventually_gt_nhds hp.det_pos)).and
    (hloss.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε)))).exists
  obtain ⟨Φ, he⟩ := hJ n
  refine ⟨Φ, ?_, ?_⟩
  · apply (unifiedStatisticInformation_posSemidef s Φ hβ).posDef_iff_det_ne_zero.mpr
    simpa only [Function.comp_apply, id_eq, ← he] using hnd.ne'
  · simpa only [Function.comp_apply, ← he] using hnl

/-- All β∈[0,1] admit actual diameter-one p-dimensional statistics with positive
information and loss arbitrarily close to the unified constant. -/
theorem exists_nearOptimal_unified_statistic (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : UnitDiameterStatistic X (E p), (unifiedStatisticInformation s Φ hβ).PosDef ∧
      finiteInverseLoss W (unifiedStatisticInformation s Φ hβ) <
        (unifiedEfficiencyConstant s W hβ).toReal + ε := by
  rcases lt_or_eq_of_le hβ.2 with hlt | rfl
  · obtain ⟨H, hH, hp, hloss⟩ := unifiedInformationRegion_posDef_near_min s hW hβ hlt hI (half_pos hε)
    obtain ⟨Φ, hΦ, hb⟩ := exists_statistic_near_posDef_information s W hβ hH hp (half_pos hε)
    exact ⟨Φ, hΦ, by linarith⟩
  · have hl := truncatedSamplingLoss_tendsto s W hI
    obtain ⟨n, hn, hb⟩ := ((truncatedSamplingInformation_eventually_posDef s hI).and
      (hl.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε)))).exists
    refine ⟨truncatedScoreStatistic s n, hn, ?_⟩
    rw [unifiedEfficiencyConstant_one_eq_finite_fisher s hW hI,
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW hI)]
    exact hb

/-- The near-optimal statistic has an invertible score matrix and the exact covariance
formula used by the moment-map inverse estimator, for every β including one. -/
theorem exists_nearOptimal_inverse_statistic (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : UnitDiameterStatistic X (E p), (statisticScoreMatrix s Φ).det ≠ 0 ∧
      (mixedCovariance (statisticCovarianceMatrix Φ μ) β).PosDef ∧
      Matrix.trace (W * ((statisticScoreMatrix s Φ)⁻¹ *
        mixedCovariance (statisticCovarianceMatrix Φ μ) β *
        (statisticScoreMatrix s Φ)⁻¹.conjTranspose)) <
          (unifiedEfficiencyConstant s W hβ).toReal + ε := by
  obtain ⟨Φ, hΦ, hloss⟩ := exists_nearOptimal_unified_statistic s hW hβ hI hε
  obtain ⟨ha, hv, he⟩ := unifiedMatrixInformation_posDef_inversion
    (statisticScoreMatrix s Φ) (statisticCovarianceMatrix_posSemidef (μ := μ) Φ) hβ hΦ
  refine ⟨Φ, ha, hv, ?_⟩
  rw [he]
  exact hloss
end FormalDP
end

end

section

/-! Approximation of a prescribed positive information matrix by actual
parameter-dimensional statistics, retaining the inverse covariance and loss. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal Matrix Matrix.Norms.Elementwise
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Positive loss weights force every finite-loss PSD information matrix to
be positive definite; singular kernel directions cannot be hidden by the loss. -/
theorem posDef_of_extendedInverseLoss_ne_top
    {W H : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) (hH : H.PosSemidef)
    (hf : extendedInverseLoss W H ≠ ⊤) : H.PosDef := by
  have hk := (extendedInverseLoss_ne_top_iff_kernel hW.posSemidef hH).mp hf
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hH.isHermitian
  intro x hx
  have hn := hH.dotProduct_mulVec_nonneg x
  by_contra hp
  have hz : star x ⬝ᵥ (H *ᵥ x) = 0 := le_antisymm (not_lt.mp hp) hn
  have he := hk x ((hH.dotProduct_mulVec_zero_iff x).mp hz)
  have hw := hW.dotProduct_mulVec_pos hx
  rw [he, dotProduct_zero] at hw
  exact lt_irrefl _ hw

/-- Any minimizing information matrix is positive definite for positive loss
and Fisher matrices, at every beta including the sampling endpoint. -/
theorem unifiedInformation_minimizer_posDef (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H ∈ unifiedInformationRegion s hβ)
    (hm : IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) H) : H.PosDef := by
  apply posDef_of_extendedInverseLoss_ne_top hW (unifiedInformationRegion_posSemidef s hβ hH)
  rw [← unifiedEfficiencyConstant_eq_of_min s W hβ hH hm]
  exact unifiedEfficiencyConstant_ne_top s hW.posSemidef hβ hI

/-- A prescribed positive region point has an everywhere-positive generating
sequence in parameter dimension. The target is fixed before selecting statistics. -/
theorem exists_statistic_sequence_tendsto_information (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H ∈ unifiedInformationRegion s hβ)
    (hp : H.PosDef) :
    ∃ Φ : ℕ → UnitDiameterStatistic X (E p),
      (∀ n, (unifiedStatisticInformation s (Φ n) hβ).PosDef) ∧
      Tendsto (fun n => unifiedStatisticInformation s (Φ n) hβ) atTop (𝓝 H) := by
  classical
  letI : FirstCountableTopology (Matrix (Fin p) (Fin p) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin p → Fin p → ℝ))
  rw [unifiedInformationRegion_fixed_dimension] at hH
  obtain ⟨J, hJ, ht⟩ := mem_closure_iff_seq_limit.mp hH
  choose Φ hΦ using hJ
  have hd := (continuous_id.matrix_det.tendsto H).comp ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.eventually (eventually_gt_nhds hp.det_pos))
  refine ⟨fun n => Φ (n + N), ?_, ?_⟩
  · intro n
    apply (unifiedStatisticInformation_posSemidef s _ hβ).posDef_iff_det_ne_zero.mpr
    rw [← hΦ]
    exact (hN (n + N) (by omega)).ne'
  · simpa only [Function.comp_def, hΦ] using ht.comp (tendsto_add_atTop_nat N)

/-- The same sequence has invertible score derivatives and actual inverse-map
covariances converging to the inverse of the prescribed information target. -/
theorem exists_inverse_statistic_sequence (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H ∈ unifiedInformationRegion s hβ)
    (hp : H.PosDef) :
    ∃ Φ : ℕ → UnitDiameterStatistic X (E p),
      (∀ n, (unifiedStatisticInformation s (Φ n) hβ).PosDef ∧
        (statisticScoreMatrix s (Φ n)).det ≠ 0 ∧
        (mixedCovariance (statisticCovarianceMatrix (Φ n) μ) β).PosDef ∧
        (statisticScoreMatrix s (Φ n))⁻¹ *
          mixedCovariance (statisticCovarianceMatrix (Φ n) μ) β *
          (statisticScoreMatrix s (Φ n))⁻¹.conjTranspose =
            (unifiedStatisticInformation s (Φ n) hβ)⁻¹) ∧
      Tendsto (fun n => unifiedStatisticInformation s (Φ n) hβ) atTop (𝓝 H) ∧
      Tendsto (fun n => (statisticScoreMatrix s (Φ n))⁻¹ *
          mixedCovariance (statisticCovarianceMatrix (Φ n) μ) β *
          (statisticScoreMatrix s (Φ n))⁻¹.conjTranspose) atTop (𝓝 H⁻¹) := by
  obtain ⟨Φ, hΦ, ht⟩ := exists_statistic_sequence_tendsto_information s hβ hH hp
  have hi (n : ℕ) := unifiedMatrixInformation_posDef_inversion (statisticScoreMatrix s (Φ n))
    (statisticCovarianceMatrix_posSemidef (μ := μ) (Φ n)) hβ (hΦ n)
  refine ⟨Φ, fun n => ⟨hΦ n, hi n⟩, ht, ?_⟩
  simpa only [Function.comp_def, (hi _).2.2, unifiedStatisticInformation] using (posDef_inverse_continuousAt hp).tendsto.comp ht

/-- Approximating any chosen optimizer also attains its loss, on the same
statistics whose exact inverse covariances converge. No uniqueness is assumed. -/
theorem exists_optimizer_inverse_statistic_sequence (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H ∈ unifiedInformationRegion s hβ)
    (hm : IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) H) :
    ∃ Φ : ℕ → UnitDiameterStatistic X (E p),
      (∀ n, (unifiedStatisticInformation s (Φ n) hβ).PosDef ∧
        (statisticScoreMatrix s (Φ n)).det ≠ 0 ∧
        (mixedCovariance (statisticCovarianceMatrix (Φ n) μ) β).PosDef ∧
        (statisticScoreMatrix s (Φ n))⁻¹ *
          mixedCovariance (statisticCovarianceMatrix (Φ n) μ) β *
          (statisticScoreMatrix s (Φ n))⁻¹.conjTranspose =
            (unifiedStatisticInformation s (Φ n) hβ)⁻¹) ∧
      Tendsto (fun n => unifiedStatisticInformation s (Φ n) hβ) atTop (𝓝 H) ∧
      Tendsto (fun n => (statisticScoreMatrix s (Φ n))⁻¹ *
          mixedCovariance (statisticCovarianceMatrix (Φ n) μ) β *
          (statisticScoreMatrix s (Φ n))⁻¹.conjTranspose) atTop (𝓝 H⁻¹) ∧
      Tendsto (fun n => Matrix.trace (W * ((statisticScoreMatrix s (Φ n))⁻¹ *
          mixedCovariance (statisticCovarianceMatrix (Φ n) μ) β *
          (statisticScoreMatrix s (Φ n))⁻¹.conjTranspose))) atTop
        (𝓝 (unifiedEfficiencyConstant s W hβ).toReal) := by
  have hp := unifiedInformation_minimizer_posDef s hW hβ hI hH hm
  obtain ⟨Φ, hΦ, ht, hi⟩ := exists_inverse_statistic_sequence s hβ hH hp
  refine ⟨Φ, hΦ, ht, hi, ?_⟩
  have he : (unifiedEfficiencyConstant s W hβ).toReal = finiteInverseLoss W H := by
    rw [unifiedEfficiencyConstant_eq_of_min s W hβ hH hm,
      extendedInverseLoss_eq_finite hW.posSemidef hp,
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hp)]
  rw [he]
  simpa only [(hΦ _).2.2.2, finiteInverseLoss, Function.comp_def] using
    (finiteInverseLoss_continuousAt W hp).tendsto.comp ht
end FormalDP
end

end

section

/-! Uniqueness of the positive-weight optimizing information matrix over the
whole beta range. No uniqueness of generating statistics is asserted. -/
noncomputable section
open MeasureTheory
open scoped Topology ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- At the sampling endpoint the only optimizing information matrix is Fisher. -/
theorem unifiedInformation_one_minimizer_eq_fisher (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H ∈ unifiedInformationRegion s (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1))
    (hm : IsMinOn (extendedInverseLoss W)
      (unifiedInformationRegion s (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) H) :
    H = operatorMatrix p (fisherInformation s) := by
  have hp := unifiedInformation_minimizer_posDef s hW _ hI hH hm
  by_contra hne
  have hs := finiteInverseLoss_strict_antitone hW hp hI
    (unifiedInformationRegion_one_le_fisher s hH) hne
  have h := isMinOn_iff.mp hm _ (fisher_mem_unifiedInformationRegion_one s hI)
  rw [extendedInverseLoss_eq_finite hW.posSemidef hp,
    extendedInverseLoss_eq_finite hW.posSemidef hI] at h
  have hl := (ENNReal.ofReal_le_ofReal_iff (finiteInverseLoss_nonneg hW.posSemidef hI)).mp h
  exact (not_lt.mpr hl) hs

/-- Every two minimizers coincide, for beta below one and at the sampling endpoint. -/
theorem unifiedInformation_minimizer_unique (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {H J : Matrix (Fin p) (Fin p) ℝ}
    (hH : H ∈ unifiedInformationRegion s hβ)
    (hmH : IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) H)
    (hJ : J ∈ unifiedInformationRegion s hβ)
    (hmJ : IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) J) : H = J := by
  rcases lt_or_eq_of_le hβ.2 with hlt | rfl
  · have hp := unifiedInformation_minimizer_posDef s hW hβ hI hH hmH
    have jp := unifiedInformation_minimizer_posDef s hW hβ hI hJ hmJ
    by_contra hne
    let C := (1 / 2 : ℝ) • H + (1 / 2 : ℝ) • J
    have cp : C.PosDef := posDef_convexCombination hp jp (by norm_num) (by norm_num) (by norm_num)
    have cm : C ∈ unifiedInformationRegion s hβ :=
      unifiedInformationRegion_convex s hβ hlt hH hJ (by norm_num) (by norm_num) (by norm_num)
    have hh := isMinOn_iff.mp hmH C cm
    have hj := isMinOn_iff.mp hmJ C cm
    rw [extendedInverseLoss_eq_finite hW.posSemidef hp,
      extendedInverseLoss_eq_finite hW.posSemidef cp] at hh
    rw [extendedInverseLoss_eq_finite hW.posSemidef jp,
      extendedInverseLoss_eq_finite hW.posSemidef cp] at hj
    have hh' := (ENNReal.ofReal_le_ofReal_iff (finiteInverseLoss_nonneg hW.posSemidef cp)).mp hh
    have hj' := (ENNReal.ofReal_le_ofReal_iff (finiteInverseLoss_nonneg hW.posSemidef cp)).mp hj
    have hs := finiteInverseLoss_strict_convexCombination hW hp jp hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    change finiteInverseLoss W C < _ at hs
    linarith
  · exact (unifiedInformation_one_minimizer_eq_fisher s hW hI hH hmH).trans
      (unifiedInformation_one_minimizer_eq_fisher s hW hI hJ hmJ).symm

/-- The compact information problem has a unique minimizer for positive weights. -/
theorem existsUnique_unifiedInformation_minimizer (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    ∃! H, H ∈ unifiedInformationRegion s hβ ∧
      IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) H := by
  obtain ⟨H, hH, hm, _⟩ := unifiedInformationRegion_exists_finite_loss_min s hW.posSemidef hβ hI
  exact ⟨H, ⟨hH, hm⟩, fun J hJ => unifiedInformation_minimizer_unique s hW hβ hI hJ.1 hJ.2 hH hm⟩

/-- The unique positive-weight optimizing information matrix. -/
def optimalUnifiedInformation (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) : Matrix (Fin p) (Fin p) ℝ :=
  (existsUnique_unifiedInformation_minimizer s hW hβ hI).exists.choose

theorem optimalUnifiedInformation_spec (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    optimalUnifiedInformation s hW hβ hI ∈ unifiedInformationRegion s hβ ∧
      IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ)
        (optimalUnifiedInformation s hW hβ hI) :=
  (existsUnique_unifiedInformation_minimizer s hW hβ hI).exists.choose_spec

theorem optimalUnifiedInformation_posDef (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    (optimalUnifiedInformation s hW hβ hI).PosDef :=
  unifiedInformation_minimizer_posDef s hW hβ hI
    (optimalUnifiedInformation_spec s hW hβ hI).1 (optimalUnifiedInformation_spec s hW hβ hI).2

theorem optimalUnifiedInformation_one (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    optimalUnifiedInformation s hW (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hI =
      operatorMatrix p (fisherInformation s) :=
  unifiedInformation_one_minimizer_eq_fisher s hW hI
    (optimalUnifiedInformation_spec s hW _ hI).1 (optimalUnifiedInformation_spec s hW _ hI).2
end FormalDP
end

end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- The unified variational constant lies above the interpolation of its
endpoint constants. Near-optimal square statistics transfer the exact
same-statistic inverse-loss identity to the full information region. -/
theorem unifiedEfficiencyConstant_toReal_ge_endpoints (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    β * (unifiedEfficiencyConstant s W
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal +
    (1 - β) * (unifiedEfficiencyConstant s W
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal ≤
        (unifiedEfficiencyConstant s W hβ).toReal := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨Φ, hΦ, hnear⟩ := exists_nearOptimal_unified_statistic s hW hβ hI hε
  have hA := (unifiedMatrixInformation_posDef_inversion (statisticScoreMatrix s Φ)
    (statisticCovarianceMatrix_posSemidef (μ := μ) Φ) hβ hΦ).1
  have hV := statisticCovarianceMatrix_posDef_of_score_det s Φ hA
  have hl {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      (unifiedEfficiencyConstant s W hb).toReal ≤
        finiteInverseLoss W (unifiedStatisticInformation s Φ hb) := by
    have hp : (unifiedStatisticInformation s Φ hb).PosDef :=
      unifiedMatrixInformation_posDef_of_invertible hA hV hb
    have ht := unifiedEfficiencyConstant_le_statistic s Φ W hb
    rw [extendedInverseLoss_eq_finite hW hp] at ht
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    simpa only [ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW hp)] using hh
  have hone := mul_le_mul_of_nonneg_left
    (hl (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) hβ.1
  have hzero := mul_le_mul_of_nonneg_left
    (hl (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) (sub_nonneg.mpr hβ.2)
  have he := unifiedMatrixInformation_loss_interpolation hA hV W hβ
  change finiteInverseLoss W (unifiedStatisticInformation s Φ hβ) =
    β * finiteInverseLoss W (unifiedStatisticInformation s Φ
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) +
    (1 - β) * finiteInverseLoss W (unifiedStatisticInformation s Φ
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) at he
  linarith

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Nonnegative loss scaling commutes with the complete variational problem,
including zero weight and infinite unscaled loss. -/
theorem unifiedEfficiencyConstant_smul_weight (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) {c : ℝ} (hc : 0 ≤ c)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s (c • W) hβ = ENNReal.ofReal c * unifiedEfficiencyConstant s W hβ := by
  letI : Nonempty (unifiedInformationRegion s hβ) := (unifiedInformationRegion_nonempty s hβ).to_subtype
  unfold unifiedEfficiencyConstant
  simp_rw [extendedInverseLoss_smul_weight _ _ hc]
  exact (ENNReal.mul_iInf (fun h => (ENNReal.ofReal_ne_top h).elim)).symm

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Nonnegative target-weight scaling also holds for the private endpoint. -/
theorem privateEfficiencyConstant_smul_weight (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    privateEfficiencyConstant s (c • W) = ENNReal.ofReal c * privateEfficiencyConstant s W := by
  rw [← unifiedEfficiencyConstant_zero, unifiedEfficiencyConstant_smul_weight s W hc,
    unifiedEfficiencyConstant_zero]

end FormalDP
end

namespace FormalDP
open MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
theorem privateEfficiencyConstant_one_lower_of_trace (s : Score μ p)
    (hΓ : 0 < traceInformationEnvelope s) :
    ENNReal.ofReal ((p : ℝ)^2 / (2 * traceInformationEnvelope s)) ≤
      privateEfficiencyConstant s 1 := by
  have hh : ENNReal.ofReal ((p : ℝ)^2 / traceInformationEnvelope s) ≤
      ⨅ J : diameterMatrixInformationRegion s, extendedInverseLoss 1 J.val := by
    apply le_iInf
    rintro ⟨J, hJ⟩
    apply extendedInverseLoss_one_lower_of_trace_bound
      (diameterMatrixInformationRegion_posSemidef s hJ) hΓ
    have hmem := hJ
    rw [diameterMatrixInformationRegion_eq_image] at hmem
    obtain ⟨K, hK, he⟩ := hmem
    rw [← he]
    exact diameterInformationRegion_trace_le_envelope s hK
  have hl := mul_le_mul_right hh ((2 : ℝ≥0∞)⁻¹)
  have he : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((p : ℝ)^2 / traceInformationEnvelope s) =
      ENNReal.ofReal ((p : ℝ)^2 / (2 * traceInformationEnvelope s)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [he] at hl
  exact hl
end FormalDP

open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
theorem unifiedEfficiencyConstant_superadditive (s : Score μ p)
    {W V : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hV : V.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s W hβ + unifiedEfficiencyConstant s V hβ ≤
      unifiedEfficiencyConstant s (W + V) hβ := by
  apply le_iInf
  intro J
  rw [extendedInverseLoss_add_weight hW hV (unifiedInformationRegion_posSemidef s hβ J.property)]
  exact add_le_add (iInf_le _ J) (iInf_le _ J)
end FormalDP
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
theorem unifiedEfficiencyConstant_add_eq_iff_common_min (s : Score μ p)
    {W V : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef) (hV : V.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    unifiedEfficiencyConstant s (W + V) hβ =
      unifiedEfficiencyConstant s W hβ + unifiedEfficiencyConstant s V hβ ↔
    ∃ J ∈ unifiedInformationRegion s hβ,
      IsMinOn (extendedInverseLoss W) (unifiedInformationRegion s hβ) J ∧
      IsMinOn (extendedInverseLoss V) (unifiedInformationRegion s hβ) J := by
  constructor
  · intro he
    obtain ⟨J, hJ, hm⟩ := unifiedInformationRegion_exists_loss_min s (W + V) hβ
    have hsum := unifiedEfficiencyConstant_eq_of_min s (W + V) hβ hJ hm
    rw [extendedInverseLoss_add_weight hW hV (unifiedInformationRegion_posSemidef s hβ hJ)] at hsum
    have hw : unifiedEfficiencyConstant s W hβ ≤ extendedInverseLoss W J := iInf_le (fun K : unifiedInformationRegion s hβ => extendedInverseLoss _ K.val) ⟨J, hJ⟩
    have hv : unifiedEfficiencyConstant s V hβ ≤ extendedInverseLoss V J := iInf_le (fun K : unifiedInformationRegion s hβ => extendedInverseLoss _ K.val) ⟨J, hJ⟩
    have hwe : extendedInverseLoss W J = unifiedEfficiencyConstant s W hβ := by
      apply le_antisymm _ hw
      apply (ENNReal.add_le_add_iff_right (unifiedEfficiencyConstant_ne_top s hV hβ hI)).mp
      exact (add_le_add le_rfl hv).trans_eq (hsum.symm.trans he)
    have hve : extendedInverseLoss V J = unifiedEfficiencyConstant s V hβ := by
      apply le_antisymm _ hv
      apply (ENNReal.add_le_add_iff_left (unifiedEfficiencyConstant_ne_top s hW hβ hI)).mp
      exact (add_le_add hw le_rfl).trans_eq (hsum.symm.trans he)
    refine ⟨J, hJ, ?_, ?_⟩
    · apply isMinOn_iff.mpr
      intro K hK
      rw [hwe]
      exact iInf_le (fun L : unifiedInformationRegion s hβ => extendedInverseLoss _ L.val) ⟨K, hK⟩
    · apply isMinOn_iff.mpr
      intro K hK
      rw [hve]
      exact iInf_le (fun L : unifiedInformationRegion s hβ => extendedInverseLoss _ L.val) ⟨K, hK⟩
  · rintro ⟨J, hJ, hw, hv⟩
    apply le_antisymm _ (unifiedEfficiencyConstant_superadditive s hW hV hβ)
    rw [unifiedEfficiencyConstant_eq_of_min s W hβ hJ hw,
      unifiedEfficiencyConstant_eq_of_min s V hβ hJ hv]
    rw [← extendedInverseLoss_add_weight hW hV (unifiedInformationRegion_posSemidef s hβ hJ)]
    exact iInf_le (fun K : unifiedInformationRegion s hβ => extendedInverseLoss _ K.val) ⟨J, hJ⟩
end FormalDP
