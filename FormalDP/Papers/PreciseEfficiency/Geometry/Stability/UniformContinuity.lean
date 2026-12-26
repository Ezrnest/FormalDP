import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.RegionContinuity
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation
import Mathlib.Topology.MetricSpace.HausdorffDistance
import FormalDP.Statistics.DensityModels.TotalVariation
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region
import Mathlib.Analysis.Asymptotics.Lemmas
import FormalDP.Statistics.MomentMaps
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation

/-!
# Papers / PreciseEfficiency / Geometry / Stability / UniformContinuity

Local Hausdorff bounds quantify how information regions vary with the model and privacy scale.
-/

section

/-! Hausdorff local Lipschitz control in `lem:unified-beta-monotonicity`.
Regions are expressed in Euclidean operator coordinates, preserving the original matrix sets. -/
noncomputable section
open MeasureTheory

namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {d p : ℕ}

/-- The original matrix region expressed in Euclidean operator coordinates. -/
def unifiedOperatorRegion (s : Score μ p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Set (E p →L[ℝ] E p) := (operatorMatrix p).symm '' unifiedInformationRegion s hβ

def unifiedOperatorGenerators (s : Score μ p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Set (E p →L[ℝ] E p) :=
  {H | ∃ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)), H = unifiedInformationOperator s Φ hβ}

theorem unifiedOperatorRegion_eq_closure (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedOperatorRegion s hβ = closure (unifiedOperatorGenerators s hβ) := by
  have he : (operatorMatrix p).symm '' unifiedInformationGenerators s hβ =
      unifiedOperatorGenerators s hβ := by
    ext H
    constructor
    · rintro ⟨J, ⟨d, Φ, rfl⟩, rfl⟩
      refine ⟨d, Φ, ?_⟩
      rw [← unifiedInformationOperator_matrix, ContinuousLinearEquiv.symm_apply_apply]
    · rintro ⟨d, Φ, rfl⟩
      refine ⟨unifiedStatisticInformation s Φ hβ, ⟨d, Φ, rfl⟩, ?_⟩
      rw [← unifiedInformationOperator_matrix, ContinuousLinearEquiv.symm_apply_apply]
  exact ((operatorMatrix p).symm.toHomeomorph.image_closure
    (unifiedInformationGenerators s hβ)).trans (congrArg closure he)

theorem unifiedOperatorRegion_nonempty (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : (unifiedOperatorRegion s hβ).Nonempty :=
  (unifiedInformationRegion_nonempty s hβ).image _

theorem unifiedOperatorRegion_isCompact (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : IsCompact (unifiedOperatorRegion s hβ) :=
  (unifiedInformationRegion_isCompact s hβ).image (operatorMatrix p).symm.continuous

def unifiedHausdorffConstant (s : Score μ p) (b : ℝ) : ℝ :=
  (scoreNormMean s / ((1 - b) / 2))^2 / 2

omit [IsProbabilityMeasure μ] in
theorem unifiedHausdorffConstant_nonneg (s : Score μ p) (b : ℝ) :
    0 ≤ unifiedHausdorffConstant s b := by unfold unifiedHausdorffConstant; positivity

theorem unifiedInformationGenerators_hausdorff_le (s : Score μ p)
    {β γ b : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hβb : β ≤ b) (hγb : γ ≤ b) (hb : b < 1) :
    Metric.hausdorffDist (unifiedOperatorGenerators s hβ) (unifiedOperatorGenerators s hγ) ≤
      unifiedHausdorffConstant s b * |β - γ| := by
  apply Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg (unifiedHausdorffConstant_nonneg s b) (abs_nonneg _))
  · rintro _ ⟨d, Φ, rfl⟩
    refine ⟨_, ⟨d, Φ, rfl⟩, ?_⟩
    simpa only [dist_eq_norm, unifiedHausdorffConstant] using
      unifiedInformation_operator_stability s Φ hβ hγ hβb hγb hb
  · rintro _ ⟨d, Φ, rfl⟩
    refine ⟨_, ⟨d, Φ, rfl⟩, ?_⟩
    simpa only [dist_eq_norm, unifiedHausdorffConstant, abs_sub_comm] using unifiedInformation_operator_stability s Φ hγ hβ hγb hβb hb

/-- Uniform Lipschitz estimate on every closed beta interval strictly below one. -/
theorem unifiedInformationRegion_hausdorff_le (s : Score μ p)
    {β γ b : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hβb : β ≤ b) (hγb : γ ≤ b) (hb : b < 1) :
    Metric.hausdorffDist (unifiedOperatorRegion s hβ) (unifiedOperatorRegion s hγ) ≤
      unifiedHausdorffConstant s b * |β - γ| := by
  rw [unifiedOperatorRegion_eq_closure, unifiedOperatorRegion_eq_closure, Metric.hausdorffDist_closure]
  exact unifiedInformationGenerators_hausdorff_le s hβ hγ hβb hγb hb

/-- Local Lipschitz neighborhoods, including the one-sided neighborhood at zero. -/
theorem unifiedInformationRegion_locally_hausdorff_lipschitz (s : Score μ p)
    {β₀ : ℝ} (h₀ : β₀ ∈ Set.Ico (0 : ℝ) 1) :
    ∃ b C : ℝ, β₀ < b ∧ b < 1 ∧ 0 ≤ C ∧
      ∀ (β γ : Set.Icc (0 : ℝ) 1), (β : ℝ) ≤ b → (γ : ℝ) ≤ b →
        Metric.hausdorffDist (unifiedOperatorRegion s β.property) (unifiedOperatorRegion s γ.property) ≤
          C * dist (β : ℝ) (γ : ℝ) := by
  let b := (β₀ + 1) / 2
  have hb : b < 1 := by dsimp [b]; linarith [h₀.2]
  refine ⟨b, unifiedHausdorffConstant s b, ?_, hb, unifiedHausdorffConstant_nonneg s b, ?_⟩
  · dsimp [b]; linarith [h₀.2]
  · intro β γ hβ hγ
    simpa only [Real.dist_eq] using unifiedInformationRegion_hausdorff_le s β.property γ.property hβ hγ hb

open scoped Matrix.Norms.Elementwise NNReal
local instance betaMatrixNormed : NormedAddCommGroup (Matrix (Fin p) (Fin p) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin p → Fin p → ℝ))
/-- The same beta stability in the original matrix coordinates, for any
Lipschitz constant of the fixed coordinate map. -/
theorem unifiedInformationRegion_matrix_hausdorff_le (s : Score μ p)
    {C : ℝ≥0} (hC : LipschitzWith C (operatorMatrix p))
    {β γ b : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hβb : β ≤ b) (hγb : γ ≤ b) (hb : b < 1) :
    Metric.hausdorffDist (unifiedInformationRegion s hβ) (unifiedInformationRegion s hγ) ≤
      C * unifiedHausdorffConstant s b * |β - γ| := by
  have hgen : ∀ (a c : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
      (hc : c ∈ Set.Icc (0 : ℝ) 1), a ≤ b → c ≤ b →
      ∀ (d : ℕ) (Φ : UnitDiameterStatistic X (E d)),
      dist (unifiedStatisticInformation s Φ ha) (unifiedStatisticInformation s Φ hc) ≤
        C * unifiedHausdorffConstant s b * |a - c| := by
    intro a c ha hc hab hcb d Φ
    rw [← unifiedInformationOperator_matrix, ← unifiedInformationOperator_matrix]
    calc
      _ ≤ C * dist (unifiedInformationOperator s Φ ha) (unifiedInformationOperator s Φ hc) :=
        hC.dist_le_mul _ _
      _ ≤ C * (unifiedHausdorffConstant s b * |a - c|) := by
        apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
        rw [dist_eq_norm]
        exact unifiedInformation_operator_stability s Φ ha hc hab hcb hb
      _ = _ := (mul_assoc _ _ _).symm
  have hc : Metric.hausdorffDist (closure (unifiedInformationGenerators s hβ))
      (closure (unifiedInformationGenerators s hγ)) =
      Metric.hausdorffDist (unifiedInformationGenerators s hβ) (unifiedInformationGenerators s hγ) :=
    Metric.hausdorffDist_closure
  rw [unifiedInformationRegion, unifiedInformationRegion, hc]
  apply Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg (mul_nonneg C.coe_nonneg (unifiedHausdorffConstant_nonneg s b)) (abs_nonneg _))
  · rintro _ ⟨d, Φ, rfl⟩
    exact ⟨_, ⟨d, Φ, rfl⟩, hgen β γ hβ hγ hβb hγb d Φ⟩
  · rintro _ ⟨d, Φ, rfl⟩
    exact ⟨_, ⟨d, Φ, rfl⟩, by
      simpa only [abs_sub_comm] using hgen γ β hγ hβ hγb hβb d Φ⟩

/-- Matrix-region local Hausdorff Lipschitz control includes the one-sided
neighborhood of beta zero. -/
theorem unifiedInformationRegion_matrix_locally_lipschitz (s : Score μ p)
    {β₀ : ℝ} (h₀ : β₀ ∈ Set.Ico (0 : ℝ) 1) :
    ∃ b C : ℝ, β₀ < b ∧ b < 1 ∧ 0 ≤ C ∧
      ∀ (β γ : Set.Icc (0 : ℝ) 1), (β : ℝ) ≤ b → (γ : ℝ) ≤ b →
        Metric.hausdorffDist (unifiedInformationRegion s β.property)
          (unifiedInformationRegion s γ.property) ≤ C * dist (β : ℝ) (γ : ℝ) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, LipschitzWith C (operatorMatrix p) :=
    ⟨_, (operatorMatrix p).toContinuousLinearMap.lipschitzWith⟩
  let b := (β₀ + 1) / 2
  have hb : b < 1 := by dsimp [b]; linarith [h₀.2]
  refine ⟨b, C * unifiedHausdorffConstant s b,
    ?_, hb, mul_nonneg C.coe_nonneg (unifiedHausdorffConstant_nonneg s b), ?_⟩
  · dsimp [b]; linarith [h₀.2]
  · intro β γ hβ hγ
    simpa only [Real.dist_eq] using
      unifiedInformationRegion_matrix_hausdorff_le s hC β.property γ.property hβ hγ hb

end FormalDP
end

end

section

/-! `eq:local-tv-info`: the probability-TV expansion and its information-envelope coefficient. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace FormalDP

theorem isLittleO_abs_of_ratio_tendsto (f : ℝ → ℝ) (c : ℝ)
    (hf : Tendsto (fun t => f t / |t|) (𝓝[≠] (0 : ℝ)) (𝓝 c)) :
    Asymptotics.IsLittleO (𝓝[≠] (0 : ℝ)) (fun t => f t - |t| * c) (fun t => |t|) := by
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
  · have hs : Tendsto (fun t => f t / |t| - c) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using hf.sub_const c
    apply hs.congr'
    filter_upwards [hn] with t ht
    field_simp
  · filter_upwards [hn] with t ht
    simp [abs_ne_zero.mpr ht]

namespace C1DensityScoreModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ} {U : Set (E p)}
  (M : C1DensityScoreModel μ U)

/-- The TV speed is the square root of the full-region directional information envelope. -/
theorem probabilityTV_envelope_ratio (θ : U) (h : E p) :
    Tendsto (fun t : ℝ =>
      (probabilityTV (μ.withDensity fun x => M.density (localParameterLine θ h t).val x)
        (μ.withDensity fun x => M.density θ.val x)).toReal / |t|)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Real.sqrt (sSup ((fun J : E p →L[ℝ] E p => ⟪h, J h⟫) '' diameterInformationRegion (M.score θ))))) := by
  rw [directionalEnvelope_eq, Real.sqrt_sq (div_nonneg (directionalMoment_nonneg _ _) (by norm_num))]
  simpa only [directionalMoment, Real.norm_eq_abs] using M.probabilityTV_directional_ratio θ h

/-- The exact little-o remainder formulation of `eq:local-tv-info`. -/
theorem probabilityTV_information_expansion (θ : U) (h : E p) :
    Asymptotics.IsLittleO (𝓝[≠] (0 : ℝ))
      (fun t : ℝ =>
        (probabilityTV (μ.withDensity fun x => M.density (localParameterLine θ h t).val x)
          (μ.withDensity fun x => M.density θ.val x)).toReal -
          |t| * Real.sqrt (sSup ((fun J : E p →L[ℝ] E p => ⟪h, J h⟫) '' diameterInformationRegion (M.score θ))))
      (fun t => |t|) :=
  isLittleO_abs_of_ratio_tendsto _ _ (M.probabilityTV_envelope_ratio θ h)
end C1DensityScoreModel
end FormalDP
end

end

section

/-! Parameter continuity of the actual score matrix and inverse-map risk.
This is the fixed-statistic step of `lem:unified-constant-continuity` and
`lem:unified-compact-charts`; the parameter domain carries its subtype topology. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- C¹ of the actual mean gives continuity of its square score matrix. -/
theorem statisticScoreMatrix_continuous
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (Φ : UnitDiameterStatistic X (E p)) :
    Continuous (fun θ : U => statisticScoreMatrix (M.score θ) Φ) := by
  let g := M.statisticMeanMap Φ
  have hc : Continuous (fun θ : U => fderiv ℝ g θ.val) :=
    ((M.statisticMeanMap_contDiffOn hC1 Φ).continuousOn_fderiv_of_isOpen
      M.open_domain (by norm_num)).restrict
  have he : (fun θ : U => statisticScoreMatrix (M.score θ) Φ) =
      (fun θ : U => operatorMatrix p (fderiv ℝ g θ.val)) := by
    funext θ
    rw [(M.statisticMeanMap_hasFDerivAt Φ θ).fderiv]
    rfl
  rw [he]
  exact (operatorMatrix p).continuous.comp hc

/-- The normalized covariance risk of the actual moment inverse, at fixed β and W.
Its interpretation as an inverse risk requires nonsingularity of the score matrix. -/
def statisticInverseRisk (Φ : UnitDiameterStatistic X (E p))
    (W : Matrix (Fin p) (Fin p) ℝ) (β : ℝ) (θ : U) : ℝ :=
  Matrix.trace (W * ((statisticScoreMatrix (M.score θ) Φ)⁻¹ *
    mixedCovariance (statisticCovarianceMatrix Φ
      (μ.withDensity (fun x => M.density θ.val x))) β *
    (statisticScoreMatrix (M.score θ) Φ)⁻¹.conjTranspose))

/-- Nonsingularity persists on a neighborhood, without any continuity assumption on Fisher. -/
theorem statisticScoreMatrix_eventually_nonsingular
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (Φ : UnitDiameterStatistic X (E p)) (θ : U)
    (hA : (statisticScoreMatrix (M.score θ) Φ).det ≠ 0) :
    ∀ᶠ t in 𝓝 θ, (statisticScoreMatrix (M.score t) Φ).det ≠ 0 :=
  ((M.statisticScoreMatrix_continuous hC1 Φ).matrix_det.continuousAt).eventually_ne hA

/-- For a fixed statistic the actual inverse risk is continuous wherever A is invertible.
No nonsingularity of the covariance, restriction on β, or sign of W is needed here. -/
theorem statisticInverseRisk_continuousAt
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (Φ : UnitDiameterStatistic X (E p))
    (W : Matrix (Fin p) (Fin p) ℝ) (β : ℝ) (θ : U)
    (hA : (statisticScoreMatrix (M.score θ) Φ).det ≠ 0) :
    ContinuousAt (M.statisticInverseRisk Φ W β) θ := by
  have hinv : ContinuousAt (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹)
      (statisticScoreMatrix (M.score θ) Φ) :=
    continuousAt_matrix_inv _ (by
      have he : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
      rw [he]
      exact continuousAt_inv₀ hA)
  have hi : ContinuousAt (fun t : U => (statisticScoreMatrix (M.score t) Φ)⁻¹) θ :=
    hinv.comp (f := fun t : U => statisticScoreMatrix (M.score t) Φ)
      (M.statisticScoreMatrix_continuous hC1 Φ).continuousAt
  have hv := (M.statisticCovarianceMatrix_continuous Φ).continuousAt (x := θ)
  have hs : ContinuousAt (fun t : U => mixedCovariance
      (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density t.val x))) β) θ := by
    unfold mixedCovariance
    exact (hv.const_smul β).add continuousAt_const
  have ht : Continuous (fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
      Matrix.trace (W * (q.1 * q.2 * q.1.conjTranspose))) := by fun_prop
  exact ht.continuousAt.comp (f := fun t : U =>
    ((statisticScoreMatrix (M.score t) Φ)⁻¹,
      mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity (fun x => M.density t.val x))) β)) (hi.prodMk hs)

/-- The same actual statistic risk is continuous for a continuous loss field. -/
theorem statisticInverseRisk_varyingWeight_continuousAt
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (Φ : UnitDiameterStatistic X (E p))
    (W : U → Matrix (Fin p) (Fin p) ℝ) (β : ℝ) (θ : U) (hW : ContinuousAt W θ)
    (hA : (statisticScoreMatrix (M.score θ) Φ).det ≠ 0) :
    ContinuousAt (fun t => M.statisticInverseRisk Φ (W t) β t) θ := by
  have hinv : ContinuousAt (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹)
      (statisticScoreMatrix (M.score θ) Φ) :=
    continuousAt_matrix_inv _ (by
      have he : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
      rw [he]
      exact continuousAt_inv₀ hA)
  have hi : ContinuousAt (fun t : U => (statisticScoreMatrix (M.score t) Φ)⁻¹) θ :=
    hinv.comp (f := fun t : U => statisticScoreMatrix (M.score t) Φ)
      (M.statisticScoreMatrix_continuous hC1 Φ).continuousAt
  have hv := (M.statisticCovarianceMatrix_continuous Φ).continuousAt (x := θ)
  have hs : ContinuousAt (fun t : U => mixedCovariance
      (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density t.val x))) β) θ := by
    unfold mixedCovariance
    exact (hv.const_smul β).add continuousAt_const
  have ht : Continuous (fun q : Matrix (Fin p) (Fin p) ℝ ×
      (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ) =>
      Matrix.trace (q.1 * (q.2.1 * q.2.2 * q.2.1.conjTranspose))) := by fun_prop
  convert! ht.continuousAt.comp (f := fun t : U =>
    (W t, (statisticScoreMatrix (M.score t) Φ)⁻¹,
      mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity (fun x => M.density t.val x))) β)) (hW.prodMk (hi.prodMk hs)) using 1

/-- Positive mixed covariance persists locally, including at β=1. -/
theorem statisticMixedCovariance_eventually_posDef (Φ : UnitDiameterStatistic X (E p)) (θ : U)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hS : (mixedCovariance (statisticCovarianceMatrix Φ
      (μ.withDensity (fun x => M.density θ.val x))) β).PosDef) :
    ∀ᶠ t in 𝓝 θ, (mixedCovariance (statisticCovarianceMatrix Φ
      (μ.withDensity (fun x => M.density t.val x))) β).PosDef := by
  have hc : Continuous (fun t : U => mixedCovariance (statisticCovarianceMatrix Φ
      (μ.withDensity (fun x => M.density t.val x))) β) := by
    unfold mixedCovariance
    exact ((M.statisticCovarianceMatrix_continuous Φ).const_smul β).add continuous_const
  filter_upwards [hc.matrix_det.continuousAt.eventually (eventually_gt_nhds hS.det_pos)] with t ht
  exact (mixedCovariance_posSemidef (statisticCovarianceMatrix_posSemidef Φ) hβ).posDef_iff_det_ne_zero.mpr ht.ne'

/-- At a nonsingular actual statistic its covariance risk bounds the efficiency constant. -/
theorem unifiedEfficiencyConstant_le_inverseRisk (Φ : UnitDiameterStatistic X (E p)) (θ : U)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hA : (statisticScoreMatrix (M.score θ) Φ).det ≠ 0)
    (hS : (mixedCovariance (statisticCovarianceMatrix Φ
      (μ.withDensity (fun x => M.density θ.val x))) β).PosDef) :
    unifiedEfficiencyConstant (M.score θ) W hβ ≤
      ENNReal.ofReal (M.statisticInverseRisk Φ W β θ) := by
  have hH : (unifiedStatisticInformation (M.score θ) Φ hβ).PosDef := by
    apply (unifiedStatisticInformation_posSemidef (M.score θ) Φ hβ).posDef_iff_det_ne_zero.mpr
    change (unifiedMatrixInformation _ _ hβ).det ≠ 0
    simp only [unifiedMatrixInformation, rangeInverse_eq_inv hS, Matrix.det_mul,
      Matrix.det_conjTranspose, star_trivial, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero hA (inv_ne_zero hS.det_pos.ne')) hA
  have hb := unifiedEfficiencyConstant_le_statistic (M.score θ) Φ W hβ
  rw [extendedInverseLoss_eq_finite hW hH] at hb
  obtain ⟨_, _, he⟩ := unifiedMatrixInformation_posDef_inversion
    (statisticScoreMatrix (M.score θ) Φ) (statisticCovarianceMatrix_posSemidef Φ) hβ hH
  simpa only [statisticInverseRisk, he, finiteInverseLoss, unifiedStatisticInformation] using hb
end FormalDP.DQMDensityModel
end

end

section

/-! Uniform parameter continuity of the β<1 information generators in parameter
dimension. Together with fixed-dimension compression, this controls the full region. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise
namespace FormalDP
variable {p : ℕ}
local instance uniformGeneratorMatrixNormed : NormedAddCommGroup (Matrix (Fin p) (Fin p) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin p → Fin p → ℝ))

/-- Matrix information is uniformly continuous near bounded pairs with PSD covariance.
The second pair need not belong to the bounded set. β<1 supplies uniform coercivity. -/
theorem ordinaryInformation_uniform_near_bounded (C D : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hb : β < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A V : Matrix (Fin p) (Fin p) ℝ,
      ‖A‖ ≤ C → ‖V‖ ≤ D → V.PosSemidef →
      ∀ B Q : Matrix (Fin p) (Fin p) ℝ, dist A B < δ → dist V Q < δ →
        dist (A.conjTranspose * (mixedCovariance V β)⁻¹ * A)
          (B.conjTranspose * (mixedCovariance Q β)⁻¹ * B) < ε := by
  let S : Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ) :=
    Metric.closedBall 0 C ×ˢ (Metric.closedBall 0 D ∩ {V | V.PosSemidef})
  have hS : IsCompact S := (isCompact_closedBall 0 C).prod
    ((isCompact_closedBall 0 D).inter_right matrix_posSemidef_isClosed)
  let F := fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
    q.1.conjTranspose * (mixedCovariance q.2 β)⁻¹ * q.1
  have hc (q) (hq : q ∈ S) : ContinuousAt F q := by
    have hp := mixedCovariance_posDef hq.2.2 hβ hb
    have hv : ContinuousAt (fun t : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
        mixedCovariance t.2 β) q := by unfold mixedCovariance; fun_prop
    have hi := (posDef_inverse_continuousAt hp).comp
      (f := fun t : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ => mixedCovariance t.2 β) hv
    have ha : ContinuousAt (fun t : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ => t.1.conjTranspose) q := by fun_prop
    exact (ha.mul hi).mul continuousAt_fst
  have hu := hS.uniformContinuousAt_of_continuousAt F hc
    (Metric.uniformity_basis_dist.mem_of_mem hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  refine ⟨δ, hδ, ?_⟩
  intro A V hA hV hp B Q hAB hVQ
  have hpair : dist (A, V) (B, Q) < δ := by simpa only [Prod.dist_eq, max_lt_iff] using And.intro hAB hVQ
  have hs : (A, V) ∈ S := ⟨by simpa using hA, by simpa using hV, hp⟩
  have hh := hd (a := ((A, V), (B, Q))) hpair hs
  exact hh

namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- At a fixed parameter, every score matrix has the same finite bound. -/
theorem exists_statisticScoreMatrix_norm_bound (θ : U) :
    ∃ C : ℝ, ∀ Φ : UnitDiameterStatistic X (E p), ‖statisticScoreMatrix (M.score θ) Φ‖ ≤ C := by
  have hB := ((isCompact_closedBall (0 : E p →L[ℝ] E p) (scoreNormMean (M.score θ))).image
    (operatorMatrix p).continuous).isBounded
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  refine ⟨C, fun Φ => hC _ ?_⟩
  refine ⟨scoreOperator (M.score θ) Φ.toFun (Φ.memLp _ 2), ?_, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using scoreOperator_norm_le (M.score θ) Φ

/-- The quarter-identity covariance bound also gives a common finite matrix norm bound. -/
theorem statisticCovarianceMatrix_norm_le (θ : U) (Φ : UnitDiameterStatistic X (E p)) :
    ‖statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density θ.val x))‖ ≤
      ‖(1 / 4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)‖ :=
  posSemidef_norm_le_of_difference (statisticCovarianceMatrix_posSemidef Φ)
    (statisticCovarianceMatrix_le_quarter_one Φ)

/-- A neighborhood chosen before Φ controls all actual parameter-dimensional
unified generators at every β<1. No Fisher continuity is required. -/
theorem eventually_uniform_unifiedStatisticInformation
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hb : β < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 θ, ∀ Φ : UnitDiameterStatistic X (E p),
      dist (unifiedStatisticInformation (M.score t) Φ hβ)
        (unifiedStatisticInformation (M.score θ) Φ hβ) < ε := by
  obtain ⟨C, hC⟩ := M.exists_statisticScoreMatrix_norm_bound θ
  obtain ⟨δ, hδ, hd⟩ := ordinaryInformation_uniform_near_bounded C
    ‖(1 / 4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)‖ hβ.1 hb hε
  filter_upwards [M.eventually_uniform_statistic_matrices hC1 θ hδ] with t ht
  intro Φ
  have hh := hd _ _ (hC Φ)
    (M.statisticCovarianceMatrix_norm_le θ Φ) (statisticCovarianceMatrix_posSemidef Φ)
    (statisticScoreMatrix (M.score t) Φ)
    (statisticCovarianceMatrix Φ (μ.withDensity (fun x => M.density t.val x)))
    (by simpa only [dist_comm] using (ht Φ).1) (by simpa only [dist_comm] using (ht Φ).2)
  simpa only [unifiedStatisticInformation, unifiedMatrixInformation_eq_inverse _ _ hβ hb,
    dist_comm] using hh
/-- Full closed information regions vary continuously with the actual parameter
at every β<1. Fixed-dimension compression preserves all original generators;
this is not merely continuity of a selected finite family. -/
theorem unifiedInformationRegion_parameter_hausdorff_tendsto
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ : U)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hb : β < 1) :
    Tendsto (fun t : U => Metric.hausdorffDist
      (unifiedInformationRegion (M.score t) hβ)
      (unifiedInformationRegion (M.score θ) hβ)) (𝓝 θ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [M.eventually_uniform_unifiedStatisticInformation hC1 θ hβ hb (half_pos hε)] with t ht
  have he : Metric.hausdorffDist (unifiedInformationRegion (M.score t) hβ)
      (unifiedInformationRegion (M.score θ) hβ) ≤ ε / 2 := by
    let S := {J : Matrix (Fin p) (Fin p) ℝ |
      ∃ Φ : UnitDiameterStatistic X (E p), J = unifiedStatisticInformation (M.score t) Φ hβ}
    let T := {J : Matrix (Fin p) (Fin p) ℝ |
      ∃ Φ : UnitDiameterStatistic X (E p), J = unifiedStatisticInformation (M.score θ) Φ hβ}
    have hc : Metric.hausdorffDist (closure S) (closure T) = Metric.hausdorffDist S T :=
      Metric.hausdorffDist_closure
    rw [unifiedInformationRegion_fixed_dimension, unifiedInformationRegion_fixed_dimension]
    change Metric.hausdorffDist (closure S) (closure T) ≤ ε / 2
    rw [hc]
    apply Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
    · rintro _ ⟨Φ, rfl⟩
      exact ⟨_, ⟨Φ, rfl⟩, (ht Φ).le⟩
    · rintro _ ⟨Φ, rfl⟩
      exact ⟨_, ⟨Φ, rfl⟩, by simpa only [dist_comm] using (ht Φ).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  linarith
end DQMDensityModel
end FormalDP
end

end
