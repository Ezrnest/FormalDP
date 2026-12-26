import FormalDP.Statistics.Scores.Spherical
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization
import FormalDP.Analysis.Asymptotics
import FormalDP.LinearAlgebra.Factorization
import FormalDP.Statistics.Scores.Moments.SecondMoment
import FormalDP.Statistics.Scores.Symmetry
import FormalDP.Statistics.Scores.Conditional

/-!
# Fixed-statistic decomposition and simultaneous endpoint efficiency

Manuscript: `prop:trans-stat-decomp`, `eq:trans-fixed-stat-decomp`,
`eq:trans-regime-lower-bound`. All statements use the same statistic at both endpoints.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Parameter-dimensional statistics with a nonsingular score derivative. -/
abbrev InvertibleScoreStatistic (s : Score μ p) :=
  {Φ : UnitDiameterStatistic X (E p) // (statisticScoreMatrix s Φ).det ≠ 0}

namespace InvertibleScoreStatistic
variable {s : Score μ p}

theorem information_posDef (Φ : InvertibleScoreStatistic s) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : (unifiedStatisticInformation s Φ.val hβ).PosDef :=
  unifiedMatrixInformation_posDef_of_invertible Φ.property
    (statisticCovarianceMatrix_posDef_of_score_det s Φ.val Φ.property) hβ

/-- Ordinary inverse loss is legitimate for every beta, including pure sampling. -/
def loss (Φ : InvertibleScoreStatistic s) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  finiteInverseLoss W (unifiedStatisticInformation s Φ.val hβ)

theorem loss_ge_constant (Φ : InvertibleScoreStatistic s)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant s W hβ).toReal ≤ Φ.loss W hβ := by
  have ht := unifiedEfficiencyConstant_le_statistic s Φ.val W hβ
  rw [extendedInverseLoss_eq_finite hW (Φ.information_posDef hβ)] at ht
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  simpa only [loss, ENNReal.toReal_ofReal
    (finiteInverseLoss_nonneg hW (Φ.information_posDef hβ))] using hh

/-- Exact additive decomposition with one fixed covariance and score map. -/
theorem loss_interpolation (Φ : InvertibleScoreStatistic s)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Φ.loss W hβ = β * Φ.loss W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) +
      (1 - β) * Φ.loss W (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) :=
  unifiedMatrixInformation_loss_interpolation Φ.property
    (statisticCovarianceMatrix_posDef_of_score_det s Φ.val Φ.property) W hβ

/-- The displayed trace decomposition uses the actual inverse derivative. -/
theorem loss_eq_trace (Φ : InvertibleScoreStatistic s)
    (W : Matrix (Fin p) (Fin p) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Φ.loss W hβ =
      β * (W * ((statisticScoreMatrix s Φ.val)⁻¹ * statisticCovarianceMatrix Φ.val μ *
        (statisticScoreMatrix s Φ.val)⁻¹.conjTranspose)).trace +
      (1 - β) / 2 * (W * ((statisticScoreMatrix s Φ.val)⁻¹ *
        (statisticScoreMatrix s Φ.val)⁻¹.conjTranspose)).trace := by
  have hi := (unifiedMatrixInformation_posDef_inversion (statisticScoreMatrix s Φ.val)
    (statisticCovarianceMatrix_posSemidef Φ.val) hβ (Φ.information_posDef hβ)).2.2
  unfold loss finiteInverseLoss unifiedStatisticInformation
  rw [← hi]
  simp only [mixedCovariance, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

end InvertibleScoreStatistic

/-- Actual nonsingular square statistics approach the unified constant. -/
theorem exists_nearOptimal_invertibleScoreStatistic (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : InvertibleScoreStatistic s,
      Φ.loss W hβ < (unifiedEfficiencyConstant s W hβ).toReal + ε := by
  obtain ⟨Φ, hp, hn⟩ := exists_nearOptimal_unified_statistic s hW hβ hI hε
  exact ⟨⟨Φ, (unifiedMatrixInformation_posDef_inversion (statisticScoreMatrix s Φ)
    (statisticCovarianceMatrix_posSemidef Φ) hβ hp).1⟩, hn⟩

/-- The full variational constant is the infimum of the same-statistic endpoint sum.
This also covers PSD losses and both beta endpoints. -/
theorem unifiedEfficiencyConstant_eq_iInf_endpointLoss (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant s W hβ).toReal =
      ⨅ Φ : InvertibleScoreStatistic s,
        β * Φ.loss W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) +
        (1 - β) * Φ.loss W (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) := by
  simp_rw [← InvertibleScoreStatistic.loss_interpolation _ _ hβ]
  obtain ⟨Φ₀, _⟩ := exists_nearOptimal_invertibleScoreStatistic s hW hI hβ (by norm_num : (0 : ℝ) < 1)
  letI : Nonempty (InvertibleScoreStatistic s) := ⟨Φ₀⟩
  have hb : BddBelow (Set.range (fun Φ : InvertibleScoreStatistic s => Φ.loss W hβ)) :=
    ⟨(unifiedEfficiencyConstant s W hβ).toReal, by rintro _ ⟨Φ, rfl⟩; exact Φ.loss_ge_constant hW hβ⟩
  apply le_antisymm (le_ciInf (fun Φ => Φ.loss_ge_constant hW hβ))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨Φ, hΦ⟩ := exists_nearOptimal_invertibleScoreStatistic s hW hI hβ hε
  exact (ciInf_le hb Φ).trans hΦ.le

end FormalDP
end

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- `eq:trans-fixed-stat-decomp`, in ordinary real values of the finite constant. -/
theorem unifiedEfficiencyConstant_eq_iInf_trace (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant s W hβ).toReal =
      ⨅ Φ : InvertibleScoreStatistic s,
        β * (W * ((statisticScoreMatrix s Φ.val)⁻¹ * statisticCovarianceMatrix Φ.val μ *
          (statisticScoreMatrix s Φ.val)⁻¹.conjTranspose)).trace +
        (1 - β) / 2 * (W * ((statisticScoreMatrix s Φ.val)⁻¹ *
          (statisticScoreMatrix s Φ.val)⁻¹.conjTranspose)).trace := by
  rw [unifiedEfficiencyConstant_eq_iInf_endpointLoss s hW hI hβ]
  simp_rw [← InvertibleScoreStatistic.loss_interpolation _ _ hβ,
    InvertibleScoreStatistic.loss_eq_trace]

/-- A sequence of actual statistics, each with an invertible derivative, realizes
the full infimum asymptotically. No optimizer statistic is assumed to exist. -/
theorem exists_invertibleScoreStatistic_minimizing_sequence (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Φ : ℕ → InvertibleScoreStatistic s,
      Tendsto (fun n => (Φ n).loss W hβ) atTop
        (𝓝 (unifiedEfficiencyConstant s W hβ).toReal) := by
  choose Φ hΦ using fun n : ℕ => exists_nearOptimal_invertibleScoreStatistic s hW hI hβ
    (by positivity : 0 < 1 / ((n : ℝ) + 1))
  refine ⟨Φ, ?_⟩
  have ht : Tendsto (fun n : ℕ => (unifiedEfficiencyConstant s W hβ).toReal + 1 / ((n : ℝ) + 1))
      atTop (𝓝 (unifiedEfficiencyConstant s W hβ).toReal) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
      (unifiedEfficiencyConstant s W hβ).toReal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (Φ n).loss_ge_constant hW hβ) (fun n => (hΦ n).le)

/-- Equality in the additive bound is equivalent to simultaneous efficiency
along one sequence, not two independently chosen endpoint sequences.
The strict beta assumptions are essential to the forward implication. -/
theorem unifiedEfficiencyConstant_eq_endpoints_iff (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 < β) (hb1 : β < 1) :
    (unifiedEfficiencyConstant s W ⟨hb0.le, hb1.le⟩).toReal =
      β * (unifiedEfficiencyConstant s W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal +
      (1 - β) * (unifiedEfficiencyConstant s W (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal ↔
    ∃ Φ : ℕ → InvertibleScoreStatistic s,
      Tendsto (fun n => (Φ n).loss W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) atTop
        (𝓝 (unifiedEfficiencyConstant s W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal) ∧
      Tendsto (fun n => (Φ n).loss W (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) atTop
        (𝓝 (unifiedEfficiencyConstant s W (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal) := by
  constructor
  · intro he
    obtain ⟨Φ, hΦ⟩ := exists_invertibleScoreStatistic_minimizing_sequence s hW hI ⟨hb0.le, hb1.le⟩
    rw [he] at hΦ
    simp_rw [InvertibleScoreStatistic.loss_interpolation _ _ ⟨hb0.le, hb1.le⟩] at hΦ
    exact ⟨Φ, tendsto_components_of_weighted_sum hb0 (sub_pos.mpr hb1)
      (fun n => (Φ n).loss_ge_constant hW _) (fun n => (Φ n).loss_ge_constant hW _) hΦ⟩
  · rintro ⟨Φ, h1, h0⟩
    apply le_antisymm _ (unifiedEfficiencyConstant_toReal_ge_endpoints s hW hI ⟨hb0.le, hb1.le⟩)
    have ht := (h1.const_mul β).add (h0.const_mul (1 - β))
    apply ge_of_tendsto' ht
    intro n
    rw [← InvertibleScoreStatistic.loss_interpolation _ _ ⟨hb0.le, hb1.le⟩]
    exact (Φ n).loss_ge_constant hW _

/-- A single common optimizer implies equality throughout the closed beta interval. -/
theorem unifiedEfficiencyConstant_eq_endpoints_of_common_statistic (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    (Φ : InvertibleScoreStatistic s)
    (h1 : Φ.loss W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      (unifiedEfficiencyConstant s W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal)
    (h0 : Φ.loss W (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
      (unifiedEfficiencyConstant s W (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant s W hβ).toReal =
      β * (unifiedEfficiencyConstant s W (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)).toReal +
      (1 - β) * (unifiedEfficiencyConstant s W (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal := by
  apply le_antisymm _ (unifiedEfficiencyConstant_toReal_ge_endpoints s hW hI hβ)
  calc
    _ ≤ Φ.loss W hβ := Φ.loss_ge_constant hW hβ
    _ = _ := by rw [Φ.loss_interpolation W hβ, h1, h0]

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- The privacy term is half the inverse Gram loss in the manuscript formula. -/
theorem InvertibleScoreStatistic.loss_eq_sampling_add_privacy {s : Score μ p}
    (Φ : InvertibleScoreStatistic s) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Φ.loss W hβ =
      β * (W * ((statisticScoreMatrix s Φ.val)⁻¹ * statisticCovarianceMatrix Φ.val μ *
        (statisticScoreMatrix s Φ.val)⁻¹.conjTranspose)).trace +
      (1 - β) / 2 * finiteInverseLoss W
        ((statisticScoreMatrix s Φ.val).conjTranspose * statisticScoreMatrix s Φ.val) := by
  simpa only [finiteInverseLoss, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
    using Φ.loss_eq_trace W hβ

/-- `eq:trans-regime-lower-bound`, with Fisher and privacy constants identified. -/
theorem unifiedEfficiencyConstant_regime_lower (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    β * finiteInverseLoss W (operatorMatrix p (fisherInformation s)) +
      (1 - β) * (privateEfficiencyConstant s W).toReal ≤
        (unifiedEfficiencyConstant s W hβ).toReal := by
  have h := unifiedEfficiencyConstant_toReal_ge_endpoints s hW hI hβ
  rw [unifiedEfficiencyConstant_one_eq_fisher s hW hI,
    extendedInverseLoss_eq_finite hW hI,
    ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW hI), unifiedEfficiencyConstant_zero] at h
  exact h

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
namespace InvertibleScoreStatistic
variable {s : Score μ p}

/-- The actual inverse derivative in orthonormal coordinates. -/
def inverseScoreOperator (Φ : InvertibleScoreStatistic s) : E p →L[ℝ] E p :=
  (operatorMatrix p).symm (statisticScoreMatrix s Φ.val)⁻¹

theorem inverseScoreOperator_matrix (Φ : InvertibleScoreStatistic s) :
    operatorMatrix p Φ.inverseScoreOperator = (statisticScoreMatrix s Φ.val)⁻¹ :=
  (operatorMatrix p).apply_symm_apply _

/-- A globally centered diameter-one version of the same statistic. -/
def centered (Φ : InvertibleScoreStatistic s) : UnitDiameterStatistic X (E p) :=
  Φ.val.translate (-(∫ x, Φ.val.toFun x ∂μ))

theorem inverseScoreOperator_comp (Φ : InvertibleScoreStatistic s) :
    Φ.inverseScoreOperator.comp (scoreOperator s Φ.val.toFun (Φ.val.memLp μ 2)) =
      ContinuousLinearMap.id ℝ (E p) := by
  apply (operatorMatrix p).injective
  rw [operatorMatrix_comp, Φ.inverseScoreOperator_matrix]
  change (statisticScoreMatrix s Φ.val)⁻¹ * statisticScoreMatrix s Φ.val = _
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr Φ.property)]
  change _ = LinearMap.toMatrix _ _ LinearMap.id
  exact (LinearMap.toMatrix_id _).symm

/-- Full matrix calibration implies the scalar trace calibration used in
spherical lower bounds. -/
theorem inverseScoreOperator_calibration (Φ : InvertibleScoreStatistic s) :
    (∫ x, ⟪s.toFun x, Φ.inverseScoreOperator (Φ.centered.toFun x)⟫ ∂μ) = (p : ℝ) := by
  have hA : scoreOperator s Φ.centered.toFun (Φ.centered.memLp μ 2) =
      scoreOperator s Φ.val.toFun (Φ.val.memLp μ 2) := by
    exact scoreOperator_translate s (Φ.val.memLp μ 2) _
  have hh := scoreOperator_hilbertSchmidt_pairing s Φ.centered Φ.inverseScoreOperator.adjoint
  simp only [ContinuousLinearMap.adjoint_inner_left] at hh
  rw [hA] at hh
  have hc (v : E p) : Φ.inverseScoreOperator
      (scoreOperator s Φ.val.toFun (Φ.val.memLp μ 2) v) = v :=
    congrArg (fun A : E p →L[ℝ] E p => A v) Φ.inverseScoreOperator_comp
  simp only [hc] at hh
  simpa using hh.symm

/-- The trace decomposition is exactly the second moment of the normalized
influence plus the squared Hilbert--Schmidt cost of its inverse derivative. -/
theorem loss_eq_influence (Φ : InvertibleScoreStatistic s) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Φ.loss (1 : Matrix (Fin p) (Fin p) ℝ) hβ =
      β*(∫ x, ‖Φ.inverseScoreOperator (Φ.centered.toFun x)‖^2 ∂μ)+
        (1-β)/2*hilbertSchmidtNorm Φ.inverseScoreOperator^2 := by
  have hm : (∫ x, ‖Φ.inverseScoreOperator (Φ.centered.toFun x)‖^2 ∂μ) =
      ((statisticScoreMatrix s Φ.val)⁻¹ * statisticCovarianceMatrix Φ.val μ *
        (statisticScoreMatrix s Φ.val)⁻¹.conjTranspose).trace := by
    change (∫ x, ‖Φ.inverseScoreOperator (centeredStatistic Φ.val μ x)‖^2 ∂μ) = _
    rw [secondMoment_linearMap_trace _ (centeredStatistic_memLp Φ.val)]
    have hc := secondMoment_score (statisticCenteredL2 Φ.val μ)
    change secondMoment (centeredStatistic Φ.val μ) (centeredStatistic_memLp Φ.val) =
      statisticCovarianceOperator Φ.val μ at hc
    rw [hc, Φ.inverseScoreOperator_matrix]
    rfl
  have hn : hilbertSchmidtNorm Φ.inverseScoreOperator^2 =
      ((statisticScoreMatrix s Φ.val)⁻¹ * (statisticScoreMatrix s Φ.val)⁻¹.conjTranspose).trace := by
    rw [← hilbertSchmidtNorm_adjoint, ← trace_operatorMatrix_gram, operatorMatrix_gram,
      operatorMatrix_adjoint, Matrix.transpose_transpose, Φ.inverseScoreOperator_matrix]
    rfl
  rw [Φ.loss_eq_trace]
  simp only [one_mul, hm, hn]

end InvertibleScoreStatistic
end FormalDP

open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
theorem exists_statistic_of_ellipsoid (s : Score μ p)
    (ψ : X → E p) (hm : Measurable ψ) (hψ : MemLp ψ 2 μ)
    (hmean : ∫ x, ψ x ∂μ = 0)
    (hc : scoreOperator s ψ hψ = ContinuousLinearMap.id ℝ (E p))
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (hd : ∀ x y, ⟪ψ x - ψ y, (operatorMatrix p).symm Q⁻¹ (ψ x - ψ y)⟫ ≤ 1) :
    ∃ Φ : InvertibleScoreStatistic s,
      (statisticScoreMatrix s Φ.val).transpose * statisticScoreMatrix s Φ.val = Q⁻¹ ∧
      (∀ x, Φ.inverseScoreOperator (Φ.centered.toFun x) = ψ x) ∧
      ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1),
        Φ.loss 1 hβ = β * (∫ x, ‖ψ x‖^2 ∂μ) + (1-β)/2 * Matrix.trace Q := by
  have hpos : PositiveSemidefinite ((operatorMatrix p).symm Q⁻¹) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    rw [(operatorMatrix p).apply_symm_apply]
    exact hQ.inv.posSemidef
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hpos
  let Φ : UnitDiameterStatistic X (E p) := {
    toFun := fun x => A (ψ x)
    measurable_toFun := A.continuous.measurable.comp hm
    diameter_le := by
      intro x y
      have hh := hd x y
      rw [← hA, gram_inner, real_inner_self_eq_norm_sq] at hh
      rw [← map_sub]
      nlinarith [norm_nonneg (A (ψ x - ψ y))] }
  have hs : scoreOperator s Φ.toFun (Φ.memLp μ 2) = A := by
    change scoreOperator s (fun x => A (ψ x)) _ = A
    rw [scoreOperator_map s hψ A, hc, ContinuousLinearMap.comp_id]
  have hg : (statisticScoreMatrix s Φ).transpose * statisticScoreMatrix s Φ = Q⁻¹ := by
    change (operatorMatrix p (scoreOperator s Φ.toFun (Φ.memLp μ 2))).transpose *
      operatorMatrix p (scoreOperator s Φ.toFun (Φ.memLp μ 2)) = _
    rw [hs, ← operatorMatrix_gram, hA, (operatorMatrix p).apply_symm_apply]
  have hi : (statisticScoreMatrix s Φ).det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_transpose, hz, zero_mul] at hh
    exact hQ.inv.det_pos.ne' hh.symm
  let Ψ : InvertibleScoreStatistic s := ⟨Φ, hi⟩
  have hmΦ : ∫ x, Φ.toFun x ∂μ = 0 := by
    change (∫ x, A (ψ x) ∂μ) = 0
    rw [A.integral_comp_comm (hψ.integrable (by norm_num)), hmean, map_zero]
  have hinv (x : X) : Ψ.inverseScoreOperator (Ψ.centered.toFun x) = ψ x := by
    have hh := congrArg (fun B : E p →L[ℝ] E p => B (ψ x)) Ψ.inverseScoreOperator_comp
    change Ψ.inverseScoreOperator ((scoreOperator s Φ.toFun (Φ.memLp μ 2)) (ψ x)) = ψ x at hh
    rw [hs] at hh
    simpa [InvertibleScoreStatistic.centered, UnitDiameterStatistic.translate, Ψ, hmΦ, Φ] using hh
  have hn : hilbertSchmidtNorm Ψ.inverseScoreOperator^2 = Matrix.trace Q := by
    rw [← hilbertSchmidtNorm_adjoint, ← trace_operatorMatrix_gram, operatorMatrix_gram,
      operatorMatrix_adjoint, Matrix.transpose_transpose, Ψ.inverseScoreOperator_matrix]
    rw [Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev]
    change Matrix.trace ((statisticScoreMatrix s Φ).transpose * statisticScoreMatrix s Φ)⁻¹ = _
    rw [hg, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')]
  refine ⟨Ψ, hg, hinv, ?_⟩
  intro β hβ
  rw [Ψ.loss_eq_influence hβ, hn]
  simp_rw [hinv]
end FormalDP
namespace FormalDP
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
theorem unifiedEfficiencyConstant_le_ellipsoid (s : Score μ p)
    (ψ : X → E p) (hm : Measurable ψ) (hψ : MemLp ψ 2 μ)
    (hmean : ∫ x, ψ x ∂μ = 0)
    (hc : scoreOperator s ψ hψ = ContinuousLinearMap.id ℝ (E p))
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (hd : ∀ x y, ⟪ψ x - ψ y, (operatorMatrix p).symm Q⁻¹ (ψ x - ψ y)⟫ ≤ 1)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s 1 hβ ≤
      ENNReal.ofReal (β * (∫ x, ‖ψ x‖^2 ∂μ) + (1-β)/2 * Matrix.trace Q) := by
  obtain ⟨Φ, _, _, hl⟩ := exists_statistic_of_ellipsoid s ψ hm hψ hmean hc Q hQ hd
  rw [← hl β hβ]
  have hh := unifiedEfficiencyConstant_le_statistic s Φ.val 1 hβ
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one (Φ.information_posDef hβ)] at hh
  exact hh
end FormalDP



namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
/-- Centered calibrated influences with a pointwise positive-definite ellipsoid bound.
Integrability follows from the bound and need not be supplied separately. -/
structure EllipsoidInfluence (s : Score μ p) where
  toFun : X → E p
  measurable_toFun : Measurable toFun
  shape : Matrix (Fin p) (Fin p) ℝ
  posDef : shape.PosDef
  diameter_le : ∀ x y, ⟪toFun x-toFun y, (operatorMatrix p).symm shape⁻¹ (toFun x-toFun y)⟫ ≤ 1
  memLp : MemLp toFun 2 μ := memLp_of_ellipsoid_diameter toFun measurable_toFun shape posDef diameter_le 2
  centered : ∫ x, toFun x ∂μ = 0
  calibrated : scoreOperator s toFun memLp = ContinuousLinearMap.id ℝ (E p)
noncomputable def EllipsoidInfluence.objective {s : Score μ p} (e : EllipsoidInfluence s) (β : ℝ) : ℝ :=
  β*(∫ x, ‖e.toFun x‖^2 ∂μ)+(1-β)/2*Matrix.trace e.shape

namespace InvertibleScoreStatistic
variable {s : Score μ p}
theorem scoreOperator_comp_inverse (Φ : InvertibleScoreStatistic s) :
    (scoreOperator s Φ.val.toFun (Φ.val.memLp μ 2)).comp Φ.inverseScoreOperator =
      ContinuousLinearMap.id ℝ (E p) := by
  apply (operatorMatrix p).injective
  rw [operatorMatrix_comp, Φ.inverseScoreOperator_matrix]
  change statisticScoreMatrix s Φ.val * (statisticScoreMatrix s Φ.val)⁻¹ = _
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr Φ.property)]
  exact (LinearMap.toMatrix_id _).symm

noncomputable def ellipsoid (Φ : InvertibleScoreStatistic s) : EllipsoidInfluence s := by
  let A := scoreOperator s Φ.val.toFun (Φ.val.memLp μ 2)
  let G := (statisticScoreMatrix s Φ.val).transpose * statisticScoreMatrix s Φ.val
  have hG : G.PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.conjTranspose_mul_self
      (statisticScoreMatrix s Φ.val)
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr Φ.property)))
  have hg : (operatorMatrix p).symm G = gram A := by
    apply (operatorMatrix p).injective
    rw [(operatorMatrix p).apply_symm_apply, operatorMatrix_gram]
    rfl
  have hi (v : E p) : A (Φ.inverseScoreOperator v) = v :=
    congrArg (fun B : E p →L[ℝ] E p => B v) Φ.scoreOperator_comp_inverse
  refine {
    toFun := fun x => Φ.inverseScoreOperator (Φ.centered.toFun x)
    measurable_toFun := Φ.inverseScoreOperator.continuous.measurable.comp Φ.centered.measurable_toFun
    memLp := (Φ.centered.memLp μ 2).continuousLinearMap_comp Φ.inverseScoreOperator
    centered := ?_
    calibrated := ?_
    shape := G⁻¹
    posDef := hG.inv
    diameter_le := ?_ }
  · intro x y
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), hg,
      gram_inner, real_inner_self_eq_norm_sq, map_sub, hi, hi]
    exact pow_le_one₀ (norm_nonneg _) (Φ.centered.diameter_le x y)
  · rw [Φ.inverseScoreOperator.integral_comp_comm ((Φ.centered.memLp μ 2).integrable (by norm_num))]
    have hz : ∫ x, Φ.centered.toFun x ∂μ = 0 := centeredStatistic_integral Φ.val
    rw [hz, map_zero]
  · rw [scoreOperator_map s (Φ.centered.memLp μ 2) Φ.inverseScoreOperator]
    have hc : scoreOperator s Φ.centered.toFun (Φ.centered.memLp μ 2) = A :=
      scoreOperator_translate s (Φ.val.memLp μ 2) _
    rw [hc]
    exact Φ.inverseScoreOperator_comp
end InvertibleScoreStatistic
end FormalDP
namespace FormalDP
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
namespace InvertibleScoreStatistic
variable {s : Score μ p}
theorem ellipsoid_objective (Φ : InvertibleScoreStatistic s) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) : Φ.ellipsoid.objective β = Φ.loss 1 hβ := by
  have hn : hilbertSchmidtNorm Φ.inverseScoreOperator^2 =
      Matrix.trace ((statisticScoreMatrix s Φ.val).transpose * statisticScoreMatrix s Φ.val)⁻¹ := by
    rw [← hilbertSchmidtNorm_adjoint, ← trace_operatorMatrix_gram, operatorMatrix_gram,
      operatorMatrix_adjoint, Matrix.transpose_transpose, Φ.inverseScoreOperator_matrix,
      Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev]
  rw [Φ.loss_eq_influence hβ, hn]
  rfl
end InvertibleScoreStatistic
namespace EllipsoidInfluence
variable {s : Score μ p}
theorem objective_nonneg (e : EllipsoidInfluence s) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ e.objective β := by
  exact add_nonneg (mul_nonneg hβ.1 (integral_nonneg (fun _ => sq_nonneg _)))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hβ.2) (by norm_num)) e.posDef.posSemidef.trace_nonneg)

theorem constant_le_objective (e : EllipsoidInfluence s) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant s 1 hβ).toReal ≤ e.objective β := by
  have hh := unifiedEfficiencyConstant_le_ellipsoid s e.toFun e.measurable_toFun e.memLp
    e.centered e.calibrated e.shape e.posDef e.diameter_le hβ
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  change (unifiedEfficiencyConstant s 1 hβ).toReal ≤ (ENNReal.ofReal (e.objective β)).toReal at ht
  simpa only [ENNReal.toReal_ofReal (e.objective_nonneg hβ)] using ht

theorem exists_statistic (e : EllipsoidInfluence s) :
    ∃ Φ : InvertibleScoreStatistic s,
      (statisticScoreMatrix s Φ.val).transpose * statisticScoreMatrix s Φ.val = e.shape⁻¹ ∧
      (∀ x, Φ.inverseScoreOperator (Φ.centered.toFun x) = e.toFun x) ∧
      ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1), Φ.loss 1 hβ = e.objective β :=
  exists_statistic_of_ellipsoid s e.toFun e.measurable_toFun e.memLp e.centered
    e.calibrated e.shape e.posDef e.diameter_le
end EllipsoidInfluence

theorem unifiedEfficiencyConstant_eq_iInf_ellipsoid (s : Score μ p)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant s 1 hβ).toReal = ⨅ e : EllipsoidInfluence s, e.objective β := by
  obtain ⟨Φ₀, _⟩ := exists_nearOptimal_invertibleScoreStatistic s Matrix.PosSemidef.one hI hβ
    (by norm_num : (0 : ℝ) < 1)
  letI : Nonempty (EllipsoidInfluence s) := ⟨Φ₀.ellipsoid⟩
  have hb : BddBelow (Set.range (fun e : EllipsoidInfluence s => e.objective β)) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact e.objective_nonneg hβ⟩
  apply le_antisymm (le_ciInf (fun e => e.constant_le_objective hβ))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨Φ, hΦ⟩ := exists_nearOptimal_invertibleScoreStatistic s Matrix.PosSemidef.one hI hβ hε
  exact (ciInf_le hb Φ.ellipsoid).trans (by rw [Φ.ellipsoid_objective hβ]; exact hΦ.le)
end FormalDP
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
theorem unifiedEfficiencyConstant_eq_iInf_ellipsoid_extended (s : Score μ p)
    (hI : (operatorMatrix p (fisherInformation s)).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s 1 hβ =
      ⨅ e : EllipsoidInfluence s, ENNReal.ofReal (e.objective β) := by
  obtain ⟨Φ, _⟩ := exists_nearOptimal_invertibleScoreStatistic s Matrix.PosSemidef.one hI hβ
    (by norm_num : (0 : ℝ) < 1)
  letI : Nonempty (EllipsoidInfluence s) := ⟨Φ.ellipsoid⟩
  rw [← ENNReal.ofReal_iInf, ← unifiedEfficiencyConstant_eq_iInf_ellipsoid s hI hβ,
    ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top s Matrix.PosSemidef.one hβ hI)]
end FormalDP

namespace FormalDP.EllipsoidInfluence
variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
    {s : Score μ p}
theorem exists_conditioned (e : EllipsoidInfluence s) :
    ∃ T : X → E p, Measurable T ∧ s.toFun =ᵐ[μ] T ∧
      ∃ g : E p → E p, StronglyMeasurable g ∧
        (∀ y, g y ∈ closure (convexHull ℝ (Set.range e.toFun))) ∧
        (∀ x y, ⟪g x-g y, (operatorMatrix p).symm e.shape⁻¹ (g x-g y)⟫ ≤ 1) ∧
        ∃ e' : EllipsoidInfluence s, e'.toFun = g ∘ T ∧ e'.shape = e.shape ∧
          ∀ β ∈ Set.Icc (0 : ℝ) 1, e'.objective β ≤ e.objective β := by
  let t := s.memLp.aestronglyMeasurable
  let T := t.mk s.toFun
  have hT : Measurable T := t.stronglyMeasurable_mk.measurable
  have ht : s.toFun =ᵐ[μ] T := t.ae_eq_mk
  let m := MeasurableSpace.comap T inferInstance
  letI : MeasurableSpace X := mX
  have hm : m ≤ mX := hT.comap_le
  obtain ⟨g, hg, hr, hd, he⟩ := exists_observed_ellipsoid_condExp μ e.toFun e.measurable_toFun
    e.shape e.posDef e.diameter_le T hT
  have hTm : StronglyMeasurable[m] T :=
    (show @Measurable X (E p) m inferInstance T from measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hsm : AEStronglyMeasurable[m] s.toFun μ := hTm.aestronglyMeasurable.congr ht.symm
  have hLp : MemLp (g ∘ T) 2 μ := MemLp.ae_eq he.symm (e.memLp.condExp (by norm_num))
  have hmean : ∫ x, (g ∘ T) x ∂μ = 0 := by
    simp only [Function.comp_apply]
    rw [integral_congr_ae he, integral_condExp hm, e.centered]
  have hcal : scoreOperator s (g ∘ T) hLp = ContinuousLinearMap.id ℝ (E p) := by
    calc
      _ = scoreOperator s (μ[e.toFun | m]) (e.memLp.condExp (by norm_num)) := by
        ext1 h
        apply integral_congr_ae
        filter_upwards [he] with x hx
        exact congrArg (fun v : E p => ⟪s.toFun x, h⟫ • v) hx
      _ = _ := (scoreOperator_condExp s hm hsm e.memLp).trans e.calibrated
  let e' : EllipsoidInfluence s := {
    toFun := g ∘ T
    measurable_toFun := hg.measurable.comp hT
    shape := e.shape
    posDef := e.posDef
    diameter_le := fun x y => hd (T x) (T y)
    memLp := hLp
    centered := hmean
    calibrated := hcal }
  refine ⟨T, hT, ht, g, hg, hr, hd, e', rfl, rfl, ?_⟩
  intro β hβ
  have henergy : (∫ x, ‖(g ∘ T) x‖^2 ∂μ) ≤ ∫ x, ‖e.toFun x‖^2 ∂μ := by
    simp only [Function.comp_apply]
    rw [integral_congr_ae (he.mono fun x hx => congrArg (fun v : E p => ‖v‖^2) hx)]
    exact integral_norm_sq_condExp_le hm e.memLp
  exact add_le_add (mul_le_mul_of_nonneg_left henergy hβ.1) le_rfl
end FormalDP.EllipsoidInfluence

namespace FormalDP.EllipsoidInfluence
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
    {s : Score μ p}
/-- Condition and Haar-average any feasible influence under a spherical score law.
The same pair works for every beta, with all score inputs feasible and scalar shape. -/
theorem exists_haarAveraged (e : EllipsoidInfluence s) (hs : s.IsSpherical) :
    ∃ T : X → E p, Measurable T ∧ s.toFun =ᵐ[μ] T ∧
      ∃ ψ : E p → E p, StronglyMeasurable ψ ∧
        (∀ G v, orthogonalAverage ψ (orthogonalOperator G v) = orthogonalOperator G (orthogonalAverage ψ v)) ∧
        (∀ v w, ⟪orthogonalAverage ψ v - orthogonalAverage ψ w,
          (operatorMatrix p).symm (orthogonalMatrixAverage e.shape)⁻¹
            (orthogonalAverage ψ v - orthogonalAverage ψ w)⟫ ≤ 1) ∧
        ∃ e' : EllipsoidInfluence s, e'.toFun = orthogonalAverage ψ ∘ T ∧
          e'.shape = (Matrix.trace e.shape / p) • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
          ∀ β ∈ Set.Icc (0 : ℝ) 1, e'.objective β ≤ e.objective β := by
  obtain ⟨T, hT, ht, ψ, hψ, _, hd, e₁, he₁, hQ₁, hobj⟩ := e.exists_conditioned
  obtain ⟨C, hC⟩ := exists_norm_bound_of_ellipsoid_diameter ψ 0 e.shape e.posDef hd
  have hae : (fun x => ψ (s.toFun x)) =ᵐ[μ] e₁.toFun := by
    filter_upwards [ht] with x hx
    simp [he₁, hx]
  have hm : (∫ x, ψ (s.toFun x) ∂μ) = 0 := (integral_congr_ae hae).trans e₁.centered
  have hc (h : E p) : (∫ x, ⟪s.toFun x, h⟫ • ψ (s.toFun x) ∂μ) = h := by
    calc
      _ = scoreOperator s e₁.toFun e₁.memLp h := by
        rw [scoreOperator_apply]
        exact integral_congr_ae (hae.mono fun x hx => congrArg (fun v => ⟪s.toFun x, h⟫ • v) hx)
      _ = h := by rw [e₁.calibrated]; rfl
  obtain ⟨ham, hac, hae₂⟩ := hs.orthogonalAverage_moments hψ hC hm hc
  have ha := stronglyMeasurable_orthogonalAverage hψ
  have haeT : (fun x => orthogonalAverage ψ (s.toFun x)) =ᵐ[μ] orthogonalAverage ψ ∘ T := by
    filter_upwards [ht] with x hx
    simp [hx]
  have hl : MemLp (orthogonalAverage ψ ∘ T) 2 μ := MemLp.of_bound
    (ha.comp_measurable hT).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => norm_orthogonalAverage_le hψ hC (T x))
  have hmean : (∫ x, (orthogonalAverage ψ ∘ T) x ∂μ) = 0 := by
    exact (integral_congr_ae haeT).symm.trans ham
  have hcal : scoreOperator s (orthogonalAverage ψ ∘ T) hl = ContinuousLinearMap.id ℝ (E p) := by
    ext1 h
    rw [scoreOperator_apply]
    exact (integral_congr_ae (haeT.mono fun x hx => congrArg (fun v => ⟪s.toFun x, h⟫ • v) hx)).symm.trans (hac h)
  let e' : EllipsoidInfluence s := {
    toFun := orthogonalAverage ψ ∘ T
    measurable_toFun := ha.measurable.comp hT
    shape := orthogonalMatrixAverage e.shape
    posDef := orthogonalMatrixAverage_posDef e.posDef
    diameter_le := fun x y => orthogonalAverage_ellipsoid_diameter hψ hC e.shape e.posDef hd (T x) (T y)
    memLp := hl
    centered := hmean
    calibrated := hcal }
  refine ⟨T, hT, ht, ψ, hψ, orthogonalAverage_equivariant hψ hC,
    orthogonalAverage_ellipsoid_diameter hψ hC e.shape e.posDef hd, e', rfl,
    orthogonalMatrixAverage_eq_scalar e.shape, ?_⟩
  intro β hβ
  have he : (∫ x, ‖e'.toFun x‖^2 ∂μ) ≤ ∫ x, ‖e₁.toFun x‖^2 ∂μ := by
    change (∫ x, ‖(orthogonalAverage ψ ∘ T) x‖^2 ∂μ) ≤ _
    rw [← integral_congr_ae (haeT.mono fun x hx => congrArg (fun v => ‖v‖^2) hx)]
    exact hae₂.trans_eq (integral_congr_ae (hae.mono fun x hx => congrArg (fun v => ‖v‖^2) hx))
  apply le_trans ?_ (hobj β hβ)
  change β * (∫ x, ‖e'.toFun x‖^2 ∂μ) + (1-β)/2 * Matrix.trace (orthogonalMatrixAverage e.shape) ≤
    β * (∫ x, ‖e₁.toFun x‖^2 ∂μ) + (1-β)/2 * Matrix.trace e₁.shape
  rw [trace_orthogonalMatrixAverage, hQ₁]
  exact add_le_add (mul_le_mul_of_nonneg_left he hβ.1) le_rfl
end FormalDP.EllipsoidInfluence

namespace FormalDP.EllipsoidInfluence
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}
    {s : Score μ p}
/-- Full influence calibration implies the scalar trace identity. -/
theorem trace_calibration (e : EllipsoidInfluence s) :
    (∫ x, ⟪s.toFun x, e.toFun x⟫ ∂μ) = (p : ℝ) := by
  obtain ⟨Φ, _, he, _⟩ := e.exists_statistic
  simpa only [he] using Φ.inverseScoreOperator_calibration

/-- Every spherical feasible influence admits a measurable radial replacement with
full-input amplitude control, scalar calibration, and simultaneous objective improvement. -/
theorem exists_radial (e : EllipsoidInfluence s) (hs : s.IsSpherical) :
    ∃ T : X → E p, Measurable T ∧ s.toFun =ᵐ[μ] T ∧
      ∃ h : ℝ → ℝ, StronglyMeasurable h ∧ h 0 = 0 ∧
        (∀ v : E p, 4 * |h ‖v‖|^2 ≤ Matrix.trace e.shape / p) ∧
        (∫ x, ‖T x‖ * h ‖T x‖ ∂μ) = (p : ℝ) ∧
        ∃ e' : EllipsoidInfluence s,
          e'.toFun = (fun x => h ‖T x‖ • (‖T x‖⁻¹ • T x)) ∧
          e'.shape = (Matrix.trace e.shape / p) • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
          ∀ β ∈ Set.Icc (0 : ℝ) 1, e'.objective β ≤ e.objective β := by
  obtain ⟨T, hT, ht, ψ, hψ, heq, hd, e', he', hQ', hobj⟩ := e.exists_haarAveraged hs
  have heq' (G : E p ≃ₗᵢ[ℝ] E p) (v : E p) :
      orthogonalAverage ψ (G v) = G (orthogonalAverage ψ v) := by
    have hh := heq (isometryOrthogonal G) v
    rw [orthogonalOperator_isometryOrthogonal] at hh
    exact hh
  obtain ⟨h, hm, h0, hr⟩ := exists_measurable_radial_amplitude
    (stronglyMeasurable_orthogonalAverage hψ) heq'
  have hpair (v : E p) : ⟪v, h ‖v‖ • (‖v‖⁻¹ • v)⟫ = ‖v‖ * h ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    · have hn := norm_ne_zero_iff.mpr hv
      simp only [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
  have hcal : (∫ x, ‖T x‖ * h ‖T x‖ ∂μ) = (p : ℝ) := by
    rw [← e'.trace_calibration]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx, he']
    exact (hpair (T x)).symm.trans (congrArg (fun w => ⟪T x, w⟫) (hr (T x)).symm)
  refine ⟨T, hT, ht, h, hm, h0, ?_, hcal, e', ?_, hQ', hobj⟩
  · intro v
    by_cases hp : p = 0
    · subst p
      have hv : v = 0 := Subsingleton.elim _ _
      simp [hv, h0]
    · have hq : 0 < Matrix.trace e.shape / p := by
        have hi := (orthogonalMatrixAverage_posDef e.posDef).diag_pos
          (i := (⟨0, Nat.pos_of_ne_zero hp⟩ : Fin p))
        rw [orthogonalMatrixAverage_eq_scalar] at hi
        simpa using hi
      have hb := (odd_scalar_ellipsoid_iff (equivariant_neg heq') hq).mp (by
        simpa only [orthogonalMatrixAverage_eq_scalar] using hd)
      have hh := hb v
      rw [hr v, radial_amplitude_norm h0] at hh
      exact hh
  · rw [he']
    funext x
    exact hr (T x)
end FormalDP.EllipsoidInfluence
