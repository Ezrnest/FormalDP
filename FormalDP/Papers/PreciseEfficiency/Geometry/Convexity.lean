import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation
import FormalDP.LinearAlgebra.Operators
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation
import Mathlib.Analysis.SpecificLimits.Basic
import FormalDP.Probability.BoundedStatistics
import FormalDP.LinearAlgebra.Factorization
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region

/-!
# Papers / PreciseEfficiency / Geometry / Convexity

Direct sums of statistics give convexity and interpolation results for information regions.
-/

section

/-! Actual-statistic realization of inverse targets for the interior downward-closure proof
in `prop:unified-region-geometry` (iv). -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d p : ℕ}

/-- Square linear changes of statistic transform the score matrix by left multiplication. -/
theorem statisticScoreMatrix_map_square (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    (T : E d →L[ℝ] E d) (hT : ‖T‖ ≤ 1) :
    statisticScoreMatrix s (Φ.map T hT) = operatorMatrix d T * statisticScoreMatrix s Φ := by
  unfold statisticScoreMatrix
  have heq : scoreOperator s (Φ.map T hT).toFun ((Φ.map T hT).memLp μ 2) =
      T.comp (scoreOperator s Φ.toFun (Φ.memLp μ 2)) := scoreOperator_map s (Φ.memLp μ 2) T
  rw [heq]
  change LinearMap.toMatrix _ _ (T.toLinearMap.comp
    (scoreOperator s Φ.toFun (Φ.memLp μ 2)).toLinearMap) = _
  rw [LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis _]
  rfl

/-- Covariance and score are transformed by the same square map. -/
theorem statisticCovarianceMatrix_map_square (Φ : UnitDiameterStatistic X (E d))
    (T : E d →L[ℝ] E d) (hT : ‖T‖ ≤ 1) :
    statisticCovarianceMatrix (Φ.map T hT) μ =
      operatorMatrix d T * statisticCovarianceMatrix Φ μ * (operatorMatrix d T).conjTranspose := by
  rw [statisticCovarianceMatrix, statisticCovarianceOperator_map,
    operatorMatrix_comp, operatorMatrix_comp, operatorMatrix_adjoint]
  exact (Matrix.mul_assoc _ _ _).symm

/-- Every positive inverse target below Σ⁻¹ is realized by an actual diameter-preserving contraction. -/
theorem exists_statistic_of_posDef_inverseTarget (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef)
    (hRS : ((mixedCovariance (statisticCovarianceMatrix Φ μ) β)⁻¹ - R).PosSemidef) :
    ∃ Ψ : UnitDiameterStatistic X (E d), diameter Ψ.toFun ≤ diameter Φ.toFun ∧
      unifiedStatisticInformation s Ψ hβ = (statisticScoreMatrix s Φ).conjTranspose * R *
        statisticScoreMatrix s Φ := by
  obtain ⟨T, hT, hgram, hcore⟩ := exists_inverseTarget_contraction
    (statisticCovarianceMatrix_posSemidef (μ := μ) Φ) hR hβ.1 hlt hRS
  let U := (operatorMatrix d).symm T
  have hUmat : operatorMatrix d U = T := (operatorMatrix d).apply_symm_apply T
  have hU : ‖U‖ ≤ 1 := operator_norm_le_one_of_matrix_gram U (by rwa [hUmat])
  refine ⟨Φ.map U hU, diameter_linear_contraction Φ.toFun U hU, ?_⟩
  rw [unifiedStatisticInformation, unifiedMatrixInformation_eq_inverse _ _ hβ hlt,
    statisticScoreMatrix_map_square, statisticCovarianceMatrix_map_square, hUmat,
    hT.isHermitian.eq, Matrix.conjTranspose_mul, hT.isHermitian.eq]
  calc
    _ = (statisticScoreMatrix s Φ).conjTranspose *
        (T * (mixedCovariance (T * statisticCovarianceMatrix Φ μ * T) β)⁻¹ * T) *
          statisticScoreMatrix s Φ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcore]

/-- Singular inverse targets admit positive regularizations realized by actual statistics. -/
theorem exists_statistic_of_interiorInverseTarget (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    (hRS : ((mixedCovariance (statisticCovarianceMatrix Φ μ) β)⁻¹ - R).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Ψ : UnitDiameterStatistic X (E d), diameter Ψ.toFun ≤ diameter Φ.toFun ∧
      unifiedStatisticInformation s Ψ hβ = (statisticScoreMatrix s Φ).conjTranspose *
        interiorInverseTarget (statisticCovarianceMatrix Φ μ) β R ε * statisticScoreMatrix s Φ :=
  exists_statistic_of_posDef_inverseTarget s Φ hβ hlt
    (interiorInverseTarget_posDef (statisticCovarianceMatrix_posSemidef Φ) hR hβ.1 hlt hε hε1)
    (interiorInverseTarget_le_inverse hRS hε1)

/-- Congruences of all PSD inverse targets below Σ⁻¹ belong to the closed unified region. -/
theorem inverseTarget_information_mem_region (s : Score μ p) (Φ : UnitDiameterStatistic X (E d))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    (hRS : ((mixedCovariance (statisticCovarianceMatrix Φ μ) β)⁻¹ - R).PosSemidef) :
    (statisticScoreMatrix s Φ).conjTranspose * R * statisticScoreMatrix s Φ ∈
      unifiedInformationRegion s hβ := by
  have hlim := (interiorInverseTarget_tendsto (statisticCovarianceMatrix Φ μ) R β).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ =>
      (statisticScoreMatrix s Φ).conjTranspose * M * statisticScoreMatrix s Φ) := by fun_prop
  have hinfo := (hc.tendsto R).comp hlim
  apply (unifiedInformationRegion_closed s hβ).mem_of_tendsto hinfo
  apply Filter.Eventually.of_forall
  intro n
  have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hε1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  obtain ⟨Ψ, _, hΨ⟩ := exists_statistic_of_interiorInverseTarget s Φ hβ hlt hR hRS hε hε1
  exact subset_closure ⟨d, Ψ, hΨ.symm⟩
end FormalDP
end

end

section

/-! Direct-sum test coefficients for `prop:unified-region-geometry` (iv).
The scalar projections retain dependence between the two statistics. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d e p : ℕ}
local instance : MeasurableSpace (HilbertSum (E d) (E e)) := borel _
local instance : BorelSpace (HilbertSum (E d) (E e)) := ⟨rfl⟩

/-- The direct sum is placed in Euclidean coordinates so it is an actual unified generator. -/
def unifiedMixStatistic (Φ : UnitDiameterStatistic X (E d)) (Ψ : UnitDiameterStatistic X (E e))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    UnitDiameterStatistic X (E (Module.finrank ℝ (HilbertSum (E d) (E e)))) :=
  (Φ.mix Ψ t ht₀ ht₁).euclidean

def mixedTestCoefficient (t : ℝ) (u : E d) (v : E e) :
    E (Module.finrank ℝ (HilbertSum (E d) (E e))) :=
  (stdOrthonormalBasis ℝ (HilbertSum (E d) (E e))).repr
    (WithLp.toLp 2 (Real.sqrt t • u, Real.sqrt (1 - t) • v))

theorem unifiedMixStatistic_projection (Φ : UnitDiameterStatistic X (E d)) (Ψ : UnitDiameterStatistic X (E e))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (u : E d) (v : E e) (x : X) :
    ⟪(unifiedMixStatistic Φ Ψ t ht₀ ht₁).toFun x, mixedTestCoefficient t u v⟫ =
      t * ⟪Φ.toFun x, u⟫ + (1 - t) * ⟪Ψ.toFun x, v⟫ := by
  change ⟪(stdOrthonormalBasis ℝ (HilbertSum (E d) (E e))).repr
    (pairStatistic (Real.sqrt t) (Real.sqrt (1 - t)) Φ.toFun Ψ.toFun x),
    (stdOrthonormalBasis ℝ (HilbertSum (E d) (E e))).repr _⟫ = _
  rw [LinearIsometryEquiv.inner_map_map]
  simp only [pairStatistic, WithLp.prod_inner_apply, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  simp only [← mul_assoc, ← pow_two, Real.sq_sqrt ht₀, Real.sq_sqrt (sub_nonneg.mpr ht₁)]

theorem mixedTestCoefficient_norm_sq (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (u : E d) (v : E e) :
    ‖mixedTestCoefficient t u v‖ ^ 2 = t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2 := by
  rw [mixedTestCoefficient, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt t • u‖ ^ 2 + ‖Real.sqrt (1 - t) • v‖ ^ 2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt ht₀, Real.sq_sqrt (sub_nonneg.mpr ht₁)]

theorem unifiedMixStatistic_score_pairing (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) (Ψ : UnitDiameterStatistic X (E e))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h : E p) (u : E d) (v : E e) :
    ⟪mixedTestCoefficient t u v, scoreOperator s (unifiedMixStatistic Φ Ψ t ht₀ ht₁).toFun
      ((unifiedMixStatistic Φ Ψ t ht₀ ht₁).memLp μ 2) h⟫ =
      t * ⟪u, scoreOperator s Φ.toFun (Φ.memLp μ 2) h⟫ +
        (1 - t) * ⟪v, scoreOperator s Ψ.toFun (Ψ.memLp μ 2) h⟫ := by
  let b := stdOrthonormalBasis ℝ (HilbertSum (E d) (E e))
  have heq : scoreOperator s (unifiedMixStatistic Φ Ψ t ht₀ ht₁).toFun
      ((unifiedMixStatistic Φ Ψ t ht₀ ht₁).memLp μ 2) =
      b.repr.toLinearIsometry.toContinuousLinearMap.comp
        (scoreOperator s (Φ.mix Ψ t ht₀ ht₁).toFun ((Φ.mix Ψ t ht₀ ht₁).memLp μ 2)) :=
    scoreOperator_map s ((Φ.mix Ψ t ht₀ ht₁).memLp μ 2) _
  rw [heq]
  change ⟪b.repr (WithLp.toLp 2 (Real.sqrt t • u, Real.sqrt (1 - t) • v)),
    b.repr (scoreOperator s (pairStatistic (Real.sqrt t) (Real.sqrt (1 - t)) Φ.toFun Ψ.toFun) _ h)⟫ = _
  rw [LinearIsometryEquiv.inner_map_map, scoreOperator_pair_apply s (Φ.memLp μ 2) (Ψ.memLp μ 2)]
  simp only [WithLp.prod_inner_apply, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, ← mul_assoc, ← pow_two,
    Real.sq_sqrt ht₀, Real.sq_sqrt (sub_nonneg.mpr ht₁)]

/-- The mixed quadratic penalty is at most the matching convex combination of the two penalties. -/
theorem unifiedMixStatistic_penalty_le (Φ : UnitDiameterStatistic X (E d)) (Ψ : UnitDiameterStatistic X (E e))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {β : ℝ} (hβ : 0 ≤ β) (u : E d) (v : E e) :
    ⟪mixedTestCoefficient t u v,
      statisticMixedCovarianceOperator (unifiedMixStatistic Φ Ψ t ht₀ ht₁) μ β
        (mixedTestCoefficient t u v)⟫ ≤
      t * ⟪u, statisticMixedCovarianceOperator Φ μ β u⟫ +
        (1 - t) * ⟪v, statisticMixedCovarianceOperator Ψ μ β v⟫ := by
  simp only [statisticMixedCovarianceOperator_quadratic, unifiedMixStatistic_projection,
    mixedTestCoefficient_norm_sq t ht₀ ht₁]
  have hv := variance_convexCombination ((Φ.memLp μ 2).inner_const (𝕜 := ℝ) u)
    ((Ψ.memLp μ 2).inner_const (𝕜 := ℝ) v) ht₀ ht₁
  nlinarith [mul_le_mul_of_nonneg_left hv hβ]

/-- A direct sum dominates the convex combination of the component information operators. -/
theorem unifiedMixStatistic_information_ge (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) (Ψ : UnitDiameterStatistic X (E e))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    LoewnerLE (t • unifiedInformationOperator s Φ hβ + (1 - t) • unifiedInformationOperator s Ψ hβ)
      (unifiedInformationOperator s (unifiedMixStatistic Φ Ψ t ht₀ ht₁) hβ) := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [map_sub, map_add, map_smul,
      (unifiedInformationOperator_positiveSemidefinite s Φ hβ).1,
      (unifiedInformationOperator_positiveSemidefinite s Ψ hβ).1,
      (unifiedInformationOperator_positiveSemidefinite s (unifiedMixStatistic Φ Ψ t ht₀ ht₁) hβ).1]
  · let u := unifiedNormalCoefficient s Φ hβ h
    let v := unifiedNormalCoefficient s Ψ hβ h
    have hΦ := (unifiedInformation_variational_eq_iff s Φ hβ h u).mpr
      (unified_rangeInverse_normal_equation s Φ hβ h)
    have hΨ := (unifiedInformation_variational_eq_iff s Ψ hβ h v).mpr
      (unified_rangeInverse_normal_equation s Ψ hβ h)
    have hvar := unifiedInformation_variational_le s (unifiedMixStatistic Φ Ψ t ht₀ ht₁)
      hβ h (mixedTestCoefficient t u v)
    rw [unifiedMixStatistic_score_pairing] at hvar
    have hpen := unifiedMixStatistic_penalty_le (μ := μ) Φ Ψ t ht₀ ht₁ hβ.1 u v
    simp only [sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
      inner_smul_right, sub_nonneg]
    rw [← hΦ, ← hΨ]
    nlinarith

/-- The preceding comparison in the exact matrix representation used by the region. -/
theorem unifiedMixStatistic_matrix_information_ge (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) (Ψ : UnitDiameterStatistic X (E e))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedStatisticInformation s (unifiedMixStatistic Φ Ψ t ht₀ ht₁) hβ -
      (t • unifiedStatisticInformation s Φ hβ + (1 - t) • unifiedStatisticInformation s Ψ hβ)).PosSemidef := by
  have hm := (loewnerLE_iff_matrix _ _).mp
    (unifiedMixStatistic_information_ge s Φ Ψ t ht₀ ht₁ hβ)
  simpa only [map_add, map_smul, unifiedInformationOperator_matrix] using hm
end FormalDP
end

end

section

/-! Downward closure below a generator, with the dominated matrix in the closed region.
This is the generating case of `prop:unified-region-geometry` (iv). -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {d p : ℕ}

/-- A PSD matrix dominated by one actual unified generator belongs to the closed region. -/
theorem unifiedInformationGenerator_downward_mem_region (s : Score μ p)
    (Φ : UnitDiameterStatistic X (E d)) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1)
    {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.PosSemidef)
    (hKH : (unifiedStatisticInformation s Φ hβ - K).PosSemidef) :
    K ∈ unifiedInformationRegion s hβ := by
  let A := scoreOperator s Φ.toFun (Φ.memLp μ 2)
  let S := operatorRangeInverse
    (statisticMixedCovarianceOperator_positiveSemidefinite (μ := μ) Φ hβ)
  let K' := (operatorMatrix p).symm K
  have hK' : PositiveSemidefinite K' := by
    rw [← operatorMatrix_posSemidef_iff]
    exact (operatorMatrix p).apply_symm_apply K ▸ hK
  have hKS : LoewnerLE K' (A.adjoint.comp (S.comp A)) := by
    change LoewnerLE K' (unifiedInformationOperator s Φ hβ)
    rw [loewnerLE_iff_matrix, unifiedInformationOperator_matrix]
    simpa only [K', ContinuousLinearEquiv.apply_symm_apply] using hKH
  obtain ⟨R, hR, hRS, heq⟩ := exists_dominated_weight_factor A
    (operatorRangeInverse_positiveSemidefinite _) hK' hKS
  have hSm : operatorMatrix d S = (mixedCovariance (statisticCovarianceMatrix Φ μ) β)⁻¹ := by
    rw [operatorRangeInverse_matrix]
    have hpos : (operatorMatrix d (statisticMixedCovarianceOperator Φ μ β)).PosDef := by
      rw [statisticMixedCovarianceOperator_matrix]
      exact mixedCovariance_posDef (statisticCovarianceMatrix_posSemidef Φ) hβ.1 hlt
    rw [rangeInverse_eq_inv hpos, statisticMixedCovarianceOperator_matrix]
  have hRm : (operatorMatrix d R).PosSemidef := (operatorMatrix_posSemidef_iff R).mpr hR
  have hbound : ((mixedCovariance (statisticCovarianceMatrix Φ μ) β)⁻¹ -
      operatorMatrix d R).PosSemidef := by
    rw [← hSm]
    exact (loewnerLE_iff_matrix R S).mp hRS
  have hm : (statisticScoreMatrix s Φ).conjTranspose * operatorMatrix d R *
      statisticScoreMatrix s Φ = K := by
    rw [← scoreOperator_congruence_matrix]
    change operatorMatrix p (A.adjoint.comp (R.comp A)) = K
    rw [heq]
    exact (operatorMatrix p).apply_symm_apply K
  rw [← hm]
  exact inverseTarget_information_mem_region s Φ hβ hlt hRm hbound
end FormalDP
end

end

section

/-! Full closed-region downward closure for `prop:unified-region-geometry` (iv).
Compact Gram-factor lifts avoid a continuity assumption on a chosen matrix square root. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- The finite-dimensional Gram map has compact preimages of compact matrix sets. -/
theorem isCompact_matrixGram_preimage {S : Set (Matrix (Fin p) (Fin p) ℝ)}
    (hS : IsCompact S) :
    IsCompact {B : E p →L[ℝ] E p | operatorMatrix p (gram B) ∈ S} := by
  have hc : Continuous (fun B : E p →L[ℝ] E p => operatorMatrix p (gram B)) :=
    (operatorMatrix p).continuous.comp gram_continuous
  apply Metric.isCompact_of_isClosed_isBounded (hS.isClosed.preimage hc)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hS.image (operatorMatrix p).symm.continuous).isBounded
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨C + 1, fun B hB => ?_⟩
  have hg : ‖gram B‖ ≤ C := hC _ ⟨operatorMatrix p (gram B), hB,
    (operatorMatrix p).symm_apply_apply _⟩
  rw [gram, ContinuousLinearMap.norm_adjoint_comp_self] at hg
  nlinarith [sq_nonneg (‖B‖ - 1)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- All fixed-parameter-dimensional Gram factors of actual unified generators. -/
def unifiedGramFactors (s : Score μ p) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    Set (E p →L[ℝ] E p) := {B | operatorMatrix p (gram B) ∈ unifiedInformationGenerators s hβ}

theorem unifiedGramFactors_closure_isCompact (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) : IsCompact (closure (unifiedGramFactors s hβ)) := by
  have hK := isCompact_matrixGram_preimage (unifiedInformationRegion_isCompact s hβ)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro B hB
    exact subset_closure (show operatorMatrix p (gram B) ∈ unifiedInformationGenerators s hβ from hB)
  · exact (unifiedInformationRegion_closed s hβ).preimage
      ((operatorMatrix p).continuous.comp gram_continuous)

theorem unifiedInformationGenerators_eq_matrixGram_image (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedInformationGenerators s hβ =
      (fun B => operatorMatrix p (gram B)) '' unifiedGramFactors s hβ := by
  ext J
  constructor
  · intro hJ
    have hp : PositiveSemidefinite ((operatorMatrix p).symm J) := by
      rw [← operatorMatrix_posSemidef_iff]
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        unifiedInformationGenerators_posSemidef s hβ hJ
    obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hp
    have heq : operatorMatrix p (gram B) = J := by rw [hB]; exact (operatorMatrix p).apply_symm_apply J
    exact ⟨B, by change operatorMatrix p (gram B) ∈ unifiedInformationGenerators s hβ; rwa [heq], heq⟩
  · rintro ⟨B, hB, rfl⟩
    exact hB

/-- Every point in the region has a limiting Gram factor of actual generators. -/
theorem unifiedInformationRegion_eq_matrixGram_image_closure (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedInformationRegion s hβ =
      (fun B => operatorMatrix p (gram B)) '' closure (unifiedGramFactors s hβ) := by
  have hc : Continuous (fun B : E p →L[ℝ] E p => operatorMatrix p (gram B)) :=
    (operatorMatrix p).continuous.comp gram_continuous
  rw [unifiedInformationRegion, unifiedInformationGenerators_eq_matrixGram_image]
  apply Set.Subset.antisymm
  · apply closure_minimal (Set.image_mono subset_closure)
    exact ((unifiedGramFactors_closure_isCompact s hβ).image hc).isClosed
  · exact image_closure_subset_closure_image hc

/-- Full Loewner downward closure, including singular and zero information. -/
theorem unifiedInformationRegion_downward_closed (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1)
    {J K : Matrix (Fin p) (Fin p) ℝ} (hJ : J ∈ unifiedInformationRegion s hβ)
    (hK : K.PosSemidef) (hKJ : (J - K).PosSemidef) :
    K ∈ unifiedInformationRegion s hβ := by
  rw [unifiedInformationRegion_eq_matrixGram_image_closure] at hJ
  obtain ⟨A, hA, rfl⟩ := hJ
  have hK' : PositiveSemidefinite ((operatorMatrix p).symm K) := by
    rw [← operatorMatrix_posSemidef_iff]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hK
  obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hK'
  have hBA : LoewnerLE (gram B) (gram A) := by
    rw [loewnerLE_iff_matrix, hB]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hKJ
  obtain ⟨T, hT, hcomp⟩ := exists_contraction_of_gram_le A B hBA
  have hc : Continuous (fun C : E p →L[ℝ] E p => operatorMatrix p (gram (T.comp C))) :=
    (operatorMatrix p).continuous.comp
      (gram_continuous.comp (Continuous.clm_comp continuous_const continuous_id))
  have hall : closure (unifiedGramFactors s hβ) ⊆
      {C | operatorMatrix p (gram (T.comp C)) ∈ unifiedInformationRegion s hβ} := by
    apply closure_minimal
    · intro C hC
      obtain ⟨d, Φ, hΦ⟩ := hC
      have hle := gram_comp_le_of_contraction C T hT
      apply unifiedInformationGenerator_downward_mem_region s Φ hβ hlt
        ((operatorMatrix_posSemidef_iff _).mpr (gram_positiveSemidefinite _))
      rw [← hΦ]
      exact (loewnerLE_iff_matrix _ _).mp hle
    · exact (unifiedInformationRegion_closed s hβ).preimage hc
  have hm := hall hA
  simpa only [Set.mem_setOf_eq, hcomp, hB, ContinuousLinearEquiv.apply_symm_apply] using hm
end FormalDP
end

end

section

/-! Convexity of the closed interior unified region, completing the fixed-distribution
geometry in `prop:unified-region-geometry` (iv). -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- A convex combination of generators lies in the closed region by direct-sum domination. -/
theorem unifiedInformationGenerators_combo_mem_region (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1)
    {J K : Matrix (Fin p) (Fin p) ℝ} (hJ : J ∈ unifiedInformationGenerators s hβ)
    (hK : K ∈ unifiedInformationGenerators s hβ) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • J + (1 - t) • K ∈ unifiedInformationRegion s hβ := by
  obtain ⟨d, Φ, rfl⟩ := hJ
  obtain ⟨e, Ψ, rfl⟩ := hK
  apply unifiedInformationRegion_downward_closed s hβ hlt
    (subset_closure ⟨_, unifiedMixStatistic Φ Ψ t ht₀ ht₁, rfl⟩)
  · exact ((unifiedStatisticInformation_posSemidef s Φ hβ).smul ht₀).add
      ((unifiedStatisticInformation_posSemidef s Ψ hβ).smul (sub_nonneg.mpr ht₁))
  · exact unifiedMixStatistic_matrix_information_ge s Φ Ψ t ht₀ ht₁ hβ

/-- The closed unified region is convex for every β<1, including zero and singular information. -/
theorem unifiedInformationRegion_convex (s : Score μ p)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1) :
    Convex ℝ (unifiedInformationRegion s hβ) := by
  intro J hJ K hK a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb' : b = 1 - a := by linarith
  have hfirst : ∀ J ∈ unifiedInformationGenerators s hβ,
      ∀ K ∈ unifiedInformationRegion s hβ, a • J + b • K ∈ unifiedInformationRegion s hβ := by
    intro J hJ K hK
    have hall : unifiedInformationRegion s hβ ⊆
        {K | a • J + b • K ∈ unifiedInformationRegion s hβ} := by
      apply closure_minimal
      · intro K hK
        rw [Set.mem_setOf_eq, hb']
        exact unifiedInformationGenerators_combo_mem_region s hβ hlt hJ hK a ha ha1
      · exact (unifiedInformationRegion_closed s hβ).preimage
          (continuous_const.add (continuous_const.smul continuous_id))
    exact hall hK
  have hall : unifiedInformationRegion s hβ ⊆
      {J | a • J + b • K ∈ unifiedInformationRegion s hβ} := by
    apply closure_minimal
    · intro J hJ
      exact hfirst J hJ K hK
    · exact (unifiedInformationRegion_closed s hβ).preimage
        ((continuous_const.smul continuous_id).add continuous_const)
  exact hall hJ
end FormalDP
end

end

section

/-! Region nesting and efficiency-constant monotonicity in `lem:unified-beta-monotonicity`.
The Hausdorff bound and sampling-limit equality are separate. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

/-- Below the sampling endpoint, increasing β enlarges the whole closed region. -/
theorem unifiedInformationRegion_mono (s : Score μ p)
    {β₁ β₂ : ℝ} (h₁ : β₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : β₂ ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β₁ ≤ β₂) (hlt : β₂ < 1) :
    unifiedInformationRegion s h₁ ⊆ unifiedInformationRegion s h₂ := by
  apply closure_minimal
  · rintro _ ⟨d, Φ, rfl⟩
    exact unifiedInformationRegion_downward_closed s h₂ hlt (subset_closure ⟨d, Φ, rfl⟩)
      (unifiedStatisticInformation_posSemidef s Φ h₁)
      (unifiedStatisticInformation_mono s Φ h₁ h₂ hβ hlt)
  · exact unifiedInformationRegion_closed s h₂

/-- Infimizing over the larger region decreases the extended constant; no finite-loss assumption. -/
theorem unifiedEfficiencyConstant_antitone_interior (s : Score μ p)
    (W : Matrix (Fin p) (Fin p) ℝ)
    {β₁ β₂ : ℝ} (h₁ : β₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : β₂ ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β₁ ≤ β₂) (hlt : β₂ < 1) :
    unifiedEfficiencyConstant s W h₂ ≤ unifiedEfficiencyConstant s W h₁ := by
  apply le_iInf
  intro J
  exact iInf_le (fun K : unifiedInformationRegion s h₂ => extendedInverseLoss W K)
    ⟨J, unifiedInformationRegion_mono s h₁ h₂ hβ hlt J.property⟩

/-- The manuscript's full constant comparison, including β₂=1, for PSD weights and positive Fisher. -/
theorem unifiedEfficiencyConstant_antitone (s : Score μ p)
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β₁ β₂ : ℝ} (h₁ : β₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : β₂ ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β₁ ≤ β₂) (hI : (operatorMatrix p (fisherInformation s)).PosDef) :
    unifiedEfficiencyConstant s W h₂ ≤ unifiedEfficiencyConstant s W h₁ := by
  rcases lt_or_eq_of_le h₂.2 with hlt | rfl
  · exact unifiedEfficiencyConstant_antitone_interior s W h₁ h₂ hβ hlt
  · exact unifiedEfficiencyConstant_sampling_le s hW h₁ hI
end FormalDP
end

end
