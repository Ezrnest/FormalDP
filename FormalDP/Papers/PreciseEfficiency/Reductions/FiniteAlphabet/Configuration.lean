import FormalDP.Statistics.Models.Categorical.Model
import FormalDP.LinearAlgebra.InverseGeometry
import FormalDP.Papers.PreciseEfficiency.Geometry.Diameter.Region
import FormalDP.LinearAlgebra.Variational
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import FormalDP.Statistics.Models.Categorical.Regularity
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Representation
import FormalDP.Papers.PreciseEfficiency.Geometry.Unified.Region
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization

/-!
# Papers / PreciseEfficiency / Reductions / FiniteAlphabet / Configuration

Gram matrices encode feasible categorical configurations and their transition information.
-/

section

/-! Transition information: concavity and a nonsingular-noise Woodbury representation.
The configuration Gram itself may be singular. -/
noncomputable section
open scoped Matrix
namespace FormalDP
variable {d r : ℕ}

/-- Saturated transition information in the nonbaseline categorical coordinates. -/
def categoricalTransitionInformation (q : Fin d → ℝ) (lam : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  categoricalPrecision q - categoricalPrecision q *
    (categoricalPrecision q + (2 * lam) • J)⁻¹ * categoricalPrecision q

/-- Exact Gaussian information representation for any rectangular factor, including singular Grams. -/
theorem covariance_woodbury_information (V : Matrix (Fin d) (Fin d) ℝ) (hV : V.PosDef)
    (U : Matrix (Fin r) (Fin d) ℝ) {t : ℝ} (ht : 0 < t) :
    V⁻¹ - V⁻¹ * (V⁻¹ + t⁻¹ • (U.transpose * U))⁻¹ * V⁻¹ =
      U.transpose * (U * V * U.transpose + t • 1)⁻¹ * U := by
  letI : Invertible (t⁻¹) := invertibleOfNonzero (inv_ne_zero ht.ne')
  have hc : (t⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.mpr ht)
  have hi : (t⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = t • 1 := by
    rw [Matrix.inv_smul (A := (1 : Matrix (Fin r) (Fin r) ℝ)) (t⁻¹) (by simp),
      invOf_eq_inv, inv_inv, inv_one]
  have hs : (U * V * U.transpose + t • 1).PosDef := by
    apply Matrix.PosDef.posSemidef_add
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.posSemidef.mul_mul_conjTranspose_same U
    · exact Matrix.PosDef.one.smul ht
  have hVV : V⁻¹⁻¹ = V := Matrix.nonsing_inv_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit)
  have hw := Matrix.add_mul_mul_inv_eq_sub V⁻¹ U.transpose (t⁻¹ • 1) U
    hV.inv.isUnit hc.isUnit (by simpa only [hi, hVV, add_comm] using hs.isUnit)
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hi, hVV] at hw
  rw [hw]
  have hPV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit)
  have hVP : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit)
  rw [Matrix.mul_sub, Matrix.sub_mul]
  simp only [← Matrix.mul_assoc, hPV, Matrix.one_mul]
  rw [Matrix.mul_assoc (U.transpose * (t • 1 + U * V * U.transpose)⁻¹ * U) V V⁻¹, hVP, Matrix.mul_one]
  rw [add_comm (t • 1)]
  abel

/-- The categorical transition map is Loewner-concave on positive-semidefinite Grams. -/
theorem categoricalTransitionInformation_concave (q : Fin d → ℝ)
    (hq : ∀ i, 0 < q i) (hbase : ∑ i, q i < 1) {lam : ℝ} (hlam : 0 ≤ lam)
    {J K : Matrix (Fin d) (Fin d) ℝ} (hJ : J.PosSemidef) (hK : K.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (categoricalTransitionInformation q lam (a • J + b • K) -
      (a • categoricalTransitionInformation q lam J + b • categoricalTransitionInformation q lam K)).PosSemidef := by
  have hbval : b = 1 - a := by linarith
  subst b
  let P := categoricalPrecision q
  have hP := categoricalPrecision_posDef q hq hbase
  have hA := hP.add_posSemidef (hJ.smul (show 0 ≤ 2 * lam by positivity))
  have hB := hP.add_posSemidef (hK.smul (show 0 ≤ 2 * lam by positivity))
  have hc := (inverse_convexCombination hA hB ha hb hab).mul_mul_conjTranspose_same P
  have hsym : P.conjTranspose = P := hP.isHermitian.eq
  have hm : a • (P + (2 * lam) • J) + (1 - a) • (P + (2 * lam) • K) =
      P + (2 * lam) • (a • J + (1 - a) • K) := by
    module
  rw [hsym] at hc
  change (P * (a • (P + (2 * lam) • J)⁻¹ + (1 - a) • (P + (2 * lam) • K)⁻¹ -
    (a • (P + (2 * lam) • J) + (1 - a) • (P + (2 * lam) • K))⁻¹) * P).PosSemidef at hc
  rw [hm] at hc
  convert! hc using 1
  unfold categoricalTransitionInformation
  dsimp only [P]
  simp only [smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  module

/-- Pullback of the saturated information to a submodel derivative D. -/
def categoricalSubmodelInformation (q : Fin d → ℝ) (lam : ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) (D : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  D.transpose * categoricalTransitionInformation q lam J * D

/-- At zero transition budget the entire center information vanishes, including
singular Grams and zero-dimensional models. -/
theorem categoricalSubmodelInformation_zero (q : Fin d → ℝ)
    (hq : ∀ i, 0 < q i) (hbase : ∑ i, q i < 1)
    (J : Matrix (Fin d) (Fin d) ℝ) (D : Matrix (Fin d) (Fin r) ℝ) :
    categoricalSubmodelInformation q 0 J D = 0 := by
  have hp := categoricalPrecision_posDef q hq hbase
  simp only [categoricalSubmodelInformation, categoricalTransitionInformation,
    mul_zero, zero_smul, add_zero]
  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),
    Matrix.one_mul, sub_self, Matrix.mul_zero, Matrix.zero_mul]

/-- The submodel information is self-adjoint for every real budget whenever the
precision is defined in the simplex interior and the Gram is self-adjoint. -/
theorem categoricalSubmodelInformation_isHermitian (q : Fin d → ℝ)
    (hq : ∀ i, 0 < q i) (hbase : ∑ i, q i < 1) (lam : ℝ)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : J.IsHermitian)
    (D : Matrix (Fin d) (Fin r) ℝ) :
    (categoricalSubmodelInformation q lam J D).IsHermitian := by
  have hP := (categoricalPrecision_posDef q hq hbase).isHermitian
  have hB := (hP.add (hJ.smul (show IsSelfAdjoint (2 * lam) from rfl))).inv
  have hI := hP.sub (by
    simpa only [hP.eq] using Matrix.isHermitian_mul_mul_conjTranspose (categoricalPrecision q) hB)
  simpa only [categoricalSubmodelInformation, categoricalTransitionInformation,
    Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_conjTranspose_mul_mul D hI

/-- Concavity is preserved by every rectangular submodel congruence. -/
theorem categoricalSubmodelInformation_concave (q : Fin d → ℝ)
    (hq : ∀ i, 0 < q i) (hbase : ∑ i, q i < 1) {lam : ℝ} (hlam : 0 ≤ lam)
    {J K : Matrix (Fin d) (Fin d) ℝ} (hJ : J.PosSemidef) (hK : K.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (D : Matrix (Fin d) (Fin r) ℝ) :
    (categoricalSubmodelInformation q lam (a • J + b • K) D -
      (a • categoricalSubmodelInformation q lam J D + b • categoricalSubmodelInformation q lam K D)).PosSemidef := by
  have h := (categoricalTransitionInformation_concave q hq hbase hlam hJ hK ha hb hab).conjTranspose_mul_mul_same D
  simpa only [categoricalSubmodelInformation, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using h

end FormalDP
end

end

section

/-! The categorical diameter Gram region G_k in `sec:trans-regime`, with d=k-1.
The baseline category is `none`; the d remaining categories are `some i`. -/
noncomputable section
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace FormalDP
variable {d : ℕ}

/-- The exact finite-dimensional inequalities for anchored diameter-one configurations. -/
def categoricalGramRegion (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {J | J.PosSemidef ∧ (∀ i, J i i ≤ 1) ∧
    ∀ i j, J i i + J j j - 2 * J i j ≤ 1}

/-- Squared distances are the pairwise linear constraints on a real Gram matrix. -/
theorem categoricalGram_distance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin d → H) (i j : Fin d) :
    Matrix.gram ℝ v i i + Matrix.gram ℝ v j j - 2 * Matrix.gram ℝ v i j =
      ‖v i - v j‖ ^ 2 := by
  simp only [Matrix.gram, Matrix.of_apply, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

/-- Every Hilbert-space configuration of diameter at most one gives a matrix in G_k. -/
theorem categoricalGram_mem_of_configuration {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : Option (Fin d) → H) (hφ : DiameterLE φ 1) :
    Matrix.gram ℝ (fun i => φ (some i) - φ none) ∈ categoricalGramRegion d := by
  refine ⟨Matrix.posSemidef_gram ℝ _, ?_, ?_⟩
  · intro i
    change ⟪φ (some i) - φ none, φ (some i) - φ none⟫ ≤ 1
    rw [real_inner_self_eq_norm_sq]
    nlinarith [hφ (some i) none, norm_nonneg (φ (some i) - φ none)]
  · intro i j
    rw [categoricalGram_distance]
    have he : (φ (some i) - φ none) - (φ (some j) - φ none) = φ (some i) - φ (some j) := by abel
    rw [he]
    nlinarith [hφ (some i) (some j), norm_nonneg (φ (some i) - φ (some j))]

/-- Every feasible matrix has an anchored realization in dimension d, including singular matrices. -/
theorem categoricalGram_exists_realization {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) :
    ∃ φ : Option (Fin d) → E d, φ none = 0 ∧ DiameterLE φ 1 ∧
      Matrix.gram ℝ (fun i => φ (some i) - φ none) = J := by
  have hp : PositiveSemidefinite ((operatorMatrix d).symm J) :=
    (operatorMatrix_posSemidef_iff _).mp (by simpa using hJ.1)
  obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hp
  let v := fun i : Fin d => B (EuclideanSpace.basisFun (Fin d) ℝ i)
  have he : Matrix.gram ℝ v = J := by
    have hb : operatorMatrix d (gram B) = J := by rw [hB]; simp
    rw [← hb]
    ext i j
    rw [operatorMatrix_apply, gram_inner]
    rfl
  have hi (i : Fin d) : ‖v i‖ ≤ 1 := by
    have h := hJ.2.1 i
    rw [← he] at h
    change ⟪v i, v i⟫ ≤ 1 at h
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v i)]
  have hij (i j : Fin d) : ‖v i - v j‖ ≤ 1 := by
    have h := hJ.2.2 i j
    rw [← he, categoricalGram_distance] at h
    nlinarith [norm_nonneg (v i - v j)]
  refine ⟨fun a => a.elim 0 v, rfl, ?_, ?_⟩
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => simp
      | some j => simpa using hi j
    | some i =>
      cases b with
      | none => simpa using hi i
      | some j => exact hij i j
  · simpa using he

/-- The matrix inequalities characterize all finite-dimensional anchored configurations exactly. -/
theorem categoricalGram_mem_iff {J : Matrix (Fin d) (Fin d) ℝ} :
    J ∈ categoricalGramRegion d ↔
      ∃ φ : Option (Fin d) → E d, φ none = 0 ∧ DiameterLE φ 1 ∧
        Matrix.gram ℝ (fun i => φ (some i) - φ none) = J := by
  constructor
  · exact categoricalGram_exists_realization
  · rintro ⟨φ, _, hφ, rfl⟩
    exact categoricalGram_mem_of_configuration φ hφ

/-- The region includes the zero configuration, even for the one-category model. -/
theorem categoricalGramRegion_nonempty (d : ℕ) : (categoricalGramRegion d).Nonempty := by
  refine ⟨0, Matrix.PosSemidef.zero, ?_, ?_⟩ <;> simp

/-- Convexity retains the same pairwise diameter constraints at all mixture endpoints. -/
theorem categoricalGramRegion_convex (d : ℕ) : Convex ℝ (categoricalGramRegion d) := by
  intro J hJ K hK a b ha hb hab
  refine ⟨(hJ.1.smul ha).add (hK.1.smul hb), ?_, ?_⟩
  · intro i
    change a * J i i + b * K i i ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left (hJ.2.1 i) ha,
      mul_le_mul_of_nonneg_left (hK.2.1 i) hb]
  · intro i j
    change (a * J i i + b * K i i) + (a * J j j + b * K j j) -
      2 * (a * J i j + b * K i j) ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left (hJ.2.2 i j) ha,
      mul_le_mul_of_nonneg_left (hK.2.2 i j) hb]

/-- Closedness follows from the PSD cone and finitely many continuous linear inequalities. -/
theorem categoricalGramRegion_isClosed (d : ℕ) : IsClosed (categoricalGramRegion d) := by
  have he : categoricalGramRegion d =
      {J : Matrix (Fin d) (Fin d) ℝ | J.PosSemidef} ∩
        ((⋂ i, {J | J i i ≤ 1}) ∩ (⋂ i, ⋂ j, {J | J i i + J j j - 2 * J i j ≤ 1})) := by
    ext J
    simp [categoricalGramRegion]
  rw [he]
  apply matrix_posSemidef_isClosed.inter
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

/-- Every entry has absolute value at most one; the ordinary matrix norm has the same bound. -/
theorem categoricalGramRegion_norm_le {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) : ‖J‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro j
  change |J i j| ≤ 1
  linarith [posSemidef_abs_entry_le hJ.1 i j, hJ.2.1 i, hJ.2.1 j]

/-- Compactness is uniform over all categorical configurations and does not require positive definiteness. -/
theorem categoricalGramRegion_isCompact (d : ℕ) : IsCompact (categoricalGramRegion d) := by
  apply Metric.isCompact_of_isClosed_isBounded (categoricalGramRegion_isClosed d)
  exact isBounded_iff_forall_norm_le.mpr ⟨1, fun J hJ => categoricalGramRegion_norm_le hJ⟩

/-- Pairwise squared-distance bounds give an exact scalar multiple of the categorical region. -/
theorem categoricalGram_exists_scaled {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Option (Fin d) → H) {C : ℝ} (hC : 0 < C)
    (hv : ∀ a b, ‖v a - v b‖^2 ≤ C) :
    ∃ J ∈ categoricalGramRegion d,
      Matrix.gram ℝ (fun i => v (some i) - v none) = C • J := by
  let G := Matrix.gram ℝ (fun i => v (some i) - v none)
  refine ⟨C⁻¹ • G, ⟨(Matrix.posSemidef_gram ℝ _).smul (inv_nonneg.mpr hC.le), ?_, ?_⟩, ?_⟩
  · intro i
    change C⁻¹ * ⟪v (some i) - v none, v (some i) - v none⟫ ≤ 1
    rw [real_inner_self_eq_norm_sq]
    have h := mul_le_mul_of_nonneg_left (hv (some i) none) (inv_nonneg.mpr hC.le)
    simpa [inv_mul_cancel₀ hC.ne'] using h
  · intro i j
    have he : (v (some i) - v none) - (v (some j) - v none) = v (some i) - v (some j) := by abel
    have h := categoricalGram_distance (fun i => v (some i) - v none) i j
    rw [he] at h
    have hb := mul_le_mul_of_nonneg_left (hv (some i) (some j)) (inv_nonneg.mpr hC.le)
    rw [inv_mul_cancel₀ hC.ne'] at hb
    change C⁻¹ * G i i + C⁻¹ * G j j - 2 * (C⁻¹ * G i j) ≤ 1
    change G i i + G j j - 2 * G i j = _ at h
    calc
      _ = C⁻¹ * (G i i + G j j - 2 * G i j) := by ring
      _ ≤ 1 := by rw [h]; exact hb
  · rw [smul_smul, mul_inv_cancel₀ hC.ne', one_smul]

end FormalDP
end

end

section

/-! Every saturated categorical statistic is an anchored linear configuration.
This connects the actual score and covariance to the finite Gram constraints. -/
noncomputable section
open MeasureTheory
open scoped Matrix RealInnerProductSpace
namespace FormalDP
variable {d r : ℕ}

/-- The columns are the contrasts against the baseline observation. -/
def categoricalConfigurationMap (φ : Option (Fin d) → E r) : E d →L[ℝ] E r :=
  ∑ j, (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) j).smulRight
    (φ (some j) - φ none)

/-- The configuration map reproduces every anchored observation exactly. -/
theorem categoricalConfigurationMap_indicator (φ : Option (Fin d) → E r)
    (a : Option (Fin d)) :
    categoricalConfigurationMap φ (categoricalIndicatorVector a) = φ a - φ none := by
  cases a with
  | none => simp [categoricalConfigurationMap, categoricalIndicatorVector, categoricalIndicator]
  | some j => simp [categoricalConfigurationMap, categoricalIndicatorVector, categoricalIndicator]

/-- Rectangular coordinates of the contrast map are the actual baseline contrasts. -/
theorem categoricalConfigurationMap_matrix (φ : Option (Fin d) → E r) :
    rectangularOperatorMatrix (categoricalConfigurationMap φ) =
      (fun i j => (φ (some j) - φ none) i) := by
  ext i j
  simp [rectangularOperatorMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.repr_apply_apply, categoricalConfigurationMap, EuclideanSpace.inner_single_left]

/-- The linear configuration inherits the original full-input diameter bound. -/
theorem categoricalConfigurationMap_diameter (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) :
    DiameterLE (fun a => categoricalConfigurationMap Φ.toFun (categoricalIndicatorVector a)) 1 := by
  intro a b
  simp only [categoricalConfigurationMap_indicator, sub_sub_sub_cancel_right]
  exact Φ.diameter_le a b

/-- Anchoring preserves the actual statistic, not merely an almost-everywhere version. -/
theorem categoricalConfigurationMap_statistic (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) :
    categoricalLinearStatistic (categoricalConfigurationMap Φ.toFun)
      (categoricalConfigurationMap_diameter Φ) = Φ.translate (-Φ.toFun none) := by
  unfold categoricalLinearStatistic UnitDiameterStatistic.translate
  congr 1
  funext a
  change categoricalConfigurationMap Φ.toFun (categoricalIndicatorVector a) = Φ.toFun a + _
  simp [categoricalConfigurationMap_indicator, sub_eq_add_neg]

/-- For every statistic, its actual score matrix is exactly its baseline contrast map. -/
theorem categoricalStatistic_scoreMatrix (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) :
    statisticScoreMatrix (categoricalProbabilityScore q) Φ =
      rectangularOperatorMatrix (categoricalConfigurationMap Φ.toFun) := by
  rw [← statisticScoreMatrix_translate (categoricalProbabilityScore q) Φ (-Φ.toFun none),
    ← categoricalConfigurationMap_statistic, categoricalLinearStatistic_scoreMatrix]

/-- The same contrast map gives the actual sampling covariance. -/
theorem categoricalStatistic_covariance (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) :
    statisticCovarianceMatrix Φ (categoricalLaw q) =
      statisticScoreMatrix (categoricalProbabilityScore q) Φ * categoricalCovariance q.val *
        (statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose := by
  rw [categoricalStatistic_scoreMatrix,
    ← statisticCovarianceMatrix_translate Φ (-Φ.toFun none),
    ← categoricalConfigurationMap_statistic, categoricalLinearStatistic_covariance]

/-- The actual score Gram is the configuration Gram, hence independent of the cell masses. -/
theorem categoricalStatistic_gram (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) :
    (statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
      statisticScoreMatrix (categoricalProbabilityScore q) Φ =
      Matrix.gram ℝ (fun i => Φ.toFun (some i) - Φ.toFun none) := by
  rw [categoricalStatistic_scoreMatrix]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [categoricalConfigurationMap_matrix]
  simp [Matrix.gram, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Every finite-dimensional statistic satisfies the exact categorical Gram constraints. -/
theorem categoricalStatistic_gram_mem (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r)) :
    (statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
      statisticScoreMatrix (categoricalProbabilityScore q) Φ ∈ categoricalGramRegion d := by
  rw [categoricalStatistic_gram]
  exact categoricalGram_mem_of_configuration Φ.toFun Φ.diameter_le

/-- Every feasible Gram is realized by one actual diameter-one statistic, simultaneously
at every interior categorical parameter. -/
theorem categoricalGram_exists_statistic {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) :
    ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d), ∀ q : CategoricalParameter d,
      (statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
        statisticScoreMatrix (categoricalProbabilityScore q) Φ = J := by
  obtain ⟨φ, _, hd, hg⟩ := categoricalGram_exists_realization hJ
  refine ⟨⟨φ, measurable_of_finite _, hd⟩, fun q => ?_⟩
  rw [categoricalStatistic_gram]
  exact hg

end FormalDP
end

end

section

noncomputable section
open MeasureTheory
open scoped BigOperators Topology Matrix
namespace FormalDP
variable {d : ℕ}
/-- The sampling endpoint has the explicit weighted covariance loss, for every PSD weight. -/
theorem categorical_sampling_constant (q : CategoricalParameter d)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosSemidef) :
    unifiedEfficiencyConstant ((categoricalDQM d).score q) W
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      ENNReal.ofReal (Matrix.trace (W * categoricalCovariance q.val)) := by
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher _ hW (categoricalDQM_fisher_posDef q),
    finiteInverseLoss, categoricalDQM_fisher_inv]

/-- Explicit sampling endpoint for squared error on the full categorical probability vector. -/
theorem categorical_fullProbability_sampling_constant (q : CategoricalParameter d) :
    unifiedEfficiencyConstant ((categoricalDQM d).score q) (categoricalFullProbabilityWeight d)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      ENNReal.ofReal (1 - ∑ a, (categoricalWeight q.val a)^2) := by
  rw [categorical_sampling_constant q _ (categoricalFullProbabilityWeight_posDef d).posSemidef,
    categoricalFullProbabilityWeight_trace]

end FormalDP
end

end

section

/-! Exact saturated categorical inverse-loss decomposition, preserving the same
configuration at every sampling share. Manuscript: `prop:trans-categorical-constant`. -/
noncomputable section
open MeasureTheory
open scoped Matrix
namespace FormalDP
variable {d : ℕ}

/-- Pulling mixed covariance back through the same invertible configuration
separates sampling covariance from inverse Gram privacy covariance. -/
theorem mixedCovariance_congruence_inverse
    (A V : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (β : ℝ) :
    A⁻¹ * mixedCovariance (A * V * A.transpose) β * A⁻¹.transpose =
      β • V + ((1 - β) / 2) • (A.transpose * A)⁻¹ := by
  have hl := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hr : A.transpose * A⁻¹.transpose = 1 := by
    rw [← Matrix.transpose_mul, hl, Matrix.transpose_one]
  simp only [mixedCovariance, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hr' : A.transpose * A.transpose⁻¹ = 1 := by
    simpa only [Matrix.transpose_nonsing_inv] using hr
  rw [Matrix.mul_assoc A V A.transpose, ← Matrix.mul_assoc A⁻¹ A, hl, Matrix.one_mul,
    Matrix.mul_assoc V A.transpose, hr', Matrix.mul_one]

/-- A full-rank configuration has positive actual covariance and unified information
at all beta endpoints. -/
theorem categoricalStatistic_information_posDef (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E d))
    (ha : (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ).PosDef := by
  have hv : (statisticCovarianceMatrix Φ (categoricalLaw q)).PosDef := by
    apply (statisticCovarianceMatrix_posSemidef Φ).posDef_iff_det_ne_zero.mpr
    rw [categoricalStatistic_covariance]
    simp only [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero ha
      (categoricalCovariance_posDef q.val q.property.1 q.property.2).det_pos.ne') ha
  have hm := mixedCovariance_posDef_of_posDef hv hβ
  apply (unifiedStatisticInformation_posSemidef (categoricalProbabilityScore q) Φ hβ).posDef_iff_det_ne_zero.mpr
  simp only [unifiedStatisticInformation, unifiedMatrixInformation, rangeInverse_eq_inv hm,
    Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero ha hm.inv.det_pos.ne') ha

/-- Every full-rank statistic has exactly the sampling plus inverse-Gram covariance. -/
theorem categoricalStatistic_information_inv (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E d))
    (ha : (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ)⁻¹ =
      β • categoricalCovariance q.val + ((1 - β) / 2) •
        ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
          statisticScoreMatrix (categoricalProbabilityScore q) Φ)⁻¹ := by
  have hi := (unifiedMatrixInformation_posDef_inversion
    (statisticScoreMatrix (categoricalProbabilityScore q) Φ)
    (statisticCovarianceMatrix_posSemidef Φ) hβ
    (categoricalStatistic_information_posDef q Φ ha hβ)).2.2
  change _ = (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ)⁻¹ at hi
  rw [← hi, Matrix.conjTranspose_eq_transpose_of_trivial, categoricalStatistic_covariance]
  exact mixedCovariance_congruence_inverse _ _ ha β

/-- The exact inverse loss uses a single configuration for both contributions. -/
theorem categoricalStatistic_loss (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E d))
    (ha : (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0)
    (W : Matrix (Fin d) (Fin d) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    finiteInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) =
      β * Matrix.trace (W * categoricalCovariance q.val) + ((1 - β) / 2) *
        finiteInverseLoss W ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
          statisticScoreMatrix (categoricalProbabilityScore q) Φ) := by
  simp only [finiteInverseLoss, categoricalStatistic_information_inv q Φ ha hβ,
    Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- Equivalently, its loss is the affine interpolation of sampling loss and its
own privacy endpoint loss. This does not interchange two optimizers. -/
theorem categoricalStatistic_loss_interpolation (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E d))
    (ha : (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0)
    (W : Matrix (Fin d) (Fin d) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    finiteInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) =
      β * Matrix.trace (W * categoricalCovariance q.val) + (1 - β) *
        finiteInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ
          (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) := by
  rw [categoricalStatistic_loss q Φ ha W hβ, categoricalStatistic_loss q Φ ha W]
  ring

/-- The closed information region is exactly the finite categorical Gram region.
Compression handles arbitrary statistic dimensions; closedness adds no new configurations. -/
theorem categorical_diameterInformationRegion (q : CategoricalParameter d) :
    diameterMatrixInformationRegion (categoricalProbabilityScore q) = categoricalGramRegion d := by
  have he : operatorMatrix d '' diameterInformationGenerators (categoricalProbabilityScore q) =
      categoricalGramRegion d := by
    rw [diameterInformationGenerators_fixed_dimension]
    ext J
    constructor
    · rintro ⟨_, ⟨Φ, rfl⟩, rfl⟩
      rw [operatorMatrix_gram]
      exact categoricalStatistic_gram_mem q Φ
    · intro hJ
      obtain ⟨Φ, hΦ⟩ := categoricalGram_exists_statistic hJ
      refine ⟨gram (scoreOperator (categoricalProbabilityScore q) Φ.toFun (Φ.memLp _ 2)),
        ⟨Φ, rfl⟩, ?_⟩
      rw [operatorMatrix_gram]
      exact hΦ q
  rw [diameterMatrixInformationRegion, he, (categoricalGramRegion_isClosed d).closure_eq]

/-- The categorical privacy constant is exactly the parameter-independent Gram infimum. -/
theorem categorical_privacy_constant (q : CategoricalParameter d)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    unifiedEfficiencyConstant (categoricalProbabilityScore q) W
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) =
      (2 : ENNReal)⁻¹ * ⨅ J : categoricalGramRegion d, extendedInverseLoss W J := by
  rw [unifiedEfficiencyConstant_zero, privateEfficiencyConstant, categorical_diameterInformationRegion]

/-- Each full-rank configuration bounds the real efficiency constant from above. -/
theorem categorical_constant_le_statistic_loss (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E d))
    (ha : (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant (categoricalProbabilityScore q) W hβ).toReal ≤
      finiteInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) := by
  have hp := categoricalStatistic_information_posDef q Φ ha hβ
  have hh := unifiedEfficiencyConstant_le_statistic (categoricalProbabilityScore q) Φ W hβ
  rw [extendedInverseLoss_eq_finite hW hp] at hh
  simpa only [ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW hp)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

/-- The optimized categorical loss interpolates affinely between sampling and privacy.
Near-optimal configurations prove both inequalities, including singular PSD weights. -/
theorem categorical_constant_interpolation_real (q : CategoricalParameter d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedEfficiencyConstant (categoricalProbabilityScore q) W hβ).toReal =
      β * Matrix.trace (W * categoricalCovariance q.val) + (1 - β) *
        (unifiedEfficiencyConstant (categoricalProbabilityScore q) W
          (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal := by
  have hI := categoricalDQM_fisher_posDef q
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  apply le_antisymm
  · apply _root_.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨Φ, hp, hl⟩ := exists_nearOptimal_unified_statistic
      (categoricalProbabilityScore q) hW hzero hI hε
    have ha := (unifiedMatrixInformation_posDef_inversion _
      (statisticCovarianceMatrix_posSemidef Φ) hzero hp).1
    have hu := categorical_constant_le_statistic_loss q Φ ha hW hβ
    rw [categoricalStatistic_loss_interpolation q Φ ha W hβ] at hu
    nlinarith [hβ.1, mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hβ.2)]
  · apply _root_.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨Φ, hp, hl⟩ := exists_nearOptimal_unified_statistic
      (categoricalProbabilityScore q) hW hβ hI hε
    have ha := (unifiedMatrixInformation_posDef_inversion _
      (statisticCovarianceMatrix_posSemidef Φ) hβ hp).1
    have hu := categorical_constant_le_statistic_loss q Φ ha hW hzero
    rw [categoricalStatistic_loss_interpolation q Φ ha W hβ] at hl
    nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hβ.2)]

/-- Full extended-value identity, with the actual Gram privacy constant.
Every beta endpoint and every positive-semidefinite weight is retained. -/
theorem categorical_unified_constant (q : CategoricalParameter d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant (categoricalProbabilityScore q) W hβ =
      ENNReal.ofReal (β * Matrix.trace (W * categoricalCovariance q.val) + (1 - β) *
        ((2 : ENNReal)⁻¹ * ⨅ J : categoricalGramRegion d, extendedInverseLoss W J).toReal) := by
  rw [← categorical_privacy_constant q W, ← categorical_constant_interpolation_real q hW hβ]
  exact (ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top
    (categoricalProbabilityScore q) hW hβ (categoricalDQM_fisher_posDef q))).symm

/-- For positive loss, the Gram infimum is achieved at a positive definite matrix. -/
theorem categoricalGram_exists_posDef_min (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.PosDef) :
    ∃ J ∈ categoricalGramRegion d, J.PosDef ∧
      IsMinOn (extendedInverseLoss W) (categoricalGramRegion d) J := by
  let q := categoricalUniformParameter d
  obtain ⟨J, hJ, hm, hf⟩ := diameterMatrixInformationRegion_exists_finite_loss_min
    (categoricalProbabilityScore q) hW.posSemidef (categoricalDQM_fisher_posDef q)
  rw [categorical_diameterInformationRegion] at hJ hm
  exact ⟨J, hJ, posDef_of_extendedInverseLoss_ne_top hW hJ.1 hf, hm⟩

/-- Zero determinant cannot be mistaken for an optimizer by using the total matrix inverse. -/
theorem categoricalStatistic_finite_loss_iff (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E d))
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) ≠ ⊤ ↔
      (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0 := by
  constructor
  · intro hf
    have hp := posDef_of_extendedInverseLoss_ne_top hW
      (unifiedStatisticInformation_posSemidef (categoricalProbabilityScore q) Φ hβ) hf
    exact (unifiedMatrixInformation_posDef_inversion _
      (statisticCovarianceMatrix_posSemidef Φ) hβ hp).1
  · intro ha
    exact extendedInverseLoss_ne_top hW.posSemidef (categoricalStatistic_information_posDef q Φ ha hβ)

/-- Exactly the same statistics optimize privacy and every non-sampling share.
This equivalence includes singular configurations, whose positive-loss objective is infinite. -/
theorem categoricalStatistic_optimal_iff_privacy (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E d))
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1) :
    extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) =
        unifiedEfficiencyConstant (categoricalProbabilityScore q) W hβ ↔
    extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
        unifiedEfficiencyConstant (categoricalProbabilityScore q) W
          (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) := by
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hc b (hb : b ∈ Set.Icc (0 : ℝ) 1) :=
    unifiedEfficiencyConstant_ne_top (categoricalProbabilityScore q) hW.posSemidef hb
      (categoricalDQM_fisher_posDef q)
  by_cases ha : (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0
  · have hp := categoricalStatistic_information_posDef q Φ ha hβ
    have hp0 := categoricalStatistic_information_posDef q Φ ha hzero
    rw [← ENNReal.toReal_eq_toReal_iff' (extendedInverseLoss_ne_top hW.posSemidef hp) (hc β hβ),
      ← ENNReal.toReal_eq_toReal_iff' (extendedInverseLoss_ne_top hW.posSemidef hp0) (hc 0 hzero),
      extendedInverseLoss_eq_finite hW.posSemidef hp,
      extendedInverseLoss_eq_finite hW.posSemidef hp0,
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hp),
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hp0),
      categoricalStatistic_loss_interpolation q Φ ha W hβ,
      categorical_constant_interpolation_real q hW.posSemidef hβ]
    constructor <;> intro he
    · nlinarith
    · rw [he]
  · have hs b (hb : b ∈ Set.Icc (0 : ℝ) 1) :
        extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hb) = ⊤ := by
      by_contra hn
      exact ha ((categoricalStatistic_finite_loss_iff q Φ hW hb).mp hn)
    simp only [hs β hβ, hs 0 hzero, ne_comm.mp (hc β hβ), ne_comm.mp (hc 0 hzero)]

/-- One actual configuration attains the privacy Gram minimum simultaneously at
every interior parameter; it therefore attains every unified constant as well. -/
theorem categorical_exists_common_optimal_statistic
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) :
    ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d), ∀ (q : CategoricalParameter d)
      (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1),
      extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) =
        unifiedEfficiencyConstant (categoricalProbabilityScore q) W hβ := by
  obtain ⟨J, hJ, hp, hm⟩ := categoricalGram_exists_posDef_min W hW
  obtain ⟨Φ, hΦ⟩ := categoricalGram_exists_statistic hJ
  refine ⟨Φ, fun q β hβ => ?_⟩
  have ha : (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0 := by
    have hh := hp.det_pos.ne'
    rw [← hΦ q, Matrix.det_mul, Matrix.det_transpose] at hh
    exact (mul_ne_zero_iff.mp hh).1
  have hg : (⨅ K : categoricalGramRegion d, extendedInverseLoss W K) = extendedInverseLoss W J := by
    apply le_antisymm
    · exact iInf_le (fun K : categoricalGramRegion d => extendedInverseLoss W K.val) ⟨J, hJ⟩
    · exact le_iInf fun K => hm K.property
  have hc0 : (unifiedEfficiencyConstant (categoricalProbabilityScore q) W
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal = (1 / 2 : ℝ) * finiteInverseLoss W J := by
    rw [categorical_privacy_constant, hg, extendedInverseLoss_eq_finite hW.posSemidef hp,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hp)]
    norm_num
  have hi := categoricalStatistic_information_posDef q Φ ha hβ
  apply (ENNReal.toReal_eq_toReal_iff' (extendedInverseLoss_ne_top hW.posSemidef hi)
    (unifiedEfficiencyConstant_ne_top (categoricalProbabilityScore q) hW.posSemidef hβ
      (categoricalDQM_fisher_posDef q))).mp
  rw [extendedInverseLoss_eq_finite hW.posSemidef hi,
    ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hi),
    categoricalStatistic_loss q Φ ha W hβ, hΦ q,
    categorical_constant_interpolation_real q hW.posSemidef hβ, hc0]
  ring

/-- Both finite-transition normalizations of the same categorical constant. -/
theorem categorical_transition_normalizations (q : CategoricalParameter d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosSemidef)
    {lam β : ℝ} (hlam : 0 < lam) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (he : β = lam / (1 + lam)) :
    let S := Matrix.trace (W * categoricalCovariance q.val)
    let C := (unifiedEfficiencyConstant (categoricalProbabilityScore q) W
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).toReal
    (unifiedEfficiencyConstant (categoricalProbabilityScore q) W hβ).toReal / β = S + C / lam ∧
    lam * ((unifiedEfficiencyConstant (categoricalProbabilityScore q) W hβ).toReal / β) =
      lam * S + C := by
  dsimp only
  rw [categorical_constant_interpolation_real q hW hβ, he]
  have hd : 1 + lam ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

end FormalDP
end

end
