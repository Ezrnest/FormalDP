import FormalDP.LinearAlgebra.WeightedL1
import FormalDP.Probability.IID
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Joint stratified binary observations

The record is the complete pair `(stratum, outcome)`. Known positive design
weights sum to one; unknown event rates range over the full closed cube.
The signed statistic uses the fixed design weights, not random stratum counts.
Source: `subsec:stratified-binary` and Section S9 of the DP supplement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Matrix
namespace FormalDP

structure StratifiedBinaryDesign (m : ℕ) where
  weight : Fin m → ℝ
  positive : ∀ i, 0 < weight i
  sum_one : ∑ i, weight i = 1

abbrev StratifiedBinaryRecord (m : ℕ) := Fin m × Bool
abbrev StratifiedBinaryParameter (m : ℕ) := Fin m → Set.Icc (0 : ℝ) 1

/-- The balanced parameter that maximizes the sampling part of the signed-mean risk. -/
def stratifiedBinaryCenter (m : ℕ) : StratifiedBinaryParameter m :=
  fun _ => ⟨1/2, by norm_num⟩

namespace StratifiedBinaryDesign
variable {m : ℕ} (D : StratifiedBinaryDesign m)

def recordWeight (θ : StratifiedBinaryParameter m) (x : StratifiedBinaryRecord m) : ℝ :=
  D.weight x.1 * if x.2 then (θ x.1).val else 1 - (θ x.1).val

theorem recordWeight_nonneg (θ : StratifiedBinaryParameter m) (x : StratifiedBinaryRecord m) :
    0 ≤ D.recordWeight θ x := by
  unfold recordWeight
  apply mul_nonneg (D.positive _).le
  split <;> linarith [(θ x.1).property.1, (θ x.1).property.2]

theorem recordWeight_sum (θ : StratifiedBinaryParameter m) :
    ∑ x, D.recordWeight θ x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [recordWeight, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  convert D.sum_one using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def law (θ : StratifiedBinaryParameter m) : Measure (StratifiedBinaryRecord m) :=
  Measure.count.withDensity (fun x => ENNReal.ofReal (D.recordWeight θ x))

theorem law_singleton (θ : StratifiedBinaryParameter m) (x : StratifiedBinaryRecord m) :
    D.law θ {x} = ENNReal.ofReal (D.recordWeight θ x) := by
  simp [law, withDensity_apply]

instance law_isProbability (θ : StratifiedBinaryParameter m) : IsProbabilityMeasure (D.law θ) where
  measure_univ := by
    rw [law, withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ, lintegral_fintype, Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => D.recordWeight_nonneg θ x),
      D.recordWeight_sum, ENNReal.ofReal_one]

theorem law_memLp {F : Type*} [NormedAddCommGroup F]
    (θ : StratifiedBinaryParameter m) (f : StratifiedBinaryRecord m → F) (r : ℝ≥0∞) :
    MemLp f r (D.law θ) := by
  apply MemLp.of_bound (SimpleFunc.ofFinite f).stronglyMeasurable.aestronglyMeasurable
    (∑ x, ‖f x‖)
  exact Filter.Eventually.of_forall fun x =>
    Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x)

theorem law_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (θ : StratifiedBinaryParameter m) (f : StratifiedBinaryRecord m → F) :
    (∫ x, f x ∂D.law θ) = ∑ x, D.recordWeight θ x • f x := by
  rw [integral_fintype ((D.law_memLp θ f 1).integrable le_rfl)]
  simp only [measureReal_def, D.law_singleton,
    ENNReal.toReal_ofReal (D.recordWeight_nonneg θ _)]

/-- The original signed record in parameter coordinates. -/
def signedRecord (x : StratifiedBinaryRecord m) : E m :=
  WithLp.toLp 2 (fun i => if x.1 = i then (if x.2 then 1 else -1) / (2 * D.weight i) else 0)

/-- Multiplication by the design weights gives a signed half-unit vector. -/
def profileRecord (_D : StratifiedBinaryDesign m) (x : StratifiedBinaryRecord m) : CoordinateL1 m :=
  WithLp.toLp 1 (Pi.single x.1 (if x.2 then (1 / 2 : ℝ) else -1 / 2))

theorem signedRecord_profileRecord (x : StratifiedBinaryRecord m) :
    weightedL1CoordinateEquiv D.weight D.positive (D.signedRecord x) = D.profileRecord x := by
  ext i
  rcases x with ⟨j,b⟩
  by_cases h : j = i
  · subst j
    cases b
    · simp [signedRecord, profileRecord]
      field_simp [(D.positive i).ne']
    · simp [signedRecord, profileRecord, (D.positive i).ne']
  · simp [signedRecord, profileRecord, h, Ne.symm h]

theorem profileRecord_norm (x : StratifiedBinaryRecord m) : ‖D.profileRecord x‖ = 1 / 2 := by
  rw [PiLp.norm_eq_of_L1]
  rcases x with ⟨i,b⟩
  rw [Finset.sum_eq_single i]
  · cases b <;> norm_num [profileRecord]
  · intro j _ hj
    simp [profileRecord, hj]
  · simp

theorem signedRecord_weightedNorm (x : StratifiedBinaryRecord m) :
    weightedCoordinateNorm D.weight (D.signedRecord x) = 1 / 2 := by
  rw [← weightedL1CoordinateEquiv_norm D.weight D.positive,
    D.signedRecord_profileRecord, D.profileRecord_norm]

/-- The bound holds across strata as well as within one stratum. -/
theorem profileRecord_dist_le (x y : StratifiedBinaryRecord m) :
    dist (D.profileRecord x) (D.profileRecord y) ≤ 1 := by
  rw [dist_eq_norm]
  calc
    _ ≤ ‖D.profileRecord x‖ + ‖D.profileRecord y‖ := norm_sub_le _ _
    _ = 1 := by rw [D.profileRecord_norm, D.profileRecord_norm]; norm_num

theorem signedRecord_mean (θ : StratifiedBinaryParameter m) (i : Fin m) :
    (∫ x, D.signedRecord x i ∂D.law θ) = (θ i).val - 1/2 := by
  rw [D.law_integral, Fintype.sum_prod_type]
  simp [recordWeight, signedRecord, mul_ite]
  field_simp [(D.positive i).ne']
  ring

theorem signedRecord_secondMoment (θ : StratifiedBinaryParameter m) (i : Fin m) :
    (∫ x, (D.signedRecord x i)^2 ∂D.law θ) = 1 / (4 * D.weight i) := by
  rw [D.law_integral, Fintype.sum_prod_type]
  simp [recordWeight, signedRecord, mul_ite]
  field_simp [(D.positive i).ne']
  ring

theorem signedRecord_variance (θ : StratifiedBinaryParameter m) (i : Fin m) :
    variance (fun x => D.signedRecord x i) (D.law θ) =
      1 / (4 * D.weight i) - ((θ i).val - 1/2)^2 := by
  rw [variance_eq_sub (D.law_memLp θ _ 2)]
  simp only [Pi.pow_apply]
  rw [D.signedRecord_secondMoment, D.signedRecord_mean]

/-- The full-input profile query uses every protected pair in the sample. -/
def profileQuery (η : ℝ) (n : ℕ) (S : Dataset (StratifiedBinaryRecord m) n) : CoordinateL1 m :=
  η • ∑ i, D.profileRecord (S i)

theorem profileQuery_measurable (η : ℝ) (n : ℕ) : Measurable (D.profileQuery η n) :=
  measurable_of_finite _

theorem profileQuery_adjacent_dist_le {η : ℝ} (hη : 0 ≤ η) {n : ℕ}
    (S T : Dataset (StratifiedBinaryRecord m) n) (hST : Adjacent S T) :
    dist (D.profileQuery η n S) (D.profileQuery η n T) ≤ η := by
  rcases hST with ⟨i, _, hrest⟩
  have he : (∑ j, D.profileRecord (S j)) - ∑ j, D.profileRecord (T j) =
      D.profileRecord (S i) - D.profileRecord (T i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      rw [hrest j hji, sub_self]
    · simp
  rw [dist_eq_norm, profileQuery, profileQuery, ← smul_sub, he, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hη]
  exact (mul_le_mul_of_nonneg_left (D.profileRecord_dist_le (S i) (T i)) hη).trans_eq
    (mul_one η)

/-- Signed means before adding the known half-vector and independent noise. -/
def signedMean (n : ℕ) (S : Dataset (StratifiedBinaryRecord m) n) : E m :=
  (n : ℝ)⁻¹ • ∑ k, D.signedRecord (S k)

theorem signedMean_apply (n : ℕ) (S : Dataset (StratifiedBinaryRecord m) n) (i : Fin m) :
    D.signedMean n S i = (n : ℝ)⁻¹ * ∑ k, D.signedRecord (S k) i := by
  simp [signedMean]

theorem signedMean_profileQuery (η : ℝ) (n : ℕ)
    (S : Dataset (StratifiedBinaryRecord m) n) (hn : n ≠ 0) (hη : η ≠ 0) :
    ((n : ℝ) * η)⁻¹ • (weightedL1CoordinateEquiv D.weight D.positive).symm
      (D.profileQuery η n S) = D.signedMean n S := by
  simp only [profileQuery, map_smul, map_sum, ← D.signedRecord_profileRecord,
    ContinuousLinearEquiv.symm_apply_apply, smul_smul, signedMean]
  congr 1
  field_simp

theorem sample_memLp {F : Type*} [NormedAddCommGroup F]
    (θ : StratifiedBinaryParameter m) (n : ℕ)
    (f : Dataset (StratifiedBinaryRecord m) n → F) (r : ℝ≥0∞) :
    MemLp f r (iidLaw (D.law θ) n) := by
  apply MemLp.of_bound (SimpleFunc.ofFinite f).stronglyMeasurable.aestronglyMeasurable
    (∑ S, ‖f S‖)
  exact Filter.Eventually.of_forall fun S =>
    Finset.single_le_sum (fun T _ => norm_nonneg (f T)) (Finset.mem_univ S)

theorem signedMean_mean (θ : StratifiedBinaryParameter m) {n : ℕ} (hn : 0 < n) (i : Fin m) :
    (∫ S, D.signedMean n S i ∂iidLaw (D.law θ) n) = (θ i).val - 1/2 := by
  simp_rw [D.signedMean_apply]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ =>
    (D.sample_memLp θ n _ 1).integrable le_rfl)]
  have hi (k : Fin n) :
      (∫ S : Dataset (StratifiedBinaryRecord m) n, D.signedRecord (S k) i
        ∂iidLaw (D.law θ) n) = (θ i).val - 1/2 := by
    have hmap := integral_map (μ := iidLaw (D.law θ) n)
      (φ := fun S => S k) (f := fun x => D.signedRecord x i)
      (measurable_pi_apply k).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable
    rw [iidLaw_coordinate] at hmap
    exact hmap.symm.trans (D.signedRecord_mean θ i)
  simp_rw [hi]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem signedMean_variance (θ : StratifiedBinaryParameter m) {n : ℕ} (hn : 0 < n) (i : Fin m) :
    variance (fun S => D.signedMean n S i) (iidLaw (D.law θ) n) =
      (1 / (4 * D.weight i) - ((θ i).val - 1/2)^2) / n := by
  simp_rw [D.signedMean_apply]
  rw [variance_const_mul]
  have hv := variance_sum_pi (μ := fun _ : Fin n => D.law θ)
    (X := fun _ x => D.signedRecord x i) (fun _ => D.law_memLp θ _ 2)
  have he : (∑ k : Fin n, fun S : Dataset (StratifiedBinaryRecord m) n =>
      D.signedRecord (S k) i) = fun S => ∑ k, D.signedRecord (S k) i := by
    funext S
    simp
  rw [he] at hv
  change variance (fun S : Dataset (StratifiedBinaryRecord m) n =>
    ∑ k, D.signedRecord (S k) i) (iidLaw (D.law θ) n) = _ at hv
  rw [hv]
  simp only [D.signedRecord_variance, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- This is the actual finite-sample centered error, including boundary rates. -/
theorem signedMean_squaredError (θ : StratifiedBinaryParameter m) {n : ℕ} (hn : 0 < n)
    (i : Fin m) :
    (∫ S, (D.signedMean n S i - ((θ i).val - 1/2))^2 ∂iidLaw (D.law θ) n) =
      (1 / (4 * D.weight i) - ((θ i).val - 1/2)^2) / n := by
  have hv := variance_eq_integral
    (D.sample_memLp θ n (fun S => D.signedMean n S i) 2).aemeasurable
  rw [D.signedMean_mean θ hn i] at hv
  rw [← hv, D.signedMean_variance θ hn i]

/-! ## Full category covariance at the balanced center -/

/-- Full balanced category probabilities, including both outcomes. -/
def centerMass (x : StratifiedBinaryRecord m) : ℝ := D.weight x.1 / 2

theorem recordWeight_center (x : StratifiedBinaryRecord m) :
    D.recordWeight (stratifiedBinaryCenter m) x = D.centerMass x := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [recordWeight, stratifiedBinaryCenter, centerMass] <;> ring

theorem centerMass_sum : ∑ x, D.centerMass x = 1 := by
  simpa only [D.recordWeight_center] using D.recordWeight_sum (stratifiedBinaryCenter m)

/-- B in the original `2m` category mass coordinates. -/
def massDerivativeMatrix : Matrix (StratifiedBinaryRecord m) (Fin m) ℝ :=
  fun x i => if x.1 = i then (if x.2 then D.weight i else -D.weight i) else 0

/-- T is the original signed-count readout. -/
def signedReadoutMatrix : Matrix (Fin m) (StratifiedBinaryRecord m) ℝ :=
  fun i x => D.signedRecord x i

/-- The full multinomial covariance Σ = diag(p) - ppᵀ. -/
def centerCountCovariance : Matrix (StratifiedBinaryRecord m) (StratifiedBinaryRecord m) ℝ :=
  Matrix.diagonal D.centerMass - Matrix.vecMulVec D.centerMass D.centerMass

/-- Covariance of the signed readout at the balanced parameter. -/
def centerReadoutCovariance : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i => 1 / (4 * D.weight i))

theorem massDerivativeMatrix_mulVec (h : Fin m → ℝ) (x : StratifiedBinaryRecord m) :
    (D.massDerivativeMatrix *ᵥ h) x =
      if x.2 then D.weight x.1 * h x.1 else -(D.weight x.1 * h x.1) := by
  simp [Matrix.mulVec, dotProduct, massDerivativeMatrix, ite_mul]

theorem signedReadoutMatrix_mulVec (x : StratifiedBinaryRecord m → ℝ) (i : Fin m) :
    (D.signedReadoutMatrix *ᵥ x) i = (x (i,true) - x (i,false)) / (2 * D.weight i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    signedReadoutMatrix, signedRecord, ite_mul]
  ring

theorem signedReadoutMatrix_centerMass : D.signedReadoutMatrix *ᵥ D.centerMass = 0 := by
  funext i
  simp [D.signedReadoutMatrix_mulVec, centerMass]

theorem signedReadoutMatrix_massDerivative :
    D.signedReadoutMatrix * D.massDerivativeMatrix = 1 := by
  apply Matrix.mulVec_injective
  funext h i
  rw [← Matrix.mulVec_mulVec, D.signedReadoutMatrix_mulVec,
    D.massDerivativeMatrix_mulVec, D.massDerivativeMatrix_mulVec]
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mulVec]
  field_simp [(D.positive i).ne']
  ring

theorem centerCountCovariance_mulVec (v : StratifiedBinaryRecord m → ℝ)
    (x : StratifiedBinaryRecord m) :
    (D.centerCountCovariance *ᵥ v) x = D.centerMass x * v x -
      D.centerMass x * (∑ y, D.centerMass y * v y) := by
  rw [centerCountCovariance, Matrix.sub_mulVec]
  change (Matrix.diagonal D.centerMass *ᵥ v) x -
    (Matrix.vecMulVec D.centerMass D.centerMass *ᵥ v) x = _
  rw [Matrix.mulVec_diagonal]
  congr 1
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Finset.mul_sum, mul_assoc]

/-- Its quadratic form is the variance of the actual categorical observation. -/
theorem centerCountCovariance_quadratic (v : StratifiedBinaryRecord m → ℝ) :
    v ⬝ᵥ (D.centerCountCovariance *ᵥ v) =
      variance v (D.law (stratifiedBinaryCenter m)) := by
  rw [variance_eq_sub (D.law_memLp _ v 2), D.law_integral, D.law_integral]
  simp only [Pi.pow_apply, D.recordWeight_center, smul_eq_mul, dotProduct,
    D.centerCountCovariance_mulVec, mul_sub, Finset.sum_sub_distrib]
  have hfirst : (∑ x, v x * (D.centerMass x * v x)) = ∑ x, D.centerMass x * v x ^ 2 := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hfirst]
  congr 1
  simp_rw [← mul_assoc, mul_comm (v _) (D.centerMass _)]
  rw [← Finset.sum_mul]
  ring

theorem centerCountCovariance_posSemidef : D.centerCountCovariance.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial, centerCountCovariance,
      Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst y
      rfl
    · simp [h, Ne.symm h, mul_comm]
  · intro v
    simpa only [star_trivial, D.centerCountCovariance_quadratic] using
      variance_nonneg v (D.law (stratifiedBinaryCenter m))

/-- The full covariance has the required zero-sum support direction. -/
theorem centerCountCovariance_one : D.centerCountCovariance *ᵥ (fun _ => 1) = 0 := by
  funext x
  simp [D.centerCountCovariance_mulVec, D.centerMass_sum]

theorem centerReadoutCovariance_posSemidef : D.centerReadoutCovariance.PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  exact (one_div_pos.mpr (mul_pos (by norm_num) (D.positive i))).le

/-- ΣTᵀ = BDπ, with both positive and negative category rows retained. -/
theorem centerCountCovariance_readout_transpose :
    D.centerCountCovariance * D.signedReadoutMatrix.transpose =
      D.massDerivativeMatrix * D.centerReadoutCovariance := by
  have hz : D.centerMass ᵥ* D.signedReadoutMatrix.transpose = 0 := by
    rw [Matrix.vecMul_transpose, D.signedReadoutMatrix_centerMass]
  have hz' : Matrix.vecMulVec D.centerMass (D.centerMass ᵥ* D.signedReadoutMatrix.transpose) = 0 := by
    ext x i
    simp only [hz, Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, Matrix.zero_apply]
  rw [centerCountCovariance, Matrix.sub_mul, Matrix.vecMulVec_mul, hz', sub_zero]
  ext x i
  rw [centerReadoutCovariance, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Matrix.transpose_apply, signedReadoutMatrix, signedRecord,
    massDerivativeMatrix, centerMass]
  by_cases h : x.1 = i
  · rw [h]
    cases x.2 <;> simp <;> field_simp [(D.positive i).ne'] <;> ring
  · simp [h]

/-- TΣTᵀ = Dπ, the efficient covariance used in the limiting experiment. -/
theorem centerReadoutCovariance_identity :
    D.signedReadoutMatrix * D.centerCountCovariance * D.signedReadoutMatrix.transpose =
      D.centerReadoutCovariance := by
  rw [Matrix.mul_assoc, D.centerCountCovariance_readout_transpose, ← Matrix.mul_assoc,
    D.signedReadoutMatrix_massDerivative, Matrix.one_mul]

/-- The entire residual has zero cross-covariance with the efficient readout. -/
theorem centerResidual_readout_covariance_zero :
    (1 - D.massDerivativeMatrix * D.signedReadoutMatrix) * D.centerCountCovariance *
      D.signedReadoutMatrix.transpose = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
    D.centerCountCovariance_readout_transpose]
  rw [Matrix.mul_assoc D.massDerivativeMatrix, Matrix.mul_assoc D.massDerivativeMatrix,
    D.centerReadoutCovariance_identity, sub_self]

end StratifiedBinaryDesign
end FormalDP
