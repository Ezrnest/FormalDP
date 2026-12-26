import FormalDP.Analysis.Lp
import Mathlib.Analysis.Matrix.Order
import FormalDP.Statistics.Scores.Moments.SecondMoment
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import FormalDP.Statistics.DQM.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import FormalDP.Statistics.Scores.Conditional
import FormalDP.Probability.Counts
import FormalDP.LinearAlgebra.Operators
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Statistics / Models / Categorical / Model

Baseline coordinates give categorical weights, covariances, precision matrices and scores.
-/

section

/-! Categorical covariance and precision in the baseline coordinates of
`eq:trans-categorical-indicator-moments` and `subsec:trans-fin-alphabet`.
These are finite-dimensional identities; the DQM and count-channel bridges are separate. -/
noncomputable section
open scoped BigOperators Matrix
namespace FormalDP
variable {d : ℕ}

/-- Cell weights in baseline coordinates; nonnegativity is a separate simplex condition. -/
def categoricalWeight (q : Fin d → ℝ) (a : Option (Fin d)) : ℝ :=
  a.elim (1 - ∑ i, q i) q

/-- Nonbaseline category indicators. -/
def categoricalIndicator (a : Option (Fin d)) (i : Fin d) : ℝ :=
  if a = some i then 1 else 0

/-- The baseline completes the vector of cell weights to total mass one. -/
theorem categoricalWeight_sum (q : Fin d → ℝ) :
    ∑ a, categoricalWeight q a = 1 := by
  simp [Fintype.sum_option, categoricalWeight]

/-- Exact categorical first moments. -/
theorem categoricalIndicator_mean (q : Fin d → ℝ) (i : Fin d) :
    ∑ a, categoricalWeight q a * categoricalIndicator a i = q i := by
  simp [categoricalWeight, categoricalIndicator]

/-- Exact categorical second moments, with disjoint distinct-category indicators. -/
theorem categoricalIndicator_second (q : Fin d → ℝ) (i j : Fin d) :
    ∑ a, categoricalWeight q a * categoricalIndicator a i * categoricalIndicator a j =
      Matrix.diagonal q i j := by
  classical
  by_cases hij : i = j
  · subst j
    simp [categoricalWeight, categoricalIndicator, mul_ite]
  · simp [categoricalWeight, categoricalIndicator, mul_ite, hij, Ne.symm hij]

/-- Covariance of the nonbaseline indicators. -/
def categoricalCovariance (q : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal q - Matrix.vecMulVec q q

/-- The covariance formula equals the centered finite expectation, not an assumed covariance. -/
theorem categoricalCovariance_centered (q : Fin d → ℝ) (i j : Fin d) :
    ∑ a, categoricalWeight q a * (categoricalIndicator a i - q i) *
      (categoricalIndicator a j - q j) = categoricalCovariance q i j := by
  calc
    _ = ∑ a, (categoricalWeight q a * categoricalIndicator a i * categoricalIndicator a j -
        q j * (categoricalWeight q a * categoricalIndicator a i) -
        q i * (categoricalWeight q a * categoricalIndicator a j) +
        (q i * q j) * categoricalWeight q a) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        categoricalIndicator_second, categoricalIndicator_mean, categoricalWeight_sum,
        categoricalCovariance, Matrix.sub_apply, Matrix.vecMulVec_apply]
      ring

/-- The precision formula; the omitted category has probability `1 - ∑ i, q i`. -/
def categoricalPrecision (q : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => (q i)⁻¹) +
    (1 - ∑ i, q i)⁻¹ • Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

/-- Direct multiplication proves the inverse formula without a rank or dimension restriction. -/
theorem categoricalCovariance_mul_precision (q : Fin d → ℝ)
    (hq : ∀ i, q i ≠ 0) (hbase : 1 - ∑ i, q i ≠ 0) :
    categoricalCovariance q * categoricalPrecision q = 1 := by
  classical
  ext i j
  simp only [categoricalCovariance, categoricalPrecision, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply]
  have hs : ∑ k : Fin d, q i * q k = q i * ∑ k : Fin d, q k := by
    rw [Finset.mul_sum]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_one]
  rw [hs]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    field_simp [hq]
    ring
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    field_simp [hq]
    ring

/-- Exact inverse on the simplex interior (algebraically, nonzero cell probabilities suffice). -/
theorem categoricalCovariance_inv (q : Fin d → ℝ)
    (hq : ∀ i, q i ≠ 0) (hbase : 1 - ∑ i, q i ≠ 0) :
    (categoricalCovariance q)⁻¹ = categoricalPrecision q :=
  Matrix.inv_eq_right_inv (categoricalCovariance_mul_precision q hq hbase)

/-- Positive cell probabilities make the explicit precision positive definite, including d=0. -/
theorem categoricalPrecision_posDef (q : Fin d → ℝ)
    (hq : ∀ i, 0 < q i) (hbase : ∑ i, q i < 1) :
    (categoricalPrecision q).PosDef := by
  apply (Matrix.PosDef.diagonal (fun i => inv_pos.mpr (hq i))).add_posSemidef
  have hp := Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin d => (1 : ℝ))
  exact (by simpa using hp : (Matrix.vecMulVec (fun _ : Fin d => (1 : ℝ))
    (fun _ => 1)).PosSemidef).smul (inv_nonneg.mpr (sub_pos.mpr hbase).le)

/-- The indicator covariance is positive definite throughout the simplex interior. -/
theorem categoricalCovariance_posDef (q : Fin d → ℝ)
    (hq : ∀ i, 0 < q i) (hbase : ∑ i, q i < 1) :
    (categoricalCovariance q).PosDef := by
  apply Matrix.posDef_inv_iff.mp
  rw [categoricalCovariance_inv q (fun i => (hq i).ne') (sub_pos.mpr hbase).ne']
  exact categoricalPrecision_posDef q hq hbase

/-- Restore a baseline coordinate so that every column sums to zero. -/
def categoricalBaselineMatrix (d : ℕ) : Matrix (Option (Fin d)) (Fin d) ℝ :=
  fun a i => a.elim (-1) (fun j => if j = i then 1 else 0)

@[simp] theorem categoricalBaselineMatrix_none (d : ℕ) (i : Fin d) :
    categoricalBaselineMatrix d none i = -1 := rfl

@[simp] theorem categoricalBaselineMatrix_some (d : ℕ) (j i : Fin d) :
    categoricalBaselineMatrix d (some j) i = if j = i then 1 else 0 := rfl

/-- Full probability increments are the same baseline restoration as counts. -/
theorem categoricalBaselineMatrix_mulVec (d : ℕ) (x : Fin d → ℝ) :
    categoricalBaselineMatrix d *ᵥ x = fun a => a.elim (-∑ i, x i) (fun i => x i) := by
  funext a
  cases a <;> simp [Matrix.mulVec, dotProduct, categoricalBaselineMatrix]

/-- Row sums of the library's `categoricalCovariance`:
`∑_k (categoricalCovariance q)_{ik} = qᵢ(1 − ∑_k q_k)`.  This is the identity that
makes the free-coordinate covariance compatible with the zero-sum cell
coordinates of `Σ_π`. -/
theorem categoricalCovariance_row_sum {d : ℕ} (q : Fin d → ℝ) (i : Fin d) :
    (∑ k, categoricalCovariance q i k) = q i * (1 - ∑ k, q k) := by
  simp only [categoricalCovariance, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum]
  ring

/-- The full categorical covariance is the pushforward of its free-coordinate
covariance, including all baseline entries and the zero-dimensional case. -/
theorem categoricalBaselineMatrix_covariance {d : ℕ} (π : Option (Fin d) → ℝ)
    (hπ : ∑ a, π a = 1) :
    categoricalBaselineMatrix d * categoricalCovariance (fun i => π (some i)) *
        (categoricalBaselineMatrix d).transpose = (Matrix.diagonal π - Matrix.vecMulVec π π) := by
  have hnone : π none = 1 - ∑ i, π (some i) := by
    rw [Fintype.sum_option] at hπ
    linarith
  have hcol (j : Fin d) : (∑ i, categoricalCovariance (fun i => π (some i)) i j) =
      π (some j) * (1 - ∑ i, π (some i)) := by
    have hs : ∀ i, categoricalCovariance (fun i => π (some i)) i j =
        categoricalCovariance (fun i => π (some i)) j i := by
      intro i
      by_cases hij : i = j
      · subst i
        rfl
      · simp [categoricalCovariance, Matrix.vecMulVec_apply,
          hij, Ne.symm hij, mul_comm]
    simp_rw [hs]
    exact categoricalCovariance_row_sum _ j
  ext a b
  cases a with
  | some i =>
    cases b with
    | some j =>
      simp [Matrix.mul_apply, Matrix.transpose_apply, categoricalBaselineMatrix_some,
        categoricalCovariance, Matrix.diagonal, Matrix.vecMulVec]
    | none =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, categoricalBaselineMatrix_some,
        categoricalBaselineMatrix_none, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, mul_neg, mul_one, Finset.sum_neg_distrib]
      rw [categoricalCovariance_row_sum, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
      simp only [Option.some_ne_none, if_false, zero_sub]
      rw [hnone]
  | none =>
    cases b with
    | some j =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, categoricalBaselineMatrix_some,
        categoricalBaselineMatrix_none, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, neg_mul, one_mul, Finset.sum_neg_distrib]
      rw [hcol, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
      simp [hnone, mul_comm]
    | none =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, categoricalBaselineMatrix_none,
        neg_mul, one_mul, Finset.sum_neg_distrib, mul_neg, mul_one, neg_neg]
      simp_rw [hcol]
      rw [← Finset.sum_mul, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, ite_eq_left rfl, hnone]
      ring


/-- Weighted covariance trace is unchanged by restoring the baseline cell
and pulling the full-coordinate quadratic weight back to free coordinates. -/
theorem categoricalBaselineMatrix_weightedTrace {d : ℕ} (π : Option (Fin d) → ℝ)
    (hπ : ∑ a, π a = 1) (W : Matrix (Option (Fin d)) (Option (Fin d)) ℝ) :
    Matrix.trace (W * (Matrix.diagonal π - Matrix.vecMulVec π π)) =
      Matrix.trace (((categoricalBaselineMatrix d).transpose * W * categoricalBaselineMatrix d) *
        categoricalCovariance (fun i => π (some i))) := by
  rw [← categoricalBaselineMatrix_covariance π hπ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (categoricalCovariance (fun i => π (some i)))]
  simp only [Matrix.mul_assoc]

/-- The usual categorical score coordinates, before installing a DQM model. -/
def categoricalScore (q : Fin d → ℝ) (a : Option (Fin d)) (i : Fin d) : ℝ :=
  a.elim (-(1 - ∑ j, q j)⁻¹) (fun j => if j = i then (q i)⁻¹ else 0)

/-- The categorical score is centered under its cell weights. -/
theorem categoricalScore_mean (q : Fin d → ℝ)
    (hq : ∀ i, q i ≠ 0) (hbase : 1 - ∑ i, q i ≠ 0) (i : Fin d) :
    ∑ a, categoricalWeight q a * categoricalScore q a i = 0 := by
  simp [Fintype.sum_option, categoricalWeight, categoricalScore, mul_ite, hq, hbase]

/-- The categorical score second moment is the explicit inverse covariance. -/
theorem categoricalScore_second (q : Fin d → ℝ)
    (hq : ∀ i, q i ≠ 0) (hbase : 1 - ∑ i, q i ≠ 0) (i j : Fin d) :
    ∑ a, categoricalWeight q a * categoricalScore q a i * categoricalScore q a j =
      categoricalPrecision q i j := by
  classical
  by_cases hij : i = j
  · subst j
    simp [Fintype.sum_option, categoricalWeight, categoricalScore, categoricalPrecision,
      mul_ite, hq, hbase, Matrix.vecMulVec_apply, add_comm]
  · simp [Fintype.sum_option, categoricalWeight, categoricalScore, categoricalPrecision,
      mul_ite, hbase, hij, Ne.symm hij, Matrix.vecMulVec_apply]

/-- The canonical category score is the inverse covariance applied to its centered indicator. -/
theorem categoricalPrecision_mul_indicator (q : Fin d → ℝ)
    (hq : ∀ i, q i ≠ 0) (hbase : 1 - ∑ i, q i ≠ 0) (a : Option (Fin d)) :
    categoricalPrecision q *ᵥ (fun i => categoricalIndicator a i - q i) = categoricalScore q a := by
  classical
  ext i
  simp only [categoricalPrecision, Matrix.add_mulVec, Matrix.mulVec_diagonal,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, dotProduct, one_mul]
  cases a with
  | none =>
    simp [categoricalIndicator, categoricalScore, Finset.sum_neg_distrib]
    field_simp [hq]
    ring
  | some j =>
    simp only [categoricalIndicator, Option.some.injEq, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, categoricalScore, Option.elim_some]
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte]
      field_simp [hq]
      ring
    · simp only [Ne.symm hij, ↓reduceIte, zero_sub]
      field_simp [hq]
      ring

/-- The indicator/score cross moment is exactly the derivative of the cell mean. -/
theorem categoricalIndicator_score (q : Fin d → ℝ) (hq : ∀ i, q i ≠ 0) (i j : Fin d) :
    ∑ a, categoricalWeight q a * categoricalIndicator a i * categoricalScore q a j =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  classical
  by_cases hij : i = j
  · subst j
    simp [categoricalWeight, categoricalIndicator, categoricalScore,
      mul_ite, hq]
  · simp [categoricalWeight, categoricalIndicator, categoricalScore,
      mul_ite, hij]

end FormalDP
end

end

section

/-! Actual categorical laws and moments in the interior simplex coordinates of
`eq:trans-categorical-indicator-moments`. The DQM derivative is a separate bridge. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace FormalDP
variable {d : ℕ}

instance categoricalObservationMeasurableSpace : MeasurableSpace (Option (Fin d)) := ⊤
instance categoricalObservationMeasurableSingleton : MeasurableSingletonClass (Option (Fin d)) :=
  ⟨fun _ => trivial⟩

/-- The open simplex in nonbaseline coordinates. -/
def openCategoricalSimplex (d : ℕ) : Set (E d) := {q | (∀ i, 0 < q i) ∧ ∑ i, q i < 1}

abbrev CategoricalParameter (d : ℕ) := openCategoricalSimplex d

/-- A fixed interior parameter, with every category assigned the same positive probability. -/
def categoricalUniformParameter (d : ℕ) : CategoricalParameter d := by
  refine ⟨WithLp.toLp 2 (fun _ => 1 / ((d : ℝ) + 1)), ?_, ?_⟩
  · intro i
    change 0 < 1 / ((d : ℝ) + 1)
    positivity
  · change (∑ _ : Fin d, 1 / ((d : ℝ) + 1)) < 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div, ← div_eq_mul_inv]
    apply (div_lt_one (by positivity : 0 < (d : ℝ) + 1)).mpr
    linarith

/-- The baseline and every nonbaseline category have strictly positive weight. -/
theorem categoricalWeight_pos (q : CategoricalParameter d) (a : Option (Fin d)) :
    0 < categoricalWeight q.val a := by
  cases a with
  | none => exact sub_pos.mpr q.property.2
  | some i => exact q.property.1 i

/-- The explicit precision varies continuously throughout the simplex interior. -/
theorem categoricalPrecision_continuous :
    Continuous (fun q : CategoricalParameter d => categoricalPrecision q.val) := by
  unfold categoricalPrecision
  apply Continuous.fun_add
  · apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      apply Continuous.fun_inv₀
      · fun_prop
      · intro q
        exact (q.property.1 i).ne'
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  · apply Continuous.fun_smul _ continuous_const
    apply Continuous.fun_inv₀
    · fun_prop
    · intro q
      exact (sub_pos.mpr q.property.2).ne'

/-- The actual probability law, dominated by counting measure. -/
def categoricalLaw (q : CategoricalParameter d) : Measure (Option (Fin d)) :=
  Measure.count.withDensity (fun a => ENNReal.ofReal (categoricalWeight q.val a))

/-- Singleton probabilities are exactly the original category weights. -/
theorem categoricalLaw_singleton (q : CategoricalParameter d) (a : Option (Fin d)) :
    categoricalLaw q {a} = ENNReal.ofReal (categoricalWeight q.val a) := by
  simp [categoricalLaw, withDensity_apply]

instance categoricalLaw_isProbability (q : CategoricalParameter d) :
    IsProbabilityMeasure (categoricalLaw q) where
  measure_univ := by
    rw [categoricalLaw, withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ, lintegral_fintype, Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (categoricalWeight_pos q a).le),
      categoricalWeight_sum, ENNReal.ofReal_one]

/-- Every function on this finite observation space has all finite and infinite Lp bounds. -/
theorem categoricalLaw_memLp {F : Type*} [NormedAddCommGroup F]
    (q : CategoricalParameter d) (f : Option (Fin d) → F) (r : ℝ≥0∞) :
    MemLp f r (categoricalLaw q) := by
  apply MemLp.of_bound (SimpleFunc.ofFinite f).stronglyMeasurable.aestronglyMeasurable (∑ a, ‖f a‖)
  exact Filter.Eventually.of_forall fun a =>
    Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ a)

/-- Finite weighted sums now compute integrals against the actual categorical law. -/
theorem categoricalLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (q : CategoricalParameter d) (f : Option (Fin d) → F) :
    (∫ a, f a ∂categoricalLaw q) = ∑ a, categoricalWeight q.val a • f a := by
  rw [integral_fintype ((categoricalLaw_memLp q f 1).integrable le_rfl)]
  simp only [measureReal_def, categoricalLaw_singleton,
    ENNReal.toReal_ofReal (categoricalWeight_pos q _).le]

/-- The categorical indicator vector in the Euclidean parameter space. -/
def categoricalIndicatorVector (a : Option (Fin d)) : E d :=
  WithLp.toLp 2 (categoricalIndicator a)

/-- The vector of centered indicators. -/
def categoricalCenteredIndicator (q : CategoricalParameter d) (a : Option (Fin d)) : E d :=
  categoricalIndicatorVector a - q.val

/-- The actual mean of the indicator vector is the parameter vector. -/
theorem categoricalIndicatorVector_mean (q : CategoricalParameter d) :
    (∫ a, categoricalIndicatorVector a ∂categoricalLaw q) = q.val := by
  rw [categoricalLaw_integral]
  ext i
  simpa [categoricalIndicatorVector] using categoricalIndicator_mean q.val i

/-- Centering uses the actual mean, not a supplied moment assumption. -/
theorem categoricalCenteredIndicator_mean (q : CategoricalParameter d) :
    (∫ a, categoricalCenteredIndicator q a ∂categoricalLaw q) = 0 := by
  rw [show categoricalCenteredIndicator q = fun a => categoricalIndicatorVector a - q.val from rfl,
    integral_sub ((categoricalLaw_memLp q _ 1).integrable le_rfl) (integrable_const _),
    categoricalIndicatorVector_mean]
  simp

/-- The actual centered indicator covariance is exactly diag(q) - qqᵀ. -/
theorem categoricalCenteredIndicator_secondMoment (q : CategoricalParameter d) :
    operatorMatrix d (secondMoment (categoricalCenteredIndicator q)
      (categoricalLaw_memLp q _ 2)) = categoricalCovariance q.val := by
  ext i j
  rw [secondMoment_matrix_apply, categoricalLaw_integral]
  simpa [categoricalCenteredIndicator, categoricalIndicatorVector, smul_eq_mul, mul_assoc] using
    categoricalCovariance_centered q.val i j

end FormalDP
end

end

section

/-! Recover the interior simplex coordinates of an actual finite probability law. -/
noncomputable section
open MeasureTheory
namespace FormalDP
variable {d : ℕ}

/-- Coordinates are the actual probabilities of the nonbaseline categories. -/
def categoricalCoordinates (Q : Measure (Option (Fin d))) : E d :=
  WithLp.toLp 2 (fun i => Q.real {some i})

/-- The omitted baseline probability is exactly one minus the coordinate sum. -/
theorem categoricalCoordinates_baseline (Q : Measure (Option (Fin d))) [IsProbabilityMeasure Q] :
    1 - ∑ i : Fin d, categoricalCoordinates Q i = Q.real {none} := by
  have h : (∑ a : Option (Fin d), Q.real {a}) = 1 := by
    simp
  rw [Fintype.sum_option] at h
  change 1 - ∑ i : Fin d, Q.real {some i} = Q.real {none}
  linarith

/-- Positive mass in every category places the actual law in the open simplex. -/
theorem categoricalCoordinates_mem (Q : Measure (Option (Fin d))) [IsProbabilityMeasure Q]
    (hp : ∀ a, Q {a} ≠ 0) : categoricalCoordinates Q ∈ openCategoricalSimplex d := by
  constructor
  · intro i
    exact ENNReal.toReal_pos (hp (some i)) (measure_ne_top _ _)
  · have h := ENNReal.toReal_pos (hp none) (measure_ne_top Q {none})
    change 0 < Q.real {none} at h
    rw [← categoricalCoordinates_baseline Q] at h
    linarith

/-- The categorical model at these coordinates is the original probability measure. -/
theorem categoricalLaw_coordinates (Q : Measure (Option (Fin d))) [IsProbabilityMeasure Q]
    (hq : categoricalCoordinates Q ∈ openCategoricalSimplex d) :
    categoricalLaw ⟨categoricalCoordinates Q, hq⟩ = Q := by
  apply Measure.ext_of_singleton
  intro a
  rw [categoricalLaw_singleton]
  cases a with
  | none =>
    change ENNReal.ofReal (1 - ∑ i, categoricalCoordinates Q i) = Q {none}
    rw [categoricalCoordinates_baseline, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  | some i =>
    exact ENNReal.ofReal_toReal (measure_ne_top Q {some i})

end FormalDP
end

end

section

/-! Actual categorical score moments and iid count covariance for
`subsec:trans-fin-alphabet`. DQM identification is supplied by `Statistics/Models/Categorical/Model`. -/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace FormalDP
variable {d n : ℕ}

/-- Euclidean coordinates of the canonical categorical score formula. -/
def categoricalScoreVector (q : CategoricalParameter d) (a : Option (Fin d)) : E d :=
  WithLp.toLp 2 (categoricalScore q.val a)

/-- The canonical score is centered under the actual categorical probability law. -/
theorem categoricalScoreVector_mean (q : CategoricalParameter d) :
    (∫ a, categoricalScoreVector q a ∂categoricalLaw q) = 0 := by
  rw [categoricalLaw_integral]
  ext i
  simpa [categoricalScoreVector] using categoricalScore_mean q.val
    (fun i => (q.property.1 i).ne') (sub_pos.mpr q.property.2).ne' i

/-- A genuine centered L² score interface for the canonical formula. -/
def categoricalProbabilityScore (q : CategoricalParameter d) : Score (categoricalLaw q) d where
  toFun := categoricalScoreVector q
  memLp := categoricalLaw_memLp q _ 2
  centered := categoricalScoreVector_mean q

/-- The actual score second moment is the explicit precision matrix. -/
theorem categoricalProbabilityScore_fisher (q : CategoricalParameter d) :
    operatorMatrix d (fisherInformation (categoricalProbabilityScore q)) =
      categoricalPrecision q.val := by
  rw [← secondMoment_score]
  ext i j
  rw [secondMoment_matrix_apply, categoricalLaw_integral]
  simpa [categoricalProbabilityScore, categoricalScoreVector, smul_eq_mul, mul_assoc] using
    categoricalScore_second q.val (fun i => (q.property.1 i).ne')
      (sub_pos.mpr q.property.2).ne' i j

/-- The actual single-observation score formula is inverse covariance times the centered indicator. -/
theorem categoricalScoreVector_linear (q : CategoricalParameter d) (a : Option (Fin d)) :
    categoricalScoreVector q a = ((operatorMatrix d).symm (categoricalPrecision q.val))
      (categoricalCenteredIndicator q a) := by
  have hm := operatorMatrix_mulVec ((operatorMatrix d).symm (categoricalPrecision q.val))
    (categoricalCenteredIndicator q a)
  rw [(operatorMatrix d).apply_symm_apply] at hm
  have he := categoricalPrecision_mul_indicator q.val (fun i => (q.property.1 i).ne')
    (sub_pos.mpr q.property.2).ne' a
  ext i
  exact congrFun (he.symm.trans hm) i

/-- Centered indicators also form a centered L² interface, used only for iid moment scaling. -/
def categoricalIndicatorMomentScore (q : CategoricalParameter d) : Score (categoricalLaw q) d where
  toFun := categoricalCenteredIndicator q
  memLp := categoricalLaw_memLp q _ 2
  centered := categoricalCenteredIndicator_mean q

/-- The actual nonbaseline count vector, with counts embedded into Euclidean coordinates. -/
def categoricalCountVector (S : Dataset (Option (Fin d)) n) : E d :=
  WithLp.toLp 2 (fun i => (datasetCounts S (some i) : ℝ))

/-- Counts are exactly the sum of observation indicators. -/
theorem categoricalCountVector_sum (S : Dataset (Option (Fin d)) n) :
    categoricalCountVector S = ∑ j, categoricalIndicatorVector (S j) := by
  ext i
  have h := congrArg (fun k : ℕ => (k : ℝ)) (datasetCounts_eq_sum S (some i))
  simpa [categoricalCountVector, categoricalIndicatorVector, categoricalIndicator] using h

/-- The centered count vector is the actual sum of centered indicators. -/
theorem categoricalCountVector_centered_sum (q : CategoricalParameter d)
    (S : Dataset (Option (Fin d)) n) :
    categoricalCountVector S - (n : ℝ) • q.val =
      (iidScore (categoricalIndicatorMomentScore q) n).toFun S := by
  simp [iidScore, categoricalIndicatorMomentScore, categoricalCenteredIndicator,
    Finset.sum_sub_distrib, ← categoricalCountVector_sum, Nat.cast_smul_eq_nsmul]

/-- The actual centered counts are square-integrable, including n=0. -/
theorem categoricalCountVector_memLp (q : CategoricalParameter d) (n : ℕ) :
    MemLp (fun S => categoricalCountVector S - (n : ℝ) • q.val) 2
      (iidLaw (categoricalLaw q) n) := by
  simpa only [categoricalCountVector_centered_sum] using
    (iidScore (categoricalIndicatorMomentScore q) n).memLp

/-- The actual mean of the nonbaseline count vector is nq. -/
theorem categoricalCountVector_mean (q : CategoricalParameter d) (n : ℕ) :
    (∫ S, categoricalCountVector S ∂iidLaw (categoricalLaw q) n) = (n : ℝ) • q.val := by
  have hz := (iidScore (categoricalIndicatorMomentScore q) n).centered
  simp_rw [← categoricalCountVector_centered_sum] at hz
  have hi : Integrable (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S)
      (iidLaw (categoricalLaw q) n) := by
    have hmem : MemLp (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S) 2
        (iidLaw (categoricalLaw q) n) := by
      convert! (categoricalCountVector_memLp q n).add (memLp_const ((n : ℝ) • q.val)) using 1
      funext S
      simp
    exact hmem.integrable (by norm_num)
  rw [integral_sub hi (integrable_const _)] at hz
  simpa using sub_eq_zero.mp hz

/-- Exact covariance nVq under the actual iid sample law, without dividing by n. -/
theorem categoricalCountVector_covariance (q : CategoricalParameter d) (n : ℕ) :
    operatorMatrix d (secondMoment (fun S => categoricalCountVector S - (n : ℝ) • q.val)
      (categoricalCountVector_memLp q n)) = (n : ℝ) • categoricalCovariance q.val := by
  have he := secondMoment_congr_ae (categoricalCountVector_memLp q n)
    (iidScore (categoricalIndicatorMomentScore q) n).memLp
    (Filter.Eventually.of_forall (categoricalCountVector_centered_sum q))
  rw [he, secondMoment_score, iidScore_fisher, map_smul, ← secondMoment_score]
  exact congrArg (fun J => (n : ℝ) • J) (categoricalCenteredIndicator_secondMoment q)

/-- A linear readout of counts centered at a possibly different parameter. -/
def categoricalCountReadout {m : ℕ} (T : E d →L[ℝ] E m)
    (qCenter : CategoricalParameter d) (n : ℕ) (S : Dataset (Option (Fin d)) n) : E m :=
  T (categoricalCountVector S - (n : ℝ) • qCenter.val)

theorem categoricalCountReadout_memLp {m : ℕ} (T : E d →L[ℝ] E m)
    (q qCenter : CategoricalParameter d) (n : ℕ) :
    MemLp (categoricalCountReadout T qCenter n) 2 (iidLaw (categoricalLaw q) n) := by
  have h : MemLp (fun S => categoricalCountVector S - (n : ℝ) • qCenter.val) 2
      (iidLaw (categoricalLaw q) n) := by
    convert (categoricalCountVector_memLp q n).add
      (memLp_const ((n : ℝ) • (q.val - qCenter.val))) using 1
    funext S
    simp only [Pi.add_apply, smul_sub]
    abel
  exact h.continuousLinearMap_comp T

/-- Its actual mean under q; the chosen center need not equal q. -/
theorem categoricalCountReadout_mean {m : ℕ} (T : E d →L[ℝ] E m)
    (q qCenter : CategoricalParameter d) (n : ℕ) :
    (∫ S, categoricalCountReadout T qCenter n S ∂iidLaw (categoricalLaw q) n) =
      (n : ℝ) • T (q.val - qCenter.val) := by
  have hi : Integrable (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S)
      (iidLaw (categoricalLaw q) n) := by
    have h : MemLp (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S) 2
        (iidLaw (categoricalLaw q) n) := by
      convert (categoricalCountVector_memLp q n).add (memLp_const ((n : ℝ) • q.val)) using 1
      funext S
      simp
    exact h.integrable (by norm_num)
  change (∫ S, T (categoricalCountVector S - (n : ℝ) • qCenter.val)
    ∂iidLaw (categoricalLaw q) n) = _
  have ht := T.integral_comp_comm (hi.sub (integrable_const ((n : ℝ) • qCenter.val)))
  change (∫ S, T (categoricalCountVector S - (n : ℝ) • qCenter.val)
    ∂iidLaw (categoricalLaw q) n) =
    T (∫ S, categoricalCountVector S - (n : ℝ) • qCenter.val
      ∂iidLaw (categoricalLaw q) n) at ht
  rw [ht, integral_sub hi (integrable_const _), categoricalCountVector_mean]
  simp [← smul_sub]

/-- Centering the readout at its actual mean removes the pilot center from
the covariance, leaving exactly n T V(q) T*. -/
theorem categoricalCountReadout_covariance {m : ℕ} (T : E d →L[ℝ] E m)
    (q qCenter : CategoricalParameter d) (n : ℕ) :
    operatorMatrix m (secondMoment
      (fun S => categoricalCountReadout T qCenter n S - (n : ℝ) • T (q.val - qCenter.val))
      ((categoricalCountReadout_memLp T q qCenter n).sub (memLp_const _))) =
      (n : ℝ) • (rectangularOperatorMatrix T * categoricalCovariance q.val *
        (rectangularOperatorMatrix T).transpose) := by
  have he (S : Dataset (Option (Fin d)) n) :
      categoricalCountReadout T qCenter n S - (n : ℝ) • T (q.val - qCenter.val) =
        T (categoricalCountVector S - (n : ℝ) • q.val) := by
    simp only [categoricalCountReadout, map_sub, map_smul]
    simp only [smul_sub]
    abel
  rw [secondMoment_congr_ae _
    ((categoricalCountVector_memLp q n).continuousLinearMap_comp T)
    (Filter.Eventually.of_forall he), secondMoment_linearMap _ (categoricalCountVector_memLp q n) T,
    operatorMatrix_rectangular_covariance, categoricalCountVector_covariance,
    Matrix.mul_smul, Matrix.smul_mul]

/-- The actual sum of canonical scores is inverse covariance times the centered count vector. -/
theorem categoricalSumScore_linear (q : CategoricalParameter d)
    (S : Dataset (Option (Fin d)) n) :
    (iidScore (categoricalProbabilityScore q) n).toFun S =
      ((operatorMatrix d).symm (categoricalPrecision q.val))
        (categoricalCountVector S - (n : ℝ) • q.val) := by
  change (∑ j, categoricalScoreVector q (S j)) = _
  simp_rw [categoricalScoreVector_linear]
  rw [← map_sum, categoricalCountVector_centered_sum]
  rfl

end FormalDP
end

end

section

/-! The actual categorical DQM model in the interior simplex, including d=0.
Manuscript: `ass:regular`, `subsec:trans-fin-alphabet`. -/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace FormalDP
variable {d : ℕ}

/-- The simplex used by the actual categorical law is an open parameter domain. -/
theorem openCategoricalSimplex_isOpen (d : ℕ) : IsOpen (openCategoricalSimplex d) := by
  have he : openCategoricalSimplex d =
      (⋂ i, {q : E d | 0 < q i}) ∩ {q : E d | ∑ i, q i < 1} := by
    ext q
    simp [openCategoricalSimplex]
  rw [he]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-- Constant derivatives of category weights in baseline coordinates. -/
def categoricalWeightDerivative (a : Option (Fin d)) : E d →L[ℝ] ℝ :=
  a.elim (-(∑ i, PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) i))
    (fun i => PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) i)

/-- Each untruncated category weight has its exact affine derivative on the ambient space. -/
theorem categoricalWeight_hasFDerivAt (a : Option (Fin d)) (q : E d) :
    HasFDerivAt (fun t : E d => categoricalWeight t a) (categoricalWeightDerivative a) q := by
  cases a with
  | none =>
    convert! (hasFDerivAt_const (1 : ℝ) q).sub
      (HasFDerivAt.fun_sum (fun i _ =>
        (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) i).hasFDerivAt)) using 1
    simp [categoricalWeightDerivative]
  | some i => exact (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) i).hasFDerivAt

/-- Weight derivatives equal weight times the canonical score direction, for every category. -/
theorem categoricalWeightDerivative_score (q : CategoricalParameter d) (a : Option (Fin d))
    (h : E d) : categoricalWeightDerivative a h =
      categoricalWeight q.val a * ⟪categoricalScoreVector q a, h⟫ := by
  cases a with
  | none =>
    simp [categoricalWeightDerivative, categoricalWeight, categoricalScoreVector, categoricalScore,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hb : 1 - ∑ i, q.val i ≠ 0 := (sub_pos.mpr q.property.2).ne'
    rw [← Finset.sum_mul]
    linear_combination -(∑ i, h i) * (mul_inv_cancel₀ hb)
  | some i =>
    simp [categoricalWeightDerivative, categoricalWeight, categoricalScoreVector, categoricalScore,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hi : q.val i ≠ 0 := (q.property.1 i).ne'
    field_simp [hi]

/-- Nonnegative density, extended outside the simplex by truncation. -/
def categoricalDensity (q : E d) (a : Option (Fin d)) : NNReal :=
  Real.toNNReal (categoricalWeight q a)

/-- An ambient L² extension of the actual square-root densities. -/
def categoricalSqrtDensity (q : E d) : Lp ℝ 2 (Measure.count : Measure (Option (Fin d))) :=
  finiteCountingL2 (fun a => Real.sqrt (categoricalWeight q a))

/-- The exact L² derivative, with all category coordinates in one linear map. -/
def categoricalSqrtDerivative (q : CategoricalParameter d) :
    E d →L[ℝ] Lp ℝ 2 (Measure.count : Measure (Option (Fin d))) :=
  finiteCountingL2.comp (ContinuousLinearMap.pi (fun a =>
    (1 / (2 * Real.sqrt (categoricalWeight q.val a))) • categoricalWeightDerivative a))

/-- Differentiation is in L² counting measure, not merely pointwise in the observation. -/
theorem categoricalSqrtDensity_hasFDerivAt (q : CategoricalParameter d) :
    HasFDerivAt categoricalSqrtDensity (categoricalSqrtDerivative q) q.val := by
  apply finiteCountingL2.hasFDerivAt.comp
  exact hasFDerivAt_pi.mpr fun a =>
    (categoricalWeight_hasFDerivAt a q.val).sqrt (categoricalWeight_pos q a).ne'

/-- Density truncation is inactive on every interior category. -/
theorem categoricalDensity_coe (q : CategoricalParameter d) (a : Option (Fin d)) :
    (categoricalDensity q.val a : ℝ) = categoricalWeight q.val a :=
  Real.coe_toNNReal _ (categoricalWeight_pos q a).le

/-- The derivative is exactly one half of the canonical score times the square-root density. -/
theorem categoricalSqrtDerivative_coe (q : CategoricalParameter d) (h : E d) :
    (categoricalSqrtDerivative q h : Option (Fin d) → ℝ) =ᵐ[Measure.count]
      (fun a => (1 / 2 : ℝ) * ⟪categoricalScoreVector q a, h⟫ *
        Real.sqrt (categoricalDensity q.val a : ℝ)) := by
  have he := finiteCountingL2_coe (fun a : Option (Fin d) =>
    (1 / (2 * Real.sqrt (categoricalWeight q.val a))) * categoricalWeightDerivative a h)
  filter_upwards [he] with a ha
  change (finiteCountingL2 (fun a =>
    (1 / (2 * Real.sqrt (categoricalWeight q.val a))) * categoricalWeightDerivative a h)) a = _
  rw [ha, categoricalWeightDerivative_score, categoricalDensity_coe]
  have hp := categoricalWeight_pos q a
  have hs : Real.sqrt (categoricalWeight q.val a) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hc : (1 / (2 * Real.sqrt (categoricalWeight q.val a))) * categoricalWeight q.val a =
      (1 / 2 : ℝ) * Real.sqrt (categoricalWeight q.val a) := by
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  calc
    _ = ((1 / (2 * Real.sqrt (categoricalWeight q.val a))) * categoricalWeight q.val a) *
        ⟪categoricalScoreVector q a, h⟫ := by ring
    _ = _ := by rw [hc]; ring

/-- Full categorical DQM model with the actual probability law and canonical score. -/
def categoricalDQM (d : ℕ) :
    DQMDensityModel (Measure.count : Measure (Option (Fin d))) (openCategoricalSimplex d) where
  open_domain := openCategoricalSimplex_isOpen d
  density := categoricalDensity
  measurable_density := fun _ => (measurable_of_finite _).aemeasurable
  probability := fun q => (show IsProbabilityMeasure (categoricalLaw q) from inferInstance)
  score := categoricalProbabilityScore
  sqrtDensityMap := categoricalSqrtDensity
  sqrtDensityMap_eq := by
    intro q
    filter_upwards [finiteCountingL2_coe (fun a => Real.sqrt (categoricalWeight q.val a))] with a ha
    change finiteCountingL2 (fun a => Real.sqrt (categoricalWeight q.val a)) a = _
    rw [ha, categoricalDensity_coe]
  derivative := categoricalSqrtDerivative
  dqm := categoricalSqrtDensity_hasFDerivAt
  derivative_eq := categoricalSqrtDerivative_coe

/-- The constructed model has exactly the categorical law already used for the count moments. -/
theorem categoricalDQM_law (q : CategoricalParameter d) :
    Measure.count.withDensity (fun a => ((categoricalDQM d).density q.val a : ENNReal)) =
      categoricalLaw q := rfl

/-- The canonical score formula is now identified with the DQM model's actual score. -/
theorem categoricalDQM_score (q : CategoricalParameter d) :
    ((categoricalDQM d).score q).toFun = categoricalScoreVector q := rfl

end FormalDP
end

end
