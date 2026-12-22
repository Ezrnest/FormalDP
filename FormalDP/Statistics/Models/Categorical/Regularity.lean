import FormalDP.Statistics.Models.Categorical.Model
import FormalDP.Statistics.Models.Categorical.Influence
import FormalDP.Statistics.Scores.Covariance
import FormalDP.LinearAlgebra.InverseLoss
import FormalDP.Statistics.DQM.Central
import FormalDP.Statistics.Experiments.FinitePartitionInfluence

/-!
# Statistics / Models / Categorical / Regularity

Linear statistics and score identities establish regularity of categorical models.
-/

section

/-! Actual mean, derivative and covariance of one bounded categorical linear statistic. -/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace FormalDP
variable {d r : ℕ}

/-- Applying a fixed linear map to the category indicators gives an actual bounded statistic. -/
def categoricalLinearStatistic (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) : UnitDiameterStatistic (Option (Fin d)) (E r) :=
  ⟨fun a => U (categoricalIndicatorVector a), measurable_of_finite _, hU⟩

/-- The mean of that same statistic is the linear map applied to the cell parameter. -/
theorem categoricalLinearStatistic_mean (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) (q : CategoricalParameter d) :
    (∫ a, (categoricalLinearStatistic U hU).toFun a ∂categoricalLaw q) = U q.val := by
  rw [← categoricalIndicatorVector_mean q]
  exact U.integral_comp_comm ((categoricalLaw_memLp q categoricalIndicatorVector 1).integrable le_rfl)

/-- The affine cell-weight expression is the same mean throughout the ambient coordinate space. -/
theorem categoricalLinearStatistic_weighted_mean (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) (q : E d) :
    (∑ a, categoricalWeight q a • (categoricalLinearStatistic U hU).toFun a) = U q := by
  change (∑ a, categoricalWeight q a • U (categoricalIndicatorVector a)) = U q
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  ext i
  simpa [categoricalIndicatorVector] using categoricalIndicator_mean q i

/-- The actual mean extension has exactly U as its Fréchet derivative, with no differentiability assumption. -/
theorem categoricalLinearStatistic_mean_hasFDerivAt (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) (q : E d) :
    HasFDerivAt (fun θ : E d => ∑ a, categoricalWeight θ a •
      (categoricalLinearStatistic U hU).toFun a) U q := by
  simp_rw [categoricalLinearStatistic_weighted_mean]
  exact U.hasFDerivAt

/-- In any differentiable submodel, the same statistic has mean derivative U ∘ D. -/
theorem categoricalLinearStatistic_submodel_mean_hasFDerivAt {k : ℕ}
    (U : E d →L[ℝ] E r) (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1)
    (f : E k → E d) {θ : E k} {D : E k →L[ℝ] E d} (hD : HasFDerivAt f D θ) :
    HasFDerivAt (fun t : E k => ∑ a, categoricalWeight (f t) a •
      (categoricalLinearStatistic U hU).toFun a) (U.comp D) θ := by
  simpa only [Function.comp_def] using
    (categoricalLinearStatistic_mean_hasFDerivAt U hU (f θ)).comp θ hD

/-- Centering the same statistic commutes with its linear map. -/
theorem categoricalLinearStatistic_centered (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) (q : CategoricalParameter d) :
    centeredStatistic (categoricalLinearStatistic U hU) (categoricalLaw q) =
      (fun a => U (categoricalCenteredIndicator q a)) := by
  funext a
  unfold centeredStatistic
  rw [categoricalLinearStatistic_mean]
  simp only [categoricalLinearStatistic, categoricalCenteredIndicator, map_sub]

/-- Actual covariance of the statistic is U V_q U*. -/
theorem categoricalLinearStatistic_covariance (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) (q : CategoricalParameter d) :
    statisticCovarianceMatrix (categoricalLinearStatistic U hU) (categoricalLaw q) =
      rectangularOperatorMatrix U * categoricalCovariance q.val * (rectangularOperatorMatrix U).transpose := by
  have h := secondMoment_linearMap (categoricalCenteredIndicator q) (categoricalLaw_memLp q _ 2) U
  have he := secondMoment_congr_ae (centeredStatistic_memLp (μ := categoricalLaw q) (categoricalLinearStatistic U hU))
    ((categoricalLaw_memLp q _ 2).continuousLinearMap_comp U)
    (Filter.Eventually.of_forall (congrFun (categoricalLinearStatistic_centered U hU q)))
  rw [h] at he
  unfold statisticCovarianceMatrix statisticCovarianceOperator
  rw [← secondMoment_score (statisticCenteredL2 (categoricalLinearStatistic U hU) (categoricalLaw q))]
  change operatorMatrix r (secondMoment (centeredStatistic (categoricalLinearStatistic U hU) (categoricalLaw q)) _) = _
  rw [he, operatorMatrix_rectangular_covariance,
    categoricalCenteredIndicator_secondMoment, Matrix.mul_assoc]

/-- The actual indicator/score map is identity in the saturated coordinates. -/
theorem categoricalIndicator_scoreOperator (q : CategoricalParameter d) :
    scoreOperator (categoricalProbabilityScore q) categoricalIndicatorVector (categoricalLaw_memLp q _ 2) =
      ContinuousLinearMap.id ℝ (E d) := by
  apply (operatorMatrix d).injective
  have hid : operatorMatrix d (ContinuousLinearMap.id ℝ (E d)) = 1 := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  rw [hid]
  ext i j
  rw [operatorMatrix_apply, scoreOperator_apply, categoricalLaw_integral]
  simp only [inner_sum, inner_smul_right, EuclideanSpace.basisFun_inner,
    EuclideanSpace.inner_basisFun_real]
  convert categoricalIndicator_score q.val (fun k => (q.property.1 k).ne') i j using 1
  apply Finset.sum_congr rfl
  intro a ha
  dsimp [categoricalProbabilityScore, categoricalScoreVector, categoricalIndicatorVector]
  ring

/-- The actual score-statistic matrix equals the very same derivative U. -/
theorem categoricalLinearStatistic_scoreMatrix (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) (q : CategoricalParameter d) :
    statisticScoreMatrix (categoricalProbabilityScore q) (categoricalLinearStatistic U hU) =
      rectangularOperatorMatrix U := by
  have h := scoreOperator_map (categoricalProbabilityScore q) (categoricalLaw_memLp q categoricalIndicatorVector 2) U
  rw [categoricalIndicator_scoreOperator, ContinuousLinearMap.comp_id] at h
  change rectangularOperatorMatrix (scoreOperator (categoricalProbabilityScore q)
    (fun a => U (categoricalIndicatorVector a)) (categoricalLaw_memLp q _ 2)) = rectangularOperatorMatrix U
  congr 1

end FormalDP
end

end

section

/-! Complete regularity of the actual saturated categorical family, and its
explicit sampling constant. Manuscript: `ass:regular`, `prop:categorical-prob`.
No continuity or positive-information assumption is supplied by the caller. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Topology Matrix
namespace FormalDP
variable {d : ℕ}

/-- The ambient, untruncated cell weights are smooth of every order. -/
theorem categoricalWeight_contDiff (a : Option (Fin d)) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun q : E d => categoricalWeight q a) := by
  cases a with
  | none =>
    exact contDiff_const.sub (ContDiff.sum fun i _ => (PiLp.proj
      (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) i).contDiff)
  | some i => exact (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin d => ℝ) i).contDiff

/-- On the simplex, the actual L¹ density map equals the affine lift of cell weights. -/
theorem categoricalDQM_densityL1_eq (q : CategoricalParameter d) :
    (categoricalDQM d).densityL1Map q.val =
      finiteCountingL1 (fun a => categoricalWeight q.val a) := by
  apply Lp.ext
  filter_upwards [(categoricalDQM d).densityL1Map_coe q,
    finiteCountingL1_coe (fun a => categoricalWeight q.val a)] with a ha hb
  rw [ha, hb]
  exact categoricalDensity_coe q a

/-- All L¹ smoothness required by the efficiency and attainment theorems follows
from the actual finite categorical density, including zero parameter dimension. -/
theorem categoricalDQM_densityL1_contDiff (r : WithTop ℕ∞) :
    ContDiffOn ℝ r (categoricalDQM d).densityL1Map (openCategoricalSimplex d) := by
  have h : ContDiff ℝ r (fun q : E d =>
      finiteCountingL1 (fun a => categoricalWeight q a)) :=
    finiteCountingL1.contDiff.comp (contDiff_pi.mpr fun a => categoricalWeight_contDiff a r)
  exact h.contDiffOn.congr fun q hq => categoricalDQM_densityL1_eq ⟨q, hq⟩

/-- Fisher information of the DQM family is the explicit categorical precision. -/
theorem categoricalDQM_fisher (q : CategoricalParameter d) :
    operatorMatrix d (fisherInformation ((categoricalDQM d).score q)) =
      categoricalPrecision q.val := categoricalProbabilityScore_fisher q

/-- Fisher positive definiteness is verified throughout the entire open simplex. -/
theorem categoricalDQM_fisher_posDef (q : CategoricalParameter d) :
    (operatorMatrix d (fisherInformation ((categoricalDQM d).score q))).PosDef := by
  rw [categoricalDQM_fisher]
  exact categoricalPrecision_posDef q.val q.property.1 q.property.2

/-- Inverse Fisher information is the actual indicator covariance. -/
theorem categoricalDQM_fisher_inv (q : CategoricalParameter d) :
    (operatorMatrix d (fisherInformation ((categoricalDQM d).score q)))⁻¹ =
      categoricalCovariance q.val := by
  rw [categoricalDQM_fisher, ← categoricalCovariance_inv q.val
    (fun i => (q.property.1 i).ne') (sub_pos.mpr q.property.2).ne']
  exact Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (categoricalCovariance_posDef q.val q.property.1 q.property.2).isUnit)

/-- Baseline-coordinate weight for squared error on the full probability vector. -/
def categoricalFullProbabilityWeight (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

/-- Full-probability squared loss is positive definite, also in dimension zero. -/
theorem categoricalFullProbabilityWeight_posDef (d : ℕ) :
    (categoricalFullProbabilityWeight d).PosDef := by
  apply Matrix.PosDef.one.add_posSemidef
  simpa using Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin d => (1 : ℝ))

/-- The weight really measures the squared error of every cell, including the baseline. -/
theorem categoricalFullProbabilityWeight_quadratic (x y : E d) :
    (x - y) ⬝ᵥ (categoricalFullProbabilityWeight d *ᵥ (x - y)) =
      ∑ a, (categoricalWeight x a - categoricalWeight y a)^2 := by
  change (fun i => x i - y i) ⬝ᵥ
    ((1 + Matrix.vecMulVec (fun _ => 1) (fun _ => 1)) *ᵥ (fun i => x i - y i)) = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.vecMulVec_mulVec,
    dotProduct_smul]
  simp only [dotProduct, one_mul, mul_one, op_smul_eq_mul,
    Fintype.sum_option, categoricalWeight, Option.elim_none, Option.elim_some,
    Finset.sum_sub_distrib]
  have hsq : ∑ i, (x i - y i) * (x i - y i) = ∑ i, (x i - y i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsq]
  ring

/-- The sampling trace for full-vector loss is one minus the sum of all squared cell masses. -/
theorem categoricalFullProbabilityWeight_trace (q : E d) :
    Matrix.trace (categoricalFullProbabilityWeight d * categoricalCovariance q) =
      1 - ∑ a, (categoricalWeight q a)^2 := by
  simp only [categoricalFullProbabilityWeight, categoricalCovariance, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_diagonal, Matrix.trace_vecMulVec]
  simp [Matrix.vecMulVec_mul, Matrix.vecMul_diagonal, Matrix.vecMul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct, categoricalWeight, Fintype.sum_option,
    ← pow_two]
  ring

end FormalDP
end

end

section

/-! The actual categorical experiment on the closed simplex, including zero cell
probabilities. No score or inverse Fisher information is assigned at the boundary. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace FormalDP
variable {d r : ℕ}

/-- Closed probability simplex in nonbaseline coordinates. -/
def closedCategoricalSimplex (d : ℕ) : Set (E d) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1}

abbrev ClosedCategoricalParameter (d : ℕ) := closedCategoricalSimplex d

theorem closedCategoricalSimplex_nonempty (d : ℕ) : (closedCategoricalSimplex d).Nonempty :=
  ⟨0, by simp [closedCategoricalSimplex]⟩

theorem closedCategoricalSimplex_convex (d : ℕ) : Convex ℝ (closedCategoricalSimplex d) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change (∑ i : Fin d, (a * x i + b * y i)) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      a * (∑ i, x i) + b * (∑ i, y i) ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by simpa using hab

theorem closedCategoricalParameter_norm_le_one (q : ClosedCategoricalParameter d) :
    ‖q.val‖ ≤ 1 := by
  have hcoord (i : Fin d) : q.val i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => q.property.1 j) (Finset.mem_univ i)).trans q.property.2
  have hsum : (∑ i, (q.val i) ^ 2) ≤ ∑ i, q.val i := by
    exact Finset.sum_le_sum (fun i _ => by nlinarith [q.property.1 i, hcoord i])
  have hnormsq := EuclideanSpace.real_norm_sq_eq q.val
  nlinarith [norm_nonneg q.val, q.property.2]

theorem closedCategoricalSimplex_isCompact (d : ℕ) : IsCompact (closedCategoricalSimplex d) := by
  have hc : IsClosed (closedCategoricalSimplex d) := by
    have he : closedCategoricalSimplex d =
        (⋂ i : Fin d, {q : E d | 0 ≤ q i}) ∩ {q : E d | ∑ i, q i ≤ 1} := by
      ext q
      simp [closedCategoricalSimplex]
    rw [he]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_le (by fun_prop) continuous_const)
  apply (Metric.isCompact_iff_isClosed_bounded).mpr
  refine ⟨hc, ?_⟩
  apply (isBounded_iff_forall_norm_le).mpr
  exact ⟨1, fun x hx => closedCategoricalParameter_norm_le_one ⟨x, hx⟩⟩

/-- Interior parameters embed without changing any cell probability. -/
def CategoricalParameter.toClosed (q : CategoricalParameter d) : ClosedCategoricalParameter d :=
  ⟨q.val, fun i => (q.property.1 i).le, q.property.2.le⟩

theorem closedCategoricalWeight_nonneg (q : ClosedCategoricalParameter d) (a : Option (Fin d)) :
    0 ≤ categoricalWeight q.val a := by
  cases a with
  | none => exact sub_nonneg.mpr q.property.2
  | some i => exact q.property.1 i

/-- Counting-density law, with zero mass allowed at any category. -/
def closedCategoricalLaw (q : ClosedCategoricalParameter d) : Measure (Option (Fin d)) :=
  Measure.count.withDensity (fun a => ENNReal.ofReal (categoricalWeight q.val a))

theorem closedCategoricalLaw_singleton (q : ClosedCategoricalParameter d) (a : Option (Fin d)) :
    closedCategoricalLaw q {a} = ENNReal.ofReal (categoricalWeight q.val a) := by
  simp [closedCategoricalLaw, withDensity_apply]

instance closedCategoricalLaw_isProbability (q : ClosedCategoricalParameter d) :
    IsProbabilityMeasure (closedCategoricalLaw q) where
  measure_univ := by
    rw [closedCategoricalLaw, withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ, lintegral_fintype, Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => closedCategoricalWeight_nonneg q a),
      categoricalWeight_sum, ENNReal.ofReal_one]

theorem closedCategoricalLaw_interior (q : CategoricalParameter d) :
    closedCategoricalLaw (CategoricalParameter.toClosed q) = categoricalLaw q := rfl

/-- Every categorical probability law has closed-simplex coordinates, without
requiring positive mass at unused labels. -/
def closedCategoricalParameterOfLaw (Q : Measure (Option (Fin d))) [IsProbabilityMeasure Q] :
    ClosedCategoricalParameter d :=
  ⟨categoricalCoordinates Q, fun _ => ENNReal.toReal_nonneg, by
    have h := categoricalCoordinates_baseline Q
    have hn : 0 ≤ Q.real {none} := ENNReal.toReal_nonneg
    linarith⟩

theorem closedCategoricalLaw_parameterOfLaw (Q : Measure (Option (Fin d))) [IsProbabilityMeasure Q] :
    closedCategoricalLaw (closedCategoricalParameterOfLaw Q) = Q := by
  apply Measure.ext_of_singleton
  intro a
  rw [closedCategoricalLaw_singleton]
  cases a with
  | none =>
    change ENNReal.ofReal (1 - ∑ i, categoricalCoordinates Q i) = Q {none}
    rw [categoricalCoordinates_baseline, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  | some i => exact ENNReal.ofReal_toReal (measure_ne_top Q {some i})

theorem closedCategoricalParameterOfLaw_law (q : ClosedCategoricalParameter d) :
    closedCategoricalParameterOfLaw (closedCategoricalLaw q) = q := by
  apply Subtype.ext
  ext i
  change (closedCategoricalLaw q {some i}).toReal = q.val i
  rw [closedCategoricalLaw_singleton, ENNReal.toReal_ofReal (closedCategoricalWeight_nonneg q _)]
  rfl

theorem closedCategoricalLaw_memLp {F : Type*} [NormedAddCommGroup F]
    (q : ClosedCategoricalParameter d) (f : Option (Fin d) → F) (r : ℝ≥0∞) :
    MemLp f r (closedCategoricalLaw q) := by
  apply MemLp.of_bound (SimpleFunc.ofFinite f).stronglyMeasurable.aestronglyMeasurable (∑ a, ‖f a‖)
  exact Filter.Eventually.of_forall fun a =>
    Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ a)

theorem closedCategoricalLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (q : ClosedCategoricalParameter d) (f : Option (Fin d) → F) :
    (∫ a, f a ∂closedCategoricalLaw q) = ∑ a, categoricalWeight q.val a • f a := by
  rw [integral_fintype ((closedCategoricalLaw_memLp q f 1).integrable le_rfl)]
  simp only [measureReal_def, closedCategoricalLaw_singleton,
    ENNReal.toReal_ofReal (closedCategoricalWeight_nonneg q _)]

theorem closedCategoricalIndicatorVector_mean (q : ClosedCategoricalParameter d) :
    (∫ a, categoricalIndicatorVector a ∂closedCategoricalLaw q) = q.val := by
  rw [closedCategoricalLaw_integral]
  ext i
  simpa [categoricalIndicatorVector] using categoricalIndicator_mean q.val i

theorem closedCategoricalIndicator_secondMoment (q : ClosedCategoricalParameter d) :
    operatorMatrix d (secondMoment (fun a => categoricalIndicatorVector a - q.val)
      (closedCategoricalLaw_memLp q _ 2)) = categoricalCovariance q.val := by
  ext i j
  rw [secondMoment_matrix_apply, closedCategoricalLaw_integral]
  simpa [categoricalIndicatorVector, smul_eq_mul, mul_assoc] using
    categoricalCovariance_centered q.val i j

private def closedCategoricalIndicatorMomentScore (q : ClosedCategoricalParameter d) :
    Score (closedCategoricalLaw q) d where
  toFun := fun a => categoricalIndicatorVector a - q.val
  memLp := closedCategoricalLaw_memLp q _ 2
  centered := by
    rw [integral_sub ((closedCategoricalLaw_memLp q _ 1).integrable le_rfl)
      (integrable_const _), closedCategoricalIndicatorVector_mean]
    simp

private theorem closedCategoricalCountVector_centered_sum (q : ClosedCategoricalParameter d)
    {n : ℕ} (S : Dataset (Option (Fin d)) n) :
    categoricalCountVector S - (n : ℝ) • q.val =
      (iidScore (closedCategoricalIndicatorMomentScore q) n).toFun S := by
  simp [iidScore, closedCategoricalIndicatorMomentScore,
    Finset.sum_sub_distrib, ← categoricalCountVector_sum, Nat.cast_smul_eq_nsmul]

theorem closedCategoricalCountVector_memLp (q : ClosedCategoricalParameter d) (n : ℕ) :
    MemLp (fun S => categoricalCountVector S - (n : ℝ) • q.val) 2
      (iidLaw (closedCategoricalLaw q) n) := by
  simpa only [closedCategoricalCountVector_centered_sum] using
    (iidScore (closedCategoricalIndicatorMomentScore q) n).memLp

theorem closedCategoricalCountVector_mean (q : ClosedCategoricalParameter d) (n : ℕ) :
    (∫ S, categoricalCountVector S ∂iidLaw (closedCategoricalLaw q) n) = (n : ℝ) • q.val := by
  have hz := (iidScore (closedCategoricalIndicatorMomentScore q) n).centered
  simp_rw [← closedCategoricalCountVector_centered_sum] at hz
  have hi : Integrable (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S)
      (iidLaw (closedCategoricalLaw q) n) := by
    have hmem : MemLp (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S) 2
        (iidLaw (closedCategoricalLaw q) n) := by
      convert! (closedCategoricalCountVector_memLp q n).add (memLp_const ((n : ℝ) • q.val)) using 1
      funext S
      simp
    exact hmem.integrable (by norm_num)
  rw [integral_sub hi (integrable_const _)] at hz
  simpa using sub_eq_zero.mp hz

theorem closedCategoricalCountVector_covariance (q : ClosedCategoricalParameter d) (n : ℕ) :
    operatorMatrix d (secondMoment (fun S => categoricalCountVector S - (n : ℝ) • q.val)
      (closedCategoricalCountVector_memLp q n)) = (n : ℝ) • categoricalCovariance q.val := by
  have he := secondMoment_congr_ae (closedCategoricalCountVector_memLp q n)
    (iidScore (closedCategoricalIndicatorMomentScore q) n).memLp
    (Filter.Eventually.of_forall (closedCategoricalCountVector_centered_sum q))
  rw [he, secondMoment_score, iidScore_fisher, map_smul, ← secondMoment_score]
  exact congrArg (fun J => (n : ℝ) • J) (closedCategoricalIndicator_secondMoment q)

/-- The raw category counts have finite second moment even when cells have zero mass. -/
theorem closedCategoricalCountVector_uncentered_memLp (q : ClosedCategoricalParameter d) (n : ℕ) :
    MemLp (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S) 2
      (iidLaw (closedCategoricalLaw q) n) := by
  convert (closedCategoricalCountVector_memLp q n).add (memLp_const ((n : ℝ) • q.val)) using 1
  funext S
  simp

/-! Actual weighted covariance traces, including closed-simplex boundaries. -/

def categoricalWeightedCovarianceTrace (W : E d →L[ℝ] E d) (q : E d) : ℝ :=
  Matrix.trace (operatorMatrix d W * categoricalCovariance q)

theorem categoricalWeightedCovarianceTrace_continuous (W : E d →L[ℝ] E d) :
    Continuous (categoricalWeightedCovarianceTrace W) := by
  unfold categoricalWeightedCovarianceTrace categoricalCovariance
  fun_prop

theorem categoricalWeightedCovarianceTrace_nonneg (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (q : ClosedCategoricalParameter d) : 0 ≤ categoricalWeightedCovarianceTrace W q.val := by
  unfold categoricalWeightedCovarianceTrace
  rw [← closedCategoricalIndicator_secondMoment q]
  apply trace_mul_nonneg ((operatorMatrix_posSemidef_iff W).mpr hW)
  exact (operatorMatrix_posSemidef_iff _).mpr (secondMoment_positiveSemidefinite _ _)

theorem categoricalWeightedCovarianceTrace_pos (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hd : 0 < d) (q : CategoricalParameter d) : 0 < categoricalWeightedCovarianceTrace W q.val := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hWp := (operatorMatrix_posDef_iff W).mpr hW
  apply trace_mul_pos_of_posDef hWp.posSemidef _ (categoricalCovariance_posDef q.val q.property.1 q.property.2)
  intro hz
  have hh := hWp.det_pos
  rw [hz, Matrix.det_zero inferInstance] at hh
  exact lt_irrefl 0 hh


/-- Square-integrable count readouts under a true law that may have zero
cell masses, centered at any positive pilot parameter. -/
theorem closedCategoricalCountReadout_memLp {m : ℕ} (T : E d →L[ℝ] E m)
    (q : ClosedCategoricalParameter d) (qCenter : CategoricalParameter d) (n : ℕ) :
    MemLp (categoricalCountReadout T qCenter n) 2 (iidLaw (closedCategoricalLaw q) n) := by
  have h : MemLp (fun S => categoricalCountVector S - (n : ℝ) • qCenter.val) 2
      (iidLaw (closedCategoricalLaw q) n) := by
    convert (closedCategoricalCountVector_memLp q n).add
      (memLp_const ((n : ℝ) • (q.val - qCenter.val))) using 1
    funext S
    simp only [Pi.add_apply, smul_sub]
    abel
  exact h.continuousLinearMap_comp T

/-- Its actual mean under q; the chosen center need not equal q. -/
theorem closedCategoricalCountReadout_mean {m : ℕ} (T : E d →L[ℝ] E m)
    (q : ClosedCategoricalParameter d) (qCenter : CategoricalParameter d) (n : ℕ) :
    (∫ S, categoricalCountReadout T qCenter n S ∂iidLaw (closedCategoricalLaw q) n) =
      (n : ℝ) • T (q.val - qCenter.val) := by
  have hi : Integrable (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S)
      (iidLaw (closedCategoricalLaw q) n) := by
    have h : MemLp (fun S : Dataset (Option (Fin d)) n => categoricalCountVector S) 2
        (iidLaw (closedCategoricalLaw q) n) := by
      convert (closedCategoricalCountVector_memLp q n).add (memLp_const ((n : ℝ) • q.val)) using 1
      funext S
      simp
    exact h.integrable (by norm_num)
  change (∫ S, T (categoricalCountVector S - (n : ℝ) • qCenter.val)
    ∂iidLaw (closedCategoricalLaw q) n) = _
  have ht := T.integral_comp_comm (hi.sub (integrable_const ((n : ℝ) • qCenter.val)))
  change (∫ S, T (categoricalCountVector S - (n : ℝ) • qCenter.val)
    ∂iidLaw (closedCategoricalLaw q) n) =
    T (∫ S, categoricalCountVector S - (n : ℝ) • qCenter.val
      ∂iidLaw (closedCategoricalLaw q) n) at ht
  rw [ht, integral_sub hi (integrable_const _), closedCategoricalCountVector_mean]
  simp [← smul_sub]

/-- Centering the readout at its actual mean removes the pilot center from
the covariance, leaving exactly n T V(q) T*. -/
theorem closedCategoricalCountReadout_covariance {m : ℕ} (T : E d →L[ℝ] E m)
    (q : ClosedCategoricalParameter d) (qCenter : CategoricalParameter d) (n : ℕ) :
    operatorMatrix m (secondMoment
      (fun S => categoricalCountReadout T qCenter n S - (n : ℝ) • T (q.val - qCenter.val))
      ((closedCategoricalCountReadout_memLp T q qCenter n).sub (memLp_const _))) =
      (n : ℝ) • (rectangularOperatorMatrix T * categoricalCovariance q.val *
        (rectangularOperatorMatrix T).transpose) := by
  have he (S : Dataset (Option (Fin d)) n) :
      categoricalCountReadout T qCenter n S - (n : ℝ) • T (q.val - qCenter.val) =
        T (categoricalCountVector S - (n : ℝ) • q.val) := by
    simp only [categoricalCountReadout, map_sub, map_smul]
    simp only [smul_sub]
    abel
  rw [secondMoment_congr_ae _
    ((closedCategoricalCountVector_memLp q n).continuousLinearMap_comp T)
    (Filter.Eventually.of_forall he), secondMoment_linearMap _ (closedCategoricalCountVector_memLp q n) T,
    operatorMatrix_rectangular_covariance, closedCategoricalCountVector_covariance,
    Matrix.mul_smul, Matrix.smul_mul]



theorem closedCategoricalLinearStatistic_mean (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) (q : ClosedCategoricalParameter d) :
    (∫ a, (categoricalLinearStatistic U hU).toFun a ∂closedCategoricalLaw q) = U q.val := by
  rw [closedCategoricalLaw_integral, categoricalLinearStatistic_weighted_mean]

/-- Covariance remains valid at faces and vertices, where it may be singular. -/
theorem closedCategoricalLinearStatistic_covariance (U : E d →L[ℝ] E r)
    (hU : DiameterLE (fun a => U (categoricalIndicatorVector a)) 1) (q : ClosedCategoricalParameter d) :
    statisticCovarianceMatrix (categoricalLinearStatistic U hU) (closedCategoricalLaw q) =
      rectangularOperatorMatrix U * categoricalCovariance q.val * (rectangularOperatorMatrix U).transpose := by
  have hc : centeredStatistic (categoricalLinearStatistic U hU) (closedCategoricalLaw q) =
      fun a => U (categoricalIndicatorVector a - q.val) := by
    funext a
    unfold centeredStatistic
    rw [closedCategoricalLinearStatistic_mean]
    simp only [categoricalLinearStatistic, map_sub]
  have h := secondMoment_linearMap (fun a => categoricalIndicatorVector a - q.val)
    (closedCategoricalLaw_memLp q _ 2) U
  have he := secondMoment_congr_ae
    (centeredStatistic_memLp (μ := closedCategoricalLaw q) (categoricalLinearStatistic U hU))
    ((closedCategoricalLaw_memLp q _ 2).continuousLinearMap_comp U)
    (Filter.Eventually.of_forall (congrFun hc))
  rw [h] at he
  unfold statisticCovarianceMatrix statisticCovarianceOperator
  rw [← secondMoment_score (statisticCenteredL2 (categoricalLinearStatistic U hU) (closedCategoricalLaw q))]
  change operatorMatrix r (secondMoment (centeredStatistic (categoricalLinearStatistic U hU) (closedCategoricalLaw q)) _) = _
  rw [he, operatorMatrix_rectangular_covariance, closedCategoricalIndicator_secondMoment, Matrix.mul_assoc]

/-- Uniform probabilities maximize the sampling trace, even among ambient vectors
whose coordinates are not probabilities. -/
theorem categoricalFullProbability_sampling_le (q : E d) :
    1 - ∑ a, (categoricalWeight q a)^2 ≤ (d : ℝ) / (d + 1) := by
  have hs := Finset.sum_nonneg (s := Finset.univ)
    (fun a (_ : a ∈ Finset.univ) => sq_nonneg (categoricalWeight q a - ((d : ℝ) + 1)⁻¹))
  have he : (∑ a : Option (Fin d), (categoricalWeight q a - ((d : ℝ) + 1)⁻¹)^2) =
      (∑ a, (categoricalWeight q a)^2) - 2 * ((d : ℝ) + 1)⁻¹ +
        ((d : ℝ) + 1) * (((d : ℝ) + 1)⁻¹)^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, categoricalWeight_sum, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [he] at hs
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  have hcancel : ((d : ℝ) + 1) * (((d : ℝ) + 1)⁻¹)^2 = ((d : ℝ) + 1)⁻¹ := by
    field_simp
  have hsum : (d : ℝ) / (d + 1) = 1 - ((d : ℝ) + 1)⁻¹ := by field_simp; ring
  rw [hcancel] at hs
  rw [hsum]
  linarith

theorem categoricalUniformParameter_weight (d : ℕ) (a : Option (Fin d)) :
    categoricalWeight (categoricalUniformParameter d).val a = ((d : ℝ) + 1)⁻¹ := by
  cases a with
  | some i => change 1 / ((d : ℝ) + 1) = _; exact one_div _
  | none =>
    change 1 - ∑ _ : Fin d, 1 / ((d : ℝ) + 1) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The global sampling maximum is attained at an interior point, including d=0. -/
theorem categoricalUniformParameter_sampling (d : ℕ) :
    1 - ∑ a, (categoricalWeight (categoricalUniformParameter d).val a)^2 = (d : ℝ) / (d + 1) := by
  simp only [categoricalUniformParameter_weight, Finset.sum_const, Finset.card_univ,
    Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end FormalDP
end

end

noncomputable section
open MeasureTheory Set
open scoped Topology Matrix BigOperators
namespace FormalDP
variable {d p : ℕ}

/-- Total categorical coordinates with a fixed uniform fallback outside the
open simplex. On the model domain this is exactly the identity chart. -/
def categoricalParameterAt (x : E d) : CategoricalParameter d := by
  classical
  exact if hx : x ∈ openCategoricalSimplex d then ⟨x, hx⟩ else categoricalUniformParameter d

/-- The fallback does not alter any interior probability vector. -/
@[simp] theorem categoricalParameterAt_apply (q : CategoricalParameter d) :
    categoricalParameterAt q.val = q := by
  simp [categoricalParameterAt, q.property]

/-- The total coordinate chart has identity derivative at every model point;
no regularity across the boundary is asserted. -/
theorem categoricalParameterAt_hasFDerivAt (q : CategoricalParameter d) :
    HasFDerivAt (fun x : E d => (categoricalParameterAt x).val)
      (ContinuousLinearMap.id ℝ (E d)) q.val := by
  apply (hasFDerivAt_id q.val).congr_of_eventuallyEq
  filter_upwards [(openCategoricalSimplex_isOpen d).mem_nhds q.property] with x hx
  simp [categoricalParameterAt, hx]

/-- Central differentiability and positive central masses construct an actual
interior chart that agrees with the original model in a neighborhood. No
positivity or regularity away from the center is assumed. -/
theorem categoricalCoordinates_centralChart
    {p d : ℕ} (P : E p → Measure (Option (Fin d)))
    (hP : ∀ θ, IsProbabilityMeasure (P θ)) (θ₀ : E p)
    (hp : ∀ a, P θ₀ {a} ≠ 0) (B : E p →L[ℝ] E d)
    (hB : HasFDerivAt (fun θ => categoricalCoordinates (P θ)) B θ₀) :
    HasFDerivAt (fun θ => (categoricalParameterAt (categoricalCoordinates (P θ))).val) B θ₀ ∧
      ∀ᶠ θ in 𝓝 θ₀, P θ = categoricalLaw (categoricalParameterAt (categoricalCoordinates (P θ))) := by
  classical
  letI := hP θ₀
  have h0 := categoricalCoordinates_mem (P θ₀) hp
  have hd := (categoricalParameterAt_hasFDerivAt ⟨categoricalCoordinates (P θ₀), h0⟩).comp θ₀ hB
  refine ⟨by simpa only [ContinuousLinearMap.id_comp, Function.comp_def] using hd, ?_⟩
  have he := hB.continuousAt.eventually ((openCategoricalSimplex_isOpen d).mem_nhds h0)
  filter_upwards [he] with θ hθ
  letI := hP θ
  have heq : categoricalParameterAt (categoricalCoordinates (P θ)) =
      ⟨categoricalCoordinates (P θ), hθ⟩ := by
    unfold categoricalParameterAt
    split
    · rfl
    · contradiction
  rw [heq]
  exact (categoricalLaw_coordinates (P θ) hθ).symm

/-- The actual categorical DQM experiment pulled back by a smooth probability
map. The law and score come from the existing categorical model. -/
def categoricalSubmodelDQM (q : E p → CategoricalParameter d)
    {U : Set (E p)} (hU : IsOpen U) (hq : ContDiffOn ℝ 1 (fun θ => (q θ).val) U) :
    DQMDensityModel (Measure.count : Measure (Option (Fin d))) U :=
  (categoricalDQM d).submodel (fun θ => (q θ).val) (fun θ _ => (q θ).property)
    (fun θ => fderiv ℝ (fun θ => (q θ).val) θ.val)
    (fun θ => ((hq.contDiffAt (hU.mem_nhds θ.property)).differentiableAt (by norm_num)).hasFDerivAt) hU

theorem categoricalSubmodelDQM_law (q : E p → CategoricalParameter d)
    {U : Set (E p)} (hU : IsOpen U) (hq : ContDiffOn ℝ 1 (fun θ => (q θ).val) U) (θ : U) :
    Measure.count.withDensity (fun a => (categoricalSubmodelDQM q hU hq).density θ.val a) =
      categoricalLaw (q θ) := rfl

/-- Actual submodel Fisher information equals the full probability-derivative
formula used by the efficient readout. No supplied information identity. -/
theorem categoricalSubmodelDQM_fisher (q : E p → CategoricalParameter d)
    {U : Set (E p)} (hU : IsOpen U) (hq : ContDiffOn ℝ 1 (fun θ => (q θ).val) U) (θ : U) :
    operatorMatrix p (fisherInformation ((categoricalSubmodelDQM q hU hq).score θ)) =
      finiteProbabilityInformation (categoricalWeight (q θ).val)
        (categoricalBaselineMatrix d * rectangularOperatorMatrix (fderiv ℝ (fun t => (q t).val) θ.val)) := by
  rw [categoricalProbabilityInformation_eq]
  unfold categoricalSubmodelDQM
  rw [DQMDensityModel.submodel_fisher, operatorMatrix_rectangular_congruence, categoricalDQM_fisher]

/-- Full rank of the probability derivative gives positive actual Fisher
information, without a new model-side positivity assumption. -/
theorem categoricalSubmodelDQM_fisher_posDef (q : E p → CategoricalParameter d)
    {U : Set (E p)} (hU : IsOpen U) (hq : ContDiffOn ℝ 1 (fun θ => (q θ).val) U) (θ : U)
    (hB : Function.Injective (fderiv ℝ (fun t => (q t).val) θ.val)) :
    PositiveDefinite (fisherInformation ((categoricalSubmodelDQM q hU hq).score θ)) := by
  apply (operatorMatrix_posDef_iff _).mp
  rw [categoricalSubmodelDQM_fisher, categoricalProbabilityInformation_eq]
  let B := fderiv ℝ (fun t => (q t).val) θ.val
  have hi : Function.Injective (rectangularOperatorMatrix B).mulVec := by
    intro x y hxy
    have he : B (WithLp.toLp 2 x) = B (WithLp.toLp 2 y) := by
      apply WithLp.ofLp_injective 2
      simpa only [← rectangularOperatorMatrix_mulVec, WithLp.ofLp_toLp] using hxy
    exact congrArg WithLp.ofLp (hB he)
  simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (categoricalPrecision_posDef (q θ).val (q θ).property.1 (q θ).property.2).conjTranspose_mul_mul_same hi

/-- The pulled-back density is C¹ in L¹ on its original open domain. -/
theorem categoricalSubmodelDQM_densityL1_contDiff (q : E p → CategoricalParameter d)
    {U : Set (E p)} (hU : IsOpen U) (hq : ContDiffOn ℝ 1 (fun θ => (q θ).val) U) :
    ContDiffOn ℝ 1 (categoricalSubmodelDQM q hU hq).densityL1Map U := by
  have he (θ : U) : (categoricalSubmodelDQM q hU hq).densityL1Map θ.val =
      (categoricalDQM d).densityL1Map (q θ).val := by
    apply Lp.ext
    filter_upwards [(categoricalSubmodelDQM q hU hq).densityL1Map_coe θ,
      (categoricalDQM d).densityL1Map_coe (q θ)] with a ha hb
    rw [ha, hb]
    rfl
  exact ((categoricalDQM_densityL1_contDiff 1).comp hq (fun θ _ => (q θ).property)).congr
    (fun θ hθ => he ⟨θ, hθ⟩)

end FormalDP
end

/-! Only-center differentiable categorical models and their exact singleton
partition for `lem:finite-alphabet-sampling-attainment` and
`eq:finite-fisher-endpoint`. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix
namespace FormalDP

variable {p d : ℕ} (q : E p → CategoricalParameter d)
  {U : Set (E p)} (hU : IsOpen U) (θ₀ : E p) (hθ₀ : θ₀ ∈ U)
  (B : E p →L[ℝ] E d) (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)

/-- Actual categorical DQM under only center differentiability of its probability
map, as required in the finite-alphabet sampling endpoint. -/
def categoricalCentralSubmodelDQM :
    CentralDQMDensityModel (Measure.count : Measure (Option (Fin d))) U :=
  (categoricalDQM d).centralSubmodel (fun θ => (q θ).val) (fun θ _ => (q θ).property)
    θ₀ hθ₀ B hq hU

/-- Every sampling law is exactly the original categorical law. -/
theorem categoricalCentralSubmodelDQM_law (θ : U) :
    Measure.count.withDensity
      (fun a => (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).density θ.val a) =
      categoricalLaw (q θ) := rfl

/-- Its actual Fisher matrix uses all categories, including the baseline. -/
theorem categoricalCentralSubmodelDQM_fisher :
    operatorMatrix p (fisherInformation (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score) =
      finiteProbabilityInformation (categoricalWeight (q θ₀).val)
        (categoricalBaselineMatrix d * rectangularOperatorMatrix B) := by
  rw [categoricalProbabilityInformation_eq]
  unfold categoricalCentralSubmodelDQM
  rw [DQMDensityModel.centralSubmodel_fisher, operatorMatrix_rectangular_congruence,
    categoricalDQM_fisher]

/-- Full rank of the actual center derivative supplies positive Fisher. -/
theorem categoricalCentralSubmodelDQM_fisher_posDef (hB : Function.Injective B) :
    PositiveDefinite (fisherInformation (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score) := by
  apply (operatorMatrix_posDef_iff _).mp
  rw [categoricalCentralSubmodelDQM_fisher, categoricalProbabilityInformation_eq]
  have hi : Function.Injective (rectangularOperatorMatrix B).mulVec := by
    intro x y hxy
    have he : B (WithLp.toLp 2 x) = B (WithLp.toLp 2 y) := by
      apply WithLp.ofLp_injective 2
      simpa only [← rectangularOperatorMatrix_mulVec, WithLp.ofLp_toLp] using hxy
    exact congrArg WithLp.ofLp (hB he)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (categoricalPrecision_posDef (q θ₀).val (q θ₀).property.1
      (q θ₀).property.2).conjTranspose_mul_mul_same hi

/-- The full probability derivative equals mass times the actual directional
score, pointwise at every category. -/
theorem categoricalCentralSubmodelDQM_weight_score (h : E p) (a : Option (Fin d)) :
    categoricalWeight (q θ₀).val a *
      ⟪(categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score.toFun a, h⟫ =
      ((categoricalBaselineMatrix d * rectangularOperatorMatrix B) *ᵥ h.ofLp) a := by
  change categoricalWeight (q θ₀).val a *
    ⟪B.adjoint (categoricalScoreVector (q θ₀) a), h⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left, ← categoricalWeightDerivative_score,
    ← Matrix.mulVec_mulVec, rectangularOperatorMatrix_mulVec, categoricalBaselineMatrix_mulVec]
  cases a <;> simp [categoricalWeightDerivative]

/-- The original score half-L¹ norm is exactly the full count derivative
half-L¹ norm; no norm-equivalence factor is introduced. -/
theorem categoricalCentralSubmodelDQM_score_halfNorm (h : E p) :
    (∫ a, |⟪(categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score.toFun a, h⟫|
      ∂categoricalLaw (q θ₀)) / 2 =
      (∑ a, |((categoricalBaselineMatrix d * rectangularOperatorMatrix B) *ᵥ h.ofLp) a|) / 2 := by
  rw [categoricalLaw_integral]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_eq_mul, ← abs_of_pos (categoricalWeight_pos (q θ₀) a), ← abs_mul]
  rw [categoricalCentralSubmodelDQM_weight_score]

/-- The singleton partition of the actual categorical model recovers its
full probability derivative, including the baseline row. -/
theorem categoricalCentralSubmodelDQM_partition_score :
    finitePartitionScoreMatrix (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score id =
      categoricalBaselineMatrix d * rectangularOperatorMatrix B := by
  classical
  ext a i
  have hw := categoricalCentralSubmodelDQM_weight_score q hU θ₀ hθ₀ B hq
    (EuclideanSpace.basisFun (Fin p) ℝ i) a
  simp [EuclideanSpace.basisFun_apply,
    PiLp.inner_apply, Matrix.mulVec, dotProduct] at hw
  change (∫ x in id ⁻¹' {a},
    (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score.toFun x ∂categoricalLaw (q θ₀)) i = _
  rw [Set.preimage_id, integral_singleton]
  simpa only [PiLp.smul_apply, smul_eq_mul, Measure.real,
    categoricalLaw_singleton, ENNReal.toReal_ofReal (categoricalWeight_pos (q θ₀) a).le] using hw

/-- Information is unchanged by the identity observation, with the exact
full-coordinate matrix used in the sampling construction. -/
theorem categoricalCentralSubmodelDQM_partition_information :
    finitePartitionInformationMatrix (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score id =
      finiteProbabilityInformation (categoricalWeight (q θ₀).val)
        (categoricalBaselineMatrix d * rectangularOperatorMatrix B) := by
  classical
  unfold finitePartitionInformationMatrix finiteProbabilityInformation
  rw [categoricalCentralSubmodelDQM_partition_score]
  have he : (fun a => ((categoricalLaw (q θ₀)).real (id ⁻¹' {a}))⁻¹) =
      (fun a => (categoricalWeight (q θ₀).val a)⁻¹) := by
    funext a
    simp [Measure.real, categoricalLaw_singleton, (categoricalWeight_pos (q θ₀) a).le]
  have hlaw : (Measure.count.withDensity fun x =>
      (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).density
        (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).center x) = categoricalLaw (q θ₀) := rfl
  rw [hlaw, he]
  simp only [Matrix.diagonal]

/-- The fixed singleton-partition influence readout is precisely the original
T_* = J I₀⁻¹ Bᵀ diag(π₀)⁻¹, without an information approximation. -/
theorem categoricalCentralSubmodelDQM_partition_readout {m : ℕ}
    (J : Matrix (Fin m) (Fin p) ℝ) :
    finitePartitionReadout (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score id J =
      finiteProbabilityReadout (categoricalWeight (q θ₀).val)
        (categoricalBaselineMatrix d * rectangularOperatorMatrix B) J := by
  classical
  unfold finitePartitionReadout finiteProbabilityReadout
  rw [categoricalCentralSubmodelDQM_partition_information,
    categoricalCentralSubmodelDQM_partition_score]
  have he : (fun a => ((categoricalLaw (q θ₀)).real (id ⁻¹' {a}))⁻¹) =
      (fun a => (categoricalWeight (q θ₀).val a)⁻¹) := by
    funext a
    simp [Measure.real, categoricalLaw_singleton, (categoricalWeight_pos (q θ₀) a).le]
  have hlaw : (Measure.count.withDensity fun x =>
      (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).density
        (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).center x) = categoricalLaw (q θ₀) := rfl
  rw [hlaw, he]
  simp only [Matrix.diagonal]
end FormalDP

end
