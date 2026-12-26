import FormalDP.Statistics.Scores.Covariance
import FormalDP.Statistics.Models.ProductBernoulli
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# Statistics / Models / BoundedMean

Laws on a closed box and their endpoint submodels describe the bounded mean problem.
-/

section

/-! All probability distributions on a closed coordinate box. The observation
space enforces the support restriction on every input, including null inputs. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace FormalDP
variable {p : ℕ} {l r : ℝ}

/-- One bounded vector observation; no independence between its coordinates is imposed. -/
abbrev MeanBox (p : ℕ) (l r : ℝ) := {x : E p // ∀ i, x i ∈ Set.Icc l r}

/-- The parameter class consists of all probability laws on the box. -/
abbrev BoundedMeanLaw (p : ℕ) (l r : ℝ) := ProbabilityMeasure (MeanBox p l r)

/-- Actual vector mean of the distribution. -/
def boundedMean (P : BoundedMeanLaw p l r) : E p := ∫ x, x.val ∂(P : Measure (MeanBox p l r))

/-- Squared diameter bound in the Euclidean norm. -/
theorem meanBox_dist_sq_le (x y : MeanBox p l r) :
    ‖x.val - y.val‖^2 ≤ (p : ℝ) * (r - l)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin p, (r - l)^2 := by
      apply Finset.sum_le_sum
      intro i _
      change (x.val i - y.val i)^2 ≤ _
      have hx := x.property i
      have hy := y.property i
      have ha : |x.val i - y.val i| ≤ r - l := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      nlinarith [sq_le_sq₀ (abs_nonneg (x.val i - y.val i)) (by linarith [hx.1, hx.2] : 0 ≤ r - l) |>.mpr ha, sq_abs (x.val i - y.val i)]
    _ = _ := by simp

/-- A strictly positive scale also in dimension zero; it is sqrt(p)*(r-l) for p>0. -/
def meanBoxScale (p : ℕ) (l r : ℝ) : ℝ := Real.sqrt (max 1 (p : ℝ)) * (r - l)

theorem meanBoxScale_pos (hlr : l < r) : 0 < meanBoxScale p l r := by
  apply mul_pos _ (sub_pos.mpr hlr)
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem meanBoxScale_sq : (meanBoxScale p l r)^2 = max 1 (p : ℝ) * (r - l)^2 := by
  rw [meanBoxScale, mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]

theorem meanBoxScale_dimension_sq : (p : ℝ) * (meanBoxScale p l r)^2 = (p : ℝ)^2 * (r - l)^2 := by
  rw [meanBoxScale_sq]
  cases p with
  | zero => simp
  | succ p => rw [max_eq_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))]; ring

/-- The normalized raw observation is a globally diameter-one statistic. -/
def boundedMeanStatistic (p : ℕ) (l r : ℝ) (hlr : l < r) : UnitDiameterStatistic (MeanBox p l r) (E p) where
  toFun x := (meanBoxScale p l r)⁻¹ • x.val
  measurable_toFun := by exact (measurable_subtypeVal : Measurable (fun x : MeanBox p l r => x.val)).const_smul ((meanBoxScale p l r)⁻¹)
  diameter_le x y := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (meanBoxScale_pos hlr).le)]
    have hs : ‖x.val - y.val‖ ≤ meanBoxScale p l r := by
      apply (sq_le_sq₀ (norm_nonneg _) (meanBoxScale_pos hlr).le).mp
      exact (meanBox_dist_sq_le x y).trans (by
        rw [meanBoxScale_sq]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    calc
      _ ≤ (meanBoxScale p l r)⁻¹ * meanBoxScale p l r :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (meanBoxScale_pos hlr).le)
      _ = 1 := inv_mul_cancel₀ (meanBoxScale_pos hlr).ne'

/-- Boundedness supplies all moments of the actual raw observation. -/
theorem boundedMean_memLp (P : BoundedMeanLaw p l r) (hlr : l < r) (s : ℝ≥0∞) :
    MemLp (fun x : MeanBox p l r => x.val) s (P : Measure (MeanBox p l r)) := by
  have hh := ((boundedMeanStatistic p l r hlr).memLp (P : Measure (MeanBox p l r)) s).const_smul
    (meanBoxScale p l r)
  change MemLp (fun x : MeanBox p l r => meanBoxScale p l r • ((meanBoxScale p l r)⁻¹ • x.val)) s (P : Measure (MeanBox p l r)) at hh
  simpa only [smul_smul, mul_inv_cancel₀ (meanBoxScale_pos hlr).ne', one_smul] using hh

/-- Scaling commutes with the actual mean, not just a formal target vector. -/
theorem boundedMeanStatistic_mean (P : BoundedMeanLaw p l r) (hlr : l < r) :
    (∫ x, (boundedMeanStatistic p l r hlr).toFun x ∂(P : Measure (MeanBox p l r))) =
      (meanBoxScale p l r)⁻¹ • boundedMean P := by
  exact integral_smul _ _

/-- The exact sampling trace is a sum of marginal variances; no independence is used. -/
theorem boundedMeanStatistic_trace (P : BoundedMeanLaw p l r) (hlr : l < r) :
    Matrix.trace (statisticCovarianceMatrix (boundedMeanStatistic p l r hlr)
      (P : Measure (MeanBox p l r))) =
      ((meanBoxScale p l r)⁻¹)^2 * ∑ i : Fin p, variance (fun x : MeanBox p l r => x.val i) (P : Measure (MeanBox p l r)) := by
  unfold Matrix.trace Matrix.diag statisticCovarianceMatrix
  simp only [operatorMatrix_apply, statisticCovariance_quadratic_eq_variance,
    EuclideanSpace.inner_basisFun_real]
  simp only [boundedMeanStatistic, PiLp.smul_apply, smul_eq_mul, variance_const_mul]
  exact (Finset.mul_sum _ _ _).symm

/-- Popoviciu's bound applied marginally gives the sharp hypercube sampling bound. -/
theorem boundedMean_sampling_le (P : BoundedMeanLaw p l r) :
    (∑ i : Fin p, variance (fun x : MeanBox p l r => x.val i) (P : Measure (MeanBox p l r))) ≤
      (p : ℝ) * (r - l)^2 / 4 := by
  calc
    _ ≤ ∑ _ : Fin p, ((r - l) / 2)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply variance_le_sq_of_bounded (Filter.Eventually.of_forall fun x => x.property i)
      exact ((by fun_prop : Measurable (fun x : MeanBox p l r => x.val i))).aemeasurable
    _ = _ := by simp; ring

end FormalDP
end

end

section

/-! Endpoint distributions inside the full hypercube probability class. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace FormalDP
variable {p : ℕ} {l r : ℝ}

/-- Two opposite corners, for sharp sampling bounds and scalar submodels. -/
def meanBoxEndpoint (p : ℕ) (l r : ℝ) (hlr : l ≤ r) (a : Option (Fin 1)) : MeanBox p l r :=
  ⟨WithLp.toLp 2 (fun _ => a.elim l (fun _ => r)), by
    intro i
    cases a <;> simp only [Option.elim_none, Option.elim_some]
    · exact ⟨le_rfl, hlr⟩
    · exact ⟨hlr, le_rfl⟩⟩

/-- Push the actual Bernoulli law to the opposite box corners. -/
def boundedMeanEndpointLaw (p : ℕ) (l r : ℝ) (hlr : l ≤ r) (q : ClosedCategoricalParameter 1) :
    BoundedMeanLaw p l r := by
  let μ := (closedCategoricalLaw q).map (meanBoxEndpoint p l r hlr)
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  exact ⟨μ, inferInstance⟩

/-- Actual integrals in the endpoint submodel retain both masses. -/
theorem boundedMeanEndpointLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hlr : l ≤ r) (q : ClosedCategoricalParameter 1) (f : MeanBox p l r → F) (hf : StronglyMeasurable f) :
    (∫ x, f x ∂(boundedMeanEndpointLaw p l r hlr q : Measure (MeanBox p l r))) =
      (1 - q.val 0) • f (meanBoxEndpoint p l r hlr none) +
        q.val 0 • f (meanBoxEndpoint p l r hlr (some 0)) := by
  change (∫ x, f x ∂(closedCategoricalLaw q).map (meanBoxEndpoint p l r hlr)) = _
  rw [integral_map (measurable_of_finite _).aemeasurable hf.aestronglyMeasurable, closedCategoricalLaw_integral]
  simp [Fintype.sum_option, categoricalWeight]

/-- The actual affine target in the endpoint Bernoulli submodel. -/
theorem boundedMeanEndpointLaw_mean (hlr : l ≤ r) (q : ClosedCategoricalParameter 1) :
    boundedMean (boundedMeanEndpointLaw p l r hlr q) =
      WithLp.toLp 2 (fun _ : Fin p => l + (r - l) * q.val 0) := by
  rw [boundedMean, boundedMeanEndpointLaw_integral hlr q _
    (measurable_subtypeVal.stronglyMeasurable)]
  ext i
  simp only [meanBoxEndpoint, PiLp.add_apply, PiLp.smul_apply,
    Option.elim_none, Option.elim_some, smul_eq_mul]
  ring

/-- The actual marginal variance is Delta^2*q*(1-q), with no p>0 premise. -/
theorem boundedMeanEndpointLaw_variance (hlr : l < r) (q : ClosedCategoricalParameter 1) (i : Fin p) :
    variance (fun x : MeanBox p l r => x.val i)
      (boundedMeanEndpointLaw p l r hlr.le q : Measure (MeanBox p l r)) =
      (r - l)^2 * q.val 0 * (1 - q.val 0) := by
  have hf : MemLp (fun x : MeanBox p l r => x.val i) 2
      (boundedMeanEndpointLaw p l r hlr.le q : Measure (MeanBox p l r)) := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      (boundedMean_memLp (boundedMeanEndpointLaw p l r hlr.le q) hlr 2).inner_const
        (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ i)
  have hm : StronglyMeasurable (fun x : MeanBox p l r => x.val i) :=
    (by fun_prop : Measurable (fun x : MeanBox p l r => x.val i)).stronglyMeasurable
  rw [variance_eq_sub hf, boundedMeanEndpointLaw_integral hlr.le q _ (hm.pow 2),
    boundedMeanEndpointLaw_integral hlr.le q _ hm]
  simp only [meanBoxEndpoint, Pi.pow_apply, WithLp.ofLp_toLp, Option.elim_none, Option.elim_some, smul_eq_mul]
  ring

/-- A single two-corner law attains all p marginal Popoviciu bounds simultaneously. -/
theorem boundedMeanEndpointLaw_sampling_max (hlr : l < r) :
    (∑ i : Fin p, variance (fun x : MeanBox p l r => x.val i)
      (boundedMeanEndpointLaw p l r hlr.le (CategoricalParameter.toClosed (categoricalUniformParameter 1)) : Measure (MeanBox p l r))) =
      (p : ℝ) * (r - l)^2 / 4 := by
  simp only [boundedMeanEndpointLaw_variance hlr, CategoricalParameter.toClosed, categoricalUniformParameter, Nat.cast_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end FormalDP
end

end

noncomputable section
open MeasureTheory
namespace FormalDP
variable {p : ℕ} {l r : ℝ}

/-- All 2^p coordinatewise endpoint vectors, rather than two opposite corners. -/
def meanBoxProductEndpoint (p : ℕ) (l r : ℝ) (hlr : l ≤ r) (y : Fin p → Bool) :
    MeanBox p l r :=
  ⟨WithLp.toLp 2 (fun i => if y i then r else l), fun i => by
    change (if y i then r else l) ∈ Set.Icc l r
    cases y i <;> simp [hlr]⟩

theorem meanBoxProductEndpoint_injective (hlr : l < r) :
    Function.Injective (meanBoxProductEndpoint p l r hlr.le) := by
  intro x y h
  funext i
  have hi := congrArg (fun z : MeanBox p l r => z.val i) h
  change (if x i then r else l) = (if y i then r else l) at hi
  cases hx : x i <;> cases hy : y i <;> simp_all <;> linarith

/-- The actual product endpoint submodel belongs to the full box distribution class. -/
def boundedMeanProductLaw (p : ℕ) (l r : ℝ) (hlr : l ≤ r)
    (q : ProductBernoulliParameter p) : BoundedMeanLaw p l r :=
  ⟨(productBernoulliLaw q).map (meanBoxProductEndpoint p l r hlr),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

/-- The target map of the product endpoint submodel in ambient parameter coordinates. -/
def meanBoxMeanMap (p : ℕ) (l r : ℝ) (q : E p) : E p :=
  WithLp.toLp 2 (fun _ => l) + (r - l) • q

theorem boundedMeanProductLaw_mean (hlr : l ≤ r) (q : ProductBernoulliParameter p) :
    boundedMean (boundedMeanProductLaw p l r hlr q) = meanBoxMeanMap p l r q.val := by
  change (∫ x : MeanBox p l r, x.val ∂(productBernoulliLaw q).map
    (meanBoxProductEndpoint p l r hlr)) = _
  rw [integral_map (measurable_of_finite _).aemeasurable
    measurable_subtypeVal.aestronglyMeasurable]
  ext i
  rw [productBernoulliLaw_integral_apply]
  change (∫ y, (if y i then r else l) ∂productBernoulliLaw q) = l + (r - l) * q.val i
  rw [productBernoulliLaw_integral_coordinate q i (fun b => if b then r else l)]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

theorem meanBoxMeanMap_hasFDerivAt (q : E p) :
    HasFDerivAt (meanBoxMeanMap p l r) ((r - l) • ContinuousLinearMap.id ℝ (E p)) q := by
  exact ((hasFDerivAt_id q).const_smul (r - l)).const_add _

end FormalDP
end
