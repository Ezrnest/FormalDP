import FormalDP.Statistics.Models.Categorical.CountLimits
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# Categorical Gaussian states on the closed simplex

Zero-mass and unused categories have a singular, but well-defined, Gaussian
count covariance. These states are defined on the closed simplex and transform
with categorical relabeling or merging. No privacy or asymptotic risk claim is
part of this statistical coordinate module.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace

namespace FormalDP
variable {d e : ℕ}

/-- The free-coordinate count covariance, allowing zero-mass categories. -/
def closedCategoricalCovarianceOperator (q : ClosedCategoricalParameter d) : E d →L[ℝ] E d :=
  (operatorMatrix d).symm (categoricalCovariance q.val)

theorem closedCategoricalCovarianceOperator_eq_secondMoment (q : ClosedCategoricalParameter d) :
    closedCategoricalCovarianceOperator q =
      secondMoment (fun a => categoricalIndicatorVector a - q.val)
        (closedCategoricalLaw_memLp q _ 2) := by
  apply (operatorMatrix d).injective
  rw [closedCategoricalIndicator_secondMoment]
  exact (operatorMatrix d).apply_symm_apply _

theorem closedCategoricalCovarianceOperator_quadratic (q : ClosedCategoricalParameter d) (t : E d) :
    ⟪t, closedCategoricalCovarianceOperator q t⟫ =
      ∫ a, ⟪t, categoricalIndicatorVector a - q.val⟫ ^ 2 ∂closedCategoricalLaw q := by
  rw [closedCategoricalCovarianceOperator_eq_secondMoment, secondMoment_quadratic]
  simp only [real_inner_comm]

theorem closedCategoricalCovarianceOperator_exists_factor (q : ClosedCategoricalParameter d) :
    ∃ A : E d →L[ℝ] E d,
      ∀ t, ‖A.adjoint t‖ ^ 2 = ⟪t, closedCategoricalCovarianceOperator q t⟫ := by
  have hpsd : PositiveSemidefinite (closedCategoricalCovarianceOperator q) := by
    rw [closedCategoricalCovarianceOperator_eq_secondMoment]
    exact secondMoment_positiveSemidefinite _ _
  obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hpsd
  refine ⟨B.adjoint, fun t => ?_⟩
  rw [← hB, gram_inner, real_inner_self_eq_norm_sq]
  simp only [ContinuousLinearMap.adjoint_adjoint]

def closedCategoricalCovarianceFactor (q : ClosedCategoricalParameter d) : E d →L[ℝ] E d :=
  Classical.choose (closedCategoricalCovarianceOperator_exists_factor q)

theorem closedCategoricalCovarianceFactor_spec (q : ClosedCategoricalParameter d) (t : E d) :
    ‖(closedCategoricalCovarianceFactor q).adjoint t‖ ^ 2 =
      ⟪t, closedCategoricalCovarianceOperator q t⟫ :=
  Classical.choose_spec (closedCategoricalCovarianceOperator_exists_factor q) t

/-- The centered Gaussian with the actual count covariance on every face of
the closed probability simplex, including vertices and dimension zero. -/
def closedCategoricalGaussian (q : ClosedCategoricalParameter d) : ProbabilityMeasure (E d) :=
  translatedCategoricalGaussianLaw (closedCategoricalCovarianceFactor q) 0

theorem charFun_closedCategoricalGaussian (q : ClosedCategoricalParameter d) (t : E d) :
    charFun (closedCategoricalGaussian q : Measure (E d)) t =
      Complex.exp (- (⟪t, closedCategoricalCovarianceOperator q t⟫ : ℝ) / 2) := by
  rw [closedCategoricalGaussian, translatedCategoricalGaussianLaw_coe]
  simp only [zero_add, Measure.map_id']
  have he : charFun ((stdGaussian (E d)).map (closedCategoricalCovarianceFactor q)) t =
      charFun (stdGaussian (E d)) ((closedCategoricalCovarianceFactor q).adjoint t) := by
    rw [charFun_apply, charFun_apply,
      integral_map (closedCategoricalCovarianceFactor q).measurable.aemeasurable (by fun_prop)]
    simp only [← ContinuousLinearMap.adjoint_inner_right]
  rw [he, charFun_stdGaussian, ← Complex.ofReal_pow, closedCategoricalCovarianceFactor_spec]

/-- The closed-simplex state agrees exactly with the existing interior state;
the choice of covariance factor has no effect on the probability law. -/
theorem closedCategoricalGaussian_interior (q : CategoricalParameter d) :
    (closedCategoricalGaussian (CategoricalParameter.toClosed q) : Measure (E d)) =
      (translatedCategoricalGaussianLaw (categoricalCountCovarianceFactor q) 0 : Measure (E d)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_closedCategoricalGaussian, charFun_categoricalCountGaussian]
  rfl

/-- Gaussian transport is determined by the count covariance quadratic form,
even when either covariance is singular or dimensions differ. -/
theorem closedCategoricalGaussian_map_of_covariance
    (q : ClosedCategoricalParameter d) (r : ClosedCategoricalParameter e)
    (L : E d →L[ℝ] E e)
    (hcov : ∀ t, ⟪L.adjoint t, closedCategoricalCovarianceOperator q (L.adjoint t)⟫ =
      ⟪t, closedCategoricalCovarianceOperator r t⟫) :
    (closedCategoricalGaussian q : Measure (E d)).map L = closedCategoricalGaussian r := by
  apply Measure.ext_of_charFun
  funext t
  have he : charFun ((closedCategoricalGaussian q : Measure (E d)).map L) t =
      charFun (closedCategoricalGaussian q : Measure (E d)) (L.adjoint t) := by
    rw [charFun_apply, charFun_apply, integral_map L.measurable.aemeasurable (by fun_prop)]
    simp only [← ContinuousLinearMap.adjoint_inner_right]
  rw [he, charFun_closedCategoricalGaussian, charFun_closedCategoricalGaussian, hcov]

/-- The linear map on free centered coordinates induced by a map of labels.
The baseline column is included through the subtraction in every column. -/
def categoricalCellMapCore (f : Option (Fin d) → Option (Fin e)) : E d →ₗ[ℝ] E e where
  toFun x := ∑ i, x i • (categoricalIndicatorVector (f (some i)) - categoricalIndicatorVector (f none))
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

def categoricalCellMap (f : Option (Fin d) → Option (Fin e)) : E d →L[ℝ] E e :=
  (categoricalCellMapCore f).toContinuousLinearMap

theorem categoricalCellMap_apply (f : Option (Fin d) → Option (Fin e)) (x : E d) :
    categoricalCellMap f x =
      ∑ i, x i • (categoricalIndicatorVector (f (some i)) - categoricalIndicatorVector (f none)) := rfl

theorem categoricalCellMap_indicator (f : Option (Fin d) → Option (Fin e)) (a : Option (Fin d)) :
    categoricalCellMap f (categoricalIndicatorVector a) =
      categoricalIndicatorVector (f a) - categoricalIndicatorVector (f none) := by
  rw [categoricalCellMap_apply]
  cases a with
  | none => simp [categoricalIndicatorVector, categoricalIndicator]
  | some j => simp [categoricalIndicatorVector, categoricalIndicator]

/-- The affine relation between probability parameters under a label map. -/
theorem categoricalCellMap_mean (q : ClosedCategoricalParameter d) (r : ClosedCategoricalParameter e)
    (f : Option (Fin d) → Option (Fin e)) (hf : (closedCategoricalLaw q).map f = closedCategoricalLaw r) :
    categoricalCellMap f q.val = r.val - categoricalIndicatorVector (f none) := by
  have hmean : (∫ a, categoricalIndicatorVector (f a) ∂closedCategoricalLaw q) = r.val := by
    rw [← integral_map (measurable_of_finite f).aemeasurable (by fun_prop), hf,
      closedCategoricalIndicatorVector_mean]
  rw [← closedCategoricalIndicatorVector_mean q]
  rw [← (categoricalCellMap f).integral_comp_comm
    ((closedCategoricalLaw_memLp q categoricalIndicatorVector 1).integrable le_rfl)]
  simp_rw [categoricalCellMap_indicator]
  rw [integral_sub ((closedCategoricalLaw_memLp q _ 1).integrable le_rfl) (integrable_const _),
    hmean, integral_const, probReal_univ, one_smul]

theorem categoricalCellMap_centered (q : ClosedCategoricalParameter d) (r : ClosedCategoricalParameter e)
    (f : Option (Fin d) → Option (Fin e)) (hf : (closedCategoricalLaw q).map f = closedCategoricalLaw r)
    (a : Option (Fin d)) :
    categoricalCellMap f (categoricalIndicatorVector a - q.val) =
      categoricalIndicatorVector (f a) - r.val := by
  rw [map_sub, categoricalCellMap_indicator, categoricalCellMap_mean q r f hf]
  abel

/-- A categorical label map transports the Gaussian count state with exactly
the same centered linear map; no positive cell masses are required. -/
theorem closedCategoricalGaussian_map_cells (q : ClosedCategoricalParameter d)
    (r : ClosedCategoricalParameter e) (f : Option (Fin d) → Option (Fin e))
    (hf : (closedCategoricalLaw q).map f = closedCategoricalLaw r) :
    (closedCategoricalGaussian q : Measure (E d)).map (categoricalCellMap f) =
      closedCategoricalGaussian r := by
  apply closedCategoricalGaussian_map_of_covariance
  intro t
  rw [closedCategoricalCovarianceOperator_quadratic, closedCategoricalCovarianceOperator_quadratic]
  simp_rw [ContinuousLinearMap.adjoint_inner_left, categoricalCellMap_centered q r f hf]
  rw [← hf, integral_map (measurable_of_finite f).aemeasurable (by fun_prop)]

end FormalDP
