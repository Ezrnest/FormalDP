import FormalDP.Statistics.Models.FeatureRegression

/-!
# Finite orthonormal systems in regression

Retain a measurable representative for point evaluations. Loss is measured
in the real Hilbert space of square integrable functions modulo a.e. equality.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP

structure RegressionFunction {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  eval : X → ℝ
  measurable : Measurable eval
  memLp : MemLp eval 2 μ

structure OrthonormalFeatures {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℕ) where
  v : X → E p
  measurable : Measurable v
  memLp : MemLp v 2 μ
  orthonormal : ∀ i j, (∫ x, v x i * v x j ∂μ) = if i = j then 1 else 0

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}

def RegressionFunction.toLp (f : RegressionFunction μ) : Lp ℝ 2 μ := f.memLp.toLp f.eval

namespace OrthonormalFeatures
variable (V : OrthonormalFeatures μ p)

def regression (θ : E p) : RegressionFunction μ where
  eval := FeatureRegression.model V.v θ
  measurable := FeatureRegression.model_measurable V.v V.measurable θ
  memLp := V.memLp.inner_const (𝕜 := ℝ) θ

def synthesis : E p →L[ℝ] Lp ℝ 2 μ := l2DirectionOperator V.v V.memLp

theorem toLp_regression (θ : E p) : (V.regression θ).toLp = V.synthesis θ := rfl

theorem moment : secondMoment V.v V.memLp = ContinuousLinearMap.id ℝ (E p) := by
  apply (operatorMatrix p).injective
  rw [show operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 from LinearMap.toMatrix_id _]
  ext i j
  rw [secondMoment_matrix_apply, V.orthonormal, Matrix.one_apply]

theorem leftInverse : Function.LeftInverse V.synthesis.adjoint V.synthesis := by
  intro x
  exact congrArg (fun A : E p →L[ℝ] E p => A x) V.moment

theorem energy (θ : E p) : (∫ x, ⟪V.v x,θ⟫^2 ∂μ) = ‖θ‖^2 := by
  rw [← secondMoment_quadratic V.v V.memLp, V.moment, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]

theorem norm_synthesis (θ : E p) : ‖V.synthesis θ‖ = ‖θ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [synthesis, l2DirectionOperator_norm_sq, V.energy]

theorem loss (θ : E p) (g : Lp ℝ 2 μ) :
    ‖V.synthesis.adjoint g - θ‖ ≤ ‖g - (V.regression θ).toLp‖ := by
  have h : ‖V.synthesis.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [V.norm_synthesis, one_mul]
  have he := V.synthesis.adjoint.le_of_opNorm_le h (g - V.synthesis θ)
  rwa [map_sub, V.leftInverse θ, one_mul] at he

variable {P : Measure X} {c : ℝ} (hP : P ≤ ENNReal.ofReal c • μ)

theorem design_memLp (hP : P ≤ ENNReal.ofReal c • μ) : MemLp V.v 2 P :=
  (V.memLp.smul_measure ENNReal.ofReal_ne_top).mono_measure hP

include hP in
theorem design_bound (hc : 0 ≤ c) : designMoment (P.map V.v) ≤ c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  let J := secondMoment V.v (V.design_memLp hP)
  have he : designMoment (P.map V.v) = operatorMatrix p J := by
    ext i j
    unfold J
    rw [secondMoment_matrix_apply]
    exact integral_map V.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : E p => x i * x j) (P.map V.v) from
        (by fun_prop : Measurable (fun x : E p => x i * x j)).aestronglyMeasurable)
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  rw [he, ← hid, ← map_smul, ← sub_nonneg, ← map_sub, Matrix.nonneg_iff_posSemidef,
      operatorMatrix_posSemidef_iff]
  constructor
  · simp [J, secondMoment_selfAdjoint]
  intro θ
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg]
  have hi := ((V.memLp.inner_const (𝕜 := ℝ) θ).smul_measure
    (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top).integrable_sq
  have h := integral_mono_measure hP (Filter.Eventually.of_forall fun x => sq_nonneg _) hi
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, V.energy, smul_eq_mul] at h
  unfold J
  rwa [secondMoment_quadratic]

end OrthonormalFeatures
end FormalDP
