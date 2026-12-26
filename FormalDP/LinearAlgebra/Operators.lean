import FormalDP.LinearAlgebra.Euclidean
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Center
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# LinearAlgebra / Operators

Euclidean operators are represented by matrices to control Gram matrices under perturbations.
-/

section

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X H K : Type*} [MeasurableSpace X] {p : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {μ : Measure X} [IsProbabilityMeasure μ]
/-- Operator representation of the manuscript Gram information. -/
def gram (A : E p →L[ℝ] H) : E p →L[ℝ] E p := A.adjoint.comp A

omit [IsProbabilityMeasure μ] in
/-- Gram operators depend continuously on their factors in any complete Hilbert codomain. -/
theorem gram_continuous : Continuous (gram (p := p) (H := H)) := by
  unfold gram
  exact Continuous.clm_comp ContinuousLinearMap.adjoint.continuous continuous_id


@[simp] theorem gram_inner (A : E p →L[ℝ] H) (h k : E p) :
    ⟪h, gram A k⟫ = ⟪A h, A k⟫ := A.adjoint_inner_right h (A k)

theorem gram_nonneg (A : E p →L[ℝ] H) (h : E p) : 0 ≤ ⟪h, gram A h⟫ := by
  rw [gram_inner]
  exact real_inner_self_nonneg

@[simp] theorem gram_zero : gram (0 : E p →L[ℝ] H) = 0 := by simp [gram]

theorem gram_selfAdjoint (A : E p →L[ℝ] H) : (gram A).adjoint = gram A := by
  simp [gram]

/-- The explicit positive-semidefinite predicate avoids pointwise matrix order. -/
def PositiveSemidefinite (J : E p →L[ℝ] E p) : Prop :=
  J.adjoint = J ∧ ∀ h, 0 ≤ ⟪h, J h⟫

theorem gram_positiveSemidefinite (A : E p →L[ℝ] H) : PositiveSemidefinite (gram A) :=
  ⟨gram_selfAdjoint A, gram_nonneg A⟩

theorem gram_isometry (A : E p →L[ℝ] H) (U : H →ₗᵢ[ℝ] K) :
    gram (U.toContinuousLinearMap.comp A) = gram A := by
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_left ℝ
  intro h
  simpa only [gram_inner, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    using U.inner_map_map (A h) (A k)
end FormalDP
end

end

section

/-! Gram perturbation estimates used in `lem:score-density-stability`. -/
noncomputable section
namespace FormalDP
variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem gram_sub_identity (A B : E p →L[ℝ] H) :
    gram A - gram B = A.adjoint.comp (A - B) + (A.adjoint - B.adjoint).comp B := by
  apply ContinuousLinearMap.ext
  intro h
  simp only [gram, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

theorem gram_sub_norm_le (A B : E p →L[ℝ] H) :
    ‖gram A - gram B‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
  rw [gram_sub_identity]
  calc
    _ ≤ ‖A.adjoint.comp (A - B)‖ + ‖(A.adjoint - B.adjoint).comp B‖ := norm_add_le _ _
    _ ≤ ‖A.adjoint‖ * ‖A - B‖ + ‖A.adjoint - B.adjoint‖ * ‖B‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = _ := by rw [← map_sub]; simp only [LinearIsometryEquiv.norm_map]; ring
end FormalDP
end

end

section

/-! Euclidean operator/matrix identification for `def:diameter-score` and
`prop:dc-info-prop`. Matrix order is expressed by positive-semidefinite differences. -/
noncomputable section
open scoped RealInnerProductSpace Matrix
namespace FormalDP
variable {p : ℕ}

/-- Standard orthonormal coordinates, with a continuous inverse. -/
def operatorMatrix (p : ℕ) : (E p →L[ℝ] E p) ≃L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  (LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis)).toContinuousLinearEquiv

theorem operatorMatrix_apply (J : E p →L[ℝ] E p) (i j : Fin p) :
    operatorMatrix p J i j =
      ⟪EuclideanSpace.basisFun (Fin p) ℝ i, J (EuclideanSpace.basisFun (Fin p) ℝ j)⟫ := by
  simp [operatorMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

theorem positiveSemidefinite_iff_isPositive (J : E p →L[ℝ] E p) :
    PositiveSemidefinite J ↔ J.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff', PositiveSemidefinite]
  simp only [ContinuousLinearMap.isSelfAdjoint_iff', real_inner_comm]

theorem operatorMatrix_posSemidef_iff (J : E p →L[ℝ] E p) :
    (operatorMatrix p J).PosSemidef ↔ PositiveSemidefinite J := by
  change (LinearMap.toMatrix _ _ J.toLinearMap).PosSemidef ↔ _
  rw [LinearMap.posSemidef_toMatrix_iff,
    ContinuousLinearMap.isPositive_toLinearMap_iff, positiveSemidefinite_iff_isPositive]

theorem operatorMatrix_adjoint (J : E p →L[ℝ] E p) :
    operatorMatrix p J.adjoint = (operatorMatrix p J).transpose := by
  change LinearMap.toMatrix _ _ J.adjoint.toLinearMap = _
  rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint]
  rfl

theorem operatorMatrix_comp (A B : E p →L[ℝ] E p) :
    operatorMatrix p (A.comp B) = operatorMatrix p A * operatorMatrix p B := by
  change LinearMap.toMatrix _ _ (A.toLinearMap.comp B.toLinearMap) = _
  exact LinearMap.toMatrix_comp _ _ _ _ _

theorem operatorMatrix_gram (A : E p →L[ℝ] E p) :
    operatorMatrix p (gram A) = (operatorMatrix p A).transpose * operatorMatrix p A := by
  rw [gram, operatorMatrix_comp, operatorMatrix_adjoint]

/-- Standard coordinates for a map between different Euclidean dimensions. -/
def rectangularOperatorMatrix {r : ℕ} (D : E r →L[ℝ] E p) : Matrix (Fin p) (Fin r) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin p) ℝ).toBasis D.toLinearMap

theorem rectangularOperatorMatrix_apply {r : ℕ} (D : E r →L[ℝ] E p)
    (i : Fin p) (j : Fin r) :
    rectangularOperatorMatrix D i j =
      ⟪EuclideanSpace.basisFun (Fin p) ℝ i, D (EuclideanSpace.basisFun (Fin r) ℝ j)⟫ := by
  simp [rectangularOperatorMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

theorem rectangularOperatorMatrix_continuous {r : ℕ} :
    Continuous (rectangularOperatorMatrix (p := p) (r := r)) :=
  ((LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis)).toContinuousLinearEquiv).continuous

theorem rectangularOperatorMatrix_mulVec {r : ℕ} (D : E r →L[ℝ] E p) (h : E r) :
    rectangularOperatorMatrix D *ᵥ WithLp.ofLp h = WithLp.ofLp (D h) := by
  have repr_eq {k : ℕ} (x : E k) :
      ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.repr x : Fin k → ℝ) = WithLp.ofLp x := by
    funext i
    exact OrthonormalBasis.coe_toBasis_repr_apply _ x i
  simpa [rectangularOperatorMatrix, repr_eq] using
    D.toLinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis h

/-- Adjoint coordinates transpose rectangular matrices as well. -/
theorem rectangularOperatorMatrix_adjoint {r : ℕ} (D : E r →L[ℝ] E p) :
    rectangularOperatorMatrix D.adjoint = (rectangularOperatorMatrix D).transpose := by
  unfold rectangularOperatorMatrix
  rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint]
  rfl

/-- Rectangular coordinates preserve the Fisher pullback congruence. -/
theorem operatorMatrix_rectangular_congruence {r : ℕ} (D : E r →L[ℝ] E p)
    (A : E p →L[ℝ] E p) :
    operatorMatrix r (D.adjoint.comp (A.comp D)) =
      (rectangularOperatorMatrix D).transpose * operatorMatrix p A * rectangularOperatorMatrix D := by
  have ha : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin r) ℝ).toBasis D.adjoint.toLinearMap =
        (rectangularOperatorMatrix D).transpose := by
    rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint]
    rfl
  change LinearMap.toMatrix _ _ (D.adjoint.toLinearMap.comp (A.toLinearMap.comp D.toLinearMap)) = _
  rw [LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin p) ℝ).toBasis,
    LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin p) ℝ).toBasis, ha]
  exact (Matrix.mul_assoc _ _ _).symm

/-- Covariance pushforward in arbitrary finite output dimension. -/
theorem operatorMatrix_rectangular_covariance {r : ℕ} (D : E p →L[ℝ] E r)
    (A : E p →L[ℝ] E p) :
    operatorMatrix r (D.comp (A.comp D.adjoint)) =
      rectangularOperatorMatrix D * operatorMatrix p A * (rectangularOperatorMatrix D).transpose := by
  simpa only [ContinuousLinearMap.adjoint_adjoint, rectangularOperatorMatrix_adjoint,
    Matrix.transpose_transpose] using operatorMatrix_rectangular_congruence D.adjoint A

/-- Loewner comparison, explicitly distinct from entrywise matrix comparison. -/
def LoewnerLE (J K : E p →L[ℝ] E p) : Prop := PositiveSemidefinite (K - J)

theorem loewnerLE_iff_matrix (J K : E p →L[ℝ] E p) :
    LoewnerLE J K ↔ (operatorMatrix p K - operatorMatrix p J).PosSemidef := by
  rw [← map_sub, operatorMatrix_posSemidef_iff]
  rfl

end FormalDP
end

end

section

/-! Strict positivity in operator and standard matrix coordinates. -/
noncomputable section
open scoped RealInnerProductSpace Matrix
namespace FormalDP
variable {p : ℕ}

/-- Strict quadratic positivity, with self-adjointness stated explicitly. -/
def PositiveDefinite (J : E p →L[ℝ] E p) : Prop :=
  J.adjoint = J ∧ ∀ h, h ≠ 0 → 0 < ⟪h, J h⟫

theorem operatorMatrix_mulVec (J : E p →L[ℝ] E p) (h : E p) :
    (operatorMatrix p J) *ᵥ WithLp.ofLp h = WithLp.ofLp (J h) := by
  have repr_eq (x : E p) :
      ((EuclideanSpace.basisFun (Fin p) ℝ).toBasis.repr x : Fin p → ℝ) = WithLp.ofLp x := by
    funext i
    exact OrthonormalBasis.coe_toBasis_repr_apply _ x i
  simpa [operatorMatrix, repr_eq] using
    J.toLinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis h

theorem operatorMatrix_quadratic (J : E p →L[ℝ] E p) (h : E p) :
    star (WithLp.ofLp h) ⬝ᵥ ((operatorMatrix p J) *ᵥ WithLp.ofLp h) = ⟪h, J h⟫ := by
  rw [operatorMatrix_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem operatorMatrix_posDef_iff (J : E p →L[ℝ] E p) :
    (operatorMatrix p J).PosDef ↔ PositiveDefinite J := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hsym, hpos⟩
    refine ⟨?_, fun h hh => ?_⟩
    · apply (operatorMatrix p).injective
      rw [operatorMatrix_adjoint]
      exact hsym.eq
    · rw [← operatorMatrix_quadratic]
      exact hpos (by intro hz; apply hh; ext i; exact congrFun hz i)
  · rintro ⟨hsym, hpos⟩
    refine ⟨?_, fun x hx => ?_⟩
    · change (operatorMatrix p J).transpose = operatorMatrix p J
      rw [← operatorMatrix_adjoint, hsym]
    · have ht : (WithLp.toLp 2 x : E p) ≠ 0 := by
        intro hz
        apply hx
        exact congrArg WithLp.ofLp hz
      simpa using (operatorMatrix_quadratic J (WithLp.toLp 2 x)).symm ▸ hpos _ ht

/-- Zero quadratic energy is equivalent to membership in the operator kernel. -/
theorem positiveSemidefinite_quadratic_zero_iff {J : E p →L[ℝ] E p}
    (hJ : PositiveSemidefinite J) (h : E p) : ⟪h, J h⟫ = 0 ↔ J h = 0 := by
  have heq := ((operatorMatrix_posSemidef_iff J).mpr hJ).dotProduct_mulVec_zero_iff
    (x := WithLp.ofLp h)
  rw [operatorMatrix_quadratic, operatorMatrix_mulVec] at heq
  simpa only [WithLp.ofLp_eq_zero] using heq

/-- Real self-adjoint operators are determined by their quadratic forms. -/
theorem selfAdjoint_eq_of_quadratic_eq {J K : E p →L[ℝ] E p}
    (hJ : J.adjoint = J) (hK : K.adjoint = K)
    (hq : ∀ h, ⟪h, J h⟫ = ⟪h, K h⟫) : J = K := by
  apply le_antisymm
  all_goals
    rw [ContinuousLinearMap.le_def, ← positiveSemidefinite_iff_isPositive]
    refine ⟨by simp only [map_sub, hJ, hK], fun h => ?_⟩
    simp only [sub_apply, inner_sub_right, hq, sub_self, le_refl]
/-- Operator-norm proximity of self-adjoint operators gives a Loewner upper
bound with an isotropic error. No invertibility or strict positivity is needed. -/
theorem loewnerLE_add_id_of_norm_sub_le (A B : E p →L[ℝ] E p)
    (hA : A.adjoint = A) (hB : B.adjoint = B) {e : ℝ} (he : ‖B - A‖ ≤ e) :
    LoewnerLE B (A + e • ContinuousLinearMap.id ℝ (E p)) := by
  refine ⟨?_, ?_⟩
  · simp only [map_sub, map_add, map_smul, ContinuousLinearMap.adjoint_id, hA, hB]
  · intro v
    have hv := (real_inner_le_norm v ((B - A) v)).trans
      (mul_le_mul_of_nonneg_left ((B - A).le_opNorm v) (norm_nonneg v))
    have hh := mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)
    simp only [sub_apply, inner_sub_right] at hv
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith

end FormalDP
end

end

section

/-! Matrix Gram domination transferred to the operator norm used by actual statistics. -/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {d : ℕ}

/-- This is an operator-norm contraction, not an entrywise matrix-norm estimate. -/
theorem operator_norm_le_one_of_matrix_gram (U : E d →L[ℝ] E d)
    (hU : (1 - (operatorMatrix d U).conjTranspose * operatorMatrix d U).PosSemidef) :
    ‖U‖ ≤ 1 := by
  have hid : operatorMatrix d (ContinuousLinearMap.id ℝ (E d)) = 1 := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  have hg : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E d) - gram U) := by
    rw [← operatorMatrix_posSemidef_iff, map_sub, hid, operatorMatrix_gram]
    exact hU
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hx := hg.2 x
  change 0 ≤ ⟪x, x - gram U x⟫ at hx
  rw [inner_sub_right, gram_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hx
  nlinarith [norm_nonneg x, norm_nonneg (U x)]
end FormalDP
end

end

namespace FormalDP
/-- An operator commuting with all orthogonal transformations is scalar.
Reflection in each line already forces every vector to be an eigenvector. -/
theorem exists_scalar_of_commutes_isometries {p : ℕ} (A : E p →L[ℝ] E p)
    (hA : ∀ (G : E p ≃ₗᵢ[ℝ] E p) v, A (G v) = G (A v)) :
    ∃ a : ℝ, A = a • ContinuousLinearMap.id ℝ (E p) := by
  have hline (v : E p) : A v ∈ ℝ ∙ v := by
    have he := hA (Submodule.reflection (ℝ ∙ v)) v
    rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)] at he
    exact (Submodule.reflection_eq_self_iff (A v)).mp he.symm
  obtain ⟨a, ha⟩ := A.toLinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (fun v => by
    by_cases hv : v = 0
    · simp [hv, linearIndependent_fin2]
    · rw [LinearIndependent.pair_iff' hv]
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hline v)
      exact fun hh => hh a ha)
  refine ⟨a, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun f : E p →ₗ[ℝ] E p => f v) ha
end FormalDP

namespace FormalDP
/-- Gram coordinates for arbitrary finite output dimension. -/
theorem operatorMatrix_rectangular_gram {p d : ℕ} (A : E p →L[ℝ] E d) :
    operatorMatrix p (gram A) =
      (rectangularOperatorMatrix A).transpose * rectangularOperatorMatrix A := by
  have hid : operatorMatrix d (ContinuousLinearMap.id ℝ (E d)) = 1 :=
    LinearMap.toMatrix_id _
  simpa only [ContinuousLinearMap.id_comp, gram, hid, Matrix.mul_one]
    using operatorMatrix_rectangular_congruence A (ContinuousLinearMap.id ℝ (E d))
end FormalDP
