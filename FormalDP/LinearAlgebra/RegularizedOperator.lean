import FormalDP.LinearAlgebra.Operators
import Mathlib.Analysis.Matrix.Order

/-!
# Regularized information in an arbitrary real Hilbert space

The observation space need not be finite-dimensional. Positive isotropic
regularization makes its covariance invertible; the parameter Gram remains a
finite matrix. No statistical or privacy assumptions enter this algebra.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- The ordinary matrix inverse transported to the Euclidean operator representation. -/
def matrixInverseOperator (H : E p →L[ℝ] E p) : E p →L[ℝ] E p :=
  (operatorMatrix p).symm ((operatorMatrix p H)⁻¹)

/-- Positive information makes the transported inverse positive definite. -/
theorem matrixInverseOperator_positiveDefinite {H : E p →L[ℝ] E p}
    (hH : PositiveDefinite H) : PositiveDefinite (matrixInverseOperator H) := by
  rw [← operatorMatrix_posDef_iff, matrixInverseOperator,
    (operatorMatrix p).apply_symm_apply]
  exact ((operatorMatrix_posDef_iff H).mpr hH).inv

/-- The inverse solves the information normal equation, including dimension zero. -/
theorem matrixInverseOperator_solve {H : E p →L[ℝ] E p}
    (hH : PositiveDefinite H) (a : E p) : H (matrixInverseOperator H a) = a := by
  have hM := (operatorMatrix_posDef_iff H).mpr hH
  have he : H.comp (matrixInverseOperator H) = ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [operatorMatrix_comp, matrixInverseOperator, (operatorMatrix p).apply_symm_apply]
    rw [Matrix.mul_nonsing_inv _ ((operatorMatrix p H).isUnit_iff_isUnit_det.mp hM.isUnit)]
    change 1 = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis LinearMap.id
    exact (LinearMap.toMatrix_id _).symm
  exact congrArg (fun T : E p →L[ℝ] E p => T a) he

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A full-column-rank Hilbert map has a positive-definite finite Gram operator. -/
theorem gram_positiveDefinite_of_injective (U : E p →L[ℝ] H)
    (hU : Function.Injective U) : PositiveDefinite (gram U) := by
  refine ⟨gram_selfAdjoint U, fun x hx => ?_⟩
  rw [gram_inner, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (hU (h.trans (map_zero U).symm))))

/-- Sampling covariance with positive isotropic regularization. -/
def regularizedHilbertCovariance (C : H →L[ℝ] H) (a c : ℝ) : H →L[ℝ] H :=
  a • C + c • ContinuousLinearMap.id ℝ H

/-- Genuine inverse-covariance information of a Hilbert-valued observation. -/
def regularizedHilbertInformation (U : E p →L[ℝ] H) (C : H →L[ℝ] H)
    (a c : ℝ) : E p →L[ℝ] E p :=
  U.adjoint.comp ((Ring.inverse (regularizedHilbertCovariance C a c)).comp U)

/-- Coercivity makes the actual operator on the whole Hilbert space invertible. -/
theorem regularizedHilbertCovariance_isUnit (U : E p →L[ℝ] H)
    {V : E p →L[ℝ] E p} (hV : PositiveSemidefinite V)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    IsUnit (regularizedHilbertCovariance (U.comp (V.comp U.adjoint)) a c) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (c := ⟨c, hc.le⟩) _ hc
  intro x
  have he : ⟪regularizedHilbertCovariance (U.comp (V.comp U.adjoint)) a c x, x⟫ =
      a * ⟪U.adjoint x, V (U.adjoint x)⟫ + c * ‖x‖^2 := by
    simp only [regularizedHilbertCovariance, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    rw [← U.adjoint_inner_right, real_inner_comm (V (U.adjoint x))]
  rw [he, Real.norm_eq_abs]
  change ‖x‖^2 * c ≤ |a * ⟪U.adjoint x, V (U.adjoint x)⟫ + c * ‖x‖^2|
  exact le_trans (by nlinarith [mul_nonneg ha (hV.2 (U.adjoint x))]) (le_abs_self _)

/-- The finite inverse-information candidate is positive even at zero sampling weight. -/
theorem hilbertConfiguration_inverseCandidate_posDef (U : E p →L[ℝ] H)
    (hU : Function.Injective U) {V : E p →L[ℝ] E p} (hV : PositiveSemidefinite V)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    PositiveDefinite (a • V + c • matrixInverseOperator (gram U)) := by
  apply (operatorMatrix_posDef_iff _).mp
  simp only [map_add, map_smul, matrixInverseOperator, ContinuousLinearEquiv.apply_symm_apply]
  exact Matrix.PosDef.posSemidef_add
    (((operatorMatrix_posSemidef_iff V).mpr hV).smul ha)
    (((operatorMatrix_posDef_iff _).mpr (gram_positiveDefinite_of_injective U hU)).inv.smul hc)

/-- Hilbert-space Woodbury reduction, proved by solving the normal equation. -/
theorem regularizedHilbertInformation_configuration (U : E p →L[ℝ] H)
    (hU : Function.Injective U) {V : E p →L[ℝ] E p} (hV : PositiveSemidefinite V)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    regularizedHilbertInformation U (U.comp (V.comp U.adjoint)) a c =
      matrixInverseOperator (a • V + c • matrixInverseOperator (gram U)) := by
  let B := a • V + c • matrixInverseOperator (gram U)
  let K := regularizedHilbertCovariance (U.comp (V.comp U.adjoint)) a c
  let R := U.comp ((matrixInverseOperator (gram U)).comp (matrixInverseOperator B))
  have hJ := gram_positiveDefinite_of_injective U hU
  have hB : PositiveDefinite B := hilbertConfiguration_inverseCandidate_posDef U hU hV ha hc
  have hK : IsUnit K := regularizedHilbertCovariance_isUnit U hV ha hc
  have hr (x : E p) : K (R x) = U x := by
    change a • U (V (gram U (matrixInverseOperator (gram U) (matrixInverseOperator B x)))) +
      c • U (matrixInverseOperator (gram U) (matrixInverseOperator B x)) = U x
    rw [matrixInverseOperator_solve hJ]
    calc
      _ = U (B (matrixInverseOperator B x)) := by
        simp only [B, add_apply, smul_apply,
          map_add, map_smul]
      _ = U x := congrArg U (matrixInverseOperator_solve hB x)
  have hinv (x : E p) : Ring.inverse K (U x) = R x := by
    rw [← hr x]
    exact congrArg (fun T : H →L[ℝ] H => T (R x)) (Ring.inverse_mul_cancel K hK)
  apply ContinuousLinearMap.ext
  intro x
  change U.adjoint (Ring.inverse K (U x)) = matrixInverseOperator B x
  rw [hinv]
  change gram U (matrixInverseOperator (gram U) (matrixInverseOperator B x)) = _
  exact matrixInverseOperator_solve hJ _

/-- The finite coordinate form of the actual Hilbert inverse-covariance information. -/
theorem regularizedHilbertInformation_configuration_matrix (U : E p →L[ℝ] H)
    (hU : Function.Injective U) {V : E p →L[ℝ] E p} (hV : PositiveSemidefinite V)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    operatorMatrix p (regularizedHilbertInformation U (U.comp (V.comp U.adjoint)) a c) =
      (a • operatorMatrix p V + c • (operatorMatrix p (gram U))⁻¹)⁻¹ := by
  rw [regularizedHilbertInformation_configuration U hU hV ha hc]
  simp only [matrixInverseOperator, ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul]

/-- The inverse information has exactly the sampling plus inverse-Gram decomposition. -/
theorem regularizedHilbertInformation_configuration_inv (U : E p →L[ℝ] H)
    (hU : Function.Injective U) {V : E p →L[ℝ] E p} (hV : PositiveSemidefinite V)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (operatorMatrix p (regularizedHilbertInformation U (U.comp (V.comp U.adjoint)) a c))⁻¹ =
      a • operatorMatrix p V + c • (operatorMatrix p (gram U))⁻¹ := by
  rw [regularizedHilbertInformation_configuration_matrix U hU hV ha hc]
  have hb := (operatorMatrix_posDef_iff _).mpr
    (hilbertConfiguration_inverseCandidate_posDef U hU hV ha hc)
  simp only [map_add, map_smul, matrixInverseOperator,
    ContinuousLinearEquiv.apply_symm_apply] at hb
  letI := hb.isUnit.invertible
  rw [Matrix.inv_inv_of_invertible]

end FormalDP
end
