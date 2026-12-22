import FormalDP.LinearAlgebra.KyFan

/-!
# Orthogonal changes of information coordinates

The regularized loss is invariant at every positive regularization
level. This also covers a singular limiting information matrix.
-/

noncomputable section
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
variable {p q : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

def informationCoordinates (U : Mat) : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Uᴴ * A * U
      map_add' := by intros; simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul] }

variable (hu : Uᴴ * U = 1)
include hu

theorem informationCoordinates_cancel (A : Mat) :
    U * (Uᴴ * A * U) * Uᴴ = A := by
  have he := mul_eq_one_comm.mp hu
  rw [Matrix.mul_assoc U, Matrix.mul_assoc (Uᴴ * A), he,
    mul_one, ← Matrix.mul_assoc, he, one_mul]

theorem informationCoordinates_mul (A B : Mat) :
    Uᴴ * A * U * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp hu, Matrix.one_mul]

theorem informationCoordinates_inv (A : Mat) :
    (Uᴴ * A * U)⁻¹ = Uᴴ * A⁻¹ * U := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hu,
    Matrix.inv_eq_right_inv hu, Matrix.mul_assoc]

theorem informationCoordinates_trace (A : Mat) :
    (Uᴴ * A * U).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, mul_eq_one_comm.mp hu, Matrix.one_mul]

theorem informationCoordinates_posDef {A : Mat} (ha : A.PosDef) :
    (Uᴴ * A * U).PosDef :=
  ha.conjTranspose_mul_mul_same fun v w h => by
    have e := congrArg (Uᴴ *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] using e

theorem informationSqrt_coordinates {A : Mat} (ha : A.PosSemidef) :
    CFC.sqrt (Uᴴ * A * U) = Uᴴ * CFC.sqrt A * U := by
  apply CFC.sqrt_unique
  · rw [informationCoordinates_mul hu, CFC.sqrt_mul_sqrt_self _ ha.nonneg]
  · exact ((Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg A)).conjTranspose_mul_mul_same U).nonneg

theorem spectralAllocations_coordinates {A P : Mat} {t : ℝ} (ha : A ∈ spectralAllocations P t) :
    Uᴴ * A * U ∈ spectralAllocations (Uᴴ * P * U) t := by
  refine ⟨ha.1.conjTranspose_mul_mul_same U, ?_, (informationCoordinates_trace hu A).trans_le ha.2.2⟩
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using ha.2.1.conjTranspose_mul_mul_same U

theorem inverseContrast_coordinates (L : Matrix (Fin q) (Fin p) ℝ) (A : Mat) :
    L * U * (Uᴴ * A * U)⁻¹ * (L * U)ᵀ = L * A⁻¹ * Lᵀ := by
  rw [informationCoordinates_inv hu, Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial U]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp hu, Matrix.one_mul]

theorem extendedInverseLoss_coordinates (W A : Mat) :
    extendedInverseLoss (Uᴴ * W * U) (Uᴴ * A * U) = extendedInverseLoss W A := by
  unfold extendedInverseLoss regularizedInverseLoss finiteInverseLoss regularizedInformation
  refine iSup_congr fun t => ?_
  have he : Uᴴ * (A + t.val • 1) * U = Uᴴ * A * U + t.val • 1 := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, hu]
  rw [← he, informationCoordinates_inv hu, informationCoordinates_mul hu,
    informationCoordinates_trace hu]

end FormalDP
end
