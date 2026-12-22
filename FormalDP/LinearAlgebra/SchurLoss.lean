import FormalDP.LinearAlgebra.InverseLoss
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Invertible

/-!
# Semidefinite block representations of inverse loss

A positive definite weight makes the information block nonsingular. The Schur
complement then gives the exact epigraph and its attained trace minimum.
-/
noncomputable section
open scoped Matrix MatrixOrder
namespace FormalDP
variable {p : ℕ}

/-- A PSD block with an invertible cross block has a positive definite leading block. -/
theorem block_posDef_of_cross_isUnit {A R Z : Matrix (Fin p) (Fin p) ℝ}
    (hR : IsUnit R) (h : (Matrix.fromBlocks A R R.transpose Z).PosSemidef) : A.PosDef := by
  have hA : A.PosSemidef := by
    convert! h.submatrix (Sum.inl : Fin p → Fin p ⊕ Fin p) using 1
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hA.isHermitian
  intro x hx
  apply lt_of_le_of_ne (hA.dotProduct_mulVec_nonneg x)
  intro hz
  have he : star (Sum.elim x (0 : Fin p → ℝ)) ⬝ᵥ
      (Matrix.fromBlocks A R R.transpose Z *ᵥ Sum.elim x 0) = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hz.symm
  have hk := (h.dotProduct_mulVec_zero_iff _).mp he
  have hr : R.transpose *ᵥ x = 0 := by
    have hh := congrArg (fun v => fun i => v (Sum.inr i)) hk
    rw [Matrix.fromBlocks_mulVec] at hh
    change R.transpose *ᵥ x + Z *ᵥ 0 = 0 at hh
    simpa using hh
  have hi := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_transpose R).mpr hR)
  exact hx (hi (by simpa using hr))

/-- Exact Schur epigraph for arbitrary invertible symmetric cross weight. -/
theorem inverseLoss_block_iff {A R Z : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsHermitian) (hRi : IsUnit R) :
    (Matrix.fromBlocks A R R Z).PosSemidef ↔
      A.PosDef ∧ (Z-R*A⁻¹*R).PosSemidef := by
  have hRt : R.transpose = R := by simpa using hR.eq
  constructor
  · intro h
    have hA := block_posDef_of_cross_isUnit hRi (by simpa only [hRt] using h)
    refine ⟨hA, ?_⟩
    letI := hA.isUnit.invertible
    have hh := (hA.fromBlocks₁₁ R Z).mp (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] using h)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] using hh
  · rintro ⟨hA, hZ⟩
    letI := hA.isUnit.invertible
    have hh := (hA.fromBlocks₁₁ R Z).mpr (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] using hZ)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRt] using hh

/-- Positive weights have invertible PSD square roots. -/
theorem positiveWeight_sqrt_isUnit {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) :
    IsUnit (CFC.sqrt W) := by
  have hs := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hd : (CFC.sqrt W).det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hs
    rw [Matrix.det_mul, hz, zero_mul] at hh
    exact hW.det_pos.ne' hh.symm
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)


/-- The manuscript's square-root-weight block is the exact inverse-loss epigraph. -/
theorem weightedInverseLoss_block_iff {W A Z : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef) :
    (Matrix.fromBlocks A (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef ↔
      A.PosDef ∧ (Z-CFC.sqrt W*A⁻¹*CFC.sqrt W).PosSemidef :=
  inverseLoss_block_iff (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
    (positiveWeight_sqrt_isUnit hW)

/-- Every feasible Schur slack has trace at least the exact inverse loss. -/
theorem weightedInverseLoss_block_trace {W A Z : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    (h : (Matrix.fromBlocks A (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef) :
    A.PosDef ∧ finiteInverseLoss W A ≤ Matrix.trace Z := by
  obtain ⟨hA, hz⟩ := (weightedInverseLoss_block_iff hW).mp h
  refine ⟨hA, ?_⟩
  have ht := hz.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg] at ht
  exact sub_nonneg.mp ht

/-- The exact epigraph boundary is feasible and attains the inverse trace loss. -/
theorem weightedInverseLoss_block_attained {W A : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosDef) (hA : A.PosDef) :
    ∃ Z : Matrix (Fin p) (Fin p) ℝ, Z.PosSemidef ∧
      (Matrix.fromBlocks A (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef ∧
      Matrix.trace Z = finiteInverseLoss W A := by
  let R := CFC.sqrt W
  have hR : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
  refine ⟨R*A⁻¹*R, ?_, (weightedInverseLoss_block_iff hW).mpr ⟨hA, ?_⟩, ?_⟩
  · simpa only [hR.eq] using hA.inv.posSemidef.conjTranspose_mul_mul_same R
  · simpa only [R, sub_self] using (Matrix.PosSemidef.zero : (0 : Matrix (Fin p) (Fin p) ℝ).PosSemidef)
  · rw [Matrix.trace_mul_cycle]
    change Matrix.trace ((CFC.sqrt W*CFC.sqrt W)*A⁻¹) = _
    rw [CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
    rfl


/-- Enlarging the information block preserves Schur feasibility. -/
theorem weightedInverseLoss_block_mono {W A B Z : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    (h : (Matrix.fromBlocks A (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef)
    (hAB : (B-A).PosSemidef) :
    (Matrix.fromBlocks B (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef := by
  obtain ⟨hA, hz⟩ := (weightedInverseLoss_block_iff hW).mp h
  have hB : B.PosDef := by convert! hA.add_posSemidef hAB using 1; abel
  apply (weightedInverseLoss_block_iff hW).mpr
  refine ⟨hB, ?_⟩
  have hQ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
  have hi := (inverse_antitone hA hB hAB).conjTranspose_mul_mul_same (CFC.sqrt W)
  rw [hQ.eq] at hi
  convert! hz.add hi using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Inverse-information epigraph scaling, used for exact β=0 elimination. -/
theorem weightedInverseLoss_block_scale {W A Z : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {c : ℝ} (hc : 0 < c) :
    (Matrix.fromBlocks (c • A) (CFC.sqrt W) (CFC.sqrt W) Z).PosSemidef ↔
      (Matrix.fromBlocks A (CFC.sqrt W) (CFC.sqrt W) (c • Z)).PosSemidef := by
  rw [weightedInverseLoss_block_iff hW, weightedInverseLoss_block_iff hW]
  have hiff : (c • A).PosDef ↔ A.PosDef := by
    constructor
    · intro h
      convert! h.smul (inv_pos.mpr hc) using 1
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · exact fun h => h.smul hc
  rw [hiff]
  constructor
  · rintro ⟨hA, hz⟩
    letI : Invertible c := invertibleOfNonzero hc.ne'
    rw [Matrix.inv_smul (A := A) c ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), invOf_eq_inv] at hz
    refine ⟨hA, ?_⟩
    convert! hz.smul hc.le using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  · rintro ⟨hA, hz⟩
    letI : Invertible c := invertibleOfNonzero hc.ne'
    refine ⟨hA, ?_⟩
    rw [Matrix.inv_smul (A := A) c ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), invOf_eq_inv]
    convert! hz.smul (inv_pos.mpr hc).le using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

end FormalDP
