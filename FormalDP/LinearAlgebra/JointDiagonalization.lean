import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Common orthogonal coordinates for real symmetric matrices

A family of real symmetric matrices, including matrices with zero or
repeated eigenvalues, has a common eigenbasis exactly when it commutes.
-/

noncomputable section
open scoped Matrix Function
namespace FormalDP
open Module.End LinearMap
variable {ι : Type*} {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Eucl" => EuclideanSpace ℝ (Fin p)

/-- Only the nonzero joint eigenspaces are needed. Their number is
finite even when the family of operators is infinite. -/
theorem joint_orthonormalBasis (T : ι → Module.End ℝ Eucl)
    (hs : ∀ i, (T i).IsSymmetric) (hc : Pairwise (Commute on T)) :
    ∃ b : OrthonormalBasis (Fin p) ℝ Eucl, ∃ d : ι → Fin p → ℝ,
      ∀ i j, T i (b j) = d i j • b j := by
  classical
  let V (χ : ι → ℝ) := ⨅ i, eigenspace (T i) (χ i)
  let I := {χ // V χ ≠ ⊥}
  have ho := IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  have hv := ho.comp (show Function.Injective (Subtype.val : I → ι → ℝ) from Subtype.val_injective)
  letI : Fintype I := ho.independent.fintypeNeBotOfFiniteDimensional
  have hi : DirectSum.IsInternal (fun χ : I => V χ.val) := by
    apply hv.isInternal_iff.mpr
    rw [iSup_ne_bot_subtype V, show iSup V = ⊤ from IsSymmetric.iSup_iInf_eq_top_of_commute hs hc,
      Submodule.top_orthogonal_eq_bot]
  have hn : Module.finrank ℝ Eucl = p := finrank_euclideanSpace.trans (Fintype.card_fin _)
  refine ⟨hi.subordinateOrthonormalBasis hn hv,
    fun i j => (hi.subordinateOrthonormalBasisIndex hn j hv).val i, fun i j => ?_⟩
  exact mem_eigenspace_iff.mp
    ((Submodule.mem_iInf _).mp (hi.subordinateOrthonormalBasis_subordinate hn j hv) i)

/-- Orthogonal joint diagonalization in matrix coordinates. -/
theorem joint_diagonalization (S : ι → Mat) (hs : ∀ i, (S i).IsHermitian)
    (hc : Pairwise (Commute on S)) :
    ∃ U : Mat, Uᴴ * U = 1 ∧ ∃ d : ι → Fin p → ℝ,
      ∀ i, Uᴴ * S i * U = Matrix.diagonal (d i) := by
  let T (i : ι) := (S i).toEuclideanLin
  have ht (i : ι) : (T i).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hs i)
  have hc' : Pairwise (Commute on T) := by
    intro i j hij
    change T i * T j = T j * T i
    apply LinearMap.ext
    intro x
    change WithLp.toLp 2 (S i *ᵥ S j *ᵥ x.ofLp) = WithLp.toLp 2 (S j *ᵥ S i *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hc hij).eq]
  obtain ⟨b,d,hd⟩ := joint_orthonormalBasis T ht hc'
  let U := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.toMatrix b.toBasis
  have hu : Uᴴ * U = 1 :=
    (EuclideanSpace.basisFun (Fin p) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  refine ⟨U,hu,d,fun i => ?_⟩
  have hm : S i * U = U * Matrix.diagonal (d i) := by
    ext k j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrArg (fun x : Eucl => x k) (hd i j)
  rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, hu, one_mul]

theorem commute_of_common_diagonal {U A B : Mat} (hu : Uᴴ * U = 1)
    {a b : Fin p → ℝ} (ha : Uᴴ * A * U = Matrix.diagonal a)
    (hb : Uᴴ * B * U = Matrix.diagonal b) : Commute A B := by
  have hu' := mul_eq_one_comm.mp hu
  have he (X : Mat) : U * (Uᴴ * X * U) * Uᴴ = X := by
    rw [Matrix.mul_assoc U, Matrix.mul_assoc (Uᴴ * X), hu', mul_one, ← Matrix.mul_assoc, hu', one_mul]
  have hr : Commute (Uᴴ * A * U) (Uᴴ * B * U) := by
    rw [ha,hb]
    change _ * _ = _ * _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp [mul_comm]
  have h := hr.eq
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hu', one_mul] at h
  change A * B = B * A
  exact (he _).symm.trans ((congrArg (fun X => U * X * Uᴴ)
    (show Uᴴ * (A * B) * U = Uᴴ * (B * A) * U by simpa only [Matrix.mul_assoc] using h)).trans
      (he _))

end FormalDP
end
