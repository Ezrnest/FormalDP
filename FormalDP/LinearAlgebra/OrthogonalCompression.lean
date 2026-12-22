import FormalDP.LinearAlgebra.InformationAllocation
import FormalDP.LinearAlgebra.Operators

/-!
# Inversion on the image of an orthonormal frame

An invertible reduced form pushes forward to a singular form whose
range inverse is the pushforward of the ordinary inverse. The resulting
inverse square root provides a linear chart with identity information.
-/

noncomputable section
open scoped Matrix MatrixOrder RealInnerProductSpace
namespace FormalDP
variable {k p d : ℕ}

theorem rectangularOperatorMatrix_comp (L : E p →L[ℝ] E k) (R : E d →L[ℝ] E p) :
    rectangularOperatorMatrix (L.comp R) = rectangularOperatorMatrix L *
      rectangularOperatorMatrix R :=
  LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin p) ℝ).toBasis _ _ _

local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

theorem rangeInverse_unique {A B : Mat} (h : A.IsHermitian) (h₁ : A * B * A = A)
    (h₂ : B * A * B = B) (hc : A * B = B * A) : rangeInverse h = B := by
  let R := rangeInverse h
  have hr : R * A = A * R := (rangeInverse_commute h).symm
  have h₃ : R * A * R = R := rangeInverse_mul_self_mul_rangeInverse h
  have h₄ : A * R * A = A := self_mul_rangeInverse_mul_self h
  calc
    R = R * A * R := h₃.symm
    _ = R * (R * A) := by rw [Matrix.mul_assoc, hr]
    _ = R * (R * (A * B * A)) := by rw [h₁]
    _ = R * A * R * A * B := by
      rw [Matrix.mul_assoc A B, ← hc, ← Matrix.mul_assoc A A, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc R R, hr,
        ← Matrix.mul_assoc R A R, hr]
    _ = R * A * B := by rw [h₃]
    _ = R * A * (B * A * B) := by rw [h₂]
    _ = (A * R * A) * B * B := by rw [hr, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = B := by rw [h₄, hc, h₂]

theorem rangeInverse_frame {A : Matrix (Fin k) (Fin k) ℝ} (h : A.IsHermitian)
    (Q : Matrix (Fin k) (Fin p) ℝ) (hq : Qᵀ * Q = 1) {H : Mat}
    (hh : H.PosDef) (he : A = Q * H * Qᵀ) :
    rangeInverse h = Q * H⁻¹ * Qᵀ := by
  letI := hh.isUnit.invertible
  have mul (B C : Mat) : Q * B * Qᵀ * (Q * C * Qᵀ) = Q * (B * C) * Qᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Q * B) Qᵀ Q,
      hq, Matrix.mul_one, Matrix.mul_assoc Q B]
  apply rangeInverse_unique h
  · rw [he, mul, mul, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  · rw [he, mul, mul, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  · rw [he, mul, mul, Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]

/-- Inverting information restricted to the columns of U and mapping
back gives a lower bound for the full inverse. The columns need not
be independent or orthonormal. The matrix G is the reduced precision. -/
theorem inverse_compression {H : Mat} (hh : H.PosDef)
    (U : Matrix (Fin p) (Fin k) ℝ) {G : Matrix (Fin k) (Fin k) ℝ}
    (hg : G.PosSemidef) (he : Uᵀ * H * U = G) :
    (H⁻¹ - U * rangeInverse hg.isHermitian * Uᵀ).PosSemidef := by
  let R := rangeInverse hg.isHermitian
  let B := U * R * Uᵀ
  have hb : B.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (rangeInverse_posSemidef hg).mul_mul_conjTranspose_same U
  have hB : B * H * B = B := by
    calc
      _ = U * (R * (Uᵀ * H * U) * R) * Uᵀ := by simp only [B, Matrix.mul_assoc]
      _ = B := by rw [he, show R * G * R = R from rangeInverse_mul_self_mul_rangeInverse _]
  have h := hh.posSemidef.conjTranspose_mul_mul_same (H⁻¹ - B)
  letI := hh.isUnit.invertible
  rw [Matrix.conjTranspose_sub, hh.inv.isHermitian.eq, hb.isHermitian.eq,
    Matrix.sub_mul, Matrix.inv_mul_of_invertible, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub (B * H), hB, Matrix.mul_assoc B H, Matrix.mul_inv_of_invertible,
    Matrix.mul_one, sub_self, sub_zero] at h
  exact h

theorem inverse_compression_posDef {H : Mat} (hh : H.PosDef)
    (U : Matrix (Fin p) (Fin k) ℝ) {G : Matrix (Fin k) (Fin k) ℝ}
    (hg : G.PosDef) (he : Uᵀ * H * U = G) :
    (H⁻¹ - U * G⁻¹ * Uᵀ).PosSemidef := by
  rw [← rangeInverse_eq_inv hg]
  exact inverse_compression hh U hg.posSemidef he

theorem inverseSqrt_whitens {H : Mat} (hh : H.PosDef) :
    CFC.sqrt H⁻¹ * H * CFC.sqrt H⁻¹ = 1 := by
  letI := hh.isUnit.invertible
  have he := sqrt_rangeInverse_sqrt hh.inv.posSemidef
  unfold informationProjection at he
  rwa [rangeInverse_eq_inv hh.inv, Matrix.inv_inv_of_invertible,
    Matrix.inv_mul_of_invertible] at he

theorem inverseSqrt_symmetric (H : Mat) :
    (CFC.sqrt H⁻¹)ᵀ = CFC.sqrt H⁻¹ := by
  have hs : (CFC.sqrt H⁻¹).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact hs.isHermitian.eq

end FormalDP
end
