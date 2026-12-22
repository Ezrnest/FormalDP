import FormalDP.LinearAlgebra.Operators

/-!
# LinearAlgebra / HilbertSchmidt

Hilbert–Schmidt norm estimates control the operator norm in finite dimensions.
-/

section

/-! Finite-dimensional Hilbert--Schmidt estimates for `lem:score-density-stability`.
We use an explicit function, so operator norms keep their existing instances. -/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {p d : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Finite-domain Hilbert--Schmidt norm in the standard Euclidean orthonormal basis.
The formula is defined for any normed codomain; the Hilbert interpretation uses an inner product. -/
def hilbertSchmidtNorm (A : E p →L[ℝ] H) : ℝ :=
  Real.sqrt (∑ i : Fin p, ‖A (EuclideanSpace.basisFun (Fin p) ℝ i)‖ ^ 2)

theorem hilbertSchmidtNorm_nonneg (A : E p →L[ℝ] H) : 0 ≤ hilbertSchmidtNorm A :=
  Real.sqrt_nonneg _

theorem hilbertSchmidtNorm_sq (A : E p →L[ℝ] H) :
    hilbertSchmidtNorm A ^ 2 = ∑ i : Fin p, ‖A (EuclideanSpace.basisFun (Fin p) ℝ i)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The definition is the square root of the sum of all squared matrix entries. -/
theorem hilbertSchmidtNorm_coordinates (A : E p →L[ℝ] E d) :
    hilbertSchmidtNorm A = Real.sqrt
      (∑ i : Fin p, ∑ j : Fin d, ‖A (EuclideanSpace.basisFun (Fin p) ℝ i) j‖ ^ 2) := by
  simp only [hilbertSchmidtNorm, PiLp.norm_sq_eq_of_L2]

/-- Parseval identifies the sum in any input orthonormal basis with the adjoint sum. -/
theorem sum_norm_image_orthonormalBasis (A : E p →L[ℝ] E d)
    (b : OrthonormalBasis (Fin p) ℝ (E p)) :
    (∑ i, ‖A (b i)‖ ^ 2) =
      ∑ j : Fin d, ‖A.adjoint (EuclideanSpace.basisFun (Fin d) ℝ j)‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j : Fin d,
        ‖⟪EuclideanSpace.basisFun (Fin d) ℝ j, A (b i)⟫‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact ((EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_right (A (b i))).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← A.adjoint_inner_left, b.sum_sq_norm_inner_left]

/-- The norm does not depend on the orthonormal basis chosen for the parameter space. -/
theorem hilbertSchmidtNorm_eq_basis (A : E p →L[ℝ] E d)
    (b : OrthonormalBasis (Fin p) ℝ (E p)) :
    hilbertSchmidtNorm A = Real.sqrt (∑ i, ‖A (b i)‖ ^ 2) := by
  unfold hilbertSchmidtNorm
  rw [sum_norm_image_orthonormalBasis A, sum_norm_image_orthonormalBasis A b]

theorem hilbertSchmidtNorm_adjoint (A : E p →L[ℝ] E d) :
    hilbertSchmidtNorm A.adjoint = hilbertSchmidtNorm A := by
  unfold hilbertSchmidtNorm
  rw [sum_norm_image_orthonormalBasis A]

@[simp] theorem hilbertSchmidtNorm_zero :
    hilbertSchmidtNorm (0 : E p →L[ℝ] E d) = 0 := by
  simp [hilbertSchmidtNorm]

/-- Only the input dimension occurs; zero input dimension is included. -/
theorem hilbertSchmidtNorm_le_opNorm (A : E p →L[ℝ] E d) :
    hilbertSchmidtNorm A ≤ Real.sqrt p * ‖A‖ := by
  calc
    _ ≤ Real.sqrt (∑ _i : Fin p, ‖A‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [(EuclideanSpace.basisFun (Fin p) ℝ).norm_eq_one, mul_one] using
        A.le_opNorm (EuclideanSpace.basisFun (Fin p) ℝ i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq (norm_nonneg A)]

/-- Continuity uses the existing operator topology, avoiding competing norm instances. -/
theorem continuous_hilbertSchmidtNorm :
    Continuous (hilbertSchmidtNorm : (E p →L[ℝ] E d) → ℝ) := by
  unfold hilbertSchmidtNorm
  fun_prop

/-- Gram perturbations inherit a dimension-explicit Hilbert--Schmidt estimate. -/
theorem gram_sub_hilbertSchmidtNorm_le (A B : E p →L[ℝ] E d) :
    hilbertSchmidtNorm (gram A - gram B) ≤
      Real.sqrt p * ((‖A‖ + ‖B‖) * ‖A - B‖) :=
  (hilbertSchmidtNorm_le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (gram_sub_norm_le A B) (Real.sqrt_nonneg _))
end FormalDP
end

end

section

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {p d : ℕ}
theorem trace_operatorMatrix_gram {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : E p →L[ℝ] H) :
    Matrix.trace (operatorMatrix p (gram A)) = hilbertSchmidtNorm A ^ 2 := by
  rw [hilbertSchmidtNorm_sq]
  simp only [Matrix.trace, Matrix.diag, operatorMatrix_apply, gram_inner, real_inner_self_eq_norm_sq]

theorem continuous_trace_operatorMatrix :
    Continuous (fun J : E p →L[ℝ] E p => Matrix.trace (operatorMatrix p J)) := by
  simp only [Matrix.trace, Matrix.diag, operatorMatrix_apply]
  fun_prop

end FormalDP
end

end

section

/-! Hilbert--Schmidt geometry in the existing operator topology.
Explicit column vectors avoid changing any operator norm instance. -/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {p d : ℕ}

/-- Columns in the standard orthonormal basis, as a Hilbert direct sum. -/
def hilbertSchmidtColumns (A : E p →L[ℝ] E d) : PiLp 2 (fun _ : Fin p => E d) :=
  WithLp.toLp 2 (fun i => A (EuclideanSpace.basisFun (Fin p) ℝ i))

/-- The explicit Hilbert--Schmidt norm is the norm of the column vector. -/
theorem hilbertSchmidtNorm_eq_columns (A : E p →L[ℝ] E d) :
    hilbertSchmidtNorm A = ‖hilbertSchmidtColumns A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (hilbertSchmidtColumns A)), PiLp.norm_sq_eq_of_L2]
  rfl

/-- Triangle inequality in the Hilbert--Schmidt norm. -/
theorem hilbertSchmidtNorm_add_le (A B : E p →L[ℝ] E d) :
    hilbertSchmidtNorm (A + B) ≤ hilbertSchmidtNorm A + hilbertSchmidtNorm B := by
  simp only [hilbertSchmidtNorm_eq_columns]
  exact norm_add_le (hilbertSchmidtColumns A) (hilbertSchmidtColumns B)

/-- Exact scalar homogeneity, including zero scalars and zero dimensions. -/
theorem hilbertSchmidtNorm_smul (c : ℝ) (A : E p →L[ℝ] E d) :
    hilbertSchmidtNorm (c • A) = |c| * hilbertSchmidtNorm A := by
  simp only [hilbertSchmidtNorm_eq_columns]
  exact norm_smul c (hilbertSchmidtColumns A)

/-- Vanishing Hilbert--Schmidt norm identifies the zero operator. -/
theorem hilbertSchmidtNorm_eq_zero_iff (A : E p →L[ℝ] E d) :
    hilbertSchmidtNorm A = 0 ↔ A = 0 := by
  rw [hilbertSchmidtNorm_eq_columns, norm_eq_zero]
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    have hx := (EuclideanSpace.basisFun (Fin p) ℝ).sum_repr x
    rw [← hx, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hi : A (EuclideanSpace.basisFun (Fin p) ℝ i) = 0 :=
      congrArg (fun B : PiLp 2 (fun _ : Fin p => E d) => B i) h
    simp only [map_smul, hi, smul_zero]
  · rintro rfl
    rfl

/-- Each column is bounded by the Hilbert--Schmidt norm. -/
theorem norm_basis_image_le_hilbertSchmidtNorm (A : E p →L[ℝ] E d) (i : Fin p) :
    ‖A (EuclideanSpace.basisFun (Fin p) ℝ i)‖ ≤ hilbertSchmidtNorm A := by
  rw [hilbertSchmidtNorm_eq_columns]
  exact PiLp.norm_apply_le (hilbertSchmidtColumns A) i

/-- A finite-dimensional comparison suffices to transfer HS boundedness to the operator topology. -/
theorem opNorm_le_dim_mul_hilbertSchmidtNorm (A : E p →L[ℝ] E d) :
    ‖A‖ ≤ (p : ℝ) * hilbertSchmidtNorm A := by
  apply A.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) (hilbertSchmidtNorm_nonneg _))
  intro x
  have hx := (EuclideanSpace.basisFun (Fin p) ℝ).sum_repr x
  calc
    ‖A x‖ = ‖∑ i, (EuclideanSpace.basisFun (Fin p) ℝ).repr x i •
        A (EuclideanSpace.basisFun (Fin p) ℝ i)‖ := by
      simpa only [map_sum, map_smul] using congrArg norm (congrArg A hx).symm
    _ ≤ ∑ i : Fin p, ‖x‖ * hilbertSchmidtNorm A := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have hi : ‖(EuclideanSpace.basisFun (Fin p) ℝ).repr x i‖ ≤ ‖x‖ := by
        simpa using PiLp.norm_apply_le ((EuclideanSpace.basisFun (Fin p) ℝ).repr x) i
      exact mul_le_mul hi (norm_basis_image_le_hilbertSchmidtNorm A i)
        (norm_nonneg _) (norm_nonneg _)
    _ = (p : ℝ) * hilbertSchmidtNorm A * ‖x‖ := by simp; ring
end FormalDP
end

end
