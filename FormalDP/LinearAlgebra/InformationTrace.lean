import FormalDP.LinearAlgebra.Factorization
import FormalDP.LinearAlgebra.HilbertSchmidt

/-!
# Trace bounds for positive semidefinite information operators
-/

namespace FormalDP

/-- The trace controls the operator norm with constant one, even for
singular information matrices and in dimension zero. -/
theorem finite_dimensional_operator_norm_le_trace {p : ℕ}
    (J : E p →L[ℝ] E p) (hJ : PositiveSemidefinite J) :
    ‖J‖ ≤ Matrix.trace (operatorMatrix p J) := by
  obtain ⟨A, rfl⟩ := positiveSemidefinite_exists_gram hJ
  rw [trace_operatorMatrix_gram, gram, A.norm_adjoint_comp_self, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_hilbertSchmidtNorm A) _

open scoped Matrix.Norms.Elementwise

/-- The entrywise norm and the operator norm have separate proofs. -/
lemma matrix_abs_entry_le_trace_of_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) {i j : n} :
    |M i j| ≤ M.trace := by
  have hi : 0 ≤ M i i := hM.diag_nonneg
  have hj : 0 ≤ M j j := hM.diag_nonneg
  have htr_i : M i i ≤ M.trace := by
    rw [Matrix.trace]
    exact Finset.single_le_sum (f := fun k => M k k)
      (fun k _ => hM.diag_nonneg) (Finset.mem_univ i)
  have htr_j : M j j ≤ M.trace := by
    rw [Matrix.trace]
    exact Finset.single_le_sum (f := fun k => M k k)
      (fun k _ => hM.diag_nonneg) (Finset.mem_univ j)
  by_cases hij : i = j
  · subst j
    rw [abs_of_nonneg hi]
    exact htr_i
  · have hplus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
    have hminus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
    simp [Matrix.mulVec] at hplus hminus
    have hsym : M j i = M i j := by
      simpa using congrFun (congrFun hM.isHermitian.eq i) j
    rw [hsym] at hplus hminus
    rw [abs_le]
    constructor <;> nlinarith

lemma matrix_norm_le_trace_of_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    ‖M‖ ≤ M.trace := by
  rw [Matrix.norm_le_iff hM.trace_nonneg]
  intro i j
  simpa only [Real.norm_eq_abs] using
    matrix_abs_entry_le_trace_of_posSemidef hM (i := i) (j := j)

end FormalDP
