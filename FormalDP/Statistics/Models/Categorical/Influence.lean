import FormalDP.Statistics.Models.Categorical.Model
import FormalDP.LinearAlgebra.InverseLoss

/-!
# Efficient readouts of finite probability increments

The full-coordinate Fisher matrix Bᵀ diag(π)⁻¹ B and readout
J I⁻¹ Bᵀ diag(π)⁻¹ used by `eq:compact-finite-sampling-estimator`.
These are statistical identities; count-space norms and privacy are separate.
-/

noncomputable section
open scoped Matrix
namespace FormalDP
variable {C : Type*} [Fintype C] [DecidableEq C] {p m : ℕ}

def finiteProbabilityInformation (π : C → ℝ) (B : Matrix C (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  B.transpose * Matrix.diagonal (fun i => (π i)⁻¹) * B

def finiteProbabilityReadout (π : C → ℝ) (B : Matrix C (Fin p) ℝ)
    (J : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) C ℝ :=
  J * (finiteProbabilityInformation π B)⁻¹ * B.transpose * Matrix.diagonal (fun i => (π i)⁻¹)

/-- Positive cell probabilities and an injective probability derivative
give strictly positive Fisher information, including a zero-dimensional domain. -/
theorem finiteProbabilityInformation_posDef (π : C → ℝ) (B : Matrix C (Fin p) ℝ)
    (hπ : ∀ i, 0 < π i) (hB : Function.Injective B.mulVec) :
    (finiteProbabilityInformation π B).PosDef := by
  simpa only [finiteProbabilityInformation, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal (fun i => inv_pos.mpr (hπ i))).conjTranspose_mul_mul_same hB

/-- The readout has the required derivative at the selected center. -/
theorem finiteProbabilityReadout_derivative (π : C → ℝ) (B : Matrix C (Fin p) ℝ)
    (J : Matrix (Fin m) (Fin p) ℝ) (hI : (finiteProbabilityInformation π B).PosDef) :
    finiteProbabilityReadout π B J * B = J := by
  have hi := Matrix.nonsing_inv_mul (finiteProbabilityInformation π B)
    (isUnit_iff_ne_zero.mpr hI.det_pos.ne')
  calc
    _ = J * ((finiteProbabilityInformation π B)⁻¹ * finiteProbabilityInformation π B) := by
      simp only [finiteProbabilityReadout, finiteProbabilityInformation, Matrix.mul_assoc]
    _ = J := by rw [hi, Matrix.mul_one]

theorem finiteProbabilityReadout_mul_mass (π : C → ℝ) (B : Matrix C (Fin p) ℝ)
    (J : Matrix (Fin m) (Fin p) ℝ) (hπ : ∀ i, π i ≠ 0) :
    finiteProbabilityReadout π B J * Matrix.diagonal π =
      J * (finiteProbabilityInformation π B)⁻¹ * B.transpose := by
  have hd : Matrix.diagonal (fun i => (π i)⁻¹) * Matrix.diagonal π = (1 : Matrix C C ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hπ _), Matrix.diagonal_one]
  simp only [finiteProbabilityReadout, Matrix.mul_assoc, hd, Matrix.mul_one]

/-- Probability derivatives have zero column sums, so the efficient readout
annihilates the center probability vector. -/
theorem finiteProbabilityReadout_centered (π : C → ℝ) (B : Matrix C (Fin p) ℝ)
    (J : Matrix (Fin m) (Fin p) ℝ) (hπ : ∀ i, π i ≠ 0)
    (hB : ∀ j, ∑ i, B i j = 0) : finiteProbabilityReadout π B J *ᵥ π = 0 := by
  have hmass : Matrix.diagonal π *ᵥ (fun _ => (1 : ℝ)) = π := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  calc
    _ = (finiteProbabilityReadout π B J * Matrix.diagonal π) *ᵥ (fun _ => 1) := by
      rw [← Matrix.mulVec_mulVec, hmass]
    _ = (J * (finiteProbabilityInformation π B)⁻¹ * B.transpose) *ᵥ (fun _ => 1) := by
      rw [finiteProbabilityReadout_mul_mass π B J hπ]
    _ = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hz : B.transpose *ᵥ (fun _ => (1 : ℝ)) = 0 := by
        ext j
        simpa [Matrix.mulVec, dotProduct] using hB j
      rw [hz, Matrix.mulVec_zero]

/-- The actual multinomial covariance gives the efficient target covariance. -/
theorem finiteProbabilityReadout_covariance (π : C → ℝ) (B : Matrix C (Fin p) ℝ)
    (J : Matrix (Fin m) (Fin p) ℝ) (hπ : ∀ i, π i ≠ 0)
    (hB : ∀ j, ∑ i, B i j = 0) (hI : (finiteProbabilityInformation π B).PosDef) :
    finiteProbabilityReadout π B J * (Matrix.diagonal π - Matrix.vecMulVec π π) *
        (finiteProbabilityReadout π B J).transpose =
      J * (finiteProbabilityInformation π B)⁻¹ * J.transpose := by
  have hc := finiteProbabilityReadout_centered π B J hπ hB
  have hm : finiteProbabilityReadout π B J * Matrix.diagonal π *
      (finiteProbabilityReadout π B J).transpose =
      J * (finiteProbabilityInformation π B)⁻¹ * J.transpose := by
    rw [finiteProbabilityReadout_mul_mass π B J hπ, Matrix.mul_assoc,
      ← Matrix.transpose_mul, finiteProbabilityReadout_derivative π B J hI]
  rw [Matrix.mul_sub, Matrix.sub_mul, hm, Matrix.mul_vecMulVec, hc]
  simp

/-- Readout continuity follows from positive information at every center;
no continuous choice of a matrix inverse is supplied. -/
theorem finiteProbabilityReadout_continuous {S : Type*} [TopologicalSpace S]
    (π : S → C → ℝ) (B : S → Matrix C (Fin p) ℝ) (J : S → Matrix (Fin m) (Fin p) ℝ)
    (hπ : Continuous π) (hB : Continuous B) (hJ : Continuous J)
    (hπpos : ∀ t i, 0 < π t i)
    (hI : ∀ t, (finiteProbabilityInformation (π t) (B t)).PosDef) :
    Continuous (fun t => finiteProbabilityReadout (π t) (B t) (J t)) := by
  have hw : Continuous (fun t => Matrix.diagonal (fun i => (π t i)⁻¹)) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact ((continuous_apply i).comp hπ).inv₀ (fun t => (hπpos t i).ne')
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  have hinfo : Continuous (fun t => finiteProbabilityInformation (π t) (B t)) :=
    (hB.matrix_transpose.matrix_mul hw).matrix_mul hB
  have hinv : Continuous (fun t => (finiteProbabilityInformation (π t) (B t))⁻¹) :=
    continuous_iff_continuousAt.mpr (fun t => (posDef_inverse_continuousAt (hI t)).comp
      (f := fun t : S => finiteProbabilityInformation (π t) (B t)) hinfo.continuousAt)
  exact ((hJ.matrix_mul hinv).matrix_mul hB.matrix_transpose).matrix_mul hw

variable {d : ℕ}

/-- Baseline restoration identifies full-cell Fisher information with the
actual categorical precision, including zero parameter dimension. -/
theorem categoricalBaselineMatrix_information (q : E d) :
    finiteProbabilityInformation (categoricalWeight q) (categoricalBaselineMatrix d) =
      categoricalPrecision q := by
  ext i j
  simp [finiteProbabilityInformation, Matrix.mul_apply,
    Matrix.transpose_apply, categoricalBaselineMatrix, categoricalWeight,
    categoricalPrecision, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  split_ifs <;> simp_all [add_comm]

/-- The full-cell formula for any rectangular probability derivative is
exactly the usual Fisher congruence in free probability coordinates. -/
theorem categoricalProbabilityInformation_eq (q : E d) (B : Matrix (Fin d) (Fin p) ℝ) :
    finiteProbabilityInformation (categoricalWeight q) (categoricalBaselineMatrix d * B) =
      B.transpose * categoricalPrecision q * B := by
  rw [← categoricalBaselineMatrix_information q]
  simp only [finiteProbabilityInformation, Matrix.transpose_mul, Matrix.mul_assoc]

end FormalDP
