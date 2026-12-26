import FormalDP.LinearAlgebra.SchurLoss

/-!
# Regularized Gram resolvents

Woodbury reduction and a Schur epigraph valid for singular Gram matrices,
nonnegative sampling weight and strictly positive isotropic regularization.
-/
noncomputable section
open scoped Matrix MatrixOrder
namespace FormalDP
variable {m d : ℕ}

/-- The invertible denominator in the full Gram coordinates. -/
def gramResolventDenominator (G V : Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  1+(a*c⁻¹) • (CFC.sqrt V*G*CFC.sqrt V)

/-- Woodbury form of F(a Fᵀ V F+c I)⁻¹Fᵀ, expressed only through G=FFᵀ. -/
def regularizedGramResolvent (G V : Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  c⁻¹ • G-(a*c⁻¹^2) • (G*CFC.sqrt V*(gramResolventDenominator G V a c)⁻¹*CFC.sqrt V*G)

/-- The exact first block constraint in the finite-alphabet unified SDP. -/
def gramResolventBlock (G V T : Matrix (Fin m) (Fin m) ℝ) (a c : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (c⁻¹ • G-T) ((Real.sqrt a*c⁻¹) • (G*CFC.sqrt V))
    ((Real.sqrt a*c⁻¹) • (CFC.sqrt V*G)) (gramResolventDenominator G V a c)

theorem gramResolventDenominator_posDef {G V : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (gramResolventDenominator G V a c).PosDef := by
  have hQ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian
  apply Matrix.PosDef.one.add_posSemidef
  apply Matrix.PosSemidef.smul _ (mul_nonneg ha (inv_pos.mpr hc).le)
  simpa only [hQ.eq] using hG.conjTranspose_mul_mul_same (CFC.sqrt V)

/-- Schur elimination of the first block is exact, with no inverse of G. -/
theorem gramResolventBlock_iff {G V T : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (gramResolventBlock G V T a c).PosSemidef ↔ (regularizedGramResolvent G V a c-T).PosSemidef := by
  have hD := gramResolventDenominator_posDef (V := V) hG ha hc
  letI := hD.isUnit.invertible
  have hQ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian
  have hK : (((Real.sqrt a*c⁻¹) • (G*CFC.sqrt V)) : Matrix (Fin m) (Fin m) ℝ).conjTranspose =
      (Real.sqrt a*c⁻¹) • (CFC.sqrt V*G) := by
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul, hQ.eq, hG.isHermitian.eq]
  unfold gramResolventBlock
  rw [← hK, hD.fromBlocks₂₂, hK]
  apply Iff.of_eq
  congr 1
  unfold regularizedGramResolvent
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (Real.sqrt a*c⁻¹)*(Real.sqrt a*c⁻¹) = a*c⁻¹^2 by nlinarith [Real.sq_sqrt ha]]
  simp only [Matrix.mul_assoc]
  abel


/-- The resolvent is exactly the information from any rectangular Gram factor;
the proof never inverts the Gram or sampling covariance. -/
theorem regularizedGramResolvent_eq_factor (F : Matrix (Fin m) (Fin d) ℝ)
    {V : Matrix (Fin m) (Fin m) ℝ} (hV : V.PosSemidef)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    regularizedGramResolvent (F*F.transpose) V a c =
      F*(a • (F.transpose*V*F)+c • 1)⁻¹*F.transpose := by
  let Q := CFC.sqrt V
  let U := Real.sqrt a • (Q*F)
  have hQ : Q.conjTranspose = Q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  have hQt : Q.transpose = Q := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hQQ : Q*Q = V := CFC.sqrt_mul_sqrt_self V hV.nonneg
  have hUt : U.transpose = Real.sqrt a • (F.transpose*Q) := by
    simp only [U, Matrix.transpose_smul, Matrix.transpose_mul, hQt]
  have hUU : U.transpose*U = a • (F.transpose*V*F) := by
    rw [hUt]
    dsimp only [U]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, Real.sq_sqrt ha]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q F, hQQ, ← Matrix.mul_assoc]
  have hUU' : U*U.transpose = a • (Q*(F*F.transpose)*Q) := by
    rw [hUt]
    dsimp only [U]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, Real.sq_sqrt ha, Matrix.mul_assoc]
  letI : Invertible c := invertibleOfNonzero hc.ne'
  have hci : (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • 1 := by
    rw [Matrix.inv_smul (A := (1 : Matrix (Fin d) (Fin d) ℝ)) c (by simp), invOf_eq_inv, inv_one]
  have hGi : (F*F.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose F
  have hD := gramResolventDenominator_posDef (V := V) hGi ha hc
  have hd : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ + U*(c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹*U.transpose =
      gramResolventDenominator (F*F.transpose) V a c := by
    rw [inv_one, hci, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU', smul_smul]
    simp only [gramResolventDenominator, Q, mul_comm c⁻¹ a]
  have hw := Matrix.add_mul_mul_inv_eq_sub (c • (1 : Matrix (Fin d) (Fin d) ℝ)) U.transpose
    (1 : Matrix (Fin m) (Fin m) ℝ) U (Matrix.PosDef.one.smul hc).isUnit
    Matrix.PosDef.one.isUnit (by rw [hd]; exact hD.isUnit)
  rw [hd, Matrix.mul_one, hUU, add_comm (c • (1 : Matrix (Fin d) (Fin d) ℝ)), hci] at hw
  have hh := congrArg (fun K : Matrix (Fin d) (Fin d) ℝ => F*K*F.transpose) hw
  rw [hh]
  unfold regularizedGramResolvent
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, smul_smul, U, Matrix.transpose_smul, Matrix.transpose_mul, hQt]
  simp only [Matrix.mul_assoc]
  congr 1
  congr 1
  ring_nf
  rw [Real.sq_sqrt ha]
  ring


/-- The resolvent is PSD even when the original Gram is singular. -/
theorem regularizedGramResolvent_posSemidef {G V : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) (hV : V.PosSemidef) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (regularizedGramResolvent G V a c).PosSemidef := by
  let F := CFC.sqrt G
  have hF : F.transpose = F := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
  have hFF : F*F.transpose = G := by rw [hF]; exact CFC.sqrt_mul_sqrt_self G hG.nonneg
  rw [← hFF, regularizedGramResolvent_eq_factor F hV ha hc]
  have hcov : (F.transpose*V*F).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.conjTranspose_mul_mul_same F
  have hN := Matrix.PosDef.posSemidef_add (hcov.smul ha) (Matrix.PosDef.one.smul hc)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hN.inv.posSemidef.mul_mul_conjTranspose_same F

/-- Continuity holds on the entire closed PSD cone; no rank constraint is imposed. -/
theorem regularizedGramResolvent_continuousOn (V : Matrix (Fin m) (Fin m) ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ContinuousOn (fun G => regularizedGramResolvent G V a c) {G | G.PosSemidef} := by
  intro G hG
  have hden : Continuous (fun G : Matrix (Fin m) (Fin m) ℝ => gramResolventDenominator G V a c) := by
    unfold gramResolventDenominator
    fun_prop
  have hi : ContinuousAt (fun H : Matrix (Fin m) (Fin m) ℝ => (gramResolventDenominator H V a c)⁻¹) G :=
    ContinuousAt.comp (f := fun H : Matrix (Fin m) (Fin m) ℝ => gramResolventDenominator H V a c)
      (posDef_inverse_continuousAt (gramResolventDenominator_posDef (V := V) hG ha hc)) hden.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold regularizedGramResolvent
  apply ContinuousAt.fun_sub
  · exact continuousAt_const.fun_smul continuousAt_id
  · apply ContinuousAt.fun_smul continuousAt_const
    exact (((continuousAt_id.fun_mul continuousAt_const).fun_mul hi).fun_mul continuousAt_const).fun_mul continuousAt_id

/-- At zero sampling weight the full resolvent is just inverse-noise scaling. -/
theorem regularizedGramResolvent_zero (G V : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    regularizedGramResolvent G V 0 c = c⁻¹ • G := by
  simp [regularizedGramResolvent]

end FormalDP
