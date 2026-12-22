import FormalDP.Papers.PreciseEfficiency.Applications.Categorical.ThreeInfoRegion

/-!
# Papers / PreciseEfficiency / Applications / Categorical / ThreeLossOptimizers

The two loss-dependent optimizers from the three-category example.  The
supporting-plane argument is stated over the closed PSD information region, so
singular feasible matrices are retained through `extendedInverseLoss`.
-/

noncomputable section
open scoped Matrix ENNReal
namespace FormalDP

/-- The isotropic quadratic loss in the two free probability coordinates. -/
def categoricalThreeIsoWeight : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]

/-- The anisotropic quadratic loss in the two free probability coordinates. -/
def categoricalThreeAnisoWeight : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(13 : ℝ), 1; 1, 2]

/-- Supporting matrix for the isotropic candidate. -/
def categoricalThreeIsoSupport : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(8 : ℝ) / 3, -4 / 3; -4 / 3, 8 / 3]

/-- Supporting matrix for the anisotropic candidate. -/
def categoricalThreeAnisoSupport : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(18 : ℝ), -9; -9, 9]

/-- The isotropic candidate is positive definite. -/
theorem categoricalThreeIsoGram_posDef : categoricalThreeIsoGram.PosDef := by
  rw [categoricalThreeIsoGram_eq_simplex]
  exact categoricalSimplexGram_posDef 2

/-- The isotropic loss weight is positive definite. -/
theorem categoricalThreeIsoWeight_posDef : categoricalThreeIsoWeight.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [categoricalThreeIsoWeight]
  · intro x hx
    norm_num [categoricalThreeIsoWeight, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hsq : 0 < (x 0)^2 + (x 1)^2 := by
      by_contra hn
      have h0 : x 0 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hx
      funext i
      fin_cases i <;> simp [h0, h1]
    nlinarith [sq_nonneg (x 0 + x 1)]

/-- The anisotropic loss weight is positive definite. -/
theorem categoricalThreeAnisoWeight_posDef : categoricalThreeAnisoWeight.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [categoricalThreeAnisoWeight]
  · intro x hx
    norm_num [categoricalThreeAnisoWeight, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hsq : 0 < (x 0)^2 + (x 1)^2 := by
      by_contra hn
      have h0 : x 0 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hx
      funext i
      fin_cases i <;> simp [h0, h1]
    nlinarith [sq_nonneg (x 0 + x 1)]

/-- The two supporting matrices are positive semidefinite. -/
theorem categoricalThreeIsoSupport_posSemidef :
    categoricalThreeIsoSupport.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [categoricalThreeIsoSupport]
  · intro x
    norm_num [categoricalThreeIsoSupport, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

theorem categoricalThreeAnisoSupport_posSemidef :
    categoricalThreeAnisoSupport.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [categoricalThreeAnisoSupport]
  · intro x
    norm_num [categoricalThreeAnisoSupport, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]

/-- The supporting matrices are the inverse-loss gradients at the candidates. -/
theorem categoricalThreeIsoSupport_eq_gradient :
    categoricalThreeIsoGram⁻¹ * categoricalThreeIsoWeight * categoricalThreeIsoGram⁻¹ =
      categoricalThreeIsoSupport := by
  norm_num [categoricalThreeIsoGram, categoricalThreeGram, categoricalThreeIsoWeight,
    categoricalThreeIsoSupport, Matrix.inv_def, Matrix.det_fin_two]

theorem categoricalThreeAnisoSupport_eq_gradient :
    categoricalThreeAnisoGram⁻¹ * categoricalThreeAnisoWeight *
        categoricalThreeAnisoGram⁻¹ = categoricalThreeAnisoSupport := by
  norm_num [categoricalThreeAnisoGram, categoricalThreeGram, categoricalThreeAnisoWeight,
    categoricalThreeAnisoSupport, Matrix.inv_def, Matrix.det_fin_two]

/-- The candidate support planes are saturated by the corresponding candidates. -/
theorem categoricalThreeIsoSupport_trace_le {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : J ∈ categoricalGramRegion 2) :
    Matrix.trace (categoricalThreeIsoSupport * J) ≤ 4 := by
  rw [categoricalGramRegion_two_eq] at hJ
  obtain ⟨a, b, c, rfl, hp, ha, hb, hc⟩ := hJ
  simp [categoricalThreeIsoSupport, categoricalThreeGram, Matrix.trace]
  nlinarith [ha, hb, hc]

theorem categoricalThreeAnisoSupport_trace_le {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : J ∈ categoricalGramRegion 2) :
    Matrix.trace (categoricalThreeAnisoSupport * J) ≤ 18 := by
  rw [categoricalGramRegion_two_eq] at hJ
  obtain ⟨a, b, c, rfl, hp, ha, hb, hc⟩ := hJ
  simp [categoricalThreeAnisoSupport, categoricalThreeGram, Matrix.trace]
  nlinarith [ha, hc]

/-- A supporting plane for `A⁻¹ W A⁻¹` gives the inverse-loss lower bound at `A`.
The statement is finite because the tangent inequality is used only at positive
information matrices; singular feasible points are handled below. -/
theorem finiteInverseLoss_ge_of_support
    {W A J : Matrix (Fin 2) (Fin 2) ℝ} (hW : W.PosSemidef)
    (hA : A.PosDef) (hJ : J.PosDef)
    (hsupport : Matrix.trace ((A⁻¹ * W * A⁻¹) * J) ≤
      Matrix.trace ((A⁻¹ * W * A⁻¹) * A)) :
    finiteInverseLoss W A ≤ finiteInverseLoss W J := by
  letI := hA.isUnit.invertible
  letI := hJ.isUnit.invertible
  have ht := trace_mul_nonneg hW (inverse_tangent_posSemidef hA hJ)
  have hcycleJ : Matrix.trace (W * (A⁻¹ * J * A⁻¹)) =
      Matrix.trace ((A⁻¹ * W * A⁻¹) * J) := by
    rw [← Matrix.mul_assoc W, Matrix.trace_mul_cycle W (A⁻¹ * J) A⁻¹]
    simp only [Matrix.mul_assoc]
  have hcycleA : Matrix.trace ((A⁻¹ * W * A⁻¹) * A) =
      Matrix.trace (W * A⁻¹) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A⁻¹ (W * A⁻¹),
      Matrix.mul_inv_of_invertible, Matrix.one_mul]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, hcycleJ] at ht
  change 0 ≤ finiteInverseLoss W J - 2 * finiteInverseLoss W A +
      Matrix.trace ((A⁻¹ * W * A⁻¹) * J) at ht
  rw [hcycleA] at hsupport
  change Matrix.trace ((A⁻¹ * W * A⁻¹) * J) ≤ finiteInverseLoss W A at hsupport
  nlinarith

/-- The isotropic candidate minimizes the finite inverse loss on positive Grams. -/
theorem categoricalThreeIsoGram_finite_loss_min
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J ∈ categoricalGramRegion 2)
    (hp : J.PosDef) :
    finiteInverseLoss categoricalThreeIsoWeight categoricalThreeIsoGram ≤
      finiteInverseLoss categoricalThreeIsoWeight J := by
  apply finiteInverseLoss_ge_of_support categoricalThreeIsoWeight_posDef.posSemidef
    categoricalThreeIsoGram_posDef hp
  rw [categoricalThreeIsoSupport_eq_gradient]
  calc
    Matrix.trace (categoricalThreeIsoSupport * J) ≤ 4 :=
      categoricalThreeIsoSupport_trace_le hJ
    _ = Matrix.trace (categoricalThreeIsoSupport * categoricalThreeIsoGram) := by
      norm_num [categoricalThreeIsoSupport, categoricalThreeIsoGram,
        categoricalThreeGram, Matrix.trace]

/-- The anisotropic candidate minimizes the finite inverse loss on positive Grams. -/
theorem categoricalThreeAnisoGram_finite_loss_min
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J ∈ categoricalGramRegion 2)
    (hp : J.PosDef) :
    finiteInverseLoss categoricalThreeAnisoWeight categoricalThreeAnisoGram ≤
      finiteInverseLoss categoricalThreeAnisoWeight J := by
  apply finiteInverseLoss_ge_of_support categoricalThreeAnisoWeight_posDef.posSemidef
    categoricalThreeAnisoGram_posDef hp
  rw [categoricalThreeAnisoSupport_eq_gradient]
  calc
    Matrix.trace (categoricalThreeAnisoSupport * J) ≤ 18 :=
      categoricalThreeAnisoSupport_trace_le hJ
    _ = Matrix.trace (categoricalThreeAnisoSupport * categoricalThreeAnisoGram) := by
      norm_num [categoricalThreeAnisoSupport, categoricalThreeAnisoGram,
        categoricalThreeGram, Matrix.trace]

/-- Each candidate minimizes its extended loss on the closed PSD region,
including singular matrices whose loss is infinite. -/
theorem categoricalThreeIsoGram_extended_loss_min
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J ∈ categoricalGramRegion 2) :
    extendedInverseLoss categoricalThreeIsoWeight categoricalThreeIsoGram ≤
      extendedInverseLoss categoricalThreeIsoWeight J := by
  by_cases hf : extendedInverseLoss categoricalThreeIsoWeight J = ⊤
  · rw [hf]
    exact le_top
  · have hp := posDef_of_extendedInverseLoss_ne_top categoricalThreeIsoWeight_posDef hJ.1 hf
    rw [extendedInverseLoss_eq_finite categoricalThreeIsoWeight_posDef.posSemidef
        categoricalThreeIsoGram_posDef,
      extendedInverseLoss_eq_finite categoricalThreeIsoWeight_posDef.posSemidef hp]
    exact ENNReal.ofReal_le_ofReal (categoricalThreeIsoGram_finite_loss_min hJ hp)

theorem categoricalThreeAnisoGram_extended_loss_min
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J ∈ categoricalGramRegion 2) :
    extendedInverseLoss categoricalThreeAnisoWeight categoricalThreeAnisoGram ≤
      extendedInverseLoss categoricalThreeAnisoWeight J := by
  by_cases hf : extendedInverseLoss categoricalThreeAnisoWeight J = ⊤
  · rw [hf]
    exact le_top
  · have hp := posDef_of_extendedInverseLoss_ne_top categoricalThreeAnisoWeight_posDef hJ.1 hf
    rw [extendedInverseLoss_eq_finite categoricalThreeAnisoWeight_posDef.posSemidef
        categoricalThreeAnisoGram_posDef,
      extendedInverseLoss_eq_finite categoricalThreeAnisoWeight_posDef.posSemidef hp]
    exact ENNReal.ofReal_le_ofReal (categoricalThreeAnisoGram_finite_loss_min hJ hp)

/-- Strict convexity upgrades an extended-loss minimum to uniqueness. -/
theorem categoricalThree_unique_of_extended_loss_min
    {W A : Matrix (Fin 2) (Fin 2) ℝ} (hW : W.PosDef) (hA : A.PosDef)
    (hAfeas : A ∈ categoricalGramRegion 2)
    (hlower : ∀ J : Matrix (Fin 2) (Fin 2) ℝ, J ∈ categoricalGramRegion 2 →
      extendedInverseLoss W A ≤ extendedInverseLoss W J)
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J ∈ categoricalGramRegion 2)
    (heq : extendedInverseLoss W J = extendedInverseLoss W A) : J = A := by
  by_contra hne
  have hfa : extendedInverseLoss W A ≠ ⊤ := extendedInverseLoss_ne_top hW.posSemidef hA
  have hfj : extendedInverseLoss W J ≠ ⊤ := by rw [heq]; exact hfa
  have hpJ := posDef_of_extendedInverseLoss_ne_top hW hJ.1 hfj
  have hfa' : finiteInverseLoss W A = finiteInverseLoss W J := by
    have hh := congrArg ENNReal.toReal heq
    rw [extendedInverseLoss_eq_finite hW.posSemidef hA,
      extendedInverseLoss_eq_finite hW.posSemidef hpJ,
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hA),
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hpJ)] at hh
    exact hh.symm
  let C := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • J
  have hC : C ∈ categoricalGramRegion 2 := by
    exact categoricalGramRegion_convex 2 hAfeas hJ (by norm_num) (by norm_num) (by norm_num)
  have hpC : C.PosDef := by
    exact posDef_convexCombination hA hpJ (by norm_num) (by norm_num) (by norm_num)
  have hle : extendedInverseLoss W A ≤ extendedInverseLoss W C := hlower C hC
  have hle' : finiteInverseLoss W A ≤ finiteInverseLoss W C := by
    rw [extendedInverseLoss_eq_finite hW.posSemidef hA,
      extendedInverseLoss_eq_finite hW.posSemidef hpC] at hle
    exact (ENNReal.ofReal_le_ofReal_iff
      (finiteInverseLoss_nonneg hW.posSemidef hpC)).mp hle
  have hstrict := finiteInverseLoss_strict_convexCombination hW hA hpJ (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp [C] at hle' hstrict
  rw [hfa'] at hstrict
  linarith

/-- The isotropic candidate is the unique extended-loss minimizer. -/
theorem categoricalThreeIsoGram_unique_optimizer
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J ∈ categoricalGramRegion 2)
    (heq : extendedInverseLoss categoricalThreeIsoWeight J =
      extendedInverseLoss categoricalThreeIsoWeight categoricalThreeIsoGram) :
    J = categoricalThreeIsoGram := by
  exact categoricalThree_unique_of_extended_loss_min categoricalThreeIsoWeight_posDef
    categoricalThreeIsoGram_posDef categoricalThreeIsoGram_mem
    (fun K hK => categoricalThreeIsoGram_extended_loss_min hK) hJ heq

/-- The anisotropic candidate is the unique extended-loss minimizer. -/
theorem categoricalThreeAnisoGram_unique_optimizer
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J ∈ categoricalGramRegion 2)
    (heq : extendedInverseLoss categoricalThreeAnisoWeight J =
      extendedInverseLoss categoricalThreeAnisoWeight categoricalThreeAnisoGram) :
    J = categoricalThreeAnisoGram := by
  exact categoricalThree_unique_of_extended_loss_min categoricalThreeAnisoWeight_posDef
    categoricalThreeAnisoGram_posDef categoricalThreeAnisoGram_mem
    (fun K hK => categoricalThreeAnisoGram_extended_loss_min hK) hJ heq

/-- Explicit inverses and the four finite objective values in the example. -/
theorem categoricalThreeIsoGram_inv :
    categoricalThreeIsoGram⁻¹ = !![(4 : ℝ) / 3, -2 / 3; -2 / 3, 4 / 3] := by
  norm_num [categoricalThreeIsoGram, categoricalThreeGram, Matrix.inv_def, Matrix.det_fin_two]

theorem categoricalThreeAnisoGram_inv :
    categoricalThreeAnisoGram⁻¹ = !![(6 : ℝ) / 5, -3 / 5; -3 / 5, 9 / 5] := by
  norm_num [categoricalThreeAnisoGram, categoricalThreeGram, Matrix.inv_def, Matrix.det_fin_two]

theorem categoricalThreeIsoGram_iso_loss :
    finiteInverseLoss categoricalThreeIsoWeight categoricalThreeIsoGram = 4 := by
  norm_num [finiteInverseLoss, categoricalThreeIsoWeight, categoricalThreeIsoGram_inv,
    Matrix.trace]

theorem categoricalThreeAnisoGram_aniso_loss :
    finiteInverseLoss categoricalThreeAnisoWeight categoricalThreeAnisoGram = 18 := by
  norm_num [finiteInverseLoss, categoricalThreeAnisoWeight, categoricalThreeAnisoGram_inv,
    Matrix.trace]

theorem categoricalThreeAnisoGram_iso_loss :
    finiteInverseLoss categoricalThreeIsoWeight categoricalThreeAnisoGram = (24 : ℝ) / 5 := by
  norm_num [finiteInverseLoss, categoricalThreeIsoWeight, categoricalThreeAnisoGram_inv,
    Matrix.trace]

theorem categoricalThreeIsoGram_aniso_loss :
    finiteInverseLoss categoricalThreeAnisoWeight categoricalThreeIsoGram = (56 : ℝ) / 3 := by
  norm_num [finiteInverseLoss, categoricalThreeAnisoWeight, categoricalThreeIsoGram_inv,
    Matrix.trace]

/-- The article's half-trace convention gives `2, 9, 12/5, 28/3`. -/
theorem categoricalThree_half_loss_values :
    (1 / 2 : ℝ) * finiteInverseLoss categoricalThreeIsoWeight categoricalThreeIsoGram = 2 ∧
    (1 / 2 : ℝ) * finiteInverseLoss categoricalThreeAnisoWeight categoricalThreeAnisoGram = 9 ∧
    (1 / 2 : ℝ) * finiteInverseLoss categoricalThreeIsoWeight categoricalThreeAnisoGram = 12 / 5 ∧
    (1 / 2 : ℝ) * finiteInverseLoss categoricalThreeAnisoWeight categoricalThreeIsoGram = 28 / 3 := by
  rw [categoricalThreeIsoGram_iso_loss, categoricalThreeAnisoGram_aniso_loss,
    categoricalThreeAnisoGram_iso_loss, categoricalThreeIsoGram_aniso_loss]
  norm_num

/-- The two optimizing information matrices are not Loewner-comparable. -/
theorem categoricalThree_optimizer_difference_det :
    Matrix.det (categoricalThreeIsoGram - categoricalThreeAnisoGram) = -(1 : ℝ) / 36 := by
  norm_num [categoricalThreeIsoGram, categoricalThreeAnisoGram, categoricalThreeGram,
    Matrix.det_fin_two]

end FormalDP
