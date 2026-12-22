import FormalDP.LinearAlgebra.RegularizedOperator
import FormalDP.LinearAlgebra.InverseLoss
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Field.Basic

/-!
# Linear configuration classes in arbitrary Hilbert spaces

Manuscript: `lem:trans-config-linear`. The same nonempty index class is used
for both infima. Its score maps and actual covariance operators are inputs;
the asserted configuration relation is exactly the hypothesis of the lemma.
The Hilbert codomain is not assumed finite-dimensional or separable.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Actual inverse-covariance information on the manuscript common scale. -/
def hilbertConfigurationInformation (U : E p →L[ℝ] H) (C : H →L[ℝ] H)
    (β : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  operatorMatrix p (regularizedHilbertInformation U C β ((1 - β) / 2))

/-- The original inverse-information identity for an arbitrary Hilbert configuration. -/
theorem hilbertConfigurationInformation_inv (U : E p →L[ℝ] H)
    (hU : Function.Injective U) (C : H →L[ℝ] H)
    {V : E p →L[ℝ] E p} (hV : PositiveDefinite V)
    (hC : C = U.comp (V.comp U.adjoint)) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    (hilbertConfigurationInformation U C β)⁻¹ =
      β • operatorMatrix p V + ((1 - β) / 2) • (operatorMatrix p (gram U))⁻¹ := by
  rw [hilbertConfigurationInformation, hC]
  exact regularizedHilbertInformation_configuration_inv U hU
    ((operatorMatrix_posSemidef_iff V).mp ((operatorMatrix_posDef_iff V).mpr hV).posSemidef)
    hβ (by linarith)

/-- The information is strictly positive, so no total-inverse singular branch is used. -/
theorem hilbertConfigurationInformation_posDef (U : E p →L[ℝ] H)
    (hU : Function.Injective U) (C : H →L[ℝ] H)
    {V : E p →L[ℝ] E p} (hV : PositiveDefinite V)
    (hC : C = U.comp (V.comp U.adjoint)) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    (hilbertConfigurationInformation U C β).PosDef := by
  have hv := (operatorMatrix_posSemidef_iff V).mp ((operatorMatrix_posDef_iff V).mpr hV).posSemidef
  have hb := (operatorMatrix_posDef_iff _).mpr
    (hilbertConfiguration_inverseCandidate_posDef U hU hv hβ
      (show 0 < (1 - β) / 2 by linarith))
  simp only [map_add, map_smul, matrixInverseOperator,
    ContinuousLinearEquiv.apply_symm_apply] at hb
  rw [hilbertConfigurationInformation, hC,
    regularizedHilbertInformation_configuration_matrix U hU hv hβ (by linarith)]
  exact hb.inv

/-- Each configuration has the same sampling term and its own inverse-Gram privacy term. -/
theorem hilbertConfigurationLoss_decomposition (U : E p →L[ℝ] H)
    (hU : Function.Injective U) (C : H →L[ℝ] H)
    {V : E p →L[ℝ] E p} (hV : PositiveDefinite V)
    (hC : C = U.comp (V.comp U.adjoint)) (W : Matrix (Fin p) (Fin p) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    finiteInverseLoss W (hilbertConfigurationInformation U C β) =
      β * Matrix.trace (W * operatorMatrix p V) +
        (1 - β) * ((1 / 2 : ℝ) * finiteInverseLoss W (operatorMatrix p (gram U))) := by
  rw [finiteInverseLoss, hilbertConfigurationInformation_inv U hU C hV hC hβ hβ1]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, finiteInverseLoss]
  ring

/-- Finite-dimensional observations give exactly the existing unified matrix
information, so the Hilbert extension preserves the original information interface. -/
theorem hilbertConfigurationInformation_eq_unifiedMatrixInformation {r : ℕ}
    (U : E p →L[ℝ] E r) (hU : Function.Injective U)
    {V : E p →L[ℝ] E p} (hV : PositiveDefinite V)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    hilbertConfigurationInformation U (U.comp (V.comp U.adjoint)) β =
      unifiedMatrixInformation (rectangularOperatorMatrix U)
        (by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            ((operatorMatrix_posDef_iff V).mpr hV).posSemidef.mul_mul_conjTranspose_same
              (rectangularOperatorMatrix U)) ⟨hβ, hβ1.le⟩ := by
  have hj := (operatorMatrix_posDef_iff _).mpr (gram_positiveDefinite_of_injective U hU)
  rw [operatorMatrix_rectangular_gram] at hj
  rw [hilbertConfigurationInformation, regularizedHilbertInformation_configuration_matrix U hU
    ((operatorMatrix_posSemidef_iff V).mp ((operatorMatrix_posDef_iff V).mpr hV).posSemidef)
      hβ (by linarith),
    rectangularConfiguration_information _ ((operatorMatrix_posDef_iff V).mpr hV)
      hj ⟨hβ, hβ1.le⟩, operatorMatrix_rectangular_gram]

variable {ι : Type*}

/-- Transition value over the exact supplied configuration class. -/
def hilbertConfigurationClassConstant (U : ι → E p →L[ℝ] H) (C : ι → H →L[ℝ] H)
    (W : Matrix (Fin p) (Fin p) ℝ) (β : ℝ) : ℝ :=
  ⨅ i, finiteInverseLoss W (hilbertConfigurationInformation (U i) (C i) β)

/-- Privacy value over the same class, with the manuscript factor one half. -/
def hilbertConfigurationPrivacyConstant (U : ι → E p →L[ℝ] H)
    (W : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⨅ i, finiteInverseLoss W (operatorMatrix p (gram (U i)))

/-- The class-restricted constant interpolates exactly; no minimizer is presumed to exist. -/
theorem hilbertConfigurationClassConstant_interpolation [Nonempty ι]
    (U : ι → E p →L[ℝ] H) (hU : ∀ i, Function.Injective (U i))
    (C : ι → H →L[ℝ] H) {V : E p →L[ℝ] E p} (hV : PositiveDefinite V)
    (hC : ∀ i, C i = (U i).comp (V.comp (U i).adjoint))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    hilbertConfigurationClassConstant U C W β =
      β * Matrix.trace (W * operatorMatrix p V) +
        (1 - β) * hilbertConfigurationPrivacyConstant U W := by
  let f : ι → ℝ := fun i => finiteInverseLoss W (operatorMatrix p (gram (U i)))
  have hf : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro y ⟨i, rfl⟩
    exact finiteInverseLoss_nonneg hW
      ((operatorMatrix_posDef_iff _).mpr (gram_positiveDefinite_of_injective (U i) (hU i)))
  let c := (1 - β) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  let b := β * Matrix.trace (W * operatorMatrix p V)
  have ht := ((OrderIso.mulLeft₀ c hc).trans (OrderIso.addLeft b)).map_ciInf hf
  have he : ∀ i, finiteInverseLoss W (hilbertConfigurationInformation (U i) (C i) β) =
      b + c * f i := by
    intro i
    rw [hilbertConfigurationLoss_decomposition (U i) (hU i) (C i) hV (hC i) W hβ hβ1]
    dsimp [b, c, f]
    ring
  unfold hilbertConfigurationClassConstant
  simp_rw [he]
  change (⨅ i, b + c * f i) = b + (1 - β) * ((1 / 2 : ℝ) * ⨅ i, f i)
  calc
    _ = b + c * ⨅ i, f i := ht.symm
    _ = _ := by dsimp [c]; ring

/-- Exactly the same configurations attain the transition and privacy infima.
This equivalence allows the common minimizer set to be empty. -/
theorem hilbertConfigurationClassConstant_attains_iff [Nonempty ι]
    (U : ι → E p →L[ℝ] H) (hU : ∀ i, Function.Injective (U i))
    (C : ι → H →L[ℝ] H) {V : E p →L[ℝ] E p} (hV : PositiveDefinite V)
    (hC : ∀ i, C i = (U i).comp (V.comp (U i).adjoint))
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosSemidef)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (i : ι) :
    finiteInverseLoss W (hilbertConfigurationInformation (U i) (C i) β) =
        hilbertConfigurationClassConstant U C W β ↔
      (1 / 2 : ℝ) * finiteInverseLoss W (operatorMatrix p (gram (U i))) =
        hilbertConfigurationPrivacyConstant U W := by
  rw [hilbertConfigurationLoss_decomposition (U i) (hU i) (C i) hV (hC i) W hβ hβ1,
    hilbertConfigurationClassConstant_interpolation U hU C hV hC hW hβ hβ1]
  constructor
  · intro h
    exact (mul_left_cancel₀ (sub_pos.mpr hβ1).ne') (add_left_cancel h)
  · intro h
    rw [h]

end FormalDP
end
