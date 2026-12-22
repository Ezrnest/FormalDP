import FormalDP.Papers.FederatedVanTrees.Domination.DominatedDual
import FormalDP.Papers.FederatedVanTrees.Domination.CompactRisk

/-!
# Original-round risk bounds under arbitrary fixed domination

The input densities are measurable in the data for each parameter
on the compact domain. Every reference measure is allowed to be
non-sigma-finite. No normalization or measurability is required
outside the domain.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol
namespace IsPrivateTranscript
variable {p d : ℕ} {ι V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
    [MeasurableSpace.CountablyGenerated V] {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {P : Kernel (∀ i, Dataset (X i) (n i)) V} [IsMarkovKernel P]
variable {Θ : Set (E p)} (π : CompactPrior Θ) (hρ : ∀ i, 0 ≤ ρ i)
    (hP : IsPrivateTranscript P ρ) (F : DominatedSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

section Heterogeneous
include hρ hP hi

/-- B.2 with original record laws and information, under exactly
one fixed reference measure for each record. -/
theorem dominatedFunctionalVanTrees (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro L
  rw [← F.model_value π hi hρ (fun J => ENNReal.ofReal (Matrix.trace (L * J⁻¹ * Lᵀ))),
      ← F.model_risk π P (fun θ g => ENNReal.ofReal (‖f g - ψ θ‖^2))]
  exact hP.compactFunctionalVanTrees π hρ (F.model π) (F.model_integrable π hi) ψ hψ f hf

/-- Attained functional dual in the original coordinates. The primal
equality holds for all target dimensions. -/
theorem dominatedFunctionalVanTrees_dual (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y, F.dual π ρ L Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro L
  rw [← F.functional_dual π hi hρ L]
  exact hP.dominatedFunctionalVanTrees π hρ F hi ψ hψ f hf

/-- B.2 with the local rank caps in the printed formula, including
rank-zero information. -/
theorem dominatedFunctionalVanTrees_capped (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ,
      traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro L
  rw [← F.functional_dual_capped π hi hρ L]
  exact hP.dominatedFunctionalVanTrees π hρ F hi ψ hψ f hf

/-- III.4. The infimum is taken using the original domain constraints. -/
theorem dominatedMatrixVanTrees (f : V → E p) (hf : Measurable f) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  rw [← F.model_value π hi hρ (extendedInverseLoss 1),
      ← F.model_risk π P (fun θ g => ENNReal.ofReal (‖f g - θ‖^2))]
  exact hP.compactMatrixVanTrees π hρ (F.model π) (F.model_integrable π hi) f hf

/-- The dual lower bound obtained by substituting III.5 into III.4. -/
theorem dominatedMatrixVanTrees_dual (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin p) ℝ, F.dual π ρ 1 Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  rw [← (F.exact_matrix_dual π hi hρ).1]
  exact hP.dominatedMatrixVanTrees π hρ F hi f hf

theorem dominatedHeterogeneousVanTrees (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  have he : (∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) =
      ∫ θ, heterogeneousTraceBudget n ρ ((F.model π).info θ) ∂π.law := by
    refine integral_congr_ae ?_
    filter_upwards [π.ae_interior] with θ hθ
    rw [F.model_info π hθ]
  rw [he, ← F.model_risk π P (fun θ g => ENNReal.ofReal (‖f g - θ‖^2))]
  exact hP.compactHeterogeneousVanTrees π hρ (F.model π) (F.model_integrable π hi) f hf

/-- B.3 directly in terms of the real target and the original local
Fisher matrices. -/
theorem dominatedScalarVanTrees (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → ℝ) (hf : Measurable f) :
    let a := (∫ θ, gradient ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ)^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro a J
  have he : J = π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • (F.model π).info θ i ∂π.law := by
    refine congrArg (π.information + ·) (integral_congr_ae ?_)
    filter_upwards [π.ae_interior] with θ hθ
    rw [F.model_info π hθ]
  rw [he, ← F.model_risk π P (fun θ g => ENNReal.ofReal ((f g - ψ θ)^2))]
  exact hP.compactScalarVanTrees π hρ (F.model π) (F.model_integrable π hi) ψ hψ f hf

end Heterogeneous

variable {W : Type*} [MeasurableSpace W]
    {Q : Kernel (∀ i, Dataset W (n i)) V} [IsMarkovKernel Q]

include hρ in
/-- III.2 for a common record distribution. The statement refers only
to the given likelihood, prior and public history. -/
theorem dominatedVanTrees (hQ : IsPrivateTranscript Q ρ) (M₀ : DominatedFamily Θ W)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • M₀.information θ‖) π.law)
    (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (M₀.information θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind Q ∂π.law := by
  let R : DominatedSample Θ (fun _ : ι => W) n := fun _ _ => M₀
  have he (θ : E p) (i : ι) : R.siteInformation θ i = (n i : ℝ) • M₀.information θ := by
    simp only [DominatedSample.siteInformation, R, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ (n i) (M₀.information θ)).symm
  have hi' (i : ι) : Integrable (fun θ => ‖R.siteInformation θ i‖) π.law := by
    simp_rw [he]
    exact hi i
  have h := hQ.dominatedHeterogeneousVanTrees π hρ R hi' f hf
  have hj (θ) : R.info θ = (fun i => operatorMatrix p ((n i : ℝ) • M₀.information θ)) := by
    funext i
    rw [DominatedSample.info, he]
  simp_rw [hj, heterogeneousTraceBudget_iid] at h
  exact h

end IsPrivateTranscript

namespace RoundProtocol
variable {p d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace G] [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A) {T : RoundHorizon}
local notation "Hist" => RoundHorizon.Output G (Batch ι M A) T
variable {Θ : Set (E p)} (π : CompactPrior Θ) (hρ : ∀ i, 0 ≤ ρ i)
    (hP : P.IsPrivate T ρ) (F : DominatedSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

section Heterogeneous
include hρ hP hi

/-- B.2 with original record laws and information, under exactly
one fixed reference measure for each record. -/
theorem dominatedFunctionalVanTrees (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).dominatedFunctionalVanTrees π hρ F hi ψ hψ f hf

/-- Attained functional dual in the original coordinates. The primal
equality holds for all target dimensions. -/
theorem dominatedFunctionalVanTrees_dual (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y, F.dual π ρ L Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).dominatedFunctionalVanTrees_dual π hρ F hi ψ hψ f hf

/-- B.2 with the local rank caps in the printed formula, including
rank-zero information. -/
theorem dominatedFunctionalVanTrees_capped (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ,
      traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).dominatedFunctionalVanTrees_capped π hρ F hi ψ hψ f hf

/-- III.4. The infimum is taken using the original domain constraints. -/
theorem dominatedMatrixVanTrees (f : Hist → E p) (hf : Measurable f) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).dominatedMatrixVanTrees π hρ F hi f hf

/-- The dual lower bound obtained by substituting III.5 into III.4. -/
theorem dominatedMatrixVanTrees_dual (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin p) ℝ, F.dual π ρ 1 Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).dominatedMatrixVanTrees_dual π hρ F hi f hf

theorem dominatedHeterogeneousVanTrees (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).dominatedHeterogeneousVanTrees π hρ F hi f hf

/-- B.3 directly in terms of the real target and the original local
Fisher matrices. -/
theorem dominatedScalarVanTrees (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → ℝ) (hf : Measurable f) :
    let a := (∫ θ, gradient ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ)^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).dominatedScalarVanTrees π hρ F hi ψ hψ f hf

end Heterogeneous

variable {W : Type*} [MeasurableSpace W]
    (Q : RoundProtocol G (fun i => Dataset W (n i)) H M A)

include hρ in
/-- III.2 for a common record distribution. The statement refers only
to the given likelihood, prior and public history. -/
theorem dominatedVanTrees (hQ : Q.IsPrivate T ρ) (M₀ : DominatedFamily Θ W)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • M₀.information θ‖) π.law)
    (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (M₀.information θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind (Q.releaseKernel T) ∂π.law :=
  (Q.private_transcript hQ).dominatedVanTrees π hρ M₀ hi f hf

end RoundProtocol
end FormalDP
end
