import FormalDP.Papers.FederatedVanTrees.Domination.CompactDual
import FormalDP.Papers.FederatedVanTrees.Domination.CompactRealization

/-!
# Original-round van Trees inequalities on the compact parameter set

All likelihoods, risks, targets, log-gradient moments and allocation
constraints in the primal statements are those of the given model. No
score fields or information at extension points have to be supplied.
The observed law need not have a density.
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
    (hP : IsPrivateTranscript P ρ) (F : CompactSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

section Heterogeneous
include hρ hP hi

/-- B.2 for a compact parameter set, with the original domain-only
target, actual public history and on-domain allocation constraints. -/
theorem compactFunctionalVanTrees (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro L
  have h := hP.compactAllocation_risk π hρ F hi ψ hψ f hf
  exact h.1.trans h.2

/-- Attained functional dual in the original coordinates. The primal
equality holds for all target dimensions. -/
theorem compactFunctionalVanTrees_dual (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y, F.dual π ρ L Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro L
  rw [← F.functional_dual π hi hρ L]
  exact hP.compactFunctionalVanTrees π hρ F hi ψ hψ f hf

/-- B.2 with the local rank caps in the printed formula, including
rank-zero information. -/
theorem compactFunctionalVanTrees_capped (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ,
      traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro L
  simp_rw [← F.dual_rank_cap π hi hρ L]
  exact hP.compactFunctionalVanTrees_dual π hρ F hi ψ hψ f hf

/-- III.4 with the extended trace inverse and the measurable allocations
in the given compact model. -/
theorem compactMatrixVanTrees (f : V → E p) (hf : Measurable f) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  have hb := (hP.compactAllocation_spec π hρ F hi).1
  refine le_trans (iInf₂_le _ hb) ?_
  rw [hP.compactAllocation_total π hρ F, extendedInverseLoss_eq_finite Matrix.PosSemidef.one
    (F.observed_total_posDef π P hi), finiteInverseLoss, Matrix.one_mul]
  exact F.observed_identity π P hi f hf

/-- The dual lower bound obtained by substituting III.5 into III.4. -/
theorem compactMatrixVanTrees_dual (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin p) ℝ, F.dual π ρ 1 Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  rw [← (F.exact_matrix_dual π hi hρ).1]
  exact hP.compactMatrixVanTrees π hρ F hi f hf

/-- The heterogeneous trace consequence, with the original client
information rather than the values of any extension. -/
theorem compactHeterogeneousVanTrees (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  let D := F.problem π hi hρ
  have he : (∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) =
      ∫ θ, D.traceBudget θ ∂D.prior := by
    refine integral_congr_ae ?_
    filter_upwards [π.ae_interior] with θ hθ
    rw [show F.info θ = D.J θ from (funext (F.problem_information π hi hρ hθ)).symm]
    rfl
  rw [he, ← π.fisher]
  exact (D.trace_lower (c1Prior_fisher_posDef π.density π.smooth π.energy)).trans
    ((F.value π hi hρ (extendedInverseLoss 1)).le.trans
      (hP.compactMatrixVanTrees π hρ F hi f hf))

/-- B.3 in one-row notation, with an ordinary real-valued readout and
the explicit caps on each client information contribution. -/
theorem compactScalarVanTrees_row (ψ : E p → E 1) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → ℝ) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal (Matrix.trace (L * J⁻¹ * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ 0)^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro L J
  let D := F.problem π hi hρ
  let g := fun x => WithLp.toLp 2 (fun _ : Fin 1 => f x)
  have hg : Measurable g := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_lambda _ fun _ => hf)
  have he (θ : E p) (x : V) : ‖g x - ψ θ‖^2 = (f x - ψ θ 0)^2 := by
    simp [g, EuclideanSpace.norm_sq_eq]
  have hJ : J = D.scalarInformation := by
    unfold J AllocationData.scalarInformation
    rw [← π.fisher]
    refine congrArg ((D.J₀ + ·)) (integral_congr_ae ?_)
    filter_upwards [π.ae_interior] with θ hθ
    rw [show F.info θ = D.J θ from (funext (F.problem_information π hi hρ hθ)).symm]
    rfl
  rw [hJ, ← D.scalar_closed (c1Prior_fisher_posDef π.density π.smooth π.energy) L]
  simp_rw [← he]
  exact (F.value π hi hρ (fun J => ENNReal.ofReal (Matrix.trace (L * J⁻¹ * Lᵀ)))).le.trans
    (hP.compactFunctionalVanTrees π hρ F hi ψ hψ g hg)

private def scalarEmbedding : ℝ →L[ℝ] E 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0)

omit hρ hP hi in
private theorem scalarEmbedding_apply (x : ℝ) : scalarEmbedding x 0 = x := by
  simp [scalarEmbedding, EuclideanSpace.basisFun_apply]

omit hρ hP hi in
private theorem average_gradient_row (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ (scalarEmbedding ∘ ψ) θ ∂π.law)
    ∀ j, L 0 j = (∫ θ, gradient ψ θ ∂π.law) j := by
  intro L j
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let adj : (E p →L[ℝ] E 1) →L[ℝ] (E 1 →L[ℝ] E p) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fderiv ℝ (scalarEmbedding ∘ ψ)
  have he : gradient ψ =ᵐ[π.law] fun θ => adj (D θ) e := by
    filter_upwards [π.ae_interior] with θ hθ
    have hh := hψ.differentiableOn_one.differentiableAt (mem_interior_iff_mem_nhds.mp hθ)
    apply ext_inner_right ℝ
    intro x
    change ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ψ θ),x⟫ =
      ⟪(D θ).adjoint e,x⟫
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (D θ x)]
    unfold D e
    rw [EuclideanSpace.inner_basisFun_real,
      (scalarEmbedding.hasFDerivAt.comp θ hh.hasFDerivAt).fderiv]
    exact (scalarEmbedding_apply _).symm
  have hd : Integrable D π.law :=
    compact_prior_integrable_fderiv π.density π.smooth π.support π.compact
      (scalarEmbedding.contDiff.comp_contDiffOn hψ)
  rw [integral_congr_ae he, ← ContinuousLinearMap.integral_apply (adj.integrable_comp hd),
    adj.integral_comp_comm hd]
  rw [show L = rectangularOperatorMatrix (∫ θ, D θ ∂π.law) from rfl, rectangularOperatorMatrix_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_basisFun_real]
  rfl

/-- B.3 in its original scalar form. Both the functional and the
decision are real-valued. The numerator uses the average gradient. -/
theorem compactScalarVanTrees (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → ℝ) (hf : Measurable f) :
    let a := (∫ θ, gradient ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ)^2) ∂(Measure.pi (F.law θ)).bind P
        ∂π.law := by
  intro a J
  let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ (scalarEmbedding ∘ ψ) θ ∂π.law)
  have he (j) : L 0 j = a j := average_gradient_row π ψ hψ j
  have hh : Matrix.trace (L * J⁻¹ * Lᵀ) = (fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.transpose_apply, dotProduct, Matrix.mulVec, he, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [← hh]
  have h := hP.compactScalarVanTrees_row π hρ F hi (scalarEmbedding ∘ ψ)
    (scalarEmbedding.contDiff.comp_contDiffOn hψ) f hf
  simpa only [Function.comp_apply, scalarEmbedding_apply] using h

end Heterogeneous
variable {W : Type*} [MeasurableSpace W]
    {P₀ : Kernel (∀ i, Dataset W (n i)) V} [IsMarkovKernel P₀]

include hρ in
/-- III.2 directly from a single compact-domain record density,
with no uniform information bound or transcript density assumption. -/
theorem compactVanTrees (hP : IsPrivateTranscript P₀ ρ) (M₀ : CompactLikelihood Θ W)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • M₀.information θ‖) π.law)
    (f : V → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (M₀.information θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind P₀ ∂π.law := by
  let F : CompactSample Θ (fun _ : ι => W) n := fun _ _ => M₀
  have he (θ : E p) (i : ι) : F.siteInformation θ i = (n i : ℝ) • M₀.information θ := by
    simp only [CompactSample.siteInformation, F, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ (n i) (M₀.information θ)).symm
  have hi' (i : ι) : Integrable (fun θ => ‖F.siteInformation θ i‖) π.law := by
    simp_rw [he]
    exact hi i
  have h := hP.compactHeterogeneousVanTrees π hρ F hi' f hf
  have hj (θ) : F.info θ = (fun i => operatorMatrix p ((n i : ℝ) • M₀.information θ)) := by
    funext i
    rw [CompactSample.info, he]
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
    (hP : P.IsPrivate T ρ) (F : CompactSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

section Heterogeneous
include hρ hP hi

/-- B.2 for a compact parameter set, with the original domain-only
target, actual public history and on-domain allocation constraints. -/
theorem compactFunctionalVanTrees (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).compactFunctionalVanTrees π hρ F hi ψ hψ f hf

/-- Attained functional dual in the original coordinates. The primal
equality holds for all target dimensions. -/
theorem compactFunctionalVanTrees_dual (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y, F.dual π ρ L Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).compactFunctionalVanTrees_dual π hρ F hi ψ hψ f hf

/-- B.2 with the local rank caps in the printed formula, including
rank-zero information. -/
theorem compactFunctionalVanTrees_capped (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ,
      traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).compactFunctionalVanTrees_capped π hρ F hi ψ hψ f hf

/-- III.4 with the extended trace inverse and the measurable allocations
in the given compact model. -/
theorem compactMatrixVanTrees (f : Hist → E p) (hf : Measurable f) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).compactMatrixVanTrees π hρ F hi f hf

/-- The dual lower bound obtained by substituting III.5 into III.4. -/
theorem compactMatrixVanTrees_dual (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin p) ℝ, F.dual π ρ 1 Y) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).compactMatrixVanTrees_dual π hρ F hi f hf

/-- The heterogeneous trace consequence, with the original client
information rather than the values of any extension. -/
theorem compactHeterogeneousVanTrees (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).compactHeterogeneousVanTrees π hρ F hi f hf

/-- B.3 in one-row notation, with an ordinary real-valued readout and
the explicit caps on each client information contribution. -/
theorem compactScalarVanTrees_row (ψ : E p → E 1) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → ℝ) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal (Matrix.trace (L * J⁻¹ * Lᵀ)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ 0)^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).compactScalarVanTrees_row π hρ F hi ψ hψ f hf

/-- B.3 in its original scalar form. Both the functional and the
decision are real-valued. The numerator uses the average gradient. -/
theorem compactScalarVanTrees (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → ℝ) (hf : Measurable f) :
    let a := (∫ θ, gradient ψ θ ∂π.law)
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ)^2) ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T)
        ∂π.law :=
  (P.private_transcript hP).compactScalarVanTrees π hρ F hi ψ hψ f hf

end Heterogeneous
variable {W : Type*} [MeasurableSpace W]
    (P₀ : RoundProtocol G (fun i => Dataset W (n i)) H M A)

include hρ in
/-- III.2 directly from a single compact-domain record density,
with no uniform information bound or transcript density assumption. -/
theorem compactVanTrees (hP : P₀.IsPrivate T ρ) (M₀ : CompactLikelihood Θ W)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • M₀.information θ‖) π.law)
    (f : Hist → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (M₀.information θ) ∂π.law) + π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (M₀.law θ) (n i))).bind (P₀.releaseKernel T) ∂π.law :=
  (P₀.private_transcript hP).compactVanTrees π hρ M₀ hi f hf

end RoundProtocol
end FormalDP
end
