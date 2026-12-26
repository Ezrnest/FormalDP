import FormalDP.LinearAlgebra.RegularizedOperator
import FormalDP.Probability.ConditionalRoot
import FormalDP.LinearAlgebra.Operators
import FormalDP.Statistics.Scores.Moments.SecondMoment
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.HeineCantor
import FormalDP.LinearAlgebra.Factorization
import FormalDP.Statistics.VanTrees.Moments
import FormalDP.Statistics.Decision.QuadraticRisk
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Statistics / VanTrees / Projection

Projecting estimation errors onto scores yields matrix and weighted Bayes risk bounds.
-/

section

/-! The moment-projection core of matrix van Trees.
Integration-by-parts identities are explicit hypotheses here, not assumed proved. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exact squared residual identity for two real L² random variables. -/
theorem l2_residual_second_moment {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x - g x)^2 ∂μ) =
      (∫ x, f x^2 ∂μ) - 2 * (∫ x, f x * g x ∂μ) + ∫ x, g x^2 ∂μ := by
  have hx := integrable_product_of_memLp_two hf hg
  have he : (fun x => (f x - g x)^2) =
      (fun x => f x^2 - 2 * (f x * g x) + g x^2) := by funext x; ring
  have hd : Integrable (fun x => f x^2 - 2 * (f x * g x)) μ :=
    hf.integrable_sq.sub (hx.const_mul 2)
  rw [he, integral_add hd hg.integrable_sq,
    integral_sub hf.integrable_sq (hx.const_mul 2), integral_const_mul]

/-- Moment projection needs only the two tested scalar directions to be in L². -/
theorem l2_projection_inequality {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    2 * (∫ x, f x * g x ∂μ) - (∫ x, g x^2 ∂μ) ≤ ∫ x, f x^2 ∂μ := by
  have hn : (0 : ℝ) ≤ ∫ x, (f x - g x)^2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (f x - g x))
  rw [l2_residual_second_moment hf hg] at hn
  linarith

variable {p : ℕ}

/-- A single error direction satisfies the inverse-information bound once the mixed
moment identity and the normal equation are proved. No vector error L² assumption is used. -/
theorem directional_projection_lowerBound {e : Ω → ℝ} (he : MemLp e 2 μ)
    {Z : Ω → E p} (hZ : MemLp Z 2 μ) (H : E p →L[ℝ] E p) (a u : E p)
    (hm : ∀ v, (∫ x, ⟪Z x, v⟫^2 ∂μ) = ⟪v, H v⟫)
    (hc : ∀ v, (∫ x, e x * ⟪Z x, v⟫ ∂μ) = ⟪a, v⟫)
    (hu : H u = a) : ⟪a, u⟫ ≤ ∫ x, e x^2 ∂μ := by
  have hb := l2_projection_inequality he (hZ.inner_const (𝕜 := ℝ) u)
  rw [hc u, hm u, hu] at hb
  linarith [real_inner_comm a u]

/-- Matrix projection in Loewner order, with the inverse and moment representations explicit.
In van Trees, the mixed moment identity comes from prior integration by parts. -/
theorem matrix_projection_lowerBound {e Z : Ω → E p}
    (he : MemLp e 2 μ) (hZ : MemLp Z 2 μ)
    (H A R : E p →L[ℝ] E p)
    (hA : A.adjoint = A) (hR : R.adjoint = R)
    (hi : ∀ a, H (A a) = a)
    (hH : ∀ a, (∫ x, ⟪Z x, a⟫^2 ∂μ) = ⟪a, H a⟫)
    (hE : ∀ a, (∫ x, ⟪e x, a⟫^2 ∂μ) = ⟪a, R a⟫)
    (hc : ∀ a b, (∫ x, ⟪e x, a⟫ * ⟪Z x, b⟫ ∂μ) = ⟪a, b⟫) :
    LoewnerLE A R := by
  refine ⟨by simp only [map_sub, hA, hR], ?_⟩
  intro a
  have hb := directional_projection_lowerBound (he.inner_const (𝕜 := ℝ) a) hZ H a
    (A a) hH (hc a) (hi a)
  rw [hE a] at hb
  simpa only [sub_apply, inner_sub_right, sub_nonneg] using hb
end FormalDP
end

end

section

/-! Positive-definite inverse specialization of the van Trees projection step. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- With the mixed moment identity, the error matrix dominates the ordinary inverse information.
This is the projection step only; prior integration by parts is still a separate obligation. -/
theorem matrix_projection_inverse_lowerBound {e Z : Ω → E p}
    (he : MemLp e 2 μ) (hZ : MemLp Z 2 μ) (H R : E p →L[ℝ] E p)
    (hH : PositiveDefinite H) (hR : R.adjoint = R)
    (hm : ∀ a, (∫ x, ⟪Z x, a⟫^2 ∂μ) = ⟪a, H a⟫)
    (hr : ∀ a, (∫ x, ⟪e x, a⟫^2 ∂μ) = ⟪a, R a⟫)
    (hc : ∀ a b, (∫ x, ⟪e x, a⟫ * ⟪Z x, b⟫ ∂μ) = ⟪a, b⟫) :
    (operatorMatrix p R - (operatorMatrix p H)⁻¹).PosSemidef := by
  have hb := matrix_projection_lowerBound he hZ H (matrixInverseOperator H) R
    (matrixInverseOperator_positiveDefinite hH).1 hR (matrixInverseOperator_solve hH) hm hr hc
  simpa only [matrixInverseOperator, (operatorMatrix p).apply_symm_apply] using
    (loewnerLE_iff_matrix _ _).mp hb
/-- Projection for actual, possibly biased errors and actual total-score moments.
The mixed moment remains an explicit hypothesis until prior integration by parts is proved. -/
theorem secondMoment_projection_inverse_lowerBound {e Z : Ω → E p}
    (he : MemLp e 2 μ) (hZ : MemLp Z 2 μ)
    (hZpos : PositiveDefinite (secondMoment Z hZ))
    (hc : ∀ a b, (∫ x, ⟪e x, a⟫ * ⟪Z x, b⟫ ∂μ) = ⟪a, b⟫) :
    (operatorMatrix p (secondMoment e he) -
      (operatorMatrix p (secondMoment Z hZ))⁻¹).PosSemidef := by
  exact matrix_projection_inverse_lowerBound he hZ _ _ hZpos
    (secondMoment_selfAdjoint e he) (fun a => (secondMoment_quadratic Z hZ a).symm)
    (fun a => (secondMoment_quadratic e he a).symm) hc

/-- Moment projection with a general cross-moment operator, as required by count-shift residuals.
No unbiasedness or identity cross moment is assumed. -/
theorem secondMoment_projection_cross_lowerBound {e Z : Ω → E p}
    (he : MemLp e 2 μ) (hZ : MemLp Z 2 μ)
    (hZpos : PositiveDefinite (secondMoment Z hZ)) (C : E p →L[ℝ] E p)
    (hc : ∀ a b, (∫ x, ⟪e x, a⟫ * ⟪Z x, b⟫ ∂μ) = ⟪a, C b⟫) :
    LoewnerLE (C.comp ((matrixInverseOperator (secondMoment Z hZ)).comp C.adjoint))
      (secondMoment e he) := by
  have hi := (matrixInverseOperator_positiveDefinite hZpos).1
  refine ⟨?_, ?_⟩
  · simp only [map_sub, secondMoment_selfAdjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hi,
      ContinuousLinearMap.comp_assoc]
  · intro a
    have hcross (b : E p) : (∫ x, ⟪e x, a⟫ * ⟪Z x, b⟫ ∂μ) = ⟪C.adjoint a, b⟫ := by
      rw [hc a b, C.adjoint_inner_left]
    have h := directional_projection_lowerBound (he.inner_const (𝕜 := ℝ) a) hZ
      (secondMoment Z hZ) (C.adjoint a)
      (matrixInverseOperator (secondMoment Z hZ) (C.adjoint a))
      (fun b => (secondMoment_quadratic Z hZ b).symm) hcross
      (matrixInverseOperator_solve hZpos (C.adjoint a))
    change 0 ≤ ⟪a, secondMoment e he a -
      C (matrixInverseOperator (secondMoment Z hZ) (C.adjoint a))⟫
    rw [inner_sub_right, secondMoment_quadratic, sub_nonneg, ← C.adjoint_inner_left]
    exact h

/-- A small self-adjoint operator perturbation gives the corresponding matrix Loewner bound. -/
theorem matrix_perturbation_add_identity {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {ε : ℝ}
    (hε : ‖(operatorMatrix p).symm A‖ ≤ ε) : (A + ε • 1).PosSemidef := by
  let T := (operatorMatrix p).symm A
  have hself : T.adjoint = T := by
    apply (operatorMatrix p).injective
    rw [operatorMatrix_adjoint]
    simpa only [T, (operatorMatrix p).apply_symm_apply, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hpos : PositiveSemidefinite (T + ε • ContinuousLinearMap.id ℝ (E p)) := by
    refine ⟨?_, ?_⟩
    · simp only [map_add, map_smul, hself, ContinuousLinearMap.adjoint_id]
    · intro x
      have ha := (abs_real_inner_le_norm x (T x)).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg x))
      have hb := mul_le_mul_of_nonneg_right hε (sq_nonneg ‖x‖)
      change 0 ≤ ⟪x, T x + ε • x⟫
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [(abs_le.mp ha).1]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  rw [← operatorMatrix_posSemidef_iff, map_add, map_smul, hid] at hpos
  simpa only [T, (operatorMatrix p).apply_symm_apply] using hpos

/-- An operator-norm replacement error gives the normalized matrix information
comparison. No sign restriction on the normalization is needed. -/
theorem operator_error_posSemidef (S T : E p →L[ℝ] E p)
    (hS : S.adjoint = S) (hT : T.adjoint = T) {c ε : ℝ}
    (he : ‖c • (S - T)‖ ≤ ε) :
    (c • operatorMatrix p T + ε • 1 - c • operatorMatrix p S).PosSemidef := by
  have hs (A : E p →L[ℝ] E p) (hA : A.adjoint = A) : (operatorMatrix p A).IsHermitian := by
    have h := operatorMatrix_adjoint A
    rw [hA] at h
    exact h.symm
  let D := c • (operatorMatrix p T - operatorMatrix p S)
  have hD : D.IsHermitian := ((hs T hT).sub (hs S hS)).smul (show IsSelfAdjoint c from rfl)
  have hn : ‖(operatorMatrix p).symm D‖ ≤ ε := by
    dsimp only [D]
    rw [map_smul, map_sub, (operatorMatrix p).symm_apply_apply,
      (operatorMatrix p).symm_apply_apply, ← neg_sub, smul_neg, norm_neg]
    exact he
  have h := matrix_perturbation_add_identity hD hn
  convert h using 1
  dsimp only [D]
  simp only [smul_sub]
  abel

open scoped Matrix.Norms.Elementwise in
/-- Uniform stability of C B Cᵀ near C=I and B in a compact matrix set.
The conclusion uses the Euclidean operator norm needed by the Loewner error bound. -/
theorem compact_matrix_conjugation_stability
    (K : Set (Matrix (Fin p) (Fin p) ℝ)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A ∈ K, ∀ C B : Matrix (Fin p) (Fin p) ℝ,
      ‖C - 1‖ < δ → ‖B - A‖ < δ →
      ‖(operatorMatrix p).symm (C * B * C.transpose - A)‖ < ε := by
  let f : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ → (E p →L[ℝ] E p) :=
    fun z => (operatorMatrix p).symm (z.1 * z.2 * z.1.transpose)
  have hf : Continuous f := by
    apply (operatorMatrix p).symm.continuous.comp
    exact (continuous_fst.mul continuous_snd).mul continuous_fst.matrix_transpose
  have hu := ((isCompact_singleton (x := (1 : Matrix (Fin p) (Fin p) ℝ))).prod hK).uniformContinuousAt_of_continuousAt f
    (fun _ _ => hf.continuousAt) (Metric.uniformity_basis_dist.mem_of_mem hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  refine ⟨δ, hδ, ?_⟩
  intro A hA C B hC hB
  have hdist : dist ((1 : Matrix (Fin p) (Fin p) ℝ), A) (C, B) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · simpa only [dist_eq_norm, norm_sub_rev] using hC
    · simpa only [dist_eq_norm, norm_sub_rev] using hB
  have h : dist (f (1, A)) (f (C, B)) < ε :=
    @hd ((1, A), (C, B)) hdist ⟨rfl, hA⟩
  simpa only [f, Matrix.transpose_one, one_mul, mul_one, dist_eq_norm,
    map_sub, norm_sub_rev] using h

/-- An isotropic residual error remains controlled after a bounded matrix conjugation. -/
theorem matrix_conjugate_identity_error (P : Matrix (Fin p) (Fin p) ℝ)
    {η ε : ℝ} (hη : 0 ≤ η) (hbound : η * ‖(operatorMatrix p).symm P‖ ^ 2 ≤ ε) :
    (ε • (1 : Matrix (Fin p) (Fin p) ℝ) - η • (P * P.transpose)).PosSemidef := by
  let T := (operatorMatrix p).symm P
  have hm : (operatorMatrix p).symm (P * P.transpose) = T.comp T.adjoint := by
    apply (operatorMatrix p).injective
    simp only [(operatorMatrix p).apply_symm_apply, operatorMatrix_comp,
      operatorMatrix_adjoint, T]
  have hn : ‖T.comp T.adjoint‖ = ‖T‖ ^ 2 := by
    simpa only [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map, pow_two]
      using ContinuousLinearMap.norm_adjoint_comp_self T.adjoint
  have hs : (P * P.transpose).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose P).isHermitian
  have hnorm : ‖(operatorMatrix p).symm (-(η • (P * P.transpose)))‖ ≤ ε := by
    rw [map_neg, map_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, hm, hn]
    exact hbound
  have h := matrix_perturbation_add_identity (hs.smul (show IsSelfAdjoint η from rfl)).neg hnorm
  convert! h using 1
  abel

/-- Uniform scalar matrix errors pull back through any bounded rectangular derivative. -/
theorem rectangular_identity_error {r : ℕ} (D : E r →L[ℝ] E p)
    {η ε : ℝ} (hη : 0 ≤ η) (hbound : η * ‖D‖ ^ 2 ≤ ε) :
    (ε • (1 : Matrix (Fin r) (Fin r) ℝ) -
      η • ((rectangularOperatorMatrix D).transpose * rectangularOperatorMatrix D)).PosSemidef := by
  let A := (rectangularOperatorMatrix D).transpose * rectangularOperatorMatrix D
  have hm : (operatorMatrix r).symm A = D.adjoint.comp D := by
    apply (operatorMatrix r).injective
    have h := operatorMatrix_rectangular_congruence D (ContinuousLinearMap.id ℝ (E p))
    have hi : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := by
      exact LinearMap.toMatrix_id _
    simpa only [(operatorMatrix r).apply_symm_apply, ContinuousLinearMap.id_comp, hi,
      Matrix.mul_one, A] using h.symm
  have hs : A.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, A] using
      (Matrix.posSemidef_conjTranspose_mul_self (rectangularOperatorMatrix D)).isHermitian
  have hn : ‖(operatorMatrix r).symm (-(η • A))‖ ≤ ε := by
    rw [map_neg, map_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη, hm,
      ContinuousLinearMap.norm_adjoint_comp_self]
    simpa only [pow_two] using hbound
  have h := matrix_perturbation_add_identity (hs.smul (show IsSelfAdjoint η from rfl)).neg hn
  convert! h using 1
  abel

end FormalDP
end

end

section

/-! Extended weighted projection bounds without an unweighted error L² hypothesis.
Manuscript: `lem:matrix-van-trees`. Integration by parts is a separate obligation. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace FormalDP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}

/-- A direction with infinite squared error automatically satisfies the projection bound.
Only directions with finite error require the mixed-moment identity. -/
theorem directional_projection_extended {e : Ω → ℝ} (hem : AEStronglyMeasurable e μ)
    {Z : Ω → E p} (hZ : MemLp Z 2 μ) (H : E p →L[ℝ] E p)
    (hH : PositiveDefinite H) (a : E p)
    (hm : ∀ v, (∫ x, ⟪Z x, v⟫^2 ∂μ) = ⟪v, H v⟫)
    (hc : MemLp e 2 μ → ∀ v, (∫ x, e x * ⟪Z x, v⟫ ∂μ) = ⟪a, v⟫) :
    ENNReal.ofReal ⟪a, matrixInverseOperator H a⟫ ≤ ∫⁻ x, ENNReal.ofReal (e x^2) ∂μ := by
  by_cases hi : MemLp e 2 μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg (e x))]
    exact ENNReal.ofReal_le_ofReal (directional_projection_lowerBound hi hZ H a
      (matrixInverseOperator H a) hm (hc hi) (matrixInverseOperator_solve hH a))
  · have hinf : (∫⁻ x, ENNReal.ofReal (e x^2) ∂μ) = ∞ := by
      by_contra hh
      apply hi
      exact (memLp_two_iff_integrable_sq hem).mpr
        ((lintegral_ofReal_ne_top_iff_integrable (hem.pow 2)
          (Filter.Eventually.of_forall fun x => sq_nonneg (e x))).mp hh)
    rw [hinf]
    exact le_top

/-- A Gram weight decomposes into the squared scalar directions of its factor. -/
theorem gram_quadratic_eq_sum (B : E p →L[ℝ] E p) (x : E p) :
    ⟪x, gram B x⟫ = ∑ i : Fin p, ⟪x, B.adjoint (EuclideanSpace.basisFun (Fin p) ℝ i)⟫^2 := by
  rw [gram_inner, real_inner_self_eq_norm_sq]
  simp_rw [B.adjoint_inner_right]
  exact ((EuclideanSpace.basisFun (Fin p) ℝ).sum_sq_inner_left (B x)).symm

/-- The same factor directions decompose the trace pairing. -/
theorem trace_gram_mul_eq_sum (B A : E p →L[ℝ] E p) :
    Matrix.trace (operatorMatrix p (gram B) * operatorMatrix p A) =
      ∑ i : Fin p, ⟪B.adjoint (EuclideanSpace.basisFun (Fin p) ℝ i),
        A (B.adjoint (EuclideanSpace.basisFun (Fin p) ℝ i))⟫ := by
  rw [operatorMatrix_gram, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  rw [← operatorMatrix_adjoint, ← operatorMatrix_comp, ← operatorMatrix_comp]
  change (∑ i, operatorMatrix p _ i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [operatorMatrix_apply]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← B.adjoint_inner_left]

/-- Full PSD-weighted projection inequality, including singular weights and infinite risk.
The error need only be measurable; mixed moments are required only in L² error directions. -/
theorem weighted_projection_extended {e Z : Ω → E p}
    (hem : AEStronglyMeasurable e μ) (hZ : MemLp Z 2 μ)
    (H W : E p →L[ℝ] E p) (hH : PositiveDefinite H) (hW : PositiveSemidefinite W)
    (hm : ∀ a, (∫ x, ⟪Z x, a⟫^2 ∂μ) = ⟪a, H a⟫)
    (hc : ∀ a, MemLp (fun x => ⟪e x, a⟫) 2 μ →
      ∀ b, (∫ x, ⟪e x, a⟫ * ⟪Z x, b⟫ ∂μ) = ⟪a, b⟫) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W * (operatorMatrix p H)⁻¹)) ≤
      ∫⁻ x, ENNReal.ofReal ⟪e x, W (e x)⟫ ∂μ := by
  obtain ⟨B, hB⟩ := positiveSemidefinite_exists_gram hW
  let a : Fin p → E p := fun i => B.adjoint (EuclideanSpace.basisFun (Fin p) ℝ i)
  have hnonneg (i : Fin p) : 0 ≤ ⟪a i, matrixInverseOperator H (a i)⟫ := by
    by_cases hz : a i = 0
    · simp [hz]
    · exact (matrixInverseOperator_positiveDefinite hH).2 _ hz |>.le
  have hInv : operatorMatrix p (matrixInverseOperator H) = (operatorMatrix p H)⁻¹ := by
    simp only [matrixInverseOperator, (operatorMatrix p).apply_symm_apply]
  have hloss : (∫⁻ x, ENNReal.ofReal ⟪e x, W (e x)⟫ ∂μ) =
      ∑ i : Fin p, ∫⁻ x, ENNReal.ofReal (⟪e x, a i⟫^2) ∂μ := by
    simp_rw [← hB, gram_quadratic_eq_sum]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact lintegral_finsetSum' _ (fun i _ =>
      ((hem.inner_const (𝕜 := ℝ) (c := a i)).pow 2).aemeasurable.ennreal_ofReal)
  rw [hloss, ← hB, ← hInv, trace_gram_mul_eq_sum,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)]
  apply Finset.sum_le_sum
  intro i _
  exact directional_projection_extended (hem.inner_const (𝕜 := ℝ) (c := a i)) hZ H hH (a i) hm (hc (a i))
end FormalDP
end

end

section

/-! Bayes risk bounds from the total-score mixed-moment identity.
Manuscript: `lem:matrix-van-trees`. These theorems discharge the moment and risk
steps; derivation of the mixed moment from prior density regularity remains separate. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace FormalDP
variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
  {π : Measure Θ} [IsProbabilityMeasure π] {p : ℕ}
  (K : Kernel Θ Y) [IsMarkovKernel K]

/-- The matrix bound with the actual sum of prior and experiment information. -/
theorem bayes_matrix_lowerBound (r : Score π p) (g : Θ × Y → E p)
    (hg : MemLp g 2 (π ⊗ₘ K))
    (hmean : ∀ᵐ θ ∂π, (∫ y, g (θ, y) ∂K θ) = 0)
    {e : Θ × Y → E p} (he : MemLp e 2 (π ⊗ₘ K))
    (hH : PositiveDefinite (fisherInformation r + secondMoment g hg))
    (hc : ∀ a b, (∫ z, ⟪e z, a⟫ * ⟪r.toFun z.1 + g z, b⟫ ∂(π ⊗ₘ K)) = ⟪a, b⟫) :
    (operatorMatrix p (secondMoment e he) -
      (operatorMatrix p (fisherInformation r + secondMoment g hg))⁻¹).PosSemidef := by
  apply matrix_projection_inverse_lowerBound he (bayesScore K r g hg hmean).memLp
    _ _ hH (secondMoment_selfAdjoint e he)
  · intro a
    rw [← bayesScore_fisher K r g hg hmean, fisherInformation_quadratic]
  · exact fun a => (secondMoment_quadratic e he a).symm
  · exact hc

/-- The extended weighted bound needs no finite unweighted error moment. -/
theorem bayes_weighted_lowerBound (r : Score π p) (g : Θ × Y → E p)
    (hg : MemLp g 2 (π ⊗ₘ K))
    (hmean : ∀ᵐ θ ∂π, (∫ y, g (θ, y) ∂K θ) = 0)
    {e : Θ × Y → E p} (hem : AEStronglyMeasurable e (π ⊗ₘ K))
    (hH : PositiveDefinite (fisherInformation r + secondMoment g hg))
    (hc : ∀ a, MemLp (fun z => ⟪e z, a⟫) 2 (π ⊗ₘ K) → ∀ b,
      (∫ z, ⟪e z, a⟫ * ⟪r.toFun z.1 + g z, b⟫ ∂(π ⊗ₘ K)) = ⟪a, b⟫)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation r + secondMoment g hg))⁻¹)) ≤
      ∫⁻ z, ENNReal.ofReal ⟪e z, W (e z)⟫ ∂(π ⊗ₘ K) := by
  apply weighted_projection_extended hem (bayesScore K r g hg hmean).memLp _ W hH hW
  · intro a
    rw [← bayesScore_fisher K r g hg hmean, fisherInformation_quadratic]
  · exact hc

/-- Actual estimator loss under the prior and conditional experiment, with extended values.
The target is explicit, so this also applies on a parameter subtype or chart. -/
theorem bayes_estimator_weighted_lowerBound (r : Score π p) (g : Θ × Y → E p)
    (hg : MemLp g 2 (π ⊗ₘ K))
    (hmean : ∀ᵐ θ ∂π, (∫ y, g (θ, y) ∂K θ) = 0)
    (target : Θ → E p) (htarget : Measurable target) (T : Y → E p) (hT : Measurable T)
    (hH : PositiveDefinite (fisherInformation r + secondMoment g hg))
    (hc : ∀ a, MemLp (fun z : Θ × Y => ⟪T z.2 - target z.1, a⟫) 2 (π ⊗ₘ K) → ∀ b,
      (∫ z, ⟪T z.2 - target z.1, a⟫ * ⟪r.toFun z.1 + g z, b⟫ ∂(π ⊗ₘ K)) = ⟪a, b⟫)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation r + secondMoment g hg))⁻¹)) ≤
      ∫⁻ θ, ∫⁻ y, quadraticLoss W (target θ) (T y) ∂K θ ∂π := by
  have he : Measurable (fun z : Θ × Y => T z.2 - target z.1) :=
    (hT.comp measurable_snd).sub (htarget.comp measurable_fst)
  have hl : Measurable (fun z : Θ × Y => quadraticLoss W (target z.1) (T z.2)) := by
    exact ENNReal.measurable_ofReal.comp (he.inner (W.continuous.measurable.comp he))
  rw [← Measure.lintegral_compProd hl]
  exact bayes_weighted_lowerBound K r g hg hmean he.aestronglyMeasurable hH hc W hW

/-- The finite-error matrix conclusion with the same explicit averaged Fisher matrix. -/
theorem bayes_matrix_lowerBound_of_integrable_trace (r : Score π p)
    (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : Θ × Y => (s z.1).toFun z.2) (π ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) π)
    {e : Θ × Y → E p} (he : MemLp e 2 (π ⊗ₘ K))
    (hH : (operatorMatrix p (fisherInformation r) + averageFisherMatrix K π s).PosDef)
    (hc : ∀ a b, (∫ z, ⟪e z, a⟫ * ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫
      ∂(π ⊗ₘ K)) = ⟪a, b⟫) :
    (operatorMatrix p (secondMoment e he) -
      (operatorMatrix p (fisherInformation r) + averageFisherMatrix K π s)⁻¹).PosSemidef := by
  have hs := experimentScore_memLp_of_integrable_trace K s hm htrace
  have hinfo := prior_add_experiment_information_matrix K r s hs
  have hp : PositiveDefinite (fisherInformation r +
      secondMoment (fun z : Θ × Y => (s z.1).toFun z.2) hs) := by
    rw [← operatorMatrix_posDef_iff, hinfo]
    exact hH
  have hb := bayes_matrix_lowerBound K r _ hs
    (Filter.Eventually.of_forall fun θ => (s θ).centered) he hp hc
  simpa only [hinfo] using hb

/-- Score-family interface with exactly the prior-plus-average Fisher matrix.
Joint L² is derived from measurability and the integrable Fisher trace. The remaining
mixed-moment hypothesis is directional and does not assume finite unweighted risk. -/
theorem bayes_estimator_weighted_lowerBound_of_integrable_trace (r : Score π p)
    (s : ∀ θ, Score (K θ) p)
    (hm : AEStronglyMeasurable (fun z : Θ × Y => (s z.1).toFun z.2) (π ⊗ₘ K))
    (htrace : Integrable (fun θ => Matrix.trace (operatorMatrix p (fisherInformation (s θ)))) π)
    (target : Θ → E p) (htarget : Measurable target) (T : Y → E p) (hT : Measurable T)
    (hH : (operatorMatrix p (fisherInformation r) +
      averageFisherMatrix K π s).PosDef)
    (hc : ∀ a, MemLp (fun z : Θ × Y => ⟪T z.2 - target z.1, a⟫) 2 (π ⊗ₘ K) → ∀ b,
      (∫ z, ⟪T z.2 - target z.1, a⟫ *
        ⟪r.toFun z.1 + (s z.1).toFun z.2, b⟫ ∂(π ⊗ₘ K)) = ⟪a, b⟫)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix p W *
      (operatorMatrix p (fisherInformation r) +
        averageFisherMatrix K π s)⁻¹)) ≤
      ∫⁻ θ, ∫⁻ y, quadraticLoss W (target θ) (T y) ∂K θ ∂π := by
  have hs := experimentScore_memLp_of_integrable_trace K s hm htrace
  have hinfo := prior_add_experiment_information_matrix K r s hs
  have hp : PositiveDefinite (fisherInformation r +
      secondMoment (fun z : Θ × Y => (s z.1).toFun z.2) hs) := by
    rw [← operatorMatrix_posDef_iff, hinfo]
    exact hH
  have hb := bayes_estimator_weighted_lowerBound K r _ hs
    (Filter.Eventually.of_forall fun θ => (s θ).centered) target htarget T hT hp hc W hW
  simpa only [hinfo] using hb
end FormalDP
end

end
