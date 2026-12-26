import Mathlib.Analysis.Convex.Mul
import FormalDP.Probability.MatrixMoments
import FormalDP.Probability.BoundedStatistics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Permutation
/-!
# Orthogonal Haar averaging

The real orthogonal group is compact, including in dimension zero. We construct
its normalized Haar probability and prove that conjugation averages are scalar,
with the original trace. The actual vector-function average is measurable, equivariant, and preserves full-input
ellipsoid diameter constraints.
-/

open Matrix MeasureTheory Set
noncomputable section
namespace FormalDP
/-- The real orthogonal matrix group, with multiplication inherited from matrices. -/
abbrev Orthogonal (p : ℕ) := Matrix.orthogonalGroup (Fin p) ℝ
variable {p : ℕ}
/-- Every orthogonal matrix entry has absolute value at most one. -/
theorem orthogonal_entry_sq_le_one (G : Orthogonal p) (i j : Fin p) : G i j ^ 2 ≤ 1 := by
  have he := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A j j)
    (Matrix.UnitaryGroup.star_mul_self G)
  have hs : ∑ k : Fin p, G k j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, pow_two] using he
  rw [← hs]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (G k j)) (Finset.mem_univ i)

instance orthogonal_compactSpace : CompactSpace (Orthogonal p) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsCompact {A : (Fin p → Fin p → ℝ) | ∀ i j, A i j ∈ Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun i => isCompact_pi_infinite fun j => isCompact_Icc
  apply hc.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin p) (Fin p) ℝ))
  intro A hA i j
  have h := orthogonal_entry_sq_le_one (⟨A, hA⟩ : Orthogonal p) i j
  constructor <;> nlinarith [sq_nonneg (A i j - 1), sq_nonneg (A i j + 1)]

instance orthogonal_secondCountableTopology : SecondCountableTopology (Orthogonal p) := by
  change SecondCountableTopology {A : Fin p → Fin p → ℝ // A ∈ Matrix.orthogonalGroup (Fin p) ℝ}
  infer_instance

instance orthogonal_measurableSpace : MeasurableSpace (Orthogonal p) := borel _
instance orthogonal_borelSpace : BorelSpace (Orthogonal p) := ⟨rfl⟩

/-- Haar probability on the full orthogonal group, normalized on the compact whole group. -/
def orthogonalHaar (p : ℕ) : Measure (Orthogonal p) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
instance orthogonalHaar_isProbabilityMeasure : IsProbabilityMeasure (orthogonalHaar p) := by
  constructor
  exact Measure.haarMeasure_self
instance orthogonalHaar_isHaarMeasure : (orthogonalHaar p).IsHaarMeasure := by
  unfold orthogonalHaar
  infer_instance
instance orthogonalHaar_isMulRightInvariant : (orthogonalHaar p).IsMulRightInvariant := by
  constructor
  intro G
  haveI : IsProbabilityMeasure ((orthogonalHaar p).map (· * G)) :=
    inferInstance
  exact ((Measure.haarMeasure_eq_iff _ _).mpr (by exact measure_univ)).symm

local instance : NormedAddCommGroup (Matrix (Fin p) (Fin p) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin p → Fin p → ℝ))
local instance : NormedSpace ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin p → Fin p → ℝ))

/-- Orthogonal change of coordinates for a shape matrix. -/
def orthogonalConjugate (G : Orthogonal p) (Q : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := G.val.transpose * Q * G.val

/-- A fixed matrix has a continuous family of orthogonal conjugates. -/
theorem continuous_orthogonalConjugate (Q : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun G : Orthogonal p => orthogonalConjugate G Q) := by
  unfold orthogonalConjugate
  fun_prop

/-- Compactness makes each conjugation family Haar integrable. -/
theorem integrable_orthogonalConjugate (Q : Matrix (Fin p) (Fin p) ℝ) :
    Integrable (fun G : Orthogonal p => orthogonalConjugate G Q) (orthogonalHaar p) :=
  (continuous_orthogonalConjugate Q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The actual Haar average of orthogonal conjugates. -/
def orthogonalMatrixAverage (Q : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∫ G, orthogonalConjugate G Q ∂orthogonalHaar p

/-- Right invariance of Haar makes the matrix average invariant under every conjugation. -/
theorem orthogonalMatrixAverage_invariant (Q : Matrix (Fin p) (Fin p) ℝ) (H : Orthogonal p) :
    orthogonalConjugate H (orthogonalMatrixAverage Q) = orthogonalMatrixAverage Q := by
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    (mulRightLinearMap (Fin p) ℝ H.val).comp (mulLeftLinearMap (Fin p) ℝ H.val.transpose)
  let C := LinearMap.toContinuousLinearMap L
  have he (A : Matrix (Fin p) (Fin p) ℝ) : C A = orthogonalConjugate H A := rfl
  change C (∫ G, orthogonalConjugate G Q ∂orthogonalHaar p) = _
  rw [← C.integral_comp_comm (integrable_orthogonalConjugate Q)]
  have hcomp (G : Orthogonal p) : C (orthogonalConjugate G Q) = orthogonalConjugate (G * H) Q := by
    simp [he, orthogonalConjugate, Matrix.transpose_mul, Matrix.mul_assoc]
  simp_rw [hcomp]
  exact integral_mul_right_eq_self (μ := orthogonalHaar p)
    (fun G : Orthogonal p => orthogonalConjugate G Q) H
/-- Reflection in a coordinate hyperplane. -/
def orthogonalSignFlip (i : Fin p) : Orthogonal p :=
  ⟨Matrix.diagonal (fun j => if j = i then (-1 : ℝ) else 1), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 1
    congr 1
    ext j
    split_ifs <;> norm_num⟩

/-- The orthogonal matrix associated with a coordinate permutation. -/
def orthogonalPermutation (σ : Equiv.Perm (Fin p)) : Orthogonal p :=
  ⟨σ.permMatrix ℝ, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    simp [Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]⟩

/-- Coordinate reflections force off-diagonal entries of the average to vanish. -/
theorem orthogonalMatrixAverage_offDiag (Q : Matrix (Fin p) (Fin p) ℝ)
    {i j : Fin p} (hij : i ≠ j) : orthogonalMatrixAverage Q i j = 0 := by
  have h := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i j)
    (orthogonalMatrixAverage_invariant Q (orthogonalSignFlip i))
  simp [orthogonalConjugate, orthogonalSignFlip, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Ne.symm hij] at h
  linarith

/-- Coordinate swaps force all diagonal entries of the average to agree. -/
theorem orthogonalMatrixAverage_diag_eq (Q : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    orthogonalMatrixAverage Q i i = orthogonalMatrixAverage Q j j := by
  have h := congrArg (fun A : Matrix (Fin p) (Fin p) ℝ => A i i)
    (orthogonalMatrixAverage_invariant Q (orthogonalPermutation (Equiv.swap i j)))
  simpa [orthogonalConjugate, orthogonalPermutation, Matrix.transpose_permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] using h.symm
/-- Orthogonal conjugation preserves trace. -/
theorem trace_orthogonalConjugate (G : Orthogonal p) (Q : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.trace (orthogonalConjugate G Q) = Matrix.trace Q := by
  have hG : G.val * G.val.transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using G.property.2
  unfold orthogonalConjugate
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hG, Matrix.one_mul]

/-- The normalized Haar average preserves the original trace. -/
theorem trace_orthogonalMatrixAverage (Q : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.trace (orthogonalMatrixAverage Q) = Matrix.trace Q := by
  exact (matrix_trace_integral _ (integrable_orthogonalConjugate Q)).trans (by
    simp [trace_orthogonalConjugate])

/-- The Haar average is exactly Tr(Q)/p times the identity; dimension zero is included. -/
theorem orthogonalMatrixAverage_eq_scalar (Q : Matrix (Fin p) (Fin p) ℝ) :
    orthogonalMatrixAverage Q = (Matrix.trace Q / p) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    have ht := trace_orthogonalMatrixAverage Q
    have he : Matrix.trace (orthogonalMatrixAverage Q) = p * orthogonalMatrixAverage Q i i := by
      simp only [Matrix.trace, Matrix.diag]
      calc
        _ = ∑ j : Fin p, orthogonalMatrixAverage Q i i :=
          Finset.sum_congr rfl (fun j _ => orthogonalMatrixAverage_diag_eq Q j i)
        _ = _ := by simp
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by have := i.isLt; omega)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    apply (eq_div_iff hp).mpr
    rw [mul_comm, ← he, ht]
  · simp [orthogonalMatrixAverage_offDiag Q hij, Matrix.smul_apply, Matrix.one_apply_ne hij]
/-- Orthogonal changes of coordinates preserve positive definiteness. -/
theorem orthogonalConjugate_posDef (G : Orthogonal p) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) : (orthogonalConjugate G Q).PosDef := by
  simpa [orthogonalConjugate, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hQ.conjTranspose_mul_mul_same (B := G.val)
      (Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := G)))

/-- The actual Haar average of a positive definite shape remains positive definite. -/
theorem orthogonalMatrixAverage_posDef {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef) :
    (orthogonalMatrixAverage Q).PosDef := by
  exact matrix_integral_posDef _ (integrable_orthogonalConjugate Q)
    (Filter.Eventually.of_forall fun G => orthogonalConjugate_posDef G hQ)

/-- Left translation preserves the integral against orthogonal Haar probability. -/
theorem orthogonalHaar_integral_mul_left {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Orthogonal p → F) (H : Orthogonal p) :
    (∫ G, f (H * G) ∂orthogonalHaar p) = ∫ G, f G ∂orthogonalHaar p :=
  integral_mul_left_eq_self f H

/-- Right translation preserves the integral against orthogonal Haar probability. -/
theorem orthogonalHaar_integral_mul_right {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Orthogonal p → F) (H : Orthogonal p) :
    (∫ G, f (G * H) ∂orthogonalHaar p) = ∫ G, f G ∂orthogonalHaar p :=
  integral_mul_right_eq_self f H
end FormalDP

namespace FormalDP
open scoped RealInnerProductSpace
variable {p : ℕ}

/-- The Euclidean continuous linear action of an orthogonal matrix. -/
def orthogonalOperator (G : Orthogonal p) : E p →L[ℝ] E p := (operatorMatrix p).symm G.val
/-- The Euclidean action has exactly the original matrix coordinates. -/
@[simp] theorem operatorMatrix_orthogonalOperator (G : Orthogonal p) :
    operatorMatrix p (orthogonalOperator G) = G.val := (operatorMatrix p).apply_symm_apply _
/-- The identity matrix acts as the identity operator. -/
@[simp] theorem orthogonalOperator_one : orthogonalOperator (1 : Orthogonal p) = ContinuousLinearMap.id ℝ (E p) := by
  apply (operatorMatrix p).injective
  rw [operatorMatrix_orthogonalOperator]
  exact (LinearMap.toMatrix_id _).symm
/-- Matrix multiplication agrees with composition of Euclidean actions. -/
@[simp] theorem orthogonalOperator_mul (G H : Orthogonal p) :
    orthogonalOperator (G * H) = (orthogonalOperator G).comp (orthogonalOperator H) := by
  apply (operatorMatrix p).injective
  simp [operatorMatrix_comp]
/-- The orthogonal action preserves Euclidean norm. -/
theorem orthogonalOperator_norm (G : Orthogonal p) (v : E p) : ‖orthogonalOperator G v‖ = ‖v‖ := by
  have hg : gram (orthogonalOperator G) = ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [operatorMatrix_gram, operatorMatrix_orthogonalOperator]
    have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
    rw [hid]
    have h := Matrix.UnitaryGroup.star_mul_self G
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have he := gram_inner (orthogonalOperator G) v v
  rw [hg] at he
  simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] using he.symm

/-- The action operator depends continuously on the orthogonal matrix. -/
theorem continuous_orthogonalOperator : Continuous (orthogonalOperator : Orthogonal p → E p →L[ℝ] E p) :=
  (operatorMatrix p).symm.continuous.comp continuous_subtypeVal

/-- Rotate the argument and pull the value back by the inverse rotation. -/
def orthogonalRotate (ψ : E p → E p) (G : Orthogonal p) (v : E p) : E p :=
  orthogonalOperator G⁻¹ (ψ (orthogonalOperator G v))

/-- The rotation family is jointly strongly measurable in the group and the input. -/
theorem stronglyMeasurable_orthogonalRotate {ψ : E p → E p} (hψ : StronglyMeasurable ψ) :
    StronglyMeasurable (fun z : Orthogonal p × E p => orthogonalRotate ψ z.1 z.2) := by
  have ho := continuous_orthogonalOperator (p := p)
  have ha : Continuous (fun z : Orthogonal p × E p => orthogonalOperator z.1 z.2) := by fun_prop
  have hi : Continuous (fun z : Orthogonal p × E p => orthogonalOperator z.1⁻¹) := by fun_prop
  have hc : Continuous (fun z : (E p →L[ℝ] E p) × E p => z.1 z.2) := by fun_prop
  have hprod := hi.stronglyMeasurable.prodMk (hψ.comp_measurable ha.measurable)
  have h := hc.comp_stronglyMeasurable hprod
  simpa only [Function.comp_def, orthogonalRotate] using! h

/-- A uniformly bounded measurable function has an integrable rotation orbit at every input. -/
theorem integrable_orthogonalRotate {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (v : E p) :
    Integrable (fun G => orthogonalRotate ψ G v) (orthogonalHaar p) := by
  have hj := stronglyMeasurable_orthogonalRotate (p := p) (ψ := ψ) hψ
  have hm := hj.comp_measurable
    (show Measurable (fun G : Orthogonal p => (G, v)) from measurable_id.prodMk measurable_const)
  apply Integrable.mono' (integrable_const C) hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun G => by
    simpa [orthogonalRotate, orthogonalOperator_norm] using hC (orthogonalOperator G v)
/-- The actual Haar average of a vector-valued function under simultaneous input/output rotations. -/
def orthogonalAverage (ψ : E p → E p) (v : E p) : E p :=
  ∫ G, orthogonalRotate ψ G v ∂orthogonalHaar p

/-- Haar averaging gives a strongly measurable function on the full input space. -/
theorem stronglyMeasurable_orthogonalAverage {ψ : E p → E p} (hψ : StronglyMeasurable ψ) :
    StronglyMeasurable (orthogonalAverage ψ) :=
  (stronglyMeasurable_orthogonalRotate hψ).integral_prod_left'

/-- A global norm bound is preserved by Haar averaging. -/
theorem norm_orthogonalAverage_le {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (v : E p) : ‖orthogonalAverage ψ v‖ ≤ C := by
  have hi := integrable_orthogonalRotate hψ hC v
  calc
    _ ≤ ∫ G, ‖orthogonalRotate ψ G v‖ ∂orthogonalHaar p := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Orthogonal p, C ∂orthogonalHaar p := integral_mono hi.norm (integrable_const C)
      (fun G => by simpa [orthogonalRotate, orthogonalOperator_norm] using hC (orthogonalOperator G v))
    _ = C := by simp

/-- Right translation of rotations is compatible with transforming the input. -/
theorem orthogonalRotate_mul (ψ : E p → E p) (G H : Orthogonal p) (v : E p) :
    orthogonalRotate ψ G (orthogonalOperator H v) =
      orthogonalOperator H (orthogonalRotate ψ (G * H) v) := by
  have he : (orthogonalOperator H).comp (orthogonalOperator (G * H)⁻¹) = orthogonalOperator G⁻¹ := by
    rw [← orthogonalOperator_mul]
    simp
  simp only [orthogonalRotate, orthogonalOperator_mul, ContinuousLinearMap.comp_apply]
  change _ = ((orthogonalOperator H).comp (orthogonalOperator (G * H)⁻¹)) _
  rw [he]

/-- The actual average is orthogonally equivariant at every input. -/
theorem orthogonalAverage_equivariant {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (H : Orthogonal p) (v : E p) :
    orthogonalAverage ψ (orthogonalOperator H v) = orthogonalOperator H (orthogonalAverage ψ v) := by
  have hi := (integrable_orthogonalRotate hψ hC v).comp_mul_right H
  unfold orthogonalAverage
  simp_rw [orthogonalRotate_mul ψ _ H v]
  rw [(orthogonalOperator H).integral_comp_comm hi]
  exact congrArg (orthogonalOperator H)
    (orthogonalHaar_integral_mul_right (fun G => orthogonalRotate ψ G v) H)
/-- Inverse orthogonal action equals the adjoint action. -/
theorem orthogonalOperator_inv_adjoint (G : Orthogonal p) :
    orthogonalOperator G⁻¹ = (orthogonalOperator G).adjoint := by
  apply (operatorMatrix p).injective
  simp only [operatorMatrix_orthogonalOperator, operatorMatrix_adjoint]
  change star G.val = G.val.transpose
  exact Matrix.conjTranspose_eq_transpose_of_trivial _

/-- Orthogonal action preserves the real inner product. -/
theorem orthogonalOperator_inner (G : Orthogonal p) (v w : E p) :
    ⟪orthogonalOperator G v, orthogonalOperator G w⟫ = ⟪v, w⟫ := by
  rw [← (orthogonalOperator G).adjoint_inner_right, ← orthogonalOperator_inv_adjoint]
  change ⟪v, ((orthogonalOperator G⁻¹).comp (orthogonalOperator G)) w⟫ = _
  rw [← orthogonalOperator_mul]
  simp

/-- Inversion commutes with orthogonal conjugation, including singular matrices. -/
theorem orthogonalConjugate_inv (G : Orthogonal p) (Q : Matrix (Fin p) (Fin p) ℝ) :
    (orthogonalConjugate G Q)⁻¹ = orthogonalConjugate G Q⁻¹ := by
  have hG : G.val⁻¹ = G.val.transpose := Matrix.inv_eq_left_inv (by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.UnitaryGroup.star_mul_self G)
  have hGt : G.val.transpose⁻¹ = G.val := Matrix.inv_eq_left_inv (by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using G.property.2)
  simp [orthogonalConjugate, Matrix.mul_inv_rev, hG, hGt, Matrix.mul_assoc]

/-- Matrix conjugation agrees with conjugation of Euclidean operators. -/
theorem orthogonalConjugate_operator (G : Orthogonal p) (Q : Matrix (Fin p) (Fin p) ℝ) :
    (operatorMatrix p).symm (orthogonalConjugate G Q) =
      (orthogonalOperator G⁻¹).comp (((operatorMatrix p).symm Q).comp (orthogonalOperator G)) := by
  apply (operatorMatrix p).injective
  simp only [(operatorMatrix p).apply_symm_apply, operatorMatrix_comp,
    operatorMatrix_orthogonalOperator]
  change G.val.transpose * Q * G.val = star G.val * (Q * G.val)
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Rotating a displacement and its ellipsoid shape preserves the inverse quadratic form. -/
theorem orthogonalConjugate_quadratic (G : Orthogonal p) (Q : Matrix (Fin p) (Fin p) ℝ) (v : E p) :
    ⟪orthogonalOperator G⁻¹ v,
      (operatorMatrix p).symm (orthogonalConjugate G Q)⁻¹ (orthogonalOperator G⁻¹ v)⟫ =
      ⟪v, (operatorMatrix p).symm Q⁻¹ v⟫ := by
  rw [orthogonalConjugate_inv, orthogonalConjugate_operator]
  simp only [ContinuousLinearMap.comp_apply]
  have he : orthogonalOperator G (orthogonalOperator G⁻¹ v) = v := by
    change ((orthogonalOperator G).comp (orthogonalOperator G⁻¹)) v = v
    rw [← orthogonalOperator_mul]
    simp
  rw [he, orthogonalOperator_inner]

/-- The actual Haar average preserves the full-input ellipsoid diameter constraint. -/
theorem orthogonalAverage_ellipsoid_diameter {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (hd : ∀ v w, ⟪ψ v - ψ w, (operatorMatrix p).symm Q⁻¹ (ψ v - ψ w)⟫ ≤ 1) :
    ∀ v w, ⟪orthogonalAverage ψ v - orthogonalAverage ψ w,
      (operatorMatrix p).symm (orthogonalMatrixAverage Q)⁻¹
        (orthogonalAverage ψ v - orthogonalAverage ψ w)⟫ ≤ 1 := by
  apply ellipsoid_diameter_integral (fun G => orthogonalConjugate G Q) (orthogonalRotate ψ)
    (integrable_orthogonalConjugate Q) (integrable_orthogonalRotate hψ hC)
    (Filter.Eventually.of_forall fun G => orthogonalConjugate_posDef G hQ)
  intro v w
  apply Filter.Eventually.of_forall
  intro G
  simpa only [orthogonalRotate, ← map_sub, orthogonalConjugate_quadratic] using
    hd (orthogonalOperator G v) (orthogonalOperator G w)
/-- Ellipsoid feasibility alone supplies the boundedness needed for the measurable, equivariant Haar average. -/
theorem orthogonalAverage_ellipsoid {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (hd : ∀ v w, ⟪ψ v - ψ w, (operatorMatrix p).symm Q⁻¹ (ψ v - ψ w)⟫ ≤ 1) :
    StronglyMeasurable (orthogonalAverage ψ) ∧
    (∀ H v, orthogonalAverage ψ (orthogonalOperator H v) = orthogonalOperator H (orthogonalAverage ψ v)) ∧
    (∀ v w, ⟪orthogonalAverage ψ v - orthogonalAverage ψ w,
      (operatorMatrix p).symm (orthogonalMatrixAverage Q)⁻¹
        (orthogonalAverage ψ v - orthogonalAverage ψ w)⟫ ≤ 1) := by
  obtain ⟨C, hC⟩ := exists_norm_bound_of_ellipsoid_diameter ψ 0 Q hQ hd
  exact ⟨stronglyMeasurable_orthogonalAverage hψ,
    orthogonalAverage_equivariant hψ hC, orthogonalAverage_ellipsoid_diameter hψ hC Q hQ hd⟩
end FormalDP

namespace FormalDP
open scoped RealInnerProductSpace
variable {p : ℕ}

/-- The matrix action as a Euclidean linear isometric equivalence. -/
def orthogonalIsometry (G : Orthogonal p) : E p ≃ₗᵢ[ℝ] E p where
  toLinearEquiv := {
    toLinearMap := (orthogonalOperator G).toLinearMap
    invFun := orthogonalOperator G⁻¹
    left_inv := by
      intro v
      change ((orthogonalOperator G⁻¹).comp (orthogonalOperator G)) v = v
      rw [← orthogonalOperator_mul]
      simp
    right_inv := by
      intro v
      change ((orthogonalOperator G).comp (orthogonalOperator G⁻¹)) v = v
      rw [← orthogonalOperator_mul]
      simp }
  norm_map' := orthogonalOperator_norm G
variable {P : Measure (E p)} [IsProbabilityMeasure P]

/-- A bounded rotation family is square integrable on the actual product probability space. -/
theorem memLp_orthogonalRotate_prod {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) :
    MemLp (fun z : Orthogonal p × E p => orthogonalRotate ψ z.1 z.2) 2 ((orthogonalHaar p).prod P) :=
  MemLp.of_bound (stronglyMeasurable_orthogonalRotate hψ).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => by
      simpa [orthogonalRotate, orthogonalOperator_norm] using hC (orthogonalOperator z.1 z.2))

/-- An invariant input law and centering give centering of each rotated function. -/
theorem integral_orthogonalRotate_eq_zero {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (hmean : ∫ v, ψ v ∂P = 0)
    (hP : ∀ G : Orthogonal p, MeasurePreserving (orthogonalOperator G) P P) (G : Orthogonal p) :
    ∫ v, orthogonalRotate ψ G v ∂P = 0 := by
  have hi : Integrable (fun v => ψ (orthogonalOperator G v)) P := by
    apply (MemLp.of_bound (hψ.comp_measurable (orthogonalOperator G).continuous.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun v => hC (orthogonalOperator G v)) : MemLp _ 2 P).integrable
    norm_num
  unfold orthogonalRotate
  rw [(orthogonalOperator G⁻¹).integral_comp_comm hi]
  rw [(hP G).integral_comp (orthogonalIsometry G).toHomeomorph.measurableEmbedding ψ, hmean, map_zero]

/-- Fubini transfers centering to the actual Haar average. -/
theorem integral_orthogonalAverage_eq_zero {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (hmean : ∫ v, ψ v ∂P = 0)
    (hP : ∀ G : Orthogonal p, MeasurePreserving (orthogonalOperator G) P P) :
    ∫ v, orthogonalAverage ψ v ∂P = 0 := by
  have hi := (memLp_orthogonalRotate_prod (P := P) hψ hC).integrable (by norm_num)
  unfold orthogonalAverage
  rw [← integral_integral_swap hi]
  simp_rw [integral_orthogonalRotate_eq_zero hψ hC hmean hP]
  simp

/-- Pointwise Jensen inequality for the squared norm of the actual Haar average. -/
theorem norm_orthogonalAverage_sq_le {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (v : E p) :
    ‖orthogonalAverage ψ v‖^2 ≤ ∫ G, ‖orthogonalRotate ψ G v‖^2 ∂orthogonalHaar p := by
  have hm := (stronglyMeasurable_orthogonalRotate hψ).comp_measurable
    (show Measurable (fun G : Orthogonal p => (G, v)) from measurable_id.prodMk measurable_const)
  have hl : MemLp (fun G => orthogonalRotate ψ G v) 2 (orthogonalHaar p) :=
    MemLp.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun G => by
      simpa [orthogonalRotate, orthogonalOperator_norm] using hC (orthogonalOperator G v))
  exact (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).map_integral_le
    (show ContinuousOn (fun x : E p => ‖x‖^2) Set.univ from (continuous_norm.pow 2).continuousOn) isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (integrable_orthogonalRotate hψ hC v) hl.norm.integrable_sq

/-- Under an invariant input law, Haar averaging does not increase quadratic energy. -/
theorem integral_norm_orthogonalAverage_sq_le {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C)
    (hP : ∀ G : Orthogonal p, MeasurePreserving (orthogonalOperator G) P P) :
    (∫ v, ‖orthogonalAverage ψ v‖^2 ∂P) ≤ ∫ v, ‖ψ v‖^2 ∂P := by
  have hl : MemLp (orthogonalAverage ψ) 2 P := MemLp.of_bound
    (stronglyMeasurable_orthogonalAverage hψ).aestronglyMeasurable C
    (Filter.Eventually.of_forall (norm_orthogonalAverage_le hψ hC))
  have hp := (memLp_orthogonalRotate_prod (P := P) hψ hC).norm.integrable_sq
  calc
    _ ≤ ∫ v, ∫ G, ‖orthogonalRotate ψ G v‖^2 ∂orthogonalHaar p ∂P :=
      integral_mono hl.norm.integrable_sq hp.integral_prod_right (norm_orthogonalAverage_sq_le hψ hC)
    _ = ∫ G, ∫ v, ‖orthogonalRotate ψ G v‖^2 ∂P ∂orthogonalHaar p := (integral_integral_swap hp).symm
    _ = _ := by
      have he (G : Orthogonal p) : (∫ v, ‖orthogonalRotate ψ G v‖^2 ∂P) = ∫ v, ‖ψ v‖^2 ∂P := by
        simp only [orthogonalRotate, orthogonalOperator_norm]
        exact (hP G).integral_comp (orthogonalIsometry G).toHomeomorph.measurableEmbedding (fun v => ‖ψ v‖^2)
      simp_rw [he]
      simp
/-- Each rotation preserves the complete directional calibration identity. -/
theorem integral_orthogonalRotate_calibrated {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (hId : MemLp (id : E p → E p) 2 P)
    (hcal : ∀ h : E p, (∫ v, ⟪v, h⟫ • ψ v ∂P) = h)
    (hP : ∀ G : Orthogonal p, MeasurePreserving (orthogonalOperator G) P P)
    (G : Orthogonal p) (h : E p) :
    (∫ v, ⟪v, h⟫ • orthogonalRotate ψ G v ∂P) = h := by
  have hl : MemLp ψ 2 P := MemLp.of_bound hψ.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hh : MemLp (fun v : E p => ⟪v, orthogonalOperator G h⟫) 2 P := hId.inner_const _
  have hi : Integrable (fun v => ⟪v, orthogonalOperator G h⟫ • ψ v) P :=
    memLp_one_iff_integrable.mp (hh.smul hl)
  have hic := (hP G).integrable_comp_of_integrable hi
  simp only [Function.comp_def] at hic
  have he (v : E p) : ⟪v, h⟫ • orthogonalRotate ψ G v =
      orthogonalOperator G⁻¹ (⟪orthogonalOperator G v, orthogonalOperator G h⟫ • ψ (orthogonalOperator G v)) := by
    simp [orthogonalRotate, map_smul, orthogonalOperator_inner]
  simp_rw [he]
  rw [(orthogonalOperator G⁻¹).integral_comp_comm hic]
  rw [(hP G).integral_comp (orthogonalIsometry G).toHomeomorph.measurableEmbedding
    (fun v => ⟪v, orthogonalOperator G h⟫ • ψ v), hcal]
  change ((orthogonalOperator G⁻¹).comp (orthogonalOperator G)) h = h
  rw [← orthogonalOperator_mul]
  simp

/-- The score-weighted rotation family is integrable on the product space. -/
theorem integrable_orthogonalRotate_pairing_prod {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (hId : MemLp (id : E p → E p) 2 P) (h : E p) :
    Integrable (fun z : Orthogonal p × E p => ⟪z.2, h⟫ • orthogonalRotate ψ z.1 z.2)
      ((orthogonalHaar p).prod P) := by
  have hi := ((hId.integrable (by norm_num)).norm.mul_const (‖h‖ * C)).comp_snd (orthogonalHaar p)
  have hm : StronglyMeasurable (fun z : Orthogonal p × E p => ⟪z.2, h⟫) :=
    (continuous_snd.inner continuous_const).stronglyMeasurable
  apply Integrable.mono' hi (hm.smul (stronglyMeasurable_orthogonalRotate hψ)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  simp only [Pi.smul_apply', norm_smul, Real.norm_eq_abs, orthogonalRotate, orthogonalOperator_norm, id_eq]
  rw [← mul_assoc]
  exact mul_le_mul (abs_real_inner_le_norm z.2 h) (hC _) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Fubini preserves the complete calibration identity for the actual Haar average. -/
theorem integral_orthogonalAverage_calibrated {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (hId : MemLp (id : E p → E p) 2 P)
    (hcal : ∀ h : E p, (∫ v, ⟪v, h⟫ • ψ v ∂P) = h)
    (hP : ∀ G : Orthogonal p, MeasurePreserving (orthogonalOperator G) P P)
    (h : E p) : (∫ v, ⟪v, h⟫ • orthogonalAverage ψ v ∂P) = h := by
  have hi := integrable_orthogonalRotate_pairing_prod hψ hC hId h
  unfold orthogonalAverage
  simp_rw [← integral_smul]
  rw [← integral_integral_swap hi]
  simp_rw [integral_orthogonalRotate_calibrated hψ hC hId hcal hP]
  simp
end FormalDP

namespace FormalDP
open scoped RealInnerProductSpace
variable {p : ℕ}

/-- Represent any Euclidean isometric equivalence by its orthogonal matrix. -/
def isometryOrthogonal (G : E p ≃ₗᵢ[ℝ] E p) : Orthogonal p :=
  ⟨operatorMatrix p G.toContinuousLinearMap, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, ← operatorMatrix_gram]
    have hg : gram G.toContinuousLinearMap = ContinuousLinearMap.id ℝ (E p) := by
      ext1 v
      apply ext_inner_left ℝ
      intro w
      rw [gram_inner]
      exact G.inner_map_map w v
    rw [hg]
    exact LinearMap.toMatrix_id _⟩
/-- The orthogonal-matrix representation recovers the original Euclidean action. -/
@[simp] theorem orthogonalOperator_isometryOrthogonal (G : E p ≃ₗᵢ[ℝ] E p) :
    orthogonalOperator (isometryOrthogonal G) = G.toContinuousLinearMap :=
  (operatorMatrix p).symm_apply_apply _

/-- An equivariant function is pointwise parallel to its input, by reflection in its span. -/
theorem equivariant_mem_span {f : E p → E p}
    (hf : ∀ (G : E p ≃ₗᵢ[ℝ] E p) v, f (G v) = G (f v)) (v : E p) : f v ∈ ℝ ∙ v := by
  have he := hf (Submodule.reflection (ℝ ∙ v)) v
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)] at he
  exact (Submodule.reflection_eq_self_iff (f v)).mp he.symm

/-- An equivariant function vanishes at the origin, including in dimension zero. -/
theorem equivariant_zero {f : E p → E p}
    (hf : ∀ (G : E p ≃ₗᵢ[ℝ] E p) v, f (G v) = G (f v)) : f 0 = 0 := by
  simpa using equivariant_mem_span hf 0

/-- Orthogonal equivariance implies oddness. -/
theorem equivariant_neg {f : E p → E p}
    (hf : ∀ (G : E p ≃ₗᵢ[ℝ] E p) v, f (G v) = G (f v)) (v : E p) : f (-v) = -f v :=
  hf (LinearIsometryEquiv.neg ℝ) v
/-- A fixed unit direction determines an equivariant function at every radius. -/
theorem equivariant_radial_formula {f : E p → E p}
    (hf : ∀ (G : E p ≃ₗᵢ[ℝ] E p) v, f (G v) = G (f v))
    (e : E p) (he : ‖e‖ = 1) (v : E p) :
    f v = ⟪e, f (‖v‖ • e)⟫ • (‖v‖⁻¹ • v) := by
  by_cases hv : v = 0
  · simp [hv, equivariant_zero hf]
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖ • e
  let G := Submodule.reflection (ℝ ∙ (w - v))ᗮ
  have hn : ‖w‖ = ‖v‖ := by simp [w, norm_smul, he]
  have hG : G w = v := Submodule.reflection_sub hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (equivariant_mem_span hf w)
  have hfv : f v = a • v := by
    rw [← hG, hf, ← ha, map_smul, hG]
  have hcoef : ⟪e, f w⟫ = a * ‖v‖ := by
    rw [← ha]
    simp [w, inner_smul_right, he]
  rw [hfv, show ‖v‖ • e = w from rfl, hcoef, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ hr, mul_one]

/-- Every measurable equivariant function has a measurable radial amplitude, vanishing at zero. -/
theorem exists_measurable_radial_amplitude {f : E p → E p} (hm : StronglyMeasurable f)
    (hf : ∀ (G : E p ≃ₗᵢ[ℝ] E p) v, f (G v) = G (f v)) :
    ∃ h : ℝ → ℝ, StronglyMeasurable h ∧ h 0 = 0 ∧
      ∀ v, f v = h ‖v‖ • (‖v‖⁻¹ • v) := by
  by_cases hp : p = 0
  · subst p
    refine ⟨fun _ => 0, stronglyMeasurable_const, rfl, ?_⟩
    intro v
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv, equivariant_zero hf]
  · let e := EuclideanSpace.basisFun (Fin p) ℝ ⟨0, Nat.pos_of_ne_zero hp⟩
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin p) ℝ).norm_eq_one _
    refine ⟨fun r => ⟪e, f (r • e)⟫, ?_, ?_, equivariant_radial_formula hf e he⟩
    · exact stronglyMeasurable_const.inner (hm.comp_measurable (by fun_prop))
    · simp [equivariant_zero hf]
/-- Matrix equivariance of the Haar average also holds for all Euclidean isometric equivalences. -/
theorem orthogonalAverage_isometry_equivariant {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) (G : E p ≃ₗᵢ[ℝ] E p) (v : E p) :
    orthogonalAverage ψ (G v) = G (orthogonalAverage ψ v) := by
  have ht := orthogonalAverage_equivariant hψ hC (isometryOrthogonal G) v
  rw [orthogonalOperator_isometryOrthogonal] at ht
  exact ht

/-- The actual Haar average admits a measurable radial expression on the full input space. -/
theorem orthogonalAverage_exists_radial {ψ : E p → E p} (hψ : StronglyMeasurable ψ)
    {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C) :
    ∃ h : ℝ → ℝ, StronglyMeasurable h ∧ h 0 = 0 ∧
      ∀ v, orthogonalAverage ψ v = h ‖v‖ • (‖v‖⁻¹ • v) :=
  exists_measurable_radial_amplitude (stronglyMeasurable_orthogonalAverage hψ)
    (orthogonalAverage_isometry_equivariant hψ hC)

/-- The norm of a radial vector is the absolute amplitude, including at the origin. -/
theorem radial_amplitude_norm {h : ℝ → ℝ} (h0 : h 0 = 0) (v : E p) :
    ‖h ‖v‖ • (‖v‖⁻¹ • v)‖ = |h ‖v‖| := by
  by_cases hv : v = 0
  · simp [hv, h0]
  · simp [norm_smul, norm_ne_zero_iff.mpr hv]
/-- A positive scalar shape has inverse quadratic form equal to squared norm divided by its scale. -/
theorem scalarShape_quadratic {q : ℝ} (hq : 0 < q) (v : E p) :
    ⟪v, (operatorMatrix p).symm (q • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ v⟫ = ‖v‖^2 / q := by
  have hi : (q • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = q⁻¹ • 1 := Matrix.inv_eq_left_inv (by
    simp [smul_smul, hq.ne'])
  have ho : (operatorMatrix p).symm (q⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) =
      q⁻¹ • ContinuousLinearMap.id ℝ (E p) := by
    apply (operatorMatrix p).injective
    rw [(operatorMatrix p).apply_symm_apply, map_smul]
    congr 1
    exact (LinearMap.toMatrix_id _).symm
  rw [hi, ho]
  simp [inner_smul_right, div_eq_mul_inv, mul_comm]

/-- For an odd function, scalar ellipsoid diameter feasibility is exactly the pointwise amplitude bound. -/
theorem odd_scalar_ellipsoid_iff {f : E p → E p} (hf : ∀ v, f (-v) = -f v)
    {q : ℝ} (hq : 0 < q) :
    (∀ v w, ⟪f v - f w, (operatorMatrix p).symm (q • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹
      (f v - f w)⟫ ≤ 1) ↔ ∀ v, 4 * ‖f v‖^2 ≤ q := by
  simp_rw [scalarShape_quadratic hq, div_le_one hq]
  constructor
  · intro hd v
    have h := hd v (-v)
    rw [hf, sub_neg_eq_add, ← two_smul ℝ (f v), norm_smul] at h
    norm_num at h
    nlinarith
  · intro hb v w
    have hv := hb v
    have hw := hb w
    have hs := Real.sq_sqrt hq.le
    have hn := Real.sqrt_nonneg q
    have hv' : ‖f v‖ ≤ Real.sqrt q / 2 := by nlinarith [norm_nonneg (f v)]
    have hw' : ‖f w‖ ≤ Real.sqrt q / 2 := by nlinarith [norm_nonneg (f w)]
    have hd : ‖f v - f w‖ ≤ Real.sqrt q := by
      have ht := norm_sub_le (f v) (f w)
      linarith
    nlinarith [norm_nonneg (f v - f w)]
end FormalDP
