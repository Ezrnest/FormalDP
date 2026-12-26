import FormalDP.LinearAlgebra.Operators
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# LinearAlgebra / Factorization

Gram domination gives factorizations and dimension reductions that preserve the relevant ranges.
-/

section

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP
/-- Isometrically embed any finite-dimensional real Hilbert space into `E p`
when its dimension is at most `p`, including dimension zero. -/
def finiteDimensionalEmbedding {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {p : ℕ}
    (hp : Module.finrank ℝ H ≤ p) : H →ₗᵢ[ℝ] E p := by
  classical
  let b := stdOrthonormalBasis ℝ H
  let c := EuclideanSpace.basisFun (Fin p) ℝ
  let f := b.toBasis.constr ℝ (fun i => c (Fin.castLE hp i))
  apply f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal
  have hf : f ∘ b.toBasis = fun i => c (Fin.castLE hp i) := by
    funext i
    simp [f]
  rw [hf]
  exact c.orthonormal.comp (Fin.castLE hp) (Fin.castLE_injective hp)

/-- A contraction into the parameter dimension is isometric on the range of a given map. -/
theorem exists_range_preserving_compression {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {p : ℕ} (B : E p →L[ℝ] H) :
    ∃ T : H →L[ℝ] E p, ‖T‖ ≤ 1 ∧ ∀ h, T.adjoint (T (B h)) = B h := by
  let V := LinearMap.range B.toLinearMap
  have hp : Module.finrank ℝ V ≤ p := by
    simpa using B.toLinearMap.finrank_range_le
  let U := finiteDimensionalEmbedding hp
  let T := U.toContinuousLinearMap.comp V.orthogonalProjectionOnto
  refine ⟨T, ?_, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul U.norm_toContinuousLinearMap_le V.orthogonalProjectionOnto_norm_le
        (norm_nonneg V.orthogonalProjectionOnto) (by norm_num)).trans (by norm_num))
  · intro h
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪U (V.orthogonalProjectionOnto y), U (V.orthogonalProjectionOnto (B h))⟫ = _
    rw [U.inner_map_map]
    have hh : B h ∈ V := ⟨h, rfl⟩
    rw [show V.orthogonalProjectionOnto (B h) = ⟨B h, hh⟩ from
      V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨B h, hh⟩]
    exact V.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨B h, hh⟩ y

/-- Projection to the range followed by an isometric embedding preserves Gram information. -/
theorem exists_gram_compression {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {p : ℕ} (A : E p →L[ℝ] H) :
    ∃ T : H →L[ℝ] E p, ‖T‖ ≤ 1 ∧ gram (T.comp A) = gram A := by
  obtain ⟨T, hT, hpres⟩ := exists_range_preserving_compression A
  refine ⟨T, hT, ?_⟩
  apply ContinuousLinearMap.ext
  intro h
  simp only [gram, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hpres]

end FormalDP
end

end

section

noncomputable section
namespace FormalDP
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] {p : ℕ}
omit [CompleteSpace H] [CompleteSpace K] in
/-- A norm-dominated finite-rank operator factors through a contraction on the
whole output space, including the orthogonal complement of the range. -/
theorem exists_contraction_factor (A : E p →L[ℝ] H) (B : E p →L[ℝ] K)
    (hBA : ∀ x, ‖B x‖ ≤ ‖A x‖) :
    ∃ T : H →L[ℝ] K, ‖T‖ ≤ 1 ∧ T.comp A = B := by
  have hker : LinearMap.ker A.toLinearMap ≤ LinearMap.ker B.toLinearMap := by
    intro x hx
    have hx' : A x = 0 := hx
    have hb := hBA x
    rw [hx', norm_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  let V := LinearMap.range A.toLinearMap
  let L : V →ₗ[ℝ] K :=
    ((LinearMap.ker A.toLinearMap).liftQ B.toLinearMap hker).comp
      A.toLinearMap.quotKerEquivRange.symm.toLinearMap
  have hL (x : E p) : L ⟨A x, ⟨x, rfl⟩⟩ = B x := by
    change ((LinearMap.ker A.toLinearMap).liftQ B.toLinearMap hker)
      (A.toLinearMap.quotKerEquivRange.symm ⟨A.toLinearMap x, ⟨x, rfl⟩⟩) = _
    rw [A.toLinearMap.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩]
    rfl
  let C := LinearMap.toContinuousLinearMap L
  have hC : ‖C‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    obtain ⟨x, hx⟩ := v.property
    have hv : v = ⟨A x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    rw [hv]
    change ‖L ⟨A x, ⟨x, rfl⟩⟩‖ ≤ 1 * ‖A x‖
    simpa [hL] using hBA x
  refine ⟨C.comp V.orthogonalProjectionOnto, ?_, ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hC V.orthogonalProjectionOnto_norm_le
        (norm_nonneg V.orthogonalProjectionOnto) (by norm_num)).trans (by norm_num))
  · ext x
    change C (V.orthogonalProjectionOnto (A x)) = B x
    rw [show V.orthogonalProjectionOnto (A x) = ⟨A x, ⟨x, rfl⟩⟩ from
      V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A x, ⟨x, rfl⟩⟩]
    exact hL x

/-- Gram domination is exactly the norm domination needed by the factorization. -/
theorem exists_contraction_of_gram_le (A : E p →L[ℝ] H) (B : E p →L[ℝ] K)
    (hBA : LoewnerLE (gram B) (gram A)) :
    ∃ T : H →L[ℝ] K, ‖T‖ ≤ 1 ∧ T.comp A = B := by
  apply exists_contraction_factor A B
  intro x
  have hx := hBA.2 x
  simp only [sub_apply, inner_sub_right, gram_inner,
    real_inner_self_eq_norm_sq] at hx
  nlinarith [norm_nonneg (A x), norm_nonneg (B x)]

open scoped MatrixOrder in
/-- Every positive-semidefinite operator, including singular ones, is a Gram. -/
theorem positiveSemidefinite_exists_gram {J : E p →L[ℝ] E p}
    (hJ : PositiveSemidefinite J) : ∃ B : E p →L[ℝ] E p, gram B = J := by
  let M := operatorMatrix p J
  have hM : M.PosSemidef := (operatorMatrix_posSemidef_iff J).mpr hJ
  let R := CFC.sqrt M
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  refine ⟨(operatorMatrix p).symm R, ?_⟩
  apply (operatorMatrix p).injective
  rw [operatorMatrix_gram, (operatorMatrix p).apply_symm_apply]
  have hsym : R.transpose = R := by simpa using hR.isHermitian.eq
  rw [hsym]
  exact CFC.sqrt_mul_sqrt_self M hM.nonneg

end FormalDP
end

end

section

/-! Dominated weighted Gram matrices factor through a smaller PSD weight.
This is the factorization step of `prop:unified-region-geometry` (iv). -/
noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {p d e : ℕ}

theorem gram_comp (A : E p →L[ℝ] E d) (T : E d →L[ℝ] E e) :
    gram (T.comp A) = A.adjoint.comp ((gram T).comp A) := by
  simp only [gram, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

/-- Applying a contraction can only decrease Gram information. -/
theorem gram_comp_le_of_contraction (A : E p →L[ℝ] E d) (T : E d →L[ℝ] E e)
    (hT : ‖T‖ ≤ 1) : LoewnerLE (gram (T.comp A)) (gram A) := by
  refine ⟨by simp only [map_sub, gram_selfAdjoint], fun x => ?_⟩
  simp only [sub_apply, inner_sub_right, gram_inner, ContinuousLinearMap.comp_apply,
    real_inner_self_eq_norm_sq]
  have hn : ‖T (A x)‖ ≤ ‖A x‖ := (T.le_opNorm _).trans
    (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg (A x)))
  nlinarith [norm_nonneg (T (A x)), norm_nonneg (A x)]

/-- Full matrix domination is realized by a PSD weight below the original weight.
No invertibility or equal-rank hypothesis is required. -/
theorem exists_dominated_weight_factor (A : E p →L[ℝ] E d)
    {S : E d →L[ℝ] E d} (hS : PositiveSemidefinite S)
    {K : E p →L[ℝ] E p} (hK : PositiveSemidefinite K)
    (hKS : LoewnerLE K (A.adjoint.comp (S.comp A))) :
    ∃ R : E d →L[ℝ] E d, PositiveSemidefinite R ∧ LoewnerLE R S ∧
      A.adjoint.comp (R.comp A) = K := by
  obtain ⟨Q, hQ⟩ := positiveSemidefinite_exists_gram hS
  obtain ⟨L, hL⟩ := positiveSemidefinite_exists_gram hK
  have hB : gram (Q.comp A) = A.adjoint.comp (S.comp A) := by rw [gram_comp, hQ]
  obtain ⟨C, hC, hCB⟩ := exists_contraction_of_gram_le (Q.comp A) L
    (by rw [hL, hB]; exact hKS)
  refine ⟨gram (C.comp Q), gram_positiveSemidefinite _, ?_, ?_⟩
  · rw [← hQ]
    exact gram_comp_le_of_contraction Q C hC
  · rw [← gram_comp, ContinuousLinearMap.comp_assoc, hCB, hL]
end FormalDP
end

end

noncomputable section
namespace FormalDP

/-- Project onto a linear image and lift it without increasing distance to image points.
No injectivity or surjectivity of the original map is required. -/
theorem exists_range_lift_contraction {p m : ℕ} (T : E p →L[ℝ] E m) :
    ∃ L : E m →L[ℝ] E p, ∀ (z : E m) (x : E p), ‖T (L z)-T x‖ ≤ ‖z-T x‖ := by
  let K := LinearMap.range T.toLinearMap
  obtain ⟨g, hg⟩ := T.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    T.toLinearMap.range_rangeRestrict
  let L := (LinearMap.toContinuousLinearMap g).comp K.orthogonalProjectionOnto
  have he (z : E m) : T (L z) = K.starProjection z := by
    exact congrArg Subtype.val (LinearMap.congr_fun hg (K.orthogonalProjectionOnto z))
  refine ⟨L, ?_⟩
  intro z x
  have hx : T x ∈ K := ⟨x, rfl⟩
  rw [he, ← K.starProjection_eq_self_iff.mpr hx, ← map_sub]
  rw [K.starProjection_eq_self_iff.mpr hx]
  exact K.norm_starProjection_apply_le _

end FormalDP
end

noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP

/-- Quadratic loss pulled back through a possibly rank-deficient linear target. -/
def pullbackWeight {p m : ℕ} (B : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) : E p →L[ℝ] E p :=
  B.adjoint.comp (W.comp B)

theorem pullbackWeight_quadratic {p m : ℕ} (B : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (x : E p) :
    ⟪x, pullbackWeight B W x⟫ = ⟪B x, W (B x)⟫ := B.adjoint_inner_right x (W (B x))

theorem pullbackWeight_positiveSemidefinite {p m : ℕ} (B : E p →L[ℝ] E m)
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W) : PositiveSemidefinite (pullbackWeight B W) := by
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hW
  rw [← hA]
  change PositiveSemidefinite (B.adjoint.comp ((gram A).comp B))
  rw [← gram_comp]
  exact gram_positiveSemidefinite _

/-- A target-space estimate can be lifted with no increase of its weighted error. -/
theorem exists_weighted_range_lift {p m : ℕ} (B : E p →L[ℝ] E m)
    {W : E m →L[ℝ] E m} (hW : PositiveSemidefinite W) :
    ∃ L : E m →L[ℝ] E p, ∀ (z : E m) (x : E p),
      ⟪L z-x, pullbackWeight B W (L z-x)⟫ ≤ ⟪z-B x, W (z-B x)⟫ := by
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hW
  obtain ⟨R, hR⟩ := exists_range_lift_contraction (A.comp B)
  refine ⟨R.comp A, ?_⟩
  intro z x
  rw [pullbackWeight_quadratic, ← hA, gram_inner, gram_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, map_sub, map_sub, map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (hR (A z) x) 2

end FormalDP
end

noncomputable section
namespace FormalDP

theorem operatorMatrix_pullbackWeight {p m : ℕ} (B : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    operatorMatrix p (pullbackWeight B W) =
      (rectangularOperatorMatrix B).transpose * operatorMatrix m W * rectangularOperatorMatrix B :=
  operatorMatrix_rectangular_congruence B W

end FormalDP
end

noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP

/-- A positive target weight loses all information under pullback exactly when
the target derivative is zero; no injectivity of that derivative is required. -/
theorem pullbackWeight_eq_zero_iff {p m : ℕ} (B : E p →L[ℝ] E m)
    {W : E m →L[ℝ] E m} (hW : PositiveDefinite W) :
    pullbackWeight B W = 0 ↔ B = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    change B x = 0
    by_contra hx
    have hp := hW.2 (B x) hx
    rw [← pullbackWeight_quadratic, h] at hp
    simp at hp
  · rintro rfl
    simp [pullbackWeight]

/-- Pullback is jointly continuous in the derivative and target weight. -/
theorem continuous_pullbackWeight {p m : ℕ} :
    Continuous (fun z : (E p →L[ℝ] E m) × (E m →L[ℝ] E m) =>
      pullbackWeight z.1 z.2) := by
  exact (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_comp
    (continuous_snd.clm_comp continuous_fst)

/-- A continuous derivative field gives a continuous field of pullback losses. -/
theorem ContinuousOn.pullbackWeight {Θ : Type*} [TopologicalSpace Θ] {p m : ℕ}
    {B : Θ → E p →L[ℝ] E m} {V : Set Θ} (hB : ContinuousOn B V)
    (W : E m →L[ℝ] E m) : ContinuousOn (fun θ => FormalDP.pullbackWeight (B θ) W) V := by
  have hc := continuous_pullbackWeight (p := p) (m := m)
  convert! hc.comp_continuousOn (hB.prodMk (continuousOn_const : ContinuousOn (fun _ : Θ => W) V)) using 1

end FormalDP
end

noncomputable section
namespace FormalDP

/-- Rectangular output covariance and parameter-space Gram loss have the same trace. -/
theorem rectangular_trace_covariance_eq_gram {p d : ℕ} (A : E p →L[ℝ] E d)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.trace (rectangularOperatorMatrix A*S*(rectangularOperatorMatrix A).transpose) =
      Matrix.trace (operatorMatrix p (gram A)*S) := by
  have hg : operatorMatrix p (gram A) =
      (rectangularOperatorMatrix A).transpose*rectangularOperatorMatrix A := by
    have hid : operatorMatrix d (ContinuousLinearMap.id ℝ (E d)) = 1 :=
      LinearMap.toMatrix_id _
    simpa only [ContinuousLinearMap.id_comp, gram, hid, Matrix.mul_one]
      using operatorMatrix_rectangular_congruence A (ContinuousLinearMap.id ℝ (E d))
  rw [hg, Matrix.trace_mul_cycle]

/-- The covariance trace of a linearized target equals the risk under its
pullback loss. All dimensions and singular maps are allowed. -/
theorem target_trace_eq_pullback {p d : ℕ} (B : E p →L[ℝ] E d)
    (R : E d →L[ℝ] E d) (A : E p →L[ℝ] E p) (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.trace (rectangularOperatorMatrix (R.comp (B.comp A))*S*
      (rectangularOperatorMatrix (R.comp (B.comp A))).transpose) =
      Matrix.trace (operatorMatrix p (pullbackWeight B (gram R))*
        (operatorMatrix p A*S*(operatorMatrix p A).transpose)) := by
  rw [rectangular_trace_covariance_eq_gram]
  have hg : gram (R.comp (B.comp A)) = pullbackWeight A (pullbackWeight B (gram R)) := by
    simp only [gram, pullbackWeight, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [hg, operatorMatrix_pullbackWeight]
  change Matrix.trace ((operatorMatrix p A).transpose*
    operatorMatrix p (pullbackWeight B (gram R))*operatorMatrix p A*S) = _
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end FormalDP
end

noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Schur block encoding membership in the ellipsoid with shape `Q`. -/
def ellipsoidBlock (Q : Matrix (Fin p) (Fin p) ℝ) (v : E p) :
    Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks Q (Matrix.of (fun i _ => v i)) (Matrix.of (fun _ j => v j)) 1

/-- A positive definite ellipsoid constraint is equivalent to block positivity. -/
theorem ellipsoidBlock_posSemidef_iff (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosDef)
    (v : E p) : (ellipsoidBlock Q v).PosSemidef ↔
      ⟪v, (operatorMatrix p).symm Q⁻¹ v⟫ ≤ 1 := by
  letI := hQ.isUnit.invertible
  let B : Matrix (Fin p) (Fin 1) ℝ := Matrix.of (fun i _ => v i)
  have hb : (ellipsoidBlock Q v).PosSemidef ↔
      (1 - B.conjTranspose * Q⁻¹ * B).PosSemidef := by
    simpa [ellipsoidBlock, B, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose]
      using Matrix.PosDef.fromBlocks₁₁ B 1 hQ
  rw [hb]
  have hquad : ⟪v, (operatorMatrix p).symm Q⁻¹ v⟫ =
      ∑ i, ∑ j, v i * Q⁻¹ i j * v j := by
    rw [← operatorMatrix_quadratic, (operatorMatrix p).apply_symm_apply]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have he : (1 - B.conjTranspose * Q⁻¹ * B) =
      Matrix.diagonal (fun _ : Fin 1 => 1-⟪v, (operatorMatrix p).symm Q⁻¹ v⟫) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [B, Matrix.mul_apply, hquad, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [he, Matrix.posSemidef_diagonal_iff]
  simp only [sub_nonneg]
  exact ⟨fun h => h 0, fun h _ => h⟩


end FormalDP
end

noncomputable section
open scoped RealInnerProductSpace
namespace FormalDP

/-- A positive-definite operator on `E d` has an invertible Gram factor. -/
theorem positiveDefinite_exists_linearEquiv_norm_sq {d : ℕ}
    {W : E d →L[ℝ] E d} (hW : PositiveDefinite W) :
    ∃ B : E d ≃L[ℝ] E d, ∀ x, ‖B x‖ ^ 2 = ⟪x, W x⟫ := by
  have hpsd : PositiveSemidefinite W := by
    refine ⟨hW.1, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hW.2 x hx).le
  obtain ⟨A, hA⟩ := positiveSemidefinite_exists_gram hpsd
  have hAinj : Function.Injective A := by
    intro x y hxy
    have hzero : A (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hquad : ⟪x - y, W (x - y)⟫ = 0 := by
      rw [← hA, gram_inner, hzero]
      simp
    by_contra hne
    have hpos := hW.2 (x - y) (sub_ne_zero.mpr hne)
    linarith
  have hAinj' : Function.Injective A.toLinearMap := hAinj
  have hAsurj : Function.Surjective A.toLinearMap :=
    LinearMap.surjective_of_injective hAinj'
  let eLin : E d ≃ₗ[ℝ] E d :=
    LinearEquiv.ofBijective A.toLinearMap ⟨hAinj', hAsurj⟩
  have hecont : Continuous (eLin : E d → E d) := by
    change Continuous (fun x : E d => A x)
    exact A.continuous
  let B : E d ≃L[ℝ] E d := eLin.toContinuousLinearEquivOfContinuous hecont
  refine ⟨B, ?_⟩
  intro x
  change ‖A x‖ ^ 2 = ⟪x, W x⟫
  rw [← hA, gram_inner]
  simp

end FormalDP
end
