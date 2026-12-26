import FormalDP.LinearAlgebra.InverseLoss
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# LinearAlgebra / GeneralizedInverse

Range inverses and kernel conditions determine the loss for singular information matrices.
-/

section

/-! Coordinate formulas for the singular inverse loss preceding
`def:diameter-score-constant`. -/
noncomputable section
open scoped ENNReal BigOperators
namespace FormalDP
variable {p : ℕ}

/-- Inverting a positive diagonal regularization is coordinatewise inversion. -/
theorem regularizedInformation_diagonal_inv (d : Fin p → ℝ)
    (hd : ∀ i, 0 ≤ d i) {t : ℝ} (ht : 0 < t) :
    (regularizedInformation (Matrix.diagonal d) t)⁻¹ =
      Matrix.diagonal (fun i => (d i + t)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have heq : regularizedInformation (Matrix.diagonal d) t =
      Matrix.diagonal (fun i => d i + t) := by
    ext i j
    by_cases hij : i = j <;> simp [regularizedInformation, Matrix.diagonal, hij]
  rw [heq, Matrix.diagonal_mul_diagonal]
  simp [ne_of_gt (add_pos_of_nonneg_of_pos (hd _) ht)]

theorem regularizedInverseLoss_diagonal (W : Matrix (Fin p) (Fin p) ℝ)
    (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) {t : ℝ} (ht : 0 < t) :
    regularizedInverseLoss W (Matrix.diagonal d) t = ∑ i, W i i / (d i + t) := by
  unfold regularizedInverseLoss finiteInverseLoss
  rw [regularizedInformation_diagonal_inv d hd ht]
  simp [Matrix.trace, Matrix.mul_diagonal, div_eq_mul_inv]

/-- The coordinate formula uses extended division: positive mass over zero is infinity. -/
theorem extendedInverseLoss_diagonal {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) :
    extendedInverseLoss W (Matrix.diagonal d) =
      ∑ i, ENNReal.ofReal (W i i) / ENNReal.ofReal (d i) := by
  have hlim : Filter.Tendsto
      (fun t : ℝ => ∑ i, ENNReal.ofReal (W i i) / ENNReal.ofReal (d i + t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i, ENNReal.ofReal (W i i) / ENNReal.ofReal (d i))) := by
    apply tendsto_finsetSum
    intro i _
    have hc : Filter.Tendsto (fun t : ℝ => ENNReal.ofReal (d i + t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (d i))) := by
      have hc : Continuous (fun t : ℝ => ENNReal.ofReal (d i + t)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ENNReal.Tendsto.const_div hc (Or.inl ENNReal.ofReal_ne_top)
  apply tendsto_nhds_unique
    (regularizedInverseLoss_tendsto_extended hW (Matrix.PosSemidef.diagonal hd))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [regularizedInverseLoss_diagonal W d hd ht, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    exact (ENNReal.ofReal_div_of_pos (add_pos_of_nonneg_of_pos (hd i) ht)).symm
  · intro i _
    exact div_nonneg hW.diag_nonneg (add_nonneg (hd i) ht.le)
/-- Zero diagonal information is harmless exactly at coordinates carrying zero weight. -/
theorem extendedInverseLoss_diagonal_ne_top_iff {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) :
    extendedInverseLoss W (Matrix.diagonal d) ≠ ⊤ ↔ ∀ i, d i = 0 → W i i = 0 := by
  rw [extendedInverseLoss_diagonal hW d hd, ENNReal.sum_ne_top]
  simp only [Finset.mem_univ, forall_true_left, ne_eq, ENNReal.div_eq_top_iff,
    ENNReal.ofReal_ne_top, false_and, or_false, not_and]
  simp only [ENNReal.ofReal_eq_zero, not_le]
  constructor
  · intro h i hi
    exact le_antisymm (le_of_not_gt (fun hw => by have hp := h i hw; rw [hi] at hp; exact (lt_irrefl 0 hp))) hW.diag_nonneg
  · intro h i hw
    by_contra hn
    have hdi := le_of_not_gt hn
    have heq := h i (le_antisymm hdi (hd i))
    linarith

/-- Unitary coordinate changes conjugate the total matrix inverse. -/
theorem matrix_inv_unitary_conjugate (U : unitary (Matrix (Fin p) (Fin p) ℝ))
    (J : Matrix (Fin p) (Fin p) ℝ) :
    ((U : Matrix (Fin p) (Fin p) ℝ) * J * (star U : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      U * J⁻¹ * (star U : Matrix (Fin p) (Fin p) ℝ) := by
  have hU : (U : Matrix (Fin p) (Fin p) ℝ)⁻¹ = (star U : Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have hS : (star U : Matrix (Fin p) (Fin p) ℝ)⁻¹ = (U : Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_star_mul_self U)
  simp [Matrix.mul_inv_rev, hU, hS, Matrix.mul_assoc]

/-- Trace loss is invariant under simultaneous orthogonal changes of coordinates. -/
theorem regularizedInverseLoss_unitary_conjugate
    (U : unitary (Matrix (Fin p) (Fin p) ℝ)) (W J : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    regularizedInverseLoss W ((U : Matrix (Fin p) (Fin p) ℝ) * J * (star U : Matrix (Fin p) (Fin p) ℝ)) t =
      regularizedInverseLoss ((star U : Matrix (Fin p) (Fin p) ℝ) * W * (U : Matrix (Fin p) (Fin p) ℝ)) J t := by
  have heq : regularizedInformation ((U : Matrix (Fin p) (Fin p) ℝ) * J * (star U : Matrix (Fin p) (Fin p) ℝ)) t =
      (U : Matrix (Fin p) (Fin p) ℝ) * regularizedInformation J t * (star U : Matrix (Fin p) (Fin p) ℝ) := by
    simp [regularizedInformation, mul_add, add_mul, Matrix.mul_assoc]
  unfold regularizedInverseLoss finiteInverseLoss
  rw [heq, matrix_inv_unitary_conjugate]
  simpa [Matrix.mul_assoc] using
    (Matrix.trace_mul_cycle W ((U : Matrix (Fin p) (Fin p) ℝ) *
      (regularizedInformation J t)⁻¹) (star U : Matrix (Fin p) (Fin p) ℝ))

theorem extendedInverseLoss_unitary_conjugate
    (U : unitary (Matrix (Fin p) (Fin p) ℝ)) (W J : Matrix (Fin p) (Fin p) ℝ) :
    extendedInverseLoss W ((U : Matrix (Fin p) (Fin p) ℝ) * J * (star U : Matrix (Fin p) (Fin p) ℝ)) =
      extendedInverseLoss ((star U : Matrix (Fin p) (Fin p) ℝ) * W * (U : Matrix (Fin p) (Fin p) ℝ)) J := by
  simp only [extendedInverseLoss, regularizedInverseLoss_unitary_conjugate]
/-- Weight expressed in an orthonormal eigenbasis of the information matrix. -/
def spectralWeight (W : Matrix (Fin p) (Fin p) ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.IsHermitian) : Matrix (Fin p) (Fin p) ℝ :=
  (star hJ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) * W *
    (hJ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)

theorem spectralWeight_posSemidef {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.IsHermitian) : (spectralWeight W hJ).PosSemidef := by
  exact hW.conjTranspose_mul_mul_same (hJ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)

/-- Full spectral formula, with zero eigenvalues and extended division retained. -/
theorem extendedInverseLoss_spectral {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef) :
    extendedInverseLoss W J = ∑ i,
      ENNReal.ofReal (spectralWeight W hJ.isHermitian i i) /
        ENNReal.ofReal (hJ.isHermitian.eigenvalues i) := by
  conv_lhs => rw [hJ.isHermitian.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, extendedInverseLoss_unitary_conjugate]
  simpa [spectralWeight] using extendedInverseLoss_diagonal
    (spectralWeight_posSemidef hW hJ.isHermitian)
    hJ.isHermitian.eigenvalues hJ.eigenvalues_nonneg

/-- Finiteness is equivalent to vanishing weights on every zero eigenvalue. -/
theorem extendedInverseLoss_ne_top_iff_spectral {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef) :
    extendedInverseLoss W J ≠ ⊤ ↔ ∀ i, hJ.isHermitian.eigenvalues i = 0 →
      spectralWeight W hJ.isHermitian i i = 0 := by
  have heq : extendedInverseLoss W J =
      extendedInverseLoss (spectralWeight W hJ.isHermitian)
        (Matrix.diagonal hJ.isHermitian.eigenvalues) := by
    conv_lhs => rw [hJ.isHermitian.spectral_theorem]
    simpa [spectralWeight] using extendedInverseLoss_unitary_conjugate
      hJ.isHermitian.eigenvectorUnitary W (Matrix.diagonal hJ.isHermitian.eigenvalues)
  rw [heq]
  exact extendedInverseLoss_diagonal_ne_top_iff
    (spectralWeight_posSemidef hW hJ.isHermitian) _ hJ.eigenvalues_nonneg
end FormalDP
end

end

section

/-! Intrinsic kernel criterion for the extended inverse-information loss. -/
noncomputable section
open scoped ENNReal MatrixOrder Matrix
namespace FormalDP
variable {p : ℕ}

/-- A zero diagonal entry of a PSD matrix forces its entire column to vanish. -/
theorem posSemidef_diag_zero_iff_column_zero {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (i : Fin p) : W i i = 0 ↔ ∀ j, W j i = 0 := by
  constructor
  · intro hi
    let R := CFC.sqrt W
    have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)
    have hs : R * R = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
    have hsym (j k) : R j k = R k j := by simpa using hR.isHermitian.apply k j
    have hsum : ∑ k, (R k i) ^ 2 = 0 := by
      rw [← hs, Matrix.mul_apply] at hi
      simpa only [hsym i, pow_two] using hi
    have hz (k) : R k i = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (R k i))).mp hsum
      exact (sq_eq_zero_iff).mp (hh k (Finset.mem_univ k))
    intro j
    rw [← hs, Matrix.mul_apply]
    simp [hz]
  · intro h
    exact h i

/-- In diagonal coordinates, zero spectral weights are exactly kernel annihilation. -/
theorem diagonal_kernel_annihilation_iff {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (d : Fin p → ℝ) :
    (∀ x : Fin p → ℝ, (Matrix.diagonal d) *ᵥ x = 0 → W *ᵥ x = 0) ↔
      ∀ i, d i = 0 → W i i = 0 := by
  constructor
  · intro h i hi
    have hx : Matrix.diagonal d *ᵥ Pi.single i 1 = 0 := by
      simp [hi]
    have hh := congrFun (h (Pi.single i 1) hx) i
    simpa using hh
  · intro h x hx
    ext j
    change ∑ i, W j i * x i = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : d i = 0
    · rw [(posSemidef_diag_zero_iff_column_zero hW i).mp (h i hi) j, zero_mul]
    · have hh : d i * x i = 0 := by simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using congrFun hx i
      rw [(mul_eq_zero.mp hh).resolve_left hi, mul_zero]

/-- Kernel annihilation is invariant under an orthogonal change of coordinates. -/
theorem kernel_annihilation_unitary_iff
    (U : unitary (Matrix (Fin p) (Fin p) ℝ)) (W J : Matrix (Fin p) (Fin p) ℝ) :
    (∀ x : Fin p → ℝ,
      ((U : Matrix (Fin p) (Fin p) ℝ) * J * (star U : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x = 0 →
      W *ᵥ x = 0) ↔
    (∀ x : Fin p → ℝ, J *ᵥ x = 0 →
      ((star U : Matrix (Fin p) (Fin p) ℝ) * W * (U : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x = 0) := by
  constructor
  · intro h x hx
    have hh := h ((U : Matrix (Fin p) (Fin p) ℝ) *ᵥ x)
    have heq : ((U : Matrix (Fin p) (Fin p) ℝ) * J *
        (star U : Matrix (Fin p) (Fin p) ℝ)) *ᵥ ((U : Matrix (Fin p) (Fin p) ℝ) *ᵥ x) = 0 := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Unitary.coe_star_mul_self,
        Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    have hz := hh heq
    simpa [← Matrix.mulVec_mulVec] using
      congrArg (fun y => (star U : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) hz
  · intro h x hx
    have hx' : J *ᵥ ((star U : Matrix (Fin p) (Fin p) ℝ) *ᵥ x) = 0 := by
      have hh := congrArg (fun y => (star U : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) hx
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using hh
    have hh := h ((star U : Matrix (Fin p) (Fin p) ℝ) *ᵥ x) hx'
    have hz := congrArg (fun y => (U : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) hh
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec_zero] at hz
    simpa [Matrix.mul_assoc] using hz
/-- The manuscript's intrinsic singular finiteness criterion: W annihilates ker J. -/
theorem extendedInverseLoss_ne_top_iff_kernel {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef) :
    extendedInverseLoss W J ≠ ⊤ ↔
      ∀ x : Fin p → ℝ, J *ᵥ x = 0 → W *ᵥ x = 0 := by
  rw [extendedInverseLoss_ne_top_iff_spectral hW hJ]
  rw [← diagonal_kernel_annihilation_iff (spectralWeight_posSemidef hW hJ.isHermitian)]
  have heq : J = (hJ.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal hJ.isHermitian.eigenvalues *
        (star hJ.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) := by
    simpa using hJ.isHermitian.spectral_theorem
  have hc := kernel_annihilation_unitary_iff hJ.isHermitian.eigenvectorUnitary W
    (Matrix.diagonal hJ.isHermitian.eigenvalues)
  rw [← heq] at hc
  exact hc.symm

/-- A non-annihilated kernel direction forces infinite loss. -/
theorem extendedInverseLoss_eq_top_iff_kernel {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef) :
    extendedInverseLoss W J = ⊤ ↔
      ∃ x : Fin p → ℝ, J *ᵥ x = 0 ∧ W *ᵥ x ≠ 0 := by
  have h := not_congr (extendedInverseLoss_ne_top_iff_kernel hW hJ)
  simpa only [not_not, not_forall, Classical.not_imp, exists_prop] using h
end FormalDP
end

end

section

/-! The inverse on the range, extended by zero on the kernel, for the singular
loss paragraph preceding `def:diameter-score-constant`. -/
noncomputable section
open scoped Matrix ENNReal
namespace FormalDP
variable {p : ℕ}

/-- Spectral inverse: inverse eigenvalues, with the real convention 0⁻¹ = 0.
Unlike the total matrix inverse, this retains all nonzero spectral directions. -/
def rangeInverse {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.IsHermitian) :
    Matrix (Fin p) (Fin p) ℝ :=
  Unitary.conjStarAlgAut ℝ _ hJ.eigenvectorUnitary
    (Matrix.diagonal (fun i => (hJ.eigenvalues i)⁻¹))

/-- Equal Hermitian matrices have equal range inverses, independently of proof witnesses. -/
theorem rangeInverse_congr {J K : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) (hK : K.IsHermitian) (h : J = K) :
    rangeInverse hJ = rangeInverse hK := by
  subst K
  rfl

/-- Reconstructing information through its range inverse leaves it unchanged. -/
theorem self_mul_rangeInverse_mul_self {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) : J * rangeInverse hJ * J = J := by
  have heq : J = Unitary.conjStarAlgAut ℝ _ hJ.eigenvectorUnitary
      (Matrix.diagonal hJ.eigenvalues) := by simpa using hJ.spectral_theorem
  conv_lhs => lhs; lhs; rw [heq]
  conv_lhs => rhs; rw [heq]
  conv_rhs => rw [heq]
  rw [rangeInverse, ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  by_cases hi : hJ.eigenvalues i = 0 <;> simp [hi]

theorem rangeInverse_mul_self_mul_rangeInverse {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) : rangeInverse hJ * J * rangeInverse hJ = rangeInverse hJ := by
  have heq : J = Unitary.conjStarAlgAut ℝ _ hJ.eigenvectorUnitary
      (Matrix.diagonal hJ.eigenvalues) := by simpa using hJ.spectral_theorem
  conv_lhs => lhs; rhs; rw [heq]
  simp only [rangeInverse, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  by_cases hi : hJ.eigenvalues i = 0 <;> simp [hi]

theorem rangeInverse_commute {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) : J * rangeInverse hJ = rangeInverse hJ * J := by
  have heq : J = Unitary.conjStarAlgAut ℝ _ hJ.eigenvectorUnitary
      (Matrix.diagonal hJ.eigenvalues) := by simpa using hJ.spectral_theorem
  conv_lhs => lhs; rw [heq]
  conv_rhs => rhs; rw [heq]
  simp only [rangeInverse, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  exact mul_comm _ _

theorem rangeInverse_posSemidef {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.PosSemidef) : (rangeInverse hJ.isHermitian).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => (hJ.isHermitian.eigenvalues i)⁻¹)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => inv_nonneg.mpr (hJ.eigenvalues_nonneg i))
  simpa only [rangeInverse, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
    hd.conjTranspose_mul_mul_same
      (star hJ.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)

/-- The range inverse annihilates every kernel vector. -/
theorem rangeInverse_mulVec_eq_zero {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) {x : Fin p → ℝ} (hx : J *ᵥ x = 0) :
    rangeInverse hJ *ᵥ x = 0 := by
  have heq : rangeInverse hJ = rangeInverse hJ * rangeInverse hJ * J := by
    rw [Matrix.mul_assoc, ← rangeInverse_commute, ← Matrix.mul_assoc,
      rangeInverse_mul_self_mul_rangeInverse]
  rw [heq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- On the range of J the range inverse is a right inverse. -/
theorem self_rangeInverse_mulVec_of_mem_range {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) {y : Fin p → ℝ} (hy : ∃ x, J *ᵥ x = y) :
    J *ᵥ (rangeInverse hJ *ᵥ y) = y := by
  obtain ⟨x, rfl⟩ := hy
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, self_mul_rangeInverse_mul_self]

/-- On the range of J the range inverse is also a left inverse. -/
theorem rangeInverse_self_mulVec_of_mem_range {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) {y : Fin p → ℝ} (hy : ∃ x, J *ᵥ x = y) :
    rangeInverse hJ *ᵥ (J *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, ← rangeInverse_commute, ← Matrix.mulVec_mulVec]
  exact self_rangeInverse_mulVec_of_mem_range hJ hy

/-- Its outputs remain in the range, so these identities give an inverse on that space. -/
theorem rangeInverse_mulVec_mem_range {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) (x : Fin p → ℝ) :
    ∃ y, J *ᵥ y = rangeInverse hJ *ᵥ x := by
  refine ⟨rangeInverse hJ *ᵥ (rangeInverse hJ *ᵥ x), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rangeInverse_commute,
    rangeInverse_mul_self_mul_rangeInverse]
/-- The range inverse has exactly the same kernel as the original information. -/
theorem rangeInverse_mulVec_eq_zero_iff {J : Matrix (Fin p) (Fin p) ℝ}
    (hJ : J.IsHermitian) (x : Fin p → ℝ) :
    rangeInverse hJ *ᵥ x = 0 ↔ J *ᵥ x = 0 := by
  constructor
  · intro hx
    have heq : J = J * J * rangeInverse hJ := by
      rw [Matrix.mul_assoc, rangeInverse_commute, ← Matrix.mul_assoc,
        self_mul_rangeInverse_mul_self]
    rw [heq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · exact rangeInverse_mulVec_eq_zero hJ

/-- In the nonsingular PSD case the range inverse is the usual matrix inverse. -/
theorem rangeInverse_eq_inv {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.PosDef) :
    rangeInverse hJ.isHermitian = J⁻¹ := by
  letI := hJ.isUnit.invertible
  have h := congrArg (fun A => J⁻¹ * A * J⁻¹)
    (self_mul_rangeInverse_mul_self hJ.isHermitian)
  simpa [Matrix.mul_assoc] using h

/-- Trace pairing with the range inverse has the ordinary real spectral sum. -/
theorem trace_mul_rangeInverse (W : Matrix (Fin p) (Fin p) ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.IsHermitian) :
    Matrix.trace (W * rangeInverse hJ) =
      ∑ i, spectralWeight W hJ i i / hJ.eigenvalues i := by
  have ht := Matrix.trace_mul_cycle W
    ((hJ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal (fun i => (hJ.eigenvalues i)⁻¹))
    (star hJ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  change Matrix.trace (W * ((hJ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
    Matrix.diagonal (fun i => (hJ.eigenvalues i)⁻¹) *
      (star hJ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ))) = _
  calc
    _ = Matrix.trace (spectralWeight W hJ *
        Matrix.diagonal (fun i => (hJ.eigenvalues i)⁻¹)) := by
      simpa [spectralWeight, Matrix.mul_assoc] using ht
    _ = _ := by simp [Matrix.trace, Matrix.mul_diagonal, div_eq_mul_inv]

/-- The finite singular loss is the trace against the inverse on the range. -/
theorem extendedInverseLoss_eq_trace_rangeInverse {W J : Matrix (Fin p) (Fin p) ℝ}
    (hW : W.PosSemidef) (hJ : J.PosSemidef)
    (hker : ∀ x : Fin p → ℝ, J *ᵥ x = 0 → W *ᵥ x = 0) :
    extendedInverseLoss W J = ENNReal.ofReal (Matrix.trace (W * rangeInverse hJ.isHermitian)) := by
  have hz := (extendedInverseLoss_ne_top_iff_spectral hW hJ).mp
    ((extendedInverseLoss_ne_top_iff_kernel hW hJ).mpr hker)
  rw [extendedInverseLoss_spectral hW hJ, trace_mul_rangeInverse,
    ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : hJ.isHermitian.eigenvalues i = 0
    · simp [hi, hz i hi]
    · exact (ENNReal.ofReal_div_of_pos (lt_of_le_of_ne (hJ.eigenvalues_nonneg i) (Ne.symm hi))).symm
  · intro i _
    exact div_nonneg (spectralWeight_posSemidef hW hJ.isHermitian).diag_nonneg
      (hJ.eigenvalues_nonneg i)
end FormalDP
end

end

section

/-! Cancellation of statistic normalization at the pure sampling endpoint. -/
noncomputable section
namespace FormalDP
variable {d p : ℕ}

/-- Positive rescaling of a statistic and its covariance cancels in sampling information. -/
theorem sampling_normalization_cancel (A : Matrix (Fin d) (Fin p) ℝ)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A).conjTranspose * rangeInverse (hV.smul (sq_pos_of_pos hc)).isHermitian * (c • A) =
      A.conjTranspose * V⁻¹ * A := by
  rw [rangeInverse_eq_inv (hV.smul (sq_pos_of_pos hc))]
  letI := hV.isUnit.invertible
  have hinv : ((c ^ 2) • V)⁻¹ = (c ^ 2)⁻¹ • V⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp [pow_ne_zero 2 hc.ne']
  have hscale : c * ((c ^ 2)⁻¹ * c) = 1 := by field_simp
  simp only [Matrix.conjTranspose_smul, star_trivial, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscale, one_smul]
end FormalDP
end

end
