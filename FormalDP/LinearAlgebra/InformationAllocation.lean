import FormalDP.LinearAlgebra.GeneralizedInverse
import FormalDP.LinearAlgebra.Operators

/-!
# Allocations supported on the range of a positive semidefinite matrix

The projection and whitening identities in
`thm:heterogeneous-matrix-information-contraction` include zero eigenvalues.
-/

noncomputable section
open scoped Matrix MatrixOrder
namespace FormalDP
variable {p : ℕ} {J A : Matrix (Fin p) (Fin p) ℝ}

/-- Orthogonal projection onto the image of J. -/
def informationProjection (hJ : J.PosSemidef) := J * rangeInverse hJ.isHermitian

theorem informationProjection_hermitian (hJ : J.PosSemidef) :
    (informationProjection hJ).IsHermitian := by
  unfold Matrix.IsHermitian informationProjection
  rw [Matrix.conjTranspose_mul, (rangeInverse_posSemidef hJ).isHermitian.eq,
    hJ.isHermitian.eq, rangeInverse_commute hJ.isHermitian]

theorem informationProjection_idempotent (hJ : J.PosSemidef) :
    informationProjection hJ * informationProjection hJ = informationProjection hJ := by
  unfold informationProjection
  rw [← Matrix.mul_assoc, self_mul_rangeInverse_mul_self]

theorem informationProjection_fix_iff (hJ : J.PosSemidef) (v : Fin p → ℝ) :
    informationProjection hJ *ᵥ v = v ↔ ∃ x, J *ᵥ x = v := by
  rw [informationProjection, ← Matrix.mulVec_mulVec]
  exact ⟨fun h => ⟨_, h⟩, self_rangeInverse_mulVec_of_mem_range hJ.isHermitian⟩

private theorem sqrt_psd (_hJ : J.PosSemidef) : (CFC.sqrt J).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)

private theorem sqrt_fixes (hA : A.PosSemidef) (hJA : (J - A).PosSemidef)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : J * P = J) :
    CFC.sqrt A * P = CFC.sqrt A := by
  let L := 1 - P
  have he : J * L = 0 := by rw [show L = 1 - P from rfl, mul_sub, mul_one, hP, sub_self]
  have hz : Lᴴ * A * L = 0 := by
    have hu := (hJA.conjTranspose_mul_mul_same L).nonneg
    rw [Matrix.mul_sub Lᴴ J A, Matrix.sub_mul, Matrix.mul_assoc Lᴴ J, he, mul_zero] at hu
    exact le_antisymm (sub_nonneg.mp hu) (hA.conjTranspose_mul_mul_same L).nonneg
  have hx : CFC.sqrt A * L = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, (sqrt_psd hA).isHermitian.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc Lᴴ (CFC.sqrt A) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg]
    exact hz
  rw [show L = 1 - P from rfl, mul_sub, mul_one] at hx
  exact (sub_eq_zero.mp hx).symm

/-- An operator fixing J on the right fixes every PSD matrix below it. -/
theorem posSemidef_mul_eq_self_of_le (hA : A.PosSemidef) (hJA : (J - A).PosSemidef)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : J * P = J) : A * P = A := by
  have h := congrArg (CFC.sqrt A * ·) (sqrt_fixes hA hJA hP)
  rwa [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg] at h

private theorem fixes_left (hA : A.PosSemidef) {P : Matrix (Fin p) (Fin p) ℝ}
    (hp : P.IsHermitian) (h : A * P = A) : P * A = A := by
  have he := congrArg Matrix.conjTranspose h
  rwa [Matrix.conjTranspose_mul, hp.eq, hA.isHermitian.eq] at he

private theorem self_mul_projection (hJ : J.PosSemidef) : J * informationProjection hJ = J := by
  rw [informationProjection, rangeInverse_commute, ← Matrix.mul_assoc,
    self_mul_rangeInverse_mul_self]

theorem informationSqrt_mul_projection (hJ : J.PosSemidef) :
    CFC.sqrt J * informationProjection hJ = CFC.sqrt J :=
  sqrt_fixes hJ (by rw [sub_self]; exact Matrix.PosSemidef.zero) (self_mul_projection hJ)

/-- Multiplication by the square root on both sides converts the range
inverse into the orthogonal projection, including the zero matrix. -/
theorem sqrt_rangeInverse_sqrt (hJ : J.PosSemidef) :
    CFC.sqrt J * rangeInverse hJ.isHermitian * CFC.sqrt J = informationProjection hJ := by
  let R := CFC.sqrt J
  let W := rangeInverse hJ.isHermitian
  have hr : R * R = J := CFC.sqrt_mul_sqrt_self J hJ.nonneg
  have hfix : R * W * R * R = R := by
    rw [Matrix.mul_assoc, hr, Matrix.mul_assoc, ← rangeInverse_commute]
    exact informationSqrt_mul_projection hJ
  calc
    R * W * R = R * W * R * informationProjection hJ := by
      rw [Matrix.mul_assoc (R * W) R (informationProjection hJ), show R * informationProjection hJ = R from informationSqrt_mul_projection hJ]
    _ = R * W * R * (R * R * W) := by rw [hr]; rfl
    _ = R * R * W := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hfix]
    _ = _ := by rw [hr]; rfl

/-- A canonical allocation, written without choosing eigenvectors for A. -/
def informationAllocation (hJ : J.PosSemidef) (A : Matrix (Fin p) (Fin p) ℝ) :=
  let L := CFC.sqrt J * rangeInverse hJ.isHermitian
  L * A * Lᴴ

/-- The canonical allocation preserves the exact weighted trace. -/
theorem informationAllocation_spec (hJ : J.PosSemidef) (hA : A.PosSemidef)
    (hJA : (J - A).PosSemidef) :
    let B := informationAllocation hJ A
    B.PosSemidef ∧ (informationProjection hJ - B).PosSemidef ∧
      CFC.sqrt J * B * CFC.sqrt J = A ∧
      B.trace = Matrix.trace (rangeInverse hJ.isHermitian * A) := by
  let W := rangeInverse hJ.isHermitian
  let R := CFC.sqrt J
  let L := R * W
  let P := informationProjection hJ
  have hr : R * R = J := CFC.sqrt_mul_sqrt_self J hJ.nonneg
  have hL : Lᴴ = W * R := by
    rw [show L = R * W from rfl, Matrix.conjTranspose_mul,
      (rangeInverse_posSemidef hJ).isHermitian.eq, (sqrt_psd hJ).isHermitian.eq]
  have he : R * L = P := by rw [show L = R * W from rfl, ← Matrix.mul_assoc, hr]; rfl
  have hd : Lᴴ * R = P := by rw [hL, Matrix.mul_assoc, hr, ← rangeInverse_commute]; rfl
  have hm : L * J * Lᴴ = P := by
    rw [hL, show L = R * W from rfl, ← Matrix.mul_assoc, Matrix.mul_assoc R W,
      Matrix.mul_assoc R, rangeInverse_mul_self_mul_rangeInverse]
    exact sqrt_rangeInverse_sqrt hJ
  have hw : Lᴴ * L = W := by
    rw [hL, show L = R * W from rfl, ← Matrix.mul_assoc, Matrix.mul_assoc W R, hr,
      rangeInverse_mul_self_mul_rangeInverse]
  have ha : A * P = A := posSemidef_mul_eq_self_of_le hA hJA (self_mul_projection hJ)
  have hap : P * A = A := fixes_left hA (informationProjection_hermitian hJ) ha
  refine ⟨hA.mul_mul_conjTranspose_same L, ?_, ?_, ?_⟩
  · have h := hJA.mul_mul_conjTranspose_same L
    rw [Matrix.mul_sub, Matrix.sub_mul, hm] at h
    exact h
  · change R * (L * A * Lᴴ) * R = A
    rw [Matrix.mul_assoc, Matrix.mul_assoc (L * A), hd, Matrix.mul_assoc L, ha,
      ← Matrix.mul_assoc, he, hap]
  · change Matrix.trace (L * A * Lᴴ) = Matrix.trace (W * A)
    rw [Matrix.trace_mul_cycle, hw]

/-- Equivalence of the two pointwise feasibility conditions in III.3. -/
theorem informationAllocation_iff (hJ : J.PosSemidef) (c : ℝ) :
    (A.PosSemidef ∧ (J - A).PosSemidef ∧ Matrix.trace (rangeInverse hJ.isHermitian * A) ≤ c) ↔
      ∃ B, B.PosSemidef ∧ (informationProjection hJ - B).PosSemidef ∧
        Matrix.trace B ≤ c ∧ CFC.sqrt J * B * CFC.sqrt J = A := by
  constructor
  · rintro ⟨hA, hJA, ht⟩
    obtain ⟨hb, hp, he, htr⟩ := informationAllocation_spec hJ hA hJA
    exact ⟨_, hb, hp, htr.trans_le ht, he⟩
  · rintro ⟨B, hb, hp, ht, rfl⟩
    let R := CFC.sqrt J
    let P := informationProjection hJ
    have hR : Rᴴ = R := (sqrt_psd hJ).isHermitian.eq
    have ha := hb.mul_mul_conjTranspose_same R
    have hu := hp.mul_mul_conjTranspose_same R
    rw [hR] at ha
    rw [hR, Matrix.mul_sub, Matrix.sub_mul, informationSqrt_mul_projection hJ,
      CFC.sqrt_mul_sqrt_self J hJ.nonneg] at hu
    have hpa : B * P = B := posSemidef_mul_eq_self_of_le hb hp (informationProjection_idempotent hJ)
    refine ⟨ha, hu, ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc, sqrt_rangeInverse_sqrt hJ, Matrix.trace_mul_comm, hpa]
    exact ht

/-- Whitening a sandwich projects its middle factor onto the
information range from both sides. -/
theorem informationAllocation_sandwich (hJ : J.PosSemidef) (B : Matrix (Fin p) (Fin p) ℝ) :
    informationAllocation hJ (CFC.sqrt J * B * CFC.sqrt J) =
      informationProjection hJ * B * informationProjection hJ := by
  let R := CFC.sqrt J
  let L := R * rangeInverse hJ.isHermitian
  have he : L * R = informationProjection hJ := sqrt_rangeInverse_sqrt hJ
  have hf : R * Lᴴ = informationProjection hJ := by
    have hh := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_mul, (informationProjection_hermitian hJ).eq,
      show Rᴴ = R from (sqrt_psd hJ).isHermitian.eq] at hh
    exact hh
  change L * (R * B * R) * Lᴴ = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc, hf]

/-- Every feasible factor is recovered, including when J is singular. -/
theorem informationAllocation_unique (hJ : J.PosSemidef) {B : Matrix (Fin p) (Fin p) ℝ}
    (hb : B.PosSemidef) (hp : (informationProjection hJ - B).PosSemidef)
    (he : CFC.sqrt J * B * CFC.sqrt J = A) :
    informationAllocation hJ A = B := by
  have h := posSemidef_mul_eq_self_of_le hb hp (informationProjection_idempotent hJ)
  rw [← he, informationAllocation_sandwich, fixes_left hb (informationProjection_hermitian hJ) h, h]

/-- Both forms of III.3 determine a unique allocation once its range
constraint is imposed. No auxiliary eigenbasis is required. -/
theorem informationAllocation_existsUnique_iff (hJ : J.PosSemidef) (c : ℝ) :
    (A.PosSemidef ∧ (J - A).PosSemidef ∧ Matrix.trace (rangeInverse hJ.isHermitian * A) ≤ c) ↔
      ∃! B, B.PosSemidef ∧ (informationProjection hJ - B).PosSemidef ∧
        Matrix.trace B ≤ c ∧ CFC.sqrt J * B * CFC.sqrt J = A := by
  rw [informationAllocation_iff hJ]
  refine ⟨?_, fun h => h.exists⟩
  rintro ⟨B,hb,hp,ht,he⟩
  refine ⟨B, ⟨hb,hp,ht,he⟩, ?_⟩
  rintro C ⟨hc,hc',_,he'⟩
  exact (informationAllocation_unique hJ hc hc' he').symm.trans
    (informationAllocation_unique hJ hb hp he)

local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

/-- The smaller of the raw trace and the weighted operator norm. -/
def clientTraceCap (J : Mat) (t : ℝ) :=
  min (t * ‖(operatorMatrix p).symm J‖) J.trace

theorem raw_opNorm_bound (hJ : J.PosSemidef) :
    (‖(operatorMatrix p).symm J‖ • (1 : Mat) - J).PosSemidef := by
  let L := (operatorMatrix p).symm J
  have he : operatorMatrix p L = J := (operatorMatrix p).apply_symm_apply _
  have hL : PositiveSemidefinite L := (operatorMatrix_posSemidef_iff L).mp (he.symm ▸ hJ)
  have h := (loewnerLE_iff_matrix _ _).mp (loewnerLE_add_id_of_norm_sub_le 0 L (by simp)
    hL.1 (show ‖L - 0‖ ≤ ‖L‖ by simp))
  rw [zero_add, map_smul, he,
    show operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 from LinearMap.toMatrix_id _] at h
  exact h

/-- The range inverse controls the trace even when the raw matrix is singular. -/
theorem clientTraceCap_bound {t : ℝ} (hJ : J.PosSemidef)
    (hA : A.PosSemidef) (hu : (J - A).PosSemidef)
    (ht : Matrix.trace (rangeInverse hJ.isHermitian * A) ≤ t) :
    A.trace ≤ clientTraceCap J t := by
  refine le_min ?_ (by simpa only [Matrix.trace_sub, sub_nonneg] using hu.trace_nonneg)
  obtain ⟨B,hB,_,hb,he⟩ := (informationAllocation_iff hJ t).mp ⟨hA,hu,ht⟩
  have h := trace_mul_mono_right hB (raw_opNorm_bound hJ)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h
  rw [← he, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self _ hJ.nonneg, Matrix.trace_mul_comm,
    mul_comm t]
  exact h.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

end FormalDP
end
