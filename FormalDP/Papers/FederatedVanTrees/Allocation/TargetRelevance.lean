import FormalDP.Papers.FederatedVanTrees.Allocation.ExactDual
import FormalDP.LinearAlgebra.OrthogonalCompression

/-!
# When the allocation cannot improve on prior information

The last example of Section III concerns a target orthogonal to the
information available at all clients. In general the relevant direction
is the target transformed by the inverse prior information. A zero
client budget imposes no condition on that client's raw information.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {Θ ι : Type*} [MeasurableSpace Θ] {p q : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ
namespace AllocationData
variable (D : AllocationData Θ ι p)

local notation "Trial" => Matrix (Fin p) (Fin q) ℝ
local notation "Target" => Matrix (Fin q) (Fin p) ℝ

theorem testMatrix_eq_zero_iff (X : Trial) (θ : Θ) (i : ι) :
    D.testMatrix X θ i = 0 ↔ D.J θ i * X = 0 := by
  let R := CFC.sqrt (D.J θ i)
  have hr : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : R * R = D.J θ i := CFC.sqrt_mul_sqrt_self _ (D.psd θ i).nonneg
  have hh : D.testMatrix X θ i = (R * X) * (R * X)ᴴ := by
    rw [Matrix.conjTranspose_mul, hr.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial X]
    simp only [testMatrix, R, Matrix.mul_assoc]
  rw [hh, Matrix.self_mul_conjTranspose_eq_zero]
  constructor
  · intro hx
    rw [← he, Matrix.mul_assoc, hx, Matrix.mul_zero]
  · intro hx
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, hr.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc R R, he, hx, Matrix.mul_zero]

theorem supportTerm_eq_zero_iff (X : Trial) (θ : Θ) (i : ι) :
    D.supportTerm X θ i = 0 ↔ D.budget i = 0 ∨ D.J θ i * X = 0 := by
  rw [supportTerm, fractionalKyFan_eq_zero_iff (D.budget_nonneg i),
    D.testMatrix_eq_zero_iff]

variable [Fintype ι] (hp : D.J₀.PosDef) (L : Matrix (Fin q) (Fin p) ℝ)

theorem total_zero : D.total 0 = D.J₀ := by
  rw [D.total_eq D.zero_mem]
  simp [allocatedFisher]

include hp

theorem zero_optimal_iff :
    (∀ B ∈ D.feasible, D.loss L 0 ≤ D.loss L B) ↔
      ∀ᵐ θ ∂D.prior, ∀ i, 0 < D.budget i → D.J θ i * (D.J₀⁻¹ * Lᵀ) = 0 := by
  rw [D.optimal_iff hp L D.zero_mem, D.total_zero]
  simp only [Pi.zero_apply, Matrix.zero_mul, Matrix.trace_zero]
  apply Filter.eventually_congr
  filter_upwards [] with θ
  apply forall_congr'
  intro i
  rw [eq_comm, D.supportTerm_eq_zero_iff]
  rcases (D.budget_nonneg i).eq_or_lt with h | h
  · simp [← h]
  · simp [h, h.ne']

/-- The prior-only formula is exact precisely when every client with
positive budget annihilates the inverse-prior-weighted target. -/
theorem prior_only_iff :
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) =
        ENNReal.ofReal (Matrix.trace (L * D.J₀⁻¹ * Lᵀ)) ↔
      ∀ᵐ θ ∂D.prior, ∀ i, 0 < D.budget i → D.J θ i * (D.J₀⁻¹ * Lᵀ) = 0 := by
  have h0 : D.loss L 0 = Matrix.trace (L * D.J₀⁻¹ * Lᵀ) := by rw [loss, D.total_zero]
  rw [← D.zero_optimal_iff hp, ← h0]
  constructor
  · intro h B hb
    have hn : 0 ≤ D.loss L B := by
      simpa only [loss, Matrix.conjTranspose_eq_transpose_of_trivial] using
        ((D.total_posDef hp hb).inv.posSemidef.mul_mul_conjTranspose_same L).trace_nonneg
    exact (ENNReal.ofReal_le_ofReal_iff hn).mp (h.symm.trans_le
      (iInf_le_of_le B (iInf_le_of_le hb le_rfl)))
  · intro h
    exact le_antisymm (iInf_le_of_le 0 (iInf_le_of_le D.zero_mem le_rfl))
      (le_iInf fun B => le_iInf fun hb => ENNReal.ofReal_le_ofReal (h B hb))

omit hp in
/-- Directions invisible to all positive-budget clients are unchanged
in every attainable matrix, even for a field of varying rank. -/
theorem total_on_null (X : Trial)
    (h : ∀ᵐ θ ∂D.prior, ∀ i, 0 < D.budget i → D.J θ i * X = 0)
    {B : Alloc} (hb : B ∈ D.feasible) :
    D.total B * X = D.J₀ * X := by
  let f : Mat →ₗ[ℝ] Trial :=
    { toFun := fun A => A * X
      map_add' := by intros; simp only [Matrix.add_mul]
      map_smul' := by intros; simp only [RingHom.id_apply, Matrix.smul_mul] }
  have hi := f.toContinuousLinearMap.integral_comp_comm (D.integrable_field hb)
  change (∫ θ, allocatedFisher D.J B θ * X ∂D.prior) =
    (∫ θ, allocatedFisher D.J B θ ∂D.prior) * X at hi
  rw [D.total_eq hb, Matrix.add_mul, ← hi]
  suffices (fun θ => allocatedFisher D.J B θ * X) =ᵐ[D.prior] 0 by
    simp only [integral_congr_ae this, Pi.zero_apply, integral_zero, add_zero]
  filter_upwards [h] with θ hθ
  rw [allocatedFisher, Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rcases (D.budget_nonneg i).eq_or_lt with hz | ht
  · have hb' : B θ i = 0 := ((hb i).2 θ).1.trace_eq_zero_iff.mp
      (le_antisymm (((hb i).2 θ).2.2.trans_eq hz.symm) ((hb i).2 θ).1.trace_nonneg)
    simp [hb']
  · have hr : (CFC.sqrt (D.J θ i)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hx : CFC.sqrt (D.J θ i) * X = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_mul, hr.isHermitian.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt _), CFC.sqrt_mul_sqrt_self _ (D.psd θ i).nonneg,
        hθ i ht, Matrix.mul_zero]
    rw [Matrix.mul_assoc, hx, Matrix.mul_zero]

/-- The prior precision restricted to directions invisible to all
positive-budget clients is unchanged. Its generalized inverse gives
a lower bound on the inverse information under every feasible allocation. -/
theorem restricted_prior_matrix {k : ℕ} (U : Matrix (Fin p) (Fin k) ℝ)
    (h : ∀ᵐ θ ∂D.prior, ∀ i, 0 < D.budget i → D.J θ i * U = 0)
    {G : Matrix (Fin k) (Fin k) ℝ} (hg : G.PosSemidef) (he : Uᵀ * D.J₀ * U = G)
    {B : Alloc} (hb : B ∈ D.feasible) :
    ((D.total B)⁻¹ - U * rangeInverse hg.isHermitian * Uᵀ).PosSemidef := by
  apply inverse_compression (D.total_posDef hp hb) U hg
  rw [Matrix.mul_assoc, D.total_on_null U h hb, ← Matrix.mul_assoc, he]

/-- Every orthonormal system of unobserved contrasts keeps at least
the inverse of its restricted prior precision. This is different from
restricting the full inverse when the prior couples the subspaces. -/
theorem orthogonal_prior_matrix (hl : L * Lᵀ = 1)
    (h : ∀ᵐ θ ∂D.prior, ∀ i, 0 < D.budget i → D.J θ i * Lᵀ = 0)
    {B : Alloc} (hb : B ∈ D.feasible) :
    (L * (D.total B)⁻¹ * Lᵀ - (L * D.J₀ * Lᵀ)⁻¹).PosSemidef := by
  have hi : Function.Injective Lᵀ.mulVec := by
    intro x y he
    simpa only [Matrix.mulVec_mulVec, hl, Matrix.one_mulVec] using congrArg L.mulVec he
  have hg : (L * D.J₀ * Lᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      using hp.conjTranspose_mul_mul_same hi
  have hB := D.restricted_prior_matrix hp Lᵀ h hg.posSemidef
    (by rw [Matrix.transpose_transpose]) hb
  rw [rangeInverse_eq_inv hg, Matrix.transpose_transpose] at hB
  have hc := hB.mul_mul_conjTranspose_same L
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc L _ L, ← Matrix.mul_assoc L Lᵀ, hl, Matrix.one_mul,
    Matrix.mul_assoc _ L Lᵀ, hl, Matrix.mul_one] at hc
  exact hc

/-- A bound depending only on the prior that retains the full
restriction of its precision to the unobserved contrasts. -/
theorem orthogonal_prior_lower (hl : L * Lᵀ = 1)
    (h : ∀ᵐ θ ∂D.prior, ∀ i, 0 < D.budget i → D.J θ i * Lᵀ = 0) :
    ENNReal.ofReal (Matrix.trace (L * D.J₀ * Lᵀ)⁻¹) ≤
      ⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B) := by
  refine le_iInf fun B => le_iInf fun hb => ENNReal.ofReal_le_ofReal ?_
  have ht := (D.orthogonal_prior_matrix hp L hl h hb).trace_nonneg
  rwa [Matrix.trace_sub, sub_nonneg] at ht

/-- Matrix equality, before taking the trace or the infimum. -/
theorem prior_only_matrix
    (h : ∀ᵐ θ ∂D.prior, ∀ i, 0 < D.budget i → D.J θ i * (D.J₀⁻¹ * Lᵀ) = 0)
    {B : Alloc} (hb : B ∈ D.feasible) :
    L * (D.total B)⁻¹ * Lᵀ = L * D.J₀⁻¹ * Lᵀ := by
  have he := D.total_on_null _ h hb
  rw [← Matrix.mul_assoc D.J₀, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    Matrix.one_mul] at he
  have ha := congrArg ((D.total B)⁻¹ * ·) he
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (D.total_posDef hp hb).det_pos.ne'), Matrix.one_mul] at ha
  rw [Matrix.mul_assoc, ← ha, Matrix.mul_assoc]

/-- A nonzero coupling on a set of positive prior measure makes the
optimized bound strictly smaller than the prior-only bound. -/
theorem strict_of_relevant
    (h : ∃ᵐ θ ∂D.prior, ∃ i, 0 < D.budget i ∧ D.J θ i * (D.J₀⁻¹ * Lᵀ) ≠ 0) :
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) <
      ENNReal.ofReal (Matrix.trace (L * D.J₀⁻¹ * Lᵀ)) := by
  refine lt_of_le_of_ne ?_ ?_
  · exact iInf_le_of_le 0 (iInf_le_of_le D.zero_mem (by rw [loss,D.total_zero]))
  · intro he
    apply h
    filter_upwards [(D.prior_only_iff hp L).mp he] with θ hθ
    rintro ⟨i,hi,hn⟩
    exact hn (hθ i hi)

end AllocationData
end FormalDP
end
