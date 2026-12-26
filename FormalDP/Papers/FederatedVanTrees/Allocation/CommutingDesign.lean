import FormalDP.LinearAlgebra.JointDiagonalization
import FormalDP.Papers.FederatedVanTrees.Allocation.RotatedAllocation
import FormalDP.Papers.FederatedVanTrees.Allocation.BalancedCoverage

/-!
# Isotropic and coordinatewise information allocations

The reductions in Section III after the dual representation are exact.
For a diagonal design, discarding the off-diagonal entries can only reduce
the inverse loss. The coordinatewise trial matrix proves this directly.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {Θ ι : Type*} [MeasurableSpace Θ] {p : ℕ} [Fintype ι]
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
namespace AllocationData
variable (D : AllocationData Θ ι p)


/-- The full-rank and singular isotropic designs all admit the same fixed
allocation rule, including sites with zero raw information. -/
theorem isotropic_totals (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c i • (1 : Mat)) :
    D.total '' D.feasible =
      (fun A : ι → Mat => D.J₀ + ∑ i, c i • A i) ''
        {A | ∀ i, A i ∈ spectralAllocations 1 (D.budget i)} := by
  simpa only [CFC.sqrt_one, one_mul, mul_one] using
    D.constant_design_full (fun _ => 1) c hc he (fun _ => Matrix.PosSemidef.one)

/-- Equal shares in all ambient directions, restricted to the actual
raw range. This rule is measurable without assuming constant rank. -/
def uniformAllocation (θ : Θ) (i : ι) : Mat :=
  min 1 (D.budget i / p) • informationProjection (D.psd θ i)

omit [Fintype ι] in
theorem uniformAllocation_feasible (hp : 0 < p) :
    D.uniformAllocation ∈ D.feasible := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let b (i : ι) := min 1 (D.budget i / p)
  have hb (i : ι) : 0 ≤ b i := le_min zero_le_one (div_nonneg (D.budget_nonneg i) hp'.le)
  have ht (i : ι) : b i * p = min (p : ℝ) (D.budget i) := by
    rw [show b i = _ from rfl, min_mul_of_nonneg _ _ hp'.le, one_mul, div_mul_cancel₀ _ hp'.ne']
  have ha (i : ι) : b i • (1 : Mat) ∈ spectralAllocations 1 (D.budget i) := by
    refine ⟨Matrix.PosSemidef.one.smul (hb i), ?_, ?_⟩
    · have h := Matrix.PosSemidef.one.smul (sub_nonneg.mpr (min_le_left 1 (D.budget i / p)))
          (n := Fin p) (R := ℝ)
      rwa [sub_smul, one_smul] at h
    · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ht]
      exact min_le_right _ _
  intro i
  have hm := (D.measurable i).mul (rangeInverse_stronglyMeasurable
    (fun θ => D.psd θ i) (D.measurable i))
  refine ⟨hm.const_smul (b i), fun θ => ?_⟩
  have he := spectralAllocations_compress (informationProjection_hermitian (D.psd θ i))
    (informationProjection_idempotent _) (ha i)
  rwa [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,informationProjection_idempotent] at he

omit [Fintype ι] in
theorem uniformAllocation_contribution (θ : Θ) (i : ι) :
    CFC.sqrt (D.J θ i) * D.uniformAllocation θ i * CFC.sqrt (D.J θ i) =
      min 1 (D.budget i / p) • D.J θ i := by
  rw [uniformAllocation, Matrix.mul_smul, Matrix.smul_mul, informationSqrt_mul_projection,
    CFC.sqrt_mul_sqrt_self _ (D.psd θ i).nonneg]

theorem uniformAllocation_total (hp : 0 < p) {r : ℝ} (hj : D.J₀ = r • (1 : Mat))
    (c : ι → ℝ) (he : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c i • (1 : Mat)) :
    D.total D.uniformAllocation =
      (r + ∑ i, c i * min 1 (D.budget i / p)) • (1 : Mat) := by
  letI := D.probability
  rw [D.total_eq (D.uniformAllocation_feasible hp),hj,add_smul,Finset.sum_smul]
  congr 1
  refine (integral_congr_ae (g := fun _ : Θ =>
    ∑ i, (c i * min 1 (D.budget i / p)) • (1 : Mat)) ?_).trans (by simp)
  filter_upwards [he] with θ hθ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.uniformAllocation_contribution,hθ i,smul_smul,mul_comm]

private theorem trace_scalar_inverse {s : ℝ} (hs : 0 < s) :
    Matrix.trace (s • (1 : Mat))⁻¹ = (p : ℝ) / s := by
  have hi : (s • (1 : Mat))⁻¹ = s⁻¹ • 1 := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, one_mul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul])
  rw [hi,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,mul_comm,div_eq_mul_inv]

/-- The closed form in Section III for a common isotropic geometry.
The value uses the exact privacy constant, without a bounded-budget
approximation. -/
theorem isotropic_value (hp : 0 < p) {r : ℝ} (hr : 0 < r) (hj : D.J₀ = r • (1 : Mat))
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c i • (1 : Mat)) :
    federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ =
      ENNReal.ofReal ((p : ℝ) / (r + ∑ i, c i * min 1 (D.budget i / p))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hj' : D.J₀.PosDef := hj.symm ▸ Matrix.PosDef.one.smul hr
  let b (i : ι) := min 1 (D.budget i / p)
  let s := r + ∑ i, c i * b i
  have hb (i : ι) : 0 ≤ b i := le_min zero_le_one (div_nonneg (D.budget_nonneg i) hp'.le)
  have ht (i : ι) : b i * p = min (p : ℝ) (D.budget i) := by
    rw [show b i = _ from rfl, min_mul_of_nonneg _ _ hp'.le, one_mul, div_mul_cancel₀ _ hp'.ne']
  have hs : 0 < s := add_pos_of_pos_of_nonneg hr
    (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hb i))
  have hx := D.isotropic_totals c hc he
  change _ = ENNReal.ofReal ((p : ℝ) / s)
  apply le_antisymm
  · let B := D.uniformAllocation
    have hB : B ∈ D.feasible := D.uniformAllocation_feasible hp
    have hM : D.total B = s • (1 : Mat) := D.uniformAllocation_total hp hj c he
    refine iInf_le_of_le B (iInf_le_of_le hB ?_)
    change extendedInverseLoss 1 (D.total B) ≤ _
    rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one (D.total_posDef hj' hB),
      hM,finiteInverseLoss,one_mul,trace_scalar_inverse hs]
  · refine le_iInf fun B => le_iInf fun hB => ?_
    have hd := D.total_posDef hj' hB
    change _ ≤ extendedInverseLoss 1 (D.total B)
    rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hd]
    apply ENNReal.ofReal_le_ofReal
    have hu : Matrix.trace (D.total B) ≤ s * p := by
      have hh := Set.mem_image_of_mem D.total (show B ∈ D.feasible from hB)
      rw [hx] at hh
      obtain ⟨A,hA,hM⟩ := hh
      rw [← hM, hj, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
        Fintype.card_fin, Matrix.trace_sum]
      unfold s
      rw [add_mul, Finset.sum_mul]
      refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
      have hm := (hA i).2.1.trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at hm
      rw [Matrix.trace_smul, smul_eq_mul, mul_assoc, ht]
      exact mul_le_mul_of_nonneg_left (le_min (sub_nonneg.mp hm) (hA i).2.2) (hc i)
    have hl := inverseTrace_ray hd (1 : Mat) (1 : Mat) (mul_pos hs hp')
      (by simpa only [traceQuadratic, Matrix.transpose_one, one_mul, mul_one] using hu)
    rw [one_mul, Matrix.trace_one, Fintype.card_fin, Matrix.transpose_one, one_mul, mul_one,
      show (p : ℝ)^2 / (s * p) = (p : ℝ) / s by field_simp] at hl
    simpa [finiteInverseLoss] using hl

/-- The isotropic formula fixes the optimal *total* information.
It does not require the individual client allocations to be scalar. -/
theorem isotropic_optimal_iff (hp : 0 < p) {r : ℝ} (hr : 0 < r)
    (hj : D.J₀ = r • (1 : Mat)) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c i • (1 : Mat))
    {B : Θ → ι → Mat} (hb : B ∈ D.feasible) :
    (∀ A ∈ D.feasible, Matrix.trace (D.total B)⁻¹ ≤ Matrix.trace (D.total A)⁻¹) ↔
      D.total B = (r + ∑ i, c i * min 1 (D.budget i / p)) • (1 : Mat) := by
  have hd : D.J₀.PosDef := hj.symm ▸ Matrix.PosDef.one.smul hr
  have hs : 0 < r + ∑ i, c i * min 1 (D.budget i / p) := by
    refine add_pos_of_pos_of_nonneg hr (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc i) (le_min zero_le_one (div_nonneg (D.budget_nonneg i) ?_)))
    positivity
  have hmin (A) (ha : A ∈ D.feasible) :
      Matrix.trace (D.total D.uniformAllocation)⁻¹ ≤ Matrix.trace (D.total A)⁻¹ := by
    have hh : federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ ≤
        extendedInverseLoss 1 (D.total A) := iInf_le_of_le A (iInf_le _ ha)
    have hda := D.total_posDef hd ha
    rw [D.isotropic_value hp hr hj c hc he, extendedInverseLoss_eq_finite
      Matrix.PosSemidef.one hda, finiteInverseLoss, one_mul] at hh
    rw [D.uniformAllocation_total hp hj c he,trace_scalar_inverse hs]
    exact (ENNReal.ofReal_le_ofReal_iff hda.inv.posSemidef.trace_nonneg).mp hh
  rw [← D.uniformAllocation_total hp hj c he]
  exact ⟨fun ho => D.optimal_total_eq hd hb (D.uniformAllocation_feasible hp) ho hmin,
    fun h A ha => by rw [h]; exact hmin A ha⟩

variable {q : ℕ} (L : Matrix (Fin q) (Fin p) ℝ) (w : Fin p → ℝ)
    (hw : Lᵀ * L = Matrix.diagonal w)

include hw in
private theorem diagonal_loss (d : Fin p → ℝ) (hd : ∀ j, 0 < d j) :
    Matrix.trace (L * (Matrix.diagonal d)⁻¹ * Lᵀ) = ∑ j, w j / d j := by
  have hi : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j => (d j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [ne_of_gt (hd _)]
  rw [Matrix.trace_mul_cycle, hw, hi, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [div_eq_mul_inv]

include hw in
/-- Removing correlations cannot increase the inverse loss if the target
Gram matrix is diagonal. This admits zero target weights. -/
theorem diagonal_lower {M : Mat} (hm : M.PosDef) :
    (∑ j, w j / M j j) ≤ Matrix.trace (L * M⁻¹ * Lᵀ) := by
  let d := fun j => M j j
  let A := Matrix.diagonal d
  let X := A⁻¹ * Lᵀ
  have hd : ∀ j, 0 < d j := fun _ => hm.diag_pos
  have ha : A.PosDef := Matrix.PosDef.diagonal hd
  have hh : ∃ v, X * Xᵀ = Matrix.diagonal v := by
    have hi : (A⁻¹)ᵀ = A⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ha.inv.isHermitian.eq]
    unfold X
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hi, Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᵀ L, hw]
    simp only [A, Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal]
    exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := hh
  have ht : traceQuadratic A X = traceQuadratic M X := by
    rw [traceQuadratic, traceQuadratic, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle Xᵀ M,
      hv]
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, A, d]
  rw [← diagonal_loss L w hw d hd, ← traceReward_eq L ha]
  change traceReward L A X ≤ _
  rw [traceReward, ht]
  exact traceReward_le L hm X

/-- Scalar feasible arrays. Entries at directions with zero raw information
may equivalently be set to zero. -/
def scalarAllocations := {b : ι → Fin p → ℝ | ∀ i,
  (∀ j, 0 ≤ b i j ∧ b i j ≤ 1) ∧ ∑ j, b i j ≤ D.budget i}

omit [Fintype ι] in
private theorem scalar_mem {A : ι → Mat} (ha : ∀ i, A i ∈ spectralAllocations 1 (D.budget i)) :
    (fun i j => A i j j) ∈ D.scalarAllocations := by
  refine fun i => ⟨fun j => ⟨(ha i).1.diag_nonneg, ?_⟩, (ha i).2.2⟩
  have hu := (ha i).2.1.diag_nonneg (i := j)
  rw [Matrix.sub_apply, Matrix.one_apply_eq] at hu
  exact sub_nonneg.mp hu

omit [Fintype ι] in
private theorem matrix_mem {b : ι → Fin p → ℝ} (hb : b ∈ D.scalarAllocations) (i : ι) :
    Matrix.diagonal (b i) ∈ spectralAllocations 1 (D.budget i) := by
  refine ⟨Matrix.PosSemidef.diagonal (fun j => ((hb i).1 j).1), ?_, ?_⟩
  · rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun j => sub_nonneg.mpr ((hb i).1 j).2
  · rw [Matrix.trace_diagonal]
    exact (hb i).2


variable (u : Fin p → ℝ) (hu : ∀ j, 0 < u j) (h0 : D.J₀ = Matrix.diagonal u)
    (a : ι → Fin p → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (he : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = Matrix.diagonal (a i))

private def diagonalTotal (A : ι → Mat) : Mat :=
    Matrix.diagonal u + ∑ i, Matrix.diagonal (fun j => Real.sqrt (a i j)) * A i *
      Matrix.diagonal (fun j => Real.sqrt (a i j))

include ha h0 he in
private theorem diagonal_totals :
    D.total '' D.feasible = diagonalTotal u a ''
      {A | ∀ i, A i ∈ spectralAllocations 1 (D.budget i)} := by
  have ps (i : ι) : (Matrix.diagonal (a i)).PosSemidef := Matrix.PosSemidef.diagonal (ha i)
  have hr (i : ι) : CFC.sqrt (Matrix.diagonal (a i)) =
      Matrix.diagonal (fun j => Real.sqrt (a i j)) := by
    apply CFC.sqrt_unique
    · simp [Matrix.diagonal_mul_diagonal, Real.mul_self_sqrt (ha i _)]
    · exact (Matrix.PosSemidef.diagonal fun j => Real.sqrt_nonneg (a i j)).nonneg
  have hx := D.constant_design_full (fun i => Matrix.diagonal (a i)) (fun _ => 1)
    (fun _ => zero_le_one) (by simpa only [one_smul] using he) ps
  simpa only [one_smul, h0, hr, diagonalTotal] using! hx

include ha in
private theorem diagonalTotal_apply (A : ι → Mat) (j : Fin p) :
    diagonalTotal u a A j j = u j + ∑ i, a i j * A i j j := by
  simp only [diagonalTotal, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.sum_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, Real.mul_self_sqrt (ha i j)]

include ha in
private theorem diagonalTotal_diag (b : ι → Fin p → ℝ) :
    diagonalTotal u a (fun i => Matrix.diagonal (b i)) =
      Matrix.diagonal (fun j => u j + ∑ i, a i j * b i j) := by
  ext j k
  by_cases h : j = k
  · subst k
    simp [diagonalTotal_apply u a ha]
  · simp [diagonalTotal, Matrix.sum_apply, Matrix.diagonal_mul_diagonal, h]

include hw ha h0 hu he in
/-- Exact reduction for diagonal prior and client matrices and any
rectangular target whose Gram matrix is diagonal in the same basis. -/
theorem diagonal_value :
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) =
      ⨅ b, ⨅ _ : b ∈ D.scalarAllocations,
        ENNReal.ofReal (∑ j, w j / (u j + ∑ i, a i j * b i j)) := by
  have hx := D.diagonal_totals u h0 a ha he
  have hp : D.J₀.PosDef := h0.symm ▸ Matrix.PosDef.diagonal hu
  apply le_antisymm
  · refine le_iInf fun b => le_iInf fun hb => ?_
    have hem : diagonalTotal u a (fun i => Matrix.diagonal (b i)) ∈ D.total '' D.feasible := by
      rw [hx]
      exact ⟨_, D.matrix_mem hb, rfl⟩
    obtain ⟨B,hB,hM⟩ := hem
    refine iInf_le_of_le B (iInf_le_of_le hB ?_)
    have hd := D.total_posDef hp hB
    rw [hM, diagonalTotal_diag u a ha] at hd
    rw [loss, hM, diagonalTotal_diag u a ha, diagonal_loss L w hw _
      (fun j => by simpa using hd.diag_pos (i := j))]
  · refine le_iInf fun B => le_iInf fun hB => ?_
    have hm := Set.mem_image_of_mem D.total (show B ∈ D.feasible from hB)
    rw [hx] at hm
    obtain ⟨A,hA,hM⟩ := hm
    refine iInf_le_of_le (fun i j => A i j j) (iInf_le_of_le (D.scalar_mem hA) ?_)
    apply ENNReal.ofReal_le_ofReal
    have hl := diagonal_lower L w hw (D.total_posDef hp hB)
    unfold loss
    rw [← hM] at hl ⊢
    simpa only [diagonalTotal_apply u a ha] using hl


/-- Allocation fractions vanish outside a client's available coordinates. -/
def fractions (S : ι → Finset (Fin p)) := {b : ι → Fin p → ℝ | ∀ i,
  (∀ j, 0 ≤ b i j ∧ b i j ≤ if j ∈ S i then 1 else 0) ∧ ∑ j, b i j ≤ D.budget i}

include hw ha h0 hu he in
theorem supported_value (S : ι → Finset (Fin p)) (hz : ∀ i j, j ∉ S i → a i j = 0) :
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) =
      ⨅ b, ⨅ _ : b ∈ D.fractions S,
        ENNReal.ofReal (∑ j, w j / (u j + ∑ i, a i j * b i j)) := by
  rw [D.diagonal_value L w hw u hu h0 a ha he]
  apply le_antisymm
  · refine le_iInf fun b => le_iInf fun hb => iInf_le_of_le b (iInf_le_of_le ?_ le_rfl)
    exact fun i => ⟨fun j => ⟨((hb i).1 j).1, ((hb i).1 j).2.trans (by split <;> norm_num)⟩,
      (hb i).2⟩
  · refine le_iInf fun b => le_iInf fun hb => ?_
    let f := fun i j => if j ∈ S i then b i j else 0
    have hf : f ∈ D.fractions S := by
      intro i
      constructor
      · intro j
        by_cases h : j ∈ S i
        · simpa only [f, ite_eq_left h] using (hb i).1 j
        simp [f, h]
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hb i).2
        unfold f
        split
        · exact le_rfl
        exact ((hb i).1 j).1
    have heq (j : Fin p) (i : ι) : a i j * f i j = a i j * b i j := by
      by_cases h : j ∈ S i
      · simp [f, h]
      simp [hz i j h]
    refine iInf_le_of_le f (iInf_le_of_le hf ?_)
    simp only [heq, le_refl]

include ha h0 hu he in
/-- The diagonal identity-target formula in the discussion after III.6.
Zero raw entries receive exactly zero mass. -/
theorem coordinatewise_value :
    federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ =
      ⨅ b, ⨅ _ : b ∈ D.fractions (fun i => Finset.univ.filter fun j => 0 < a i j),
        ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j)) := by
  have hp : D.J₀.PosDef := h0.symm ▸ Matrix.PosDef.diagonal hu
  rw [← D.supported_value (1 : Mat) (fun _ => 1) (by simp) u hu h0 a ha he _
    (fun i j h => le_antisymm (by simpa using h) (ha i j))]
  unfold federatedMatrixValue
  apply iInf_congr
  intro B
  apply iInf_congr
  intro hb
  simpa [loss, finiteInverseLoss, total] using
    extendedInverseLoss_eq_finite Matrix.PosSemidef.one (D.total_posDef hp hb)

include hu h0 in
/-- The coordinate-target formula just before III.7. The sets may be
unbalanced and the noise and sample sizes may differ across clients. -/
theorem target_value (T : Finset (Fin p)) (S : ι → Finset (Fin p)) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c i • coordinateMask (S i)) :
    let R := rectangularOperatorMatrix (coordinateRestriction T)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss R B)) =
      ⨅ b, ⨅ _ : b ∈ D.fractions S, ENNReal.ofReal
        (∑ j ∈ T, 1 / (u j + ∑ i ∈ Finset.univ.filter (fun i => j ∈ S i), c i * b i j)) := by
  intro R
  let d := fun i j => if j ∈ S i then c i else 0
  have hd : ∀ i j, 0 ≤ d i j := by intro i j; unfold d; split <;> simp [hc]
  have hx : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = Matrix.diagonal (d i) := by
    filter_upwards [hs] with θ hθ i
    rw [hθ, coordinateMask, ← Matrix.diagonal_smul]
    congr 1
    funext j
    by_cases h : j ∈ S i <;> simp [d, h]
  rw [D.supported_value R (fun j => if j ∈ T then 1 else 0) (coordinateRestriction_gram T)
    u hu h0 d hd hx S (fun i j h => ite_eq_right h)]
  apply iInf_congr
  intro b
  apply iInf_congr
  intro _
  simp [d, ite_mul, ite_div, ← Finset.sum_filter]


section CommonBasis
variable {U : Matrix (Fin p) (Fin p) ℝ} (hU : Uᴴ * U = 1)
    (hp : D.J₀.PosDef) (u : Fin p → ℝ)
    (hprior : Uᴴ * D.J₀ * U = Matrix.diagonal u) (a : ι → Fin p → ℝ)
    (hraw : ∀ᵐ θ ∂D.prior, ∀ i, Uᴴ * D.J θ i * U = Matrix.diagonal (a i))

include hp hU hprior hraw in
omit [Fintype ι] in
private theorem signs_in_basis :
    (∀ j, 0 < u j) ∧ (∀ i j, 0 ≤ a i j) := by
  letI := D.probability
  have ht := informationCoordinates_posDef hU hp
  rw [hprior] at ht
  obtain ⟨θ,hθ⟩ := hraw.exists
  refine ⟨fun j => by simpa using ht.diag_pos (i := j),fun i j => ?_⟩
  have hi := (D.psd θ i).conjTranspose_mul_mul_same U
  rw [hθ i] at hi
  simpa using hi.diag_nonneg (i := j)

include hp hU hprior hraw in
/-- The coordinatewise reduction in any common orthonormal basis. -/
theorem value_in_basis :
    federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ =
      ⨅ b, ⨅ _ : b ∈ D.fractions (fun i => Finset.univ.filter fun j => 0 < a i j),
        ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j)) := by
  obtain ⟨hu,ha⟩ := D.signs_in_basis hU hp u hprior a hraw
  exact (D.rotated_value hU).symm.trans
    ((D.rotated U).coordinatewise_value u hu hprior a ha hraw)

include hp hU hprior hraw in
/-- The same formula for a linear target whose Gram matrix is diagonal
in this basis. The target need not be a coordinate restriction. -/
theorem target_in_basis (L : Matrix (Fin q) (Fin p) ℝ) (w : Fin p → ℝ)
    (hL : Uᴴ * (Lᵀ * L) * U = Matrix.diagonal w) :
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss L B)) =
      ⨅ b, ⨅ _ : b ∈ D.fractions (fun i => Finset.univ.filter fun j => 0 < a i j),
        ENNReal.ofReal (∑ j, w j / (u j + ∑ i, a i j * b i j)) := by
  obtain ⟨hu,ha⟩ := D.signs_in_basis hU hp u hprior a hraw
  have hw : (L * U)ᵀ * (L * U) = Matrix.diagonal w := by
    rw [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial U]
    simpa only [Matrix.mul_assoc] using hL
  exact (D.rotated_loss hU L).symm.trans
    ((D.rotated U).supported_value (L * U) w hw u hu hprior a ha hraw _
      (fun i j h => le_antisymm (by simpa using h) (ha i j)))

end CommonBasis

/-- Pairwise commutation with each other and the prior suffices for the
scalar formula. The common basis and its eigenvalues are conclusions. -/
theorem commuting_value (hp : D.J₀.PosDef) (S : ι → Mat)
    (he : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = S i)
    (hc : ∀ i, Commute D.J₀ (S i)) (hh : ∀ i j, Commute (S i) (S j)) :
    ∃ U : Mat, Uᴴ * U = 1 ∧ ∃ (u : Fin p → ℝ) (a : ι → Fin p → ℝ),
      Uᴴ * D.J₀ * U = Matrix.diagonal u ∧ (∀ i, Uᴴ * S i * U = Matrix.diagonal (a i)) ∧
      (∀ j, 0 < u j) ∧ (∀ i j, 0 ≤ a i j) ∧
      federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ =
        ⨅ b, ⨅ _ : b ∈ D.fractions (fun i => Finset.univ.filter fun j => 0 < a i j),
          ENNReal.ofReal (∑ j, 1 / (u j + ∑ i, a i j * b i j)) := by
  letI := D.probability
  let T (k : Option ι) := k.elim D.J₀ S
  obtain ⟨θ,hθ⟩ := he.exists
  have ht : ∀ k, (T k).IsHermitian := by
    rintro (_|i)
    · exact hp.isHermitian
    · change (S i).IsHermitian
      rw [← hθ i]
      exact (D.psd θ i).isHermitian
  have hcomm : ∀ k l, Commute (T k) (T l) := by
    rintro (_|i) (_|j)
    · exact Commute.refl _
    · exact hc j
    · exact (hc i).symm
    · exact hh i j
  obtain ⟨U,hU,d,hd⟩ := joint_diagonalization T ht (fun i j _ => hcomm i j)
  let a := fun i => d (some i)
  have he' : ∀ᵐ z ∂D.prior, ∀ i, Uᴴ * D.J z i * U = Matrix.diagonal (a i) :=
    he.mono fun z hz i => by rw [hz i]; exact hd (some i)
  have hs := D.signs_in_basis hU hp (d none) (hd none) a he'
  exact ⟨U,hU,d none,a,hd none,fun i => hd (some i),hs.1,hs.2,
    D.value_in_basis hU hp (d none) (hd none) a he'⟩

/-- The fraction allocated equally to each available target coordinate.
A disjoint client contributes zero, including with a positive budget. -/
def targetShare (T : Finset (Fin p)) (S : ι → Finset (Fin p)) (i : ι) :=
  min 1 (D.budget i / (T ∩ S i).card)

omit [Fintype ι] in
theorem targetShare_nonneg (T : Finset (Fin p)) (S : ι → Finset (Fin p)) (i : ι) :
    0 ≤ D.targetShare T S i :=
  le_min zero_le_one (div_nonneg (D.budget_nonneg i) (Nat.cast_nonneg _))

omit [Fintype ι] in
theorem targetShare_mass (T : Finset (Fin p)) (S : ι → Finset (Fin p)) (i : ι) :
    (T ∩ S i).card * D.targetShare T S i =
      min ((T ∩ S i).card : ℝ) (D.budget i) := by
  rcases (Nat.cast_nonneg (α := ℝ) (T ∩ S i).card).eq_or_lt with h | h
  · rw [← h, zero_mul, min_eq_left (D.budget_nonneg i)]
  rw [targetShare, mul_min_of_nonneg _ _ h.le, mul_one, mul_div_cancel₀ _ h.ne']

omit [Fintype ι] in
theorem targetShare_feasible (T : Finset (Fin p)) (S : ι → Finset (Fin p)) :
    (fun i j => if j ∈ T ∩ S i then D.targetShare T S i else 0) ∈ D.fractions S := by
  intro i
  constructor
  · intro j
    by_cases h : j ∈ T ∩ S i
    · simp only [ite_eq_left h, ite_eq_left (Finset.mem_inter.mp h).2]
      exact ⟨D.targetShare_nonneg T S i, min_le_left _ _⟩
    · simp only [ite_eq_right h]
      split <;> norm_num
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, D.targetShare_mass]
  exact min_le_right _ _

/-- Balanced effective information permits different budgets, widths
and information strengths. Double counting identifies the trace bound
and the equal-share rule supplies a matching feasible point. -/
theorem balanced_share_value (T : Finset (Fin p)) (S : ι → Finset (Fin p))
    {j₀ b : ℝ} (hj : 0 < j₀) (hprior : D.J₀ = j₀ • (1 : Mat))
    (hT : T.Nonempty) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hraw : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c i • coordinateMask (S i))
    (he : ∀ j ∈ T, ∑ i ∈ Finset.univ.filter (fun i => j ∈ S i),
      c i * D.targetShare T S i = b) :
    let R := rectangularOperatorMatrix (coordinateRestriction T)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss R B)) =
      ENNReal.ofReal ((T.card : ℝ) / (j₀ + b)) := by
  intro R
  apply le_antisymm
  · have hd : D.J₀ = Matrix.diagonal (fun _ => j₀) := by
      rw [hprior]
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [D.target_value (fun _ => j₀) (fun _ => hj) hd T S c hc hraw]
    refine iInf_le_of_le _ (iInf_le_of_le (D.targetShare_feasible T S)
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    have hh (j) (hj : j ∈ T) :
        ∑ i ∈ Finset.univ.filter (fun i => j ∈ S i),
          c i * (if j ∈ T ∩ S i then D.targetShare T S i else 0) = b := by
      refine Eq.trans ?_ (he j hj)
      exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_left (Finset.mem_inter.mpr ⟨hj,(Finset.mem_filter.mp hi).2⟩)]
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => 1 / (j₀ + x)) (hh j hj)),
      Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  · have hp : D.J₀.PosDef := hprior.symm ▸ Matrix.PosDef.one.smul hj
    have hb : 0 ≤ b := by
      obtain ⟨j,hj⟩ := hT
      rw [← he j hj]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (D.targetShare_nonneg T S i)
    refine D.target_coverage T S hp hj (by rw [hprior, sub_self]; exact Matrix.PosSemidef.zero)
      hT c hc hb ?_ (hraw.mono fun _ h i => by rw [h i, sub_self]; exact Matrix.PosSemidef.zero)
    apply le_of_eq
    calc
      _ = ∑ i, ∑ j ∈ T, (if j ∈ S i then c i * D.targetShare T S i else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const,
          nsmul_eq_mul, mul_left_comm, D.targetShare_mass]
      _ = ∑ _j ∈ T, b := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_filter, he j hj]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Under III.7 with an isotropic prior, the displayed lower bound
is exact for the variational problem, even with zero coverage or
budget. The budgets of disjoint clients may be arbitrary. -/
theorem balanced_value (T : Finset (Fin p)) (S : ι → Finset (Fin p))
    {j₀ c t : ℝ} {count r : ℕ} (hj : 0 < j₀) (hprior : D.J₀ = j₀ • (1 : Mat))
    (hc : 0 ≤ c) (hbudget : ∀ i, (T ∩ S i).Nonempty → D.budget i = t)
    (hT : T.Nonempty)
    (hw : ∀ i, (T ∩ S i).Nonempty → (T ∩ S i).card = r)
    (hq : ∀ j ∈ T, (Finset.univ.filter fun i => j ∈ S i).card = count)
    (hraw : ∀ᵐ θ ∂D.prior, ∀ i, D.J θ i = c • coordinateMask (S i)) :
    let R := rectangularOperatorMatrix (coordinateRestriction T)
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss R B)) =
      ENNReal.ofReal ((T.card : ℝ) / (j₀ + c * count * min 1 (t / r))) := by
  refine D.balanced_share_value T S hj hprior hT (fun _ => c) (fun _ => hc) hraw ?_
  intro j hj
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => j ∈ S i), c * min 1 (t / r) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh : (T ∩ S i).Nonempty := ⟨j,Finset.mem_inter.mpr ⟨hj,(Finset.mem_filter.mp hi).2⟩⟩
      rw [targetShare, hw i hh, hbudget i hh]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hq j hj]; ring

end AllocationData
end FormalDP
end
