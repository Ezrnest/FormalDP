import FormalDP.Papers.FederatedVanTrees.Allocation.AllocationSupport

/-!
# Exact matrix dual and optimal allocations

The primal and dual variables are exhibited as a saddle pair. This
proves III.5, III.6 and the rectangular identity of B.2 in one argument.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise ENNReal
namespace FormalDP
variable {Θ ι : Type*} [MeasurableSpace Θ] {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ

namespace AllocationData
variable (D : AllocationData Θ ι p)

variable {q : ℕ}
local notation "Trial" => Matrix (Fin p) (Fin q) ℝ
local notation "Target" => Matrix (Fin q) (Fin p) ℝ

variable [Fintype ι] (h : D.J₀.PosDef) (L : Matrix (Fin q) (Fin p) ℝ)

/-- The finite objective for a target with average Jacobian L. -/
def loss (B : Alloc) := Matrix.trace (L * (D.total B)⁻¹ * Lᵀ)

include h

theorem weak_dual {B : Alloc} (hb : B ∈ D.feasible) (X : Trial) :
    D.dual L X ≤ D.loss L B :=
  (D.dual_spec L X hb).1.trans (traceReward_le L (D.total_posDef h hb) X)

/-- Exact support of the optimum by its inverse-weighted target. -/
theorem saddle_eq {B : Alloc} (hb : B ∈ D.feasible)
    (ho : ∀ A ∈ D.feasible, D.loss L B ≤ D.loss L A) :
    D.dual L ((D.total B)⁻¹ * Lᵀ) = D.loss L B := by
  let X := (D.total B)⁻¹ * Lᵀ
  obtain ⟨A, ha, he⟩ := D.dual_attained L X
  have hp : ∀ M ∈ D.total '' D.feasible, M.PosDef := by
    rintro _ ⟨B,hB,rfl⟩
    exact D.total_posDef h hB
  have hs : traceQuadratic (D.total A) X ≤ traceQuadratic (D.total B) X := by
    apply inverseTrace_support L D.total_convex hp
      (Set.mem_image_of_mem _ hb) _ (Set.mem_image_of_mem _ ha)
    rintro _ ⟨C,hC,rfl⟩
    exact ho C hC
  refine le_antisymm (D.weak_dual h L hb _) ?_
  rw [he, loss, ← traceReward_eq L (D.total_posDef h hb)]
  exact sub_le_sub_left hs _

/-- Spectral optimality characterizes every primal optimizer, including
rectangular targets whose derivative has a kernel. -/
theorem optimal_iff {B : Alloc} (hb : B ∈ D.feasible) :
    (∀ A ∈ D.feasible, D.loss L B ≤ D.loss L A) ↔
      let X := (D.total B)⁻¹ * Lᵀ
      ∀ᵐ θ ∂D.prior, ∀ i, Matrix.trace (B θ i * D.testMatrix X θ i) = D.supportTerm X θ i := by
  let X := (D.total B)⁻¹ * Lᵀ
  have he : traceReward L (D.total B) X = D.loss L B := traceReward_eq L (D.total_posDef h hb)
  constructor
  · intro ho
    exact (D.dual_spec L X hb).2.mp ((D.saddle_eq h L hb ho).trans he.symm)
  · intro hs A ha
    exact he.symm.trans_le (((D.dual_spec L X hb).2.mpr hs).symm.trans_le (D.weak_dual h L ha X))

/-- The finite-dimensional concave dual attains the primal minimum. -/
theorem saddle :
    ∃ B ∈ D.feasible, (∀ A ∈ D.feasible, D.loss L B ≤ D.loss L A) ∧
      IsGreatest (Set.range (D.dual L)) (D.loss L B) := by
  obtain ⟨B,hb,ho⟩ := D.exists_minimizer h L
  refine ⟨B,hb,ho,⟨_, D.saddle_eq h L hb ho⟩, ?_⟩
  rintro _ ⟨X,rfl⟩
  exact D.weak_dual h L hb X

/-- Real-valued dual representation, for the identity or any q by p target. -/
theorem exact_dual :
    (⨅ B : D.feasible, D.loss L B) = ⨆ X : Trial, D.dual L X := by
  obtain ⟨B,hb,ho,hs⟩ := D.saddle h L
  have hmin : IsLeast (Set.range (fun B : D.feasible => D.loss L B)) (D.loss L B) := by
    refine ⟨⟨⟨B,hb⟩,rfl⟩, ?_⟩
    rintro _ ⟨A,rfl⟩
    exact ho A A.property
  exact hmin.csInf_eq.trans hs.csSup_eq.symm

/-- `eq:functional-federated-vt-dual`, with exactly the extended primal
appearing in `FederatedProtocol.functionalVanTrees`. -/
theorem functional_dual :
    (⨅ B, ⨅ _ : IsFeasibleAllocation D.psd D.n D.ρ B,
      ENNReal.ofReal (Matrix.trace (L * (allocationInformation D.prior D.J₀ D.J B)⁻¹ * Lᵀ))) =
      ENNReal.ofReal (⨆ X : Trial, D.dual L X) := by
  obtain ⟨B,hb,ho,hs⟩ := D.saddle h L
  have he : (⨆ X, D.dual L X) = D.loss L B := hs.csSup_eq
  rw [he]
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hb le_rfl)) ?_
  exact le_iInf fun A => le_iInf fun ha => ENNReal.ofReal_le_ofReal (ho A ha)

/-- `thm:exact-matrix-dual` (III.5) connects the extended value of III.4
to the finite maximum. Concavity and attainment are part of the result. -/
theorem exact_matrix_dual :
    federatedMatrixValue D.prior D.J₀ D.J D.psd D.n D.ρ =
      ENNReal.ofReal (⨆ X : Mat, D.dual 1 X) ∧
    ConcaveOn ℝ Set.univ (D.dual (1 : Mat)) ∧
    ∃ B ∈ D.feasible, (∀ A ∈ D.feasible,
      Matrix.trace (D.total B)⁻¹ ≤ Matrix.trace (D.total A)⁻¹) ∧
      IsGreatest (Set.range (D.dual (1 : Mat))) (Matrix.trace (D.total B)⁻¹) := by
  refine ⟨?_, D.dual_concave h _, ?_⟩
  · rw [← D.functional_dual h (1 : Mat)]
    unfold federatedMatrixValue
    apply iInf_congr
    intro B
    apply iInf_congr
    intro hb
    simpa [finiteInverseLoss, total] using
      extendedInverseLoss_eq_finite Matrix.PosSemidef.one (D.total_posDef h hb)
  · simpa [loss] using D.saddle h (1 : Mat)


omit h in
private theorem saturated_or_full {C B : Mat} (hC : C.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (hb : B ∈ spectralAllocations 1 t)
    (he : Matrix.trace (B * C) = fractionalKyFan t hC) :
    B.trace = t ∨ Matrix.trace (B * C) = C.trace := by
  obtain ⟨hc, hm⟩ := (fractionalKyFan_optimal ht hC hb.1 hb.2.1 hb.2.2).2.mp he
  rcases mul_eq_zero.mp hc with hz | hz
  · right
    have hu (i : Fin (Fintype.card (Fin p))) : spectralMass (1 : Mat) hC i = 1 := by
      unfold spectralMass spectralWeight
      rw [mul_one, hC.isHermitian.eigenvectorUnitary.property.1, Matrix.one_apply_eq]
    conv_rhs => rw [← Matrix.one_mul C]
    rw [trace_spectralMass _ hC, trace_spectralMass _ hC]
    apply Finset.sum_congr rfl
    intro i _
    have hn : 0 ≤ hC.isHermitian.eigenvalues₀ i := by
      let e : Fin (Fintype.card (Fin p)) ≃ Fin p := Fintype.equivOfCardEq (Fintype.card_fin _)
      have hd := hC.eigenvalues_nonneg (e i)
      change 0 ≤ hC.isHermitian.eigenvalues₀ (e.symm (e i)) at hd
      rwa [Equiv.symm_apply_apply] at hd
    rcases hn.eq_or_lt with hi | hi
    · simp [← hi]
    · rw [(hm i).1 (hz.trans_lt hi), hu i]
  · exact Or.inl (sub_eq_zero.mp hz).symm

omit h in
private theorem full_trace {J X B : Mat} (hj : J.PosSemidef) (hx : X.PosDef)
    (hb : B.PosSemidef) (hu : (informationProjection hj - B).PosSemidef)
    (he : Matrix.trace (B * (CFC.sqrt J * (X * Xᵀ) * CFC.sqrt J)) =
      Matrix.trace (CFC.sqrt J * (X * Xᵀ) * CFC.sqrt J)) :
    B.trace = (J.rank : ℝ) := by
  let R := CFC.sqrt J
  let W := rangeInverse hj.isHermitian
  let P := informationProjection hj
  have hr : R * R = J := CFC.sqrt_mul_sqrt_self _ hj.nonneg
  have hpx : (X * Xᵀ).PosDef := by
    have hp := Matrix.PosDef.conjTranspose_mul_self X (Matrix.mulVec_injective_of_isUnit hx.isUnit)
    rw [hx.isHermitian.eq] at hp
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, hx.isHermitian.eq]
  have hd : (J - R * B * R).PosSemidef :=
    ((informationAllocation_iff hj B.trace).mpr ⟨B,hb,hu,le_rfl,rfl⟩).2.1
  have hz : J - R * B * R = 0 := by
    by_contra hn
    have ht := trace_mul_pos_of_posDef hd hn hpx
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc (R * B), Matrix.mul_assoc R B,
      Matrix.trace_mul_comm R, Matrix.mul_assoc B] at ht
    change Matrix.trace (B * (R * (X * Xᵀ) * R)) = Matrix.trace (R * (X * Xᵀ) * R) at he
    rw [Matrix.trace_mul_cycle, hr] at he
    exact (sub_pos.mp ht).ne he
  have hfix : B * P = B :=
    posSemidef_mul_eq_self_of_le hb hu (informationProjection_idempotent hj)
  have heq : Matrix.trace (W * (R * B * R)) = B.trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
      sqrt_rangeInverse_sqrt hj, Matrix.trace_mul_comm, hfix]
  rw [← sub_eq_zero.mp hz, Matrix.trace_mul_comm] at heq
  exact heq.symm.trans (informationProjection_trace hj)


/-- `cor:matrix-water-filling` (III.6). Every optimizer attains each
spectral maximum, spending exactly the budget capped by the raw rank. -/
theorem matrix_water_filling {B : Alloc} (hb : B ∈ D.feasible)
    (ho : ∀ A ∈ D.feasible, Matrix.trace (D.total B)⁻¹ ≤ Matrix.trace (D.total A)⁻¹) :
    ∀ᵐ θ ∂D.prior, ∀ i,
      let X := (D.total B)⁻¹
      let C := CFC.sqrt (D.J θ i) * (X ^ 2) * CFC.sqrt (D.J θ i)
      let P := informationProjection (D.psd θ i)
      IsGreatest ((fun U => Matrix.trace (U * C)) '' spectralAllocations P (D.budget i))
        (Matrix.trace (B θ i * C)) ∧
      Matrix.trace (B θ i) = min (D.budget i) (D.J θ i).rank ∧
      Matrix.trace (B θ i * C) = D.supportTerm X θ i := by
  let X := (D.total B)⁻¹
  have hx : X.PosDef := (D.total_posDef h hb).inv
  have he := (D.optimal_iff h (1 : Mat) hb).mp (by simpa [loss] using ho)
  simp only [Matrix.transpose_one, Matrix.mul_one] at he
  filter_upwards [he] with θ hθ i
  have hi : Matrix.trace (B θ i * D.testMatrix X θ i) = D.supportTerm X θ i := hθ i
  have hj := D.psd θ i
  let P := informationProjection hj
  have hh := informationProjection_hermitian hj
  have hid := informationProjection_idempotent hj
  have hp : B θ i ∈ spectralAllocations P (D.budget i) := (hb i).2 θ
  have hu := spectralAllocations_le_one hh hid hp
  have hC : CFC.sqrt (D.J θ i) * (X ^ 2) * CFC.sqrt (D.J θ i) = D.testMatrix X θ i := by
    rw [testMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial, hx.isHermitian.eq, pow_two]
  dsimp only
  rw [hC]
  refine ⟨⟨⟨_, hp, rfl⟩, ?_⟩, ?_, hi⟩
  · rintro _ ⟨U,hU,rfl⟩
    have hu' := spectralAllocations_le_one hh hid hU
    rw [hi]
    exact (fractionalKyFan_optimal (D.budget_nonneg i) (D.testMatrix_psd X θ i)
      hu'.1 hu'.2.1 hu'.2.2).1
  · have ht := hp.2.1.trace_nonneg
    rw [Matrix.trace_sub, informationProjection_trace] at ht
    apply le_antisymm (le_min hp.2.2 (sub_nonneg.mp ht))
    rcases saturated_or_full (D.testMatrix_psd X θ i) (D.budget_nonneg i) hu hi with he | he
    · exact (min_le_left _ _).trans_eq he.symm
    · exact (min_le_right _ _).trans_eq (full_trace hj hx hp.1 hp.2.1 he).symm

/-- The leading-direction interpretation of III.6, also valid for the
rectangular problem in B.2. The exceptional set is independent of the
client, the eigenvalue and the direction, even for a repeated eigenvalue. -/
theorem optimal_eigenspaces {B : Alloc} (hb : B ∈ D.feasible)
    (ho : ∀ A ∈ D.feasible, D.loss L B ≤ D.loss L A) :
    let X := (D.total B)⁻¹ * Lᵀ
    ∀ᵐ θ ∂D.prior, ∀ i,
      let C := D.testMatrix X θ i
      let c := spectralPrice (D.testMatrix_psd X θ i).isHermitian.eigenvalues₀ (D.budget i)
      Commute (B θ i) C ∧
        ∀ (μ : ℝ) (v : Fin p → ℝ), C *ᵥ v = μ • v →
          (c < μ → B θ i *ᵥ v = v) ∧ (μ < c → B θ i *ᵥ v = 0) := by
  intro X
  filter_upwards [(D.optimal_iff h L hb).mp ho] with θ hθ i
  have hu := spectralAllocations_le_one (informationProjection_hermitian (D.psd θ i))
    (informationProjection_idempotent _) (t := D.budget i) (B := B θ i) ((hb i).2 θ)
  have hc := D.testMatrix_psd X θ i
  exact ⟨fractionalKyFan_commute (D.budget_nonneg i) hc hu (hθ i),
    fun _ _ hv => fractionalKyFan_eigenspaces (D.budget_nonneg i) hc hu (hθ i) hv⟩


/-- The gap splits into a squared residual and the expected sum of
local spectral deficits. Both terms are nonnegative for feasible B. -/
theorem duality_gap {B : Alloc} (hb : B ∈ D.feasible) (X : Trial) :
    D.loss L B - D.dual L X =
      traceQuadratic (D.total B) (X - (D.total B)⁻¹ * Lᵀ) +
        ∫ θ, ∑ i, (D.supportTerm X θ i -
          Matrix.trace (B θ i * D.testMatrix X θ i)) ∂D.prior := by
  obtain ⟨hi,he⟩ := D.quadratic_total hb X
  simp_rw [Finset.sum_sub_distrib]
  rw [integral_sub (D.support_integrable X) hi, ← traceReward_gap L (D.total_posDef h hb),
    loss, dual, traceReward, traceReward, he]
  ring

/-- Every primal optimum determines the same dual maximizer. -/
theorem dual_maximizer_iff {B : Alloc} (hb : B ∈ D.feasible)
    (ho : ∀ A ∈ D.feasible, D.loss L B ≤ D.loss L A) (X : Trial) :
    (∀ Y, D.dual L Y ≤ D.dual L X) ↔ X = (D.total B)⁻¹ * Lᵀ := by
  constructor
  · intro hx
    apply (traceReward_eq_iff L (D.total_posDef h hb) X).mp
    exact le_antisymm (traceReward_le L (D.total_posDef h hb) X)
      ((D.saddle_eq h L hb ho).symm.trans_le ((hx _).trans (D.dual_spec L X hb).1))
  · rintro rfl Y
    rw [D.saddle_eq h L hb ho]
    exact D.weak_dual h L hb Y

theorem unique_dual_maximizer : ∃! X, ∀ Y, D.dual L Y ≤ D.dual L X := by
  obtain ⟨B,hb,ho⟩ := D.exists_minimizer h L
  exact ⟨_,(D.dual_maximizer_iff h L hb ho _).mpr rfl,
    fun X => (D.dual_maximizer_iff h L hb ho X).mp⟩

/-- For rectangular targets, only the action of the optimal inverse
on the target space must be unique. -/
theorem optimal_inverse_target {B A : Alloc} (hb : B ∈ D.feasible) (ha : A ∈ D.feasible)
    (ho : ∀ C ∈ D.feasible, D.loss L B ≤ D.loss L C)
    (ho' : ∀ C ∈ D.feasible, D.loss L A ≤ D.loss L C) :
    (D.total B)⁻¹ * Lᵀ = (D.total A)⁻¹ * Lᵀ :=
  (D.dual_maximizer_iff h L ha ho' _).mp ((D.dual_maximizer_iff h L hb ho _).mpr rfl)

/-- In III.6 the aggregate optimum is unique, even if the maximizing
allocations within a tied eigenspace are not. -/
theorem optimal_total_eq {B A : Alloc} (hb : B ∈ D.feasible) (ha : A ∈ D.feasible)
    (ho : ∀ C ∈ D.feasible, Matrix.trace (D.total B)⁻¹ ≤ Matrix.trace (D.total C)⁻¹)
    (ho' : ∀ C ∈ D.feasible, Matrix.trace (D.total A)⁻¹ ≤ Matrix.trace (D.total C)⁻¹) :
    D.total B = D.total A := by
  have he := D.optimal_inverse_target h (1 : Mat) hb ha
    (by simpa only [loss, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using ho)
    (by simpa only [loss, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using ho')
  simp only [Matrix.transpose_one, Matrix.mul_one] at he
  have hi := congrArg (·⁻¹) he
  rwa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.total_posDef h hb).det_pos.ne'),
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.total_posDef h ha).det_pos.ne')] at hi

end AllocationData
end FormalDP
end
