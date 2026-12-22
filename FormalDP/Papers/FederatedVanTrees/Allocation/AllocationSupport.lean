import FormalDP.LinearAlgebra.TraceVariational
import FormalDP.Papers.FederatedVanTrees.Allocation.AllocationGeometry

/-!
# Integrated support function for Fisher allocations

All sites may choose different eigenspaces. Equality in the integrated
support bound is equivalent to simultaneous pointwise equality off one
prior-null set.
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

/-- The matrix tested in the variable-budget Ky Fan functional. -/
def testMatrix (X : Trial) (θ : Θ) (i : ι) :=
  CFC.sqrt (D.J θ i) * (X * Xᵀ) * CFC.sqrt (D.J θ i)

theorem testMatrix_psd (X : Trial) (θ : Θ) (i : ι) :
    (D.testMatrix X θ i).PosSemidef := by
  let R := CFC.sqrt (D.J θ i)
  have hr : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have h := (Matrix.posSemidef_self_mul_conjTranspose X).mul_mul_conjTranspose_same R
  rw [hr.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem testMatrix_supported (X : Trial) (θ : Θ) (i : ι) :
    let P := informationProjection (D.psd θ i)
    P * D.testMatrix X θ i * P = D.testMatrix X θ i := by
  let R := CFC.sqrt (D.J θ i)
  let P := informationProjection (D.psd θ i)
  have hr : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have h₁ : R * P = R := informationSqrt_mul_projection _
  have h₂ := congrArg Matrix.conjTranspose h₁
  rw [Matrix.conjTranspose_mul, (informationProjection_hermitian _).eq, hr.isHermitian.eq] at h₂
  change P * (R * (X * Xᵀ) * R) * P = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc _ R, h₁]
  rfl

/-- Sitewise term in `eq:exact-matrix-dual`. -/
def supportTerm (X : Trial) (θ : Θ) (i : ι) :=
  fractionalKyFan (D.budget i) (D.testMatrix_psd X θ i)

/-- The rank cap printed in `eq:functional-federated-vt-dual` gives exactly
the same term, also at rank zero. -/
theorem supportTerm_rank_cap (X : Trial) (θ : Θ) (i : ι) :
    D.supportTerm X θ i =
      fractionalKyFan (min (D.budget i) (D.J θ i).rank) (D.testMatrix_psd X θ i) := by
  have h := fractionalKyFan_rank_cap (D.budget_nonneg i) (D.testMatrix_psd X θ i)
    (informationProjection_hermitian (D.psd θ i)) (informationProjection_idempotent _)
    (D.testMatrix_supported X θ i)
  rw [← projection_trace (informationProjection_idempotent _), informationProjection_trace] at h
  exact h.symm

theorem trace_le_supportTerm {B : Alloc} (hb : B ∈ D.feasible) (X : Trial) (θ : Θ) (i : ι) :
    Matrix.trace (B θ i * D.testMatrix X θ i) ≤ D.supportTerm X θ i := by
  have hu := spectralAllocations_le_one (informationProjection_hermitian (D.psd θ i))
    (informationProjection_idempotent _) (t := D.budget i) ((hb i).2 θ)
  exact (fractionalKyFan_optimal (D.budget_nonneg i) (D.testMatrix_psd X θ i)
    hu.1 hu.2.1 hu.2.2).1

theorem exists_support (X : Trial) :
    ∃ B ∈ D.feasible, ∀ θ i, Matrix.trace (B θ i * D.testMatrix X θ i) = D.supportTerm X θ i := by
  have h (i : ι) : ∃ A : Θ → Mat, StronglyMeasurable A ∧ ∀ θ,
      A θ ∈ spectralAllocations (informationProjection (D.psd θ i)) (D.budget i) ∧
        Matrix.trace (A θ * D.testMatrix X θ i) = D.supportTerm X θ i := by
    have hr := informationSqrt_stronglyMeasurable (fun θ => D.psd θ i) (D.measurable i)
    exact exists_measurable_spectralAllocation (D.budget_nonneg i)
      (fun θ => D.testMatrix_psd X θ i) ((hr.mul stronglyMeasurable_const).mul hr)
      ((D.measurable i).mul (rangeInverse_stronglyMeasurable (fun θ => D.psd θ i) (D.measurable i)))
      (fun θ => informationProjection_hermitian _) (fun θ => informationProjection_idempotent _)
      (fun θ => D.testMatrix_supported X θ i)
  choose A ha he using h
  exact ⟨fun θ i => A i θ, fun i => ⟨ha i, fun θ => (he i θ).1⟩,
    fun θ i => (he i θ).2⟩

variable [Fintype ι]

/-- Continuous linear representation of the quadratic term as a function of information. -/
def quadraticMap (X : Trial) : Mat →L[ℝ] ℝ where
  toFun := fun M => traceQuadratic M X
  map_add' := by
    intro M N
    simp [traceQuadratic, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' := by
    intro a M
    simp [traceQuadratic, Matrix.trace_smul]
  cont := by unfold traceQuadratic; fun_prop

private theorem quadratic_site (R B : Mat) (X : Trial) :
    traceQuadratic (R * B * R) X = Matrix.trace (B * (R * (X * Xᵀ) * R)) := by
  rw [traceQuadratic, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Integrability and evaluation of the same trace pairing. -/
theorem quadratic_total {B : Alloc} (hb : B ∈ D.feasible) (X : Trial) :
    Integrable (fun θ => ∑ i, Matrix.trace (B θ i * D.testMatrix X θ i)) D.prior ∧
    traceQuadratic (D.total B) X = traceQuadratic D.J₀ X +
      ∫ θ, ∑ i, Matrix.trace (B θ i * D.testMatrix X θ i) ∂D.prior := by
  have he (θ : Θ) : (∑ i, Matrix.trace (B θ i * D.testMatrix X θ i)) =
      quadraticMap X (allocatedFisher D.J B θ) := by
    rw [allocatedFisher, map_sum]
    exact Finset.sum_congr rfl fun i _ => (quadratic_site _ _ _).symm
  simp_rw [he]
  refine ⟨(quadraticMap X).integrable_comp (D.integrable_field hb), ?_⟩
  rw [D.total_eq hb]
  exact (map_add (quadraticMap X) D.J₀ (∫ θ, allocatedFisher D.J B θ ∂D.prior)).trans
    (congrArg (traceQuadratic D.J₀ X + ·)
      ((quadraticMap X).integral_comp_comm (D.integrable_field hb)).symm)


theorem support_integrable (X : Trial) :
    Integrable (fun θ => ∑ i, D.supportTerm X θ i) D.prior := by
  obtain ⟨B,hb,he⟩ := D.exists_support X
  simp_rw [← he]
  exact (D.quadratic_total hb X).1

/-- Dual objective in III.5 and B.2, with no simultaneous diagonalization. -/
def dual (L : Target) (X : Trial) :=
  traceReward L D.J₀ X - ∫ θ, ∑ i, D.supportTerm X θ i ∂D.prior

/-- A feasible allocation realizes the dual infimum at X if and only if
every site attains its spectral bound simultaneously almost everywhere. -/
theorem dual_spec (L : Target) (X : Trial) {B : Alloc} (hb : B ∈ D.feasible) :
    D.dual L X ≤ traceReward L (D.total B) X ∧
    (D.dual L X = traceReward L (D.total B) X ↔
      ∀ᵐ θ ∂D.prior, ∀ i, Matrix.trace (B θ i * D.testMatrix X θ i) = D.supportTerm X θ i) := by
  let f := fun θ => ∑ i, Matrix.trace (B θ i * D.testMatrix X θ i)
  let g := fun θ => ∑ i, D.supportTerm X θ i
  have he (θ : Θ) : f θ ≤ g θ := Finset.sum_le_sum fun i _ => D.trace_le_supportTerm hb X θ i
  obtain ⟨hi,hq⟩ := D.quadratic_total hb X
  have hj := D.support_integrable X
  have h : f ≤ᵐ[D.prior] g := Eventually.of_forall he
  rw [dual, traceReward, traceReward, hq, ← sub_add_eq_sub_sub]
  refine ⟨sub_le_sub_left (add_le_add_right (integral_mono_ae hi hj h) _) _, ?_⟩
  rw [sub_right_inj, add_right_inj, eq_comm, integral_eq_iff_of_ae_le hi hj h]
  constructor
  · intro hs
    filter_upwards [hs] with θ hθ i
    exact (Finset.sum_eq_sum_iff_of_le
      (fun j _ => D.trace_le_supportTerm hb X θ j)).mp hθ i (Finset.mem_univ _)
  · intro hs
    filter_upwards [hs] with θ hθ
    exact Finset.sum_congr rfl fun i _ => hθ i

theorem dual_attained (L : Target) (X : Trial) :
    ∃ B ∈ D.feasible, D.dual L X = traceReward L (D.total B) X := by
  obtain ⟨B, hb, he⟩ := D.exists_support X
  exact ⟨B, hb, (D.dual_spec L X hb).2.mpr (Eventually.of_forall he)⟩

/-- The integrated dual is a pointwise minimum of concave rewards. -/
theorem dual_concave (h : D.J₀.PosDef) (L : Target) :
    ConcaveOn ℝ Set.univ (D.dual L) := by
  refine ⟨convex_univ, ?_⟩
  intro X hx Y hy a b ha hb he
  obtain ⟨B,hB,heq⟩ := D.dual_attained L (a • X + b • Y)
  rw [heq]
  apply le_trans _ ((traceReward_concave L (D.total_posDef h hB).posSemidef).2 hx hy ha hb he)
  exact add_le_add (smul_le_smul_of_nonneg_left (D.dual_spec L X hB).1 ha)
    (smul_le_smul_of_nonneg_left (D.dual_spec L Y hB).1 hb)

end AllocationData
end FormalDP
end
