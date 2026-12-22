import FormalDP.Papers.FederatedVanTrees.Allocation.DomainAllocation

/-!
# Duality on the original parameter domain

The raw matrices can differ from their measurable representatives away
from a full-measure subset. The prior information is allowed an equal
but separately defined representation, as with a log gradient and a
score defined by differentiating a density.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData

/-- A design as stated on a parameter set and a measurable version used
for integration. No regularity outside the full-measure core is needed. -/
structure AllocationDomain (Θ ι : Type*) [MeasurableSpace Θ] (p : ℕ) where
  data : AllocationData Θ ι p
  domain : Set Θ
  core : Set Θ
  included : core ⊆ domain
  measurable : MeasurableSet core
  full : ∀ᵐ θ ∂data.prior, θ ∈ core
  info : Θ → ι → Matrix (Fin p) (Fin p) ℝ
  agrees : ∀ θ ∈ core, ∀ i, data.J θ i = info θ i
  priorInformation : Matrix (Fin p) (Fin p) ℝ
  fisher : data.J₀ = priorInformation
  positive : data.J₀.PosDef

namespace AllocationDomain
variable {p d : ℕ} {Θ ι : Type*} [MeasurableSpace Θ] (F : AllocationDomain Θ ι p)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => Θ → ι → Matrix (Fin p) (Fin p) ℝ
local notation "Trial" => Matrix (Fin p) (Fin d) ℝ
local notation "Target" => Matrix (Fin d) (Fin p) ℝ

theorem allocationTest_posSemidef (J : Mat) (Y : Trial) :
    (CFC.sqrt J * (Y * Yᵀ) * CFC.sqrt J).PosSemidef := by
  let R := CFC.sqrt J
  have hr : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have h := (Matrix.posSemidef_self_mul_conjTranspose Y).mul_mul_conjTranspose_same R
  rw [hr.isHermitian.eq, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

def feasible : Set Alloc := {B | IsAllocationOn F.domain F.info F.data.n F.data.ρ B}

def testMatrix (Y : Trial) (θ : Θ) (i : ι) :=
  CFC.sqrt (F.info θ i) * (Y * Yᵀ) * CFC.sqrt (F.info θ i)

theorem testMatrix_psd (Y : Trial) (θ : Θ) (i : ι) :
    (F.testMatrix Y θ i).PosSemidef :=
  allocationTest_posSemidef (F.info θ i) Y

def supportTerm (Y : Trial) (θ : Θ) (i : ι) :=
  fractionalKyFan (F.data.budget i) (F.testMatrix_psd Y θ i)

variable [Fintype ι]

def total (B : Alloc) := allocationInformation F.data.prior F.priorInformation F.info B

theorem totals :
    F.data.total '' F.data.feasible =
      F.total '' F.feasible := by
  unfold total
  rw [← F.fisher]
  exact F.data.totals_domain_eq F.included F.measurable F.agrees F.full

theorem value {α : Type*} [CompleteLattice α] (loss : Mat → α) :
    (⨅ B, ⨅ _ : B ∈ F.data.feasible, loss (F.data.total B)) =
      ⨅ B, ⨅ _ : B ∈ F.feasible, loss (F.total B) := by
  unfold total
  rw [← F.fisher]
  exact F.data.value_domain_eq F.included F.measurable F.agrees F.full loss

def dual (L : Target) (Y : Trial) :=
  traceReward L F.priorInformation Y - ∫ θ, ∑ i, F.supportTerm Y θ i ∂F.data.prior

def loss (L : Target) (B : Alloc) := Matrix.trace (L * (F.total B)⁻¹ * Lᵀ)

private theorem kyFan_congr {A B : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {t s : ℝ} (he : A = B) (ht : t = s) :
    fractionalKyFan t ha = fractionalKyFan s hb := by
  subst B s
  rfl

omit [Fintype ι] in
theorem problem_testMatrix (Y : Trial) {θ : Θ} (hθ : θ ∈ F.core) (i : ι) :
    F.data.testMatrix Y θ i = F.testMatrix Y θ i := by
  unfold AllocationData.testMatrix testMatrix
  rw [F.agrees _ hθ]

omit [Fintype ι] in
theorem problem_supportTerm (Y : Trial) {θ : Θ} (hθ : θ ∈ F.core) (i : ι) :
    F.data.supportTerm Y θ i = F.supportTerm Y θ i :=
  kyFan_congr _ _ (F.problem_testMatrix Y hθ i) rfl

theorem support_integrable (Y : Trial) :
    Integrable (fun θ => ∑ i, F.supportTerm Y θ i) F.data.prior := by
  refine (F.data.support_integrable Y).congr ?_
  filter_upwards [F.full] with θ hθ
  exact Finset.sum_congr rfl fun i _ => F.problem_supportTerm Y hθ i

theorem dual_eq (L : Target) : F.data.dual L = F.dual L := by
  funext Y
  unfold AllocationData.dual dual
  rw [F.fisher]
  refine congrArg (_ - ·) (integral_congr_ae ?_)
  filter_upwards [F.full] with θ hθ
  exact Finset.sum_congr rfl fun i _ => F.problem_supportTerm Y hθ i

/-- The rank-capped dual objective of B.2 in the original coordinates. -/
theorem dual_rank_cap (L : Target) (Y : Trial) :
    F.dual L Y =
      traceReward L F.priorInformation Y - ∫ θ, ∑ i,
        fractionalKyFan (min (F.data.budget i) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂F.data.prior := by
  unfold dual
  refine congrArg (_ - ·) (integral_congr_ae ?_)
  filter_upwards [F.full] with θ hθ
  apply Finset.sum_congr rfl
  intro i _
  rw [← F.problem_supportTerm Y hθ, AllocationData.supportTerm_rank_cap]
  exact kyFan_congr _ _ (F.problem_testMatrix Y hθ i)
    (congrArg (fun J : Mat => min (F.data.budget i) (J.rank : ℝ))
      (F.agrees _ hθ i))

theorem dual_concave (L : Target) : ConcaveOn ℝ Set.univ (F.dual L) := by
  rw [← F.dual_eq]
  exact F.data.dual_concave F.positive L

/-- A single allocation realizes both the minimum and the attained
maximum value for every fixed rectangular target. -/
theorem saddle (L : Target) :
    ∃ B, B ∈ F.feasible ∧
      (∀ A, A ∈ F.feasible → F.loss L B ≤ F.loss L A) ∧
      IsGreatest (Set.range (F.dual L)) (F.loss L B) := by
  let D := F.data
  obtain ⟨B,hb,ho,hs⟩ := D.saddle F.positive L
  have he := F.totals
  obtain ⟨B',hb',he'⟩ := he ▸ (show D.total B ∈ D.total '' D.feasible from ⟨B,hb,rfl⟩)
  refine ⟨B',hb',?_,?_⟩
  · intro A ha
    obtain ⟨A',ha',heA⟩ := he.symm ▸
      (show F.total A ∈ F.total '' F.feasible from ⟨A,ha,rfl⟩)
    unfold loss
    rw [he', ← heA]
    exact ho A' ha'
  · unfold loss
    rw [← F.dual_eq, he']
    exact hs

/-- The real infimum in III.5, with a rectangular target allowed. -/
theorem exact_dual (L : Target) :
    (⨅ B : F.feasible, F.loss L B) =
      ⨆ Y : Trial, F.dual L Y := by
  obtain ⟨B,hb,ho,hs⟩ := F.saddle L
  have hm : IsLeast (Set.range (fun A : F.feasible =>
      F.loss L A)) (F.loss L B) := by
    refine ⟨⟨⟨B,hb⟩,rfl⟩, ?_⟩
    rintro _ ⟨A,rfl⟩
    exact ho A A.property
  exact hm.csInf_eq.trans hs.csSup_eq.symm

/-- B.2 in the extended-real convention of the risk statement. -/
theorem functional_dual (L : Target) :
    (⨅ B, ⨅ _ : B ∈ F.feasible,
      ENNReal.ofReal (Matrix.trace (L * (F.total B)⁻¹ * Lᵀ))) =
      ENNReal.ofReal (⨆ Y : Trial, F.dual L Y) := by
  rw [← F.dual_eq, ← F.value (fun J => ENNReal.ofReal (Matrix.trace (L * J⁻¹ * Lᵀ)))]
  exact F.data.functional_dual F.positive L

/-- III.5 including both extrema, concavity and equality with the
extended primal of III.4. No information is required off the domain. -/
theorem exact_matrix_dual :
    (⨅ B, ⨅ _ : B ∈ F.feasible, extendedInverseLoss 1 (F.total B)) =
      ENNReal.ofReal (⨆ Y : Mat, F.dual 1 Y) ∧
    ConcaveOn ℝ Set.univ (F.dual (1 : Mat)) ∧
    ∃ B, B ∈ F.feasible ∧
      (∀ A, A ∈ F.feasible →
        Matrix.trace (F.total B)⁻¹ ≤ Matrix.trace (F.total A)⁻¹) ∧
      IsGreatest (Set.range (F.dual (1 : Mat))) (Matrix.trace (F.total B)⁻¹) := by
  refine ⟨?_, F.dual_concave _, ?_⟩
  · rw [← F.dual_eq, ← F.value (extendedInverseLoss 1)]
    exact (F.data.exact_matrix_dual F.positive).1
  · simpa only [loss, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using
      F.saddle (1 : Mat)

/-- The rank-capped dual of B.2 with both sides on the original domain. -/
theorem functional_dual_capped (L : Target) :
    (⨅ B, ⨅ _ : B ∈ F.feasible,
      ENNReal.ofReal (Matrix.trace (L * (F.total B)⁻¹ * Lᵀ))) =
      ENNReal.ofReal (⨆ Y : Trial, traceReward L F.priorInformation Y - ∫ θ, ∑ i,
        fractionalKyFan (min (F.data.budget i) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂F.data.prior) := by
  rw [F.functional_dual L]
  exact congrArg ENNReal.ofReal (iSup_congr fun Y => F.dual_rank_cap L Y)

theorem unique_dual_maximizer (L : Target) : ∃! X, ∀ Y, F.dual L Y ≤ F.dual L X := by
  rw [← F.dual_eq]
  exact F.data.unique_dual_maximizer F.positive L

end AllocationDomain
end FormalDP
end
