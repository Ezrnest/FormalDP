import FormalDP.Papers.FederatedVanTrees.Sites.SiteSample
import FormalDP.Papers.FederatedVanTrees.Allocation.DomainDual

/-!
# Exact duality with the original site second moments

The primal ranges over functions measurable on the parameter set. Both
sides of the equality use the raw Fisher matrices. The rank cap in B.2
and the uncapped expression in III.5 give the same objective.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData

namespace SiteSample
variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : SiteSample Θ X n) (h : F.HasFiniteInformation) (π : CompactPrior Θ)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ
local notation "Trial" => Matrix (Fin p) (Fin d) ℝ
local notation "Target" => Matrix (Fin d) (Fin p) ℝ

def testMatrix (Y : Trial) (θ : E p) (i : ι) :=
  CFC.sqrt (F.info θ i) * (Y * Yᵀ) * CFC.sqrt (F.info θ i)

theorem testMatrix_psd (Y : Trial) (θ : E p) (i : ι) :
    (F.testMatrix Y θ i).PosSemidef :=
  AllocationDomain.allocationTest_posSemidef (F.info θ i) Y

def supportTerm (ρ : ι → ℝ) (Y : Trial) (θ : E p) (i : ι) :=
  fractionalKyFan ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.testMatrix_psd Y θ i)

variable [Fintype ι]

def dual (ρ : ι → ℝ) (L : Target) (Y : Trial) :=
  traceReward L π.information Y - ∫ θ, ∑ i, F.supportTerm ρ Y θ i ∂π.law

def loss (L : Target) (B : Alloc) := Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ)

variable (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    (hρ : ∀ i, 0 ≤ ρ i)

/-- The prior puts full mass on the interior, where the certificate
uses exactly the supplied raw site information. -/
def design : AllocationDomain (E p) ι p where
  data := F.problem h π hi hρ
  domain := Θ
  core := interior Θ
  included := interior_subset
  measurable := isOpen_interior.measurableSet
  full := π.ae_interior
  info := F.info
  agrees := fun _ hx => F.problem_information h π hi hρ hx
  priorInformation := π.information
  fisher := π.fisher
  positive := c1Prior_fisher_posDef π.density π.smooth π.energy

include h hi hρ

omit [Fintype ι] in
theorem problem_testMatrix (Y : Trial) {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    (F.problem h π hi hρ).testMatrix Y θ i = F.testMatrix Y θ i :=
  (F.design h π hi hρ).problem_testMatrix Y hθ i

omit [Fintype ι] in
theorem problem_supportTerm (Y : Trial) {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    (F.problem h π hi hρ).supportTerm Y θ i = F.supportTerm ρ Y θ i :=
  (F.design h π hi hρ).problem_supportTerm Y hθ i

theorem support_integrable (Y : Trial) :
    Integrable (fun θ => ∑ i, F.supportTerm ρ Y θ i) π.law :=
  (F.design h π hi hρ).support_integrable Y

theorem dual_eq (L : Target) : (F.problem h π hi hρ).dual L = F.dual π ρ L :=
  (F.design h π hi hρ).dual_eq L

/-- The rank-capped dual objective of B.2 in the original coordinates. -/
theorem dual_rank_cap (L : Target) (Y : Trial) :
    F.dual π ρ L Y =
      traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law :=
  (F.design h π hi hρ).dual_rank_cap L Y

theorem dual_concave (L : Target) : ConcaveOn ℝ Set.univ (F.dual π ρ L) :=
  (F.design h π hi hρ).dual_concave L

/-- A single allocation realizes both the minimum and the attained
maximum value for every fixed rectangular target. -/
theorem saddle (L : Target) :
    ∃ B, IsAllocationOn Θ F.info n ρ B ∧
      (∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) ∧
      IsGreatest (Set.range (F.dual π ρ L)) (F.loss π L B) :=
  (F.design h π hi hρ).saddle L

/-- The real infimum in III.5, with a rectangular target allowed. -/
theorem exact_dual (L : Target) :
    (⨅ B : {A // IsAllocationOn Θ F.info n ρ A}, F.loss π L B) =
      ⨆ Y : Trial, F.dual π ρ L Y :=
  (F.design h π hi hρ).exact_dual L

/-- B.2 in the extended-real convention of the risk statement. -/
theorem functional_dual (L : Target) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) =
      ENNReal.ofReal (⨆ Y : Trial, F.dual π ρ L Y) :=
  (F.design h π hi hρ).functional_dual L

/-- III.5 including both extrema, concavity and equality with the
extended primal of III.4. No information is required off the domain. -/
theorem exact_matrix_dual :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)) =
      ENNReal.ofReal (⨆ Y : Mat, F.dual π ρ 1 Y) ∧
    ConcaveOn ℝ Set.univ (F.dual π ρ (1 : Mat)) ∧
    ∃ B, IsAllocationOn Θ F.info n ρ B ∧
      (∀ A, IsAllocationOn Θ F.info n ρ A →
        Matrix.trace (F.total π B)⁻¹ ≤ Matrix.trace (F.total π A)⁻¹) ∧
      IsGreatest (Set.range (F.dual π ρ (1 : Mat))) (Matrix.trace (F.total π B)⁻¹) :=
  (F.design h π hi hρ).exact_matrix_dual

/-- The rank-capped dual of B.2 with both sides on the original domain. -/
theorem functional_dual_capped (L : Target) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))) =
      ENNReal.ofReal (⨆ Y : Trial, traceReward L π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law) :=
  (F.design h π hi hρ).functional_dual_capped L

theorem unique_dual_maximizer (L : Target) : ∃! X, ∀ Y, F.dual π ρ L Y ≤ F.dual π ρ L X :=
  (F.design h π hi hρ).unique_dual_maximizer L

end SiteSample
end FormalDP
end
