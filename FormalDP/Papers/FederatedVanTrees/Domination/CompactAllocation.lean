import FormalDP.Papers.FederatedVanTrees.Domination.CompactDual
import FormalDP.Papers.FederatedVanTrees.Domination.DominatedAllocation

/-!
# Optimal spectral allocations on the compact parameter set

The support condition characterizes every optimizer, including for
rectangular targets. For the identity target one also has exact trace
saturation up to the rank of the local Fisher matrix.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace CompactSample
variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : CompactSample Θ X n) (π : CompactPrior Θ)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ
local notation "Trial" => Matrix (Fin p) (Fin d) ℝ
local notation "Target" => Matrix (Fin d) (Fin p) ℝ
variable [Fintype ι]
variable (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
    (hρ : ∀ i, 0 ≤ ρ i)
include hi hρ

theorem extend_allocation {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    let D := F.problem π hi hρ
    (interior Θ).indicator B ∈ D.feasible ∧
      D.total ((interior Θ).indicator B) = F.total π B := by
  intro D
  have hj : ∀ θ ∈ interior Θ, ∀ i, D.J θ i = F.info θ i :=
    fun _ hx => F.problem_information π hi hρ hx
  refine ⟨D.feasible_of_domain interior_subset isOpen_interior.measurableSet hj hb, ?_⟩
  unfold total
  rw [show π.information = D.J₀ from π.fisher.symm]
  exact D.total_domain_eq hj π.ae_interior fun _ h => Set.indicator_of_mem h B

/-- An on-domain optimizer extends to an optimizer, and conversely.
This holds for every real loss depending on the total information. -/
theorem extend_optimal_iff {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B)
    (ℓ : Mat → ℝ) :
    let D := F.problem π hi hρ
    (∀ A, IsAllocationOn Θ F.info n ρ A → ℓ (F.total π B) ≤ ℓ (F.total π A)) ↔
      (∀ A ∈ D.feasible, ℓ (D.total ((interior Θ).indicator B)) ≤ ℓ (D.total A)) := by
  intro D
  rw [(F.extend_allocation π hi hρ hb).2]
  have he := F.totals π hi hρ
  constructor
  · intro hm A ha
    obtain ⟨A',ha',he'⟩ := he ▸ (show D.total A ∈ D.total '' D.feasible from ⟨A,ha,rfl⟩)
    rw [← he']
    exact hm A' ha'
  · intro hm A ha
    obtain ⟨A',ha',he'⟩ := he.symm ▸
      (show F.total π A ∈ F.total π '' {A | IsAllocationOn Θ F.info n ρ A} from ⟨A,ha,rfl⟩)
    rw [← he']
    exact hm A' ha'

theorem total_posDef {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    (F.total π B).PosDef :=
  F.asDominated.total_posDef π hi hρ hb

/-- The optimality condition is necessary and sufficient on the raw
model and uses one full-measure set for all clients. -/
theorem optimal_iff (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    (∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) ↔
      let Y := (F.total π B)⁻¹ * Lᵀ
      ∀ᵐ θ ∂π.law, ∀ i, Matrix.trace (B θ i * F.testMatrix Y θ i) = F.supportTerm ρ Y θ i :=
  F.asDominated.optimal_iff π hi hρ L hb

/-- Every optimizer preserves a leading eigenspace and kills every
direction strictly below the threshold. Ties need not select a basis. -/
theorem optimal_eigenspaces (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B)
    (ho : ∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) :
    let Y := (F.total π B)⁻¹ * Lᵀ
    ∀ᵐ θ ∂π.law, ∀ i,
      let C := F.testMatrix Y θ i
      let t := (Real.exp (2 * ρ i) - 1) * (n i : ℝ)
      let c := spectralPrice (F.testMatrix_psd Y θ i).isHermitian.eigenvalues₀ t
      Commute (B θ i) C ∧
        ∀ (μ : ℝ) (v : Fin p → ℝ), C *ᵥ v = μ • v →
          (c < μ → B θ i *ᵥ v = v) ∧ (μ < c → B θ i *ᵥ v = 0) :=
  F.asDominated.optimal_eigenspaces π hi hρ L hb ho

/-- III.6 on the compact parameter set. The maximum is valid even
against competitors without the range constraint. The optimizing
allocation itself satisfies the range constraint by feasibility. -/
theorem matrix_water_filling {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B)
    (ho : ∀ A, IsAllocationOn Θ F.info n ρ A →
      Matrix.trace (F.total π B)⁻¹ ≤ Matrix.trace (F.total π A)⁻¹) :
    ∀ᵐ θ ∂π.law, ∀ i,
      let Y := (F.total π B)⁻¹
      let C := CFC.sqrt (F.info θ i) * (Y ^ 2) * CFC.sqrt (F.info θ i)
      let t := (Real.exp (2 * ρ i) - 1) * (n i : ℝ)
      IsGreatest ((fun U => Matrix.trace (U * C)) '' spectralAllocations 1 t)
        (Matrix.trace (B θ i * C)) ∧
      Matrix.trace (B θ i) = min t (F.info θ i).rank ∧
      Matrix.trace (B θ i * C) = F.supportTerm ρ Y θ i :=
  F.asDominated.matrix_water_filling π hi hρ hb ho

end CompactSample
end FormalDP
end
