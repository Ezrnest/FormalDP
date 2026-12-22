import FormalDP.Papers.FederatedVanTrees.Sites.SiteDual
import FormalDP.Papers.FederatedVanTrees.Allocation.DomainSpectrum

/-!
# Optimal spectral allocations with the original site second moments

The support condition characterizes every optimizer, including for
rectangular targets. For the identity target one also has exact trace
saturation up to the rank of the local Fisher matrix.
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
variable [Fintype ι]
variable (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    (hρ : ∀ i, 0 ≤ ρ i)
include h hi hρ

theorem extend_allocation {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    let D := F.problem h π hi hρ
    (interior Θ).indicator B ∈ D.feasible ∧
      D.total ((interior Θ).indicator B) = F.total π B :=
  (F.design h π hi hρ).extend_allocation hb

/-- An on-domain optimizer extends to an optimizer, and conversely.
This holds for every real loss depending on the total information. -/
theorem extend_optimal_iff {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B)
    (ℓ : Mat → ℝ) :
    let D := F.problem h π hi hρ
    (∀ A, IsAllocationOn Θ F.info n ρ A → ℓ (F.total π B) ≤ ℓ (F.total π A)) ↔
      (∀ A ∈ D.feasible, ℓ (D.total ((interior Θ).indicator B)) ≤ ℓ (D.total A)) :=
  (F.design h π hi hρ).extend_optimal_iff hb ℓ

theorem total_posDef {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    (F.total π B).PosDef :=
  (F.design h π hi hρ).total_posDef hb

/-- The optimality condition is necessary and sufficient on the raw
model and uses one full-measure set for all clients. -/
theorem optimal_iff (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    (∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) ↔
      let Y := (F.total π B)⁻¹ * Lᵀ
      ∀ᵐ θ ∂π.law, ∀ i, Matrix.trace (B θ i * F.testMatrix Y θ i) = F.supportTerm ρ Y θ i :=
  (F.design h π hi hρ).optimal_iff L hb

/-- A tie-aware necessary and sufficient condition, simultaneously for
all sites. At the threshold the individual diagonal weights may differ.
Complementary slackness still accounts for their total mass. -/
theorem optimal_spectral_iff (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) :
    (∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) ↔
      let Y := (F.total π B)⁻¹ * Lᵀ
      ∀ᵐ θ ∂π.law, ∀ i,
        let hC := F.testMatrix_psd Y θ i
        let t := (Real.exp (2 * ρ i) - 1) * (n i : ℝ)
        let c := spectralPrice hC.isHermitian.eigenvalues₀ t
        c * (t - (B θ i).trace) = 0 ∧
          ∀ j, (c < hC.isHermitian.eigenvalues₀ j → spectralMass (B θ i) hC j = 1) ∧
            (hC.isHermitian.eigenvalues₀ j < c → spectralMass (B θ i) hC j = 0) :=
  (F.design h π hi hρ).optimal_spectral_iff L hb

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
  (F.design h π hi hρ).optimal_eigenspaces L hb ho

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
  (F.design h π hi hρ).matrix_water_filling hb ho

theorem duality_gap (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B) (X : Trial) :
    F.loss π L B - F.dual π ρ L X =
      traceQuadratic (F.total π B) (X - (F.total π B)⁻¹ * Lᵀ) +
        ∫ θ, ∑ i, (F.supportTerm ρ X θ i -
          Matrix.trace (B θ i * F.testMatrix X θ i)) ∂π.law :=
  (F.design h π hi hρ).duality_gap L hb X

theorem dual_maximizer_iff (L : Target) {B : Alloc} (hb : IsAllocationOn Θ F.info n ρ B)
    (ho : ∀ A, IsAllocationOn Θ F.info n ρ A → F.loss π L B ≤ F.loss π L A) (X : Trial) :
    (∀ Y, F.dual π ρ L Y ≤ F.dual π ρ L X) ↔ X = (F.total π B)⁻¹ * Lᵀ :=
  (F.design h π hi hρ).dual_maximizer_iff L hb ho X

theorem optimal_total_eq {B A : Alloc}
    (hb : IsAllocationOn Θ F.info n ρ B) (ha : IsAllocationOn Θ F.info n ρ A)
    (ho : ∀ C, IsAllocationOn Θ F.info n ρ C →
      Matrix.trace (F.total π B)⁻¹ ≤ Matrix.trace (F.total π C)⁻¹)
    (ho' : ∀ C, IsAllocationOn Θ F.info n ρ C →
      Matrix.trace (F.total π A)⁻¹ ≤ Matrix.trace (F.total π C)⁻¹) :
    F.total π B = F.total π A :=
  (F.design h π hi hρ).optimal_total_eq hb ha ho ho'

end SiteSample
end FormalDP
end
