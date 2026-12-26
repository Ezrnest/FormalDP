import FormalDP.Statistics.DensityModels.DominatedFamily
import FormalDP.Papers.FederatedVanTrees.Domination.CompactSample

/-!
# Transport under general fixed domination

Each record may use a different parameter-independent dominating
measure. The reduction preserves every transcript risk and the entire
set of attainable total information matrices, with the original
domain constraints including at the boundary.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData

abbrev DominatedSample {p : ℕ} {ι : Type*} (Θ : Set (E p)) (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] (n : ι → ℕ) :=
  (i : ι) → Fin (n i) → DominatedFamily Θ (X i)

namespace DominatedSample
variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : DominatedSample Θ X n) (π : CompactPrior Θ)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ

def model : CompactSample Θ X n :=
  fun i j => (F i j).compactModel π.compact.measurableSet

def law (θ : E p) (i : ι) : Measure (Dataset (X i) (n i)) :=
  Measure.pi (fun j => (F i j).law θ)

def siteInformation (θ : E p) (i : ι) := ∑ j, (F i j).information θ

def info (θ : E p) (i : ι) := operatorMatrix p (F.siteInformation θ i)

theorem model_law {θ : E p} (hθ : θ ∈ Θ) : (F.model π).law θ = F.law θ := by
  funext i
  apply congrArg Measure.pi
  funext j
  exact (F i j).compactModel_law _ hθ

theorem model_siteInformation {θ : E p} (hθ : θ ∈ interior Θ) (i) :
    (F.model π).siteInformation θ i = F.siteInformation θ i :=
  Finset.sum_congr rfl fun j _ => (F i j).compactModel_fisher _ hθ

theorem model_info {θ : E p} (hθ : θ ∈ interior Θ) :
    (F.model π).info θ = F.info θ :=
  funext fun i => congrArg (operatorMatrix p) (F.model_siteInformation π hθ i)

variable (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
include hi in
theorem model_integrable (i) :
    Integrable (fun θ => ‖(F.model π).siteInformation θ i‖) π.law := by
  refine (hi i).congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  rw [F.model_siteInformation π hθ]

variable [Fintype ι]

theorem model_risk {W : Type*} [MeasurableSpace W]
    (K : Kernel ((i : ι) → Dataset (X i) (n i)) W) (ℓ : E p → W → ℝ≥0∞) :
    (∫⁻ θ, ∫⁻ g, ℓ θ g ∂(Measure.pi ((F.model π).law θ)).bind K ∂π.law) =
      ∫⁻ θ, ∫⁻ g, ℓ θ g ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  apply lintegral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  rw [F.model_law π (interior_subset hθ)]

def total (B : Alloc) := allocationInformation π.law π.information F.info B

/-- All allocations have the same integrated matrix before and after
reduction, even those with no measurability assumptions. -/
theorem model_total (B : Alloc) :
    (F.model π).total π B = F.total π B := by
  unfold CompactSample.total total allocationInformation
  apply congrArg (π.information + ·)
  ext i j
  apply integral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  simp only [allocatedFisher, F.model_info π hθ]

variable (hρ : ∀ i, 0 ≤ ρ i)
include hi hρ

def problem := (F.model π).problem π (F.model_integrable π hi) hρ

omit [Fintype ι] in
theorem problem_information {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    (F.problem π hi hρ).J θ i = F.info θ i :=
  ((F.model π).problem_information π (F.model_integrable π hi) hρ hθ i).trans
    (congrFun (F.model_info π hθ) i)

theorem totals :
    let D := F.problem π hi hρ
    D.total '' D.feasible = F.total π '' {B | IsAllocationOn Θ F.info n ρ B} := by
  intro D
  unfold total
  rw [show π.information = D.J₀ from π.fisher.symm]
  exact D.totals_domain_eq (interior_subset (s := Θ)) isOpen_interior.measurableSet
    (fun _ hx => F.problem_information π hi hρ hx) π.ae_interior

theorem model_totals :
    (F.model π).total π '' {B | IsAllocationOn Θ (F.model π).info n ρ B} =
      F.total π '' {B | IsAllocationOn Θ F.info n ρ B} :=
  ((F.model π).totals π (F.model_integrable π hi) hρ).symm.trans (F.totals π hi hρ)

theorem value {α : Type*} [CompleteLattice α] (loss : Mat → α) :
    let D := F.problem π hi hρ
    (⨅ B, ⨅ _ : B ∈ D.feasible, loss (D.total B)) =
      ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, loss (F.total π B) := by
  intro D
  unfold total
  rw [show π.information = D.J₀ from π.fisher.symm]
  exact D.value_domain_eq (interior_subset (s := Θ)) isOpen_interior.measurableSet
    (fun _ hx => F.problem_information π hi hρ hx) π.ae_interior loss

theorem model_value {α : Type*} [CompleteLattice α] (loss : Mat → α) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ (F.model π).info n ρ B,
      loss ((F.model π).total π B)) =
      ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, loss (F.total π B) :=
  ((F.model π).value π (F.model_integrable π hi) hρ loss).symm.trans (F.value π hi hρ loss)

end DominatedSample
namespace CompactSample
variable {p : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {Θ : Set (E p)} (F : CompactSample Θ X n)

/-- Forget joint measurability and sigma finiteness. All pointwise
densities and Fisher matrices remain definitionally unchanged. -/
def asDominated : DominatedSample Θ X n :=
  fun i j => {
    ref := (F i j).ref
    density := (F i j).density
    measurable := fun θ _ => (F i j).measurable_at θ
    probability := (F i j).probability
    smooth := (F i j).smooth
    finite := (F i j).finite
    interchange := (F i j).interchange }

end CompactSample

end FormalDP
end
