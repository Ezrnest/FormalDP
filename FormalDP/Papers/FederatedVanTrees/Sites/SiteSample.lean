import FormalDP.Statistics.DensityModels.DominatedSite
import FormalDP.Papers.FederatedVanTrees.Domination.DominatedObservation

/-!
# Federated experiments specified by site information

Assumption 1(iii) places moment conditions on the entire site. We
recover the component conditions and identify the same set of attainable
matrices using the literal second moments of the original site scores.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData

/-- A site consists of independent observations. Neither the densities
nor their fixed reference measures need agree between observations. -/
abbrev SiteSample {p : ℕ} {ι : Type*} (Θ : Set (E p)) (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] (n : ι → ℕ) :=
  (i : ι) → DominatedSite Θ (fun _ : Fin (n i) => X i)

namespace SiteSample

variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : SiteSample Θ X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "Alloc" => E p → ι → Matrix (Fin p) (Fin p) ℝ

def law (θ : E p) (i : ι) : Measure (Dataset (X i) (n i)) := (F i).law θ

/-- Literally the second moment of the sum of the site's log gradients. -/
def info (θ : E p) (i : ι) := operatorMatrix p ((F i).information θ)

def HasFiniteInformation : Prop := ∀ i, (F i).HasFiniteInformation

variable (h : F.HasFiniteInformation)

def records : DominatedSample Θ X n := fun i => (F i).record (h i)

theorem records_law (θ : E p) : (F.records h).law θ = F.law θ := rfl

theorem records_score (θ : E p) (i : ι) :
    (F.records h).siteGradient θ i = (F i).gradientSum θ := rfl

/-- At the boundary, retain the original score mean identities. -/
structure RegularAt (θ : E p) : Prop where
  mem : θ ∈ Θ
  integrable : ∀ i j, Integrable ((F i).recordGradient θ j) ((F i).recordLaw θ j)
  centered : ∀ i j, ∫ y, (F i).recordGradient θ j y ∂(F i).recordLaw θ j = 0
  finite : ∀ i, FiniteFisher (F.law θ i) ((F i).gradientSum θ)

theorem records_regular {θ : E p} (hr : F.RegularAt θ) : (F.records h).RegularAt θ :=
  fun i => (F i).regularAt_of_site (h i) hr.mem (hr.integrable i) (hr.centered i) (hr.finite i)

theorem info_at {θ : E p} (hr : (F.records h).RegularAt θ) :
    (F.records h).info θ = F.info θ :=
  funext fun i => congrArg (operatorMatrix p) ((F i).information_eq_sum_at (h i) (hr i)).symm

include h in
theorem regularAt_of_interior (hΘ : MeasurableSet Θ) {θ : E p} (hθ : θ ∈ interior Θ) :
    F.RegularAt θ := by
  letI (i) (j) : IsProbabilityMeasure ((F.records h i j).law θ) :=
    (F.records h i j).probability θ (interior_subset hθ)
  have hr := (F.records h).regularAt_of_interior hΘ hθ
  exact ⟨interior_subset hθ, fun i j => (hr i j).memLp.integrable (by norm_num),
    fun i j => (hr i j).centered, fun i => h i θ hθ⟩

variable (π : CompactPrior Θ)

include π in
theorem info_interior {θ : E p} (hθ : θ ∈ interior Θ) :
    (F.records h).info θ = F.info θ :=
  F.info_at h ((F.records h).regularAt_of_interior π.compact.measurableSet hθ)

variable (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    (hρ : ∀ i, 0 ≤ ρ i)
include hi in
theorem records_integrable (i : ι) :
    Integrable (fun θ => ‖(F.records h).siteInformation θ i‖) π.law := by
  refine (hi i).congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  exact congrArg norm ((F i).information_eq_sum (h i) π.compact.measurableSet hθ)

variable [Fintype ι]

def total (B : Alloc) := allocationInformation π.law π.information F.info B

theorem records_total (B : Alloc) : (F.records h).total π B = F.total π B := by
  unfold DominatedSample.total total allocationInformation
  congr 1
  ext i j
  apply integral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  simp only [allocatedFisher, F.info_interior h π hθ]

def problem := (F.records h).problem π (F.records_integrable h π hi) hρ

include hi hρ

omit [Fintype ι] in
theorem problem_information {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    (F.problem h π hi hρ).J θ i = F.info θ i :=
  ((F.records h).problem_information π (F.records_integrable h π hi) hρ hθ i).trans
    (congrFun (F.info_interior h π hθ) i)

theorem totals :
    let D := F.problem h π hi hρ
    D.total '' D.feasible = F.total π '' {B | IsAllocationOn Θ F.info n ρ B} := by
  intro D
  unfold total
  rw [show π.information = D.J₀ from π.fisher.symm]
  exact D.totals_domain_eq (interior_subset (s := Θ)) isOpen_interior.measurableSet
    (fun _ hx => F.problem_information h π hi hρ hx) π.ae_interior

/-- Every criterion has the same value with the literal site information,
even if the site matrix is singular or has varying rank. -/
theorem records_value {α : Type*} [CompleteLattice α] (loss : Mat → α) :
    (⨅ B, ⨅ _ : IsAllocationOn Θ (F.records h).info n ρ B,
      loss ((F.records h).total π B)) =
      ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, loss (F.total π B) := by
  rw [← (F.records h).value π (F.records_integrable h π hi) hρ loss]
  let D := F.problem h π hi hρ
  unfold total
  rw [show π.information = D.J₀ from π.fisher.symm]
  exact D.value_domain_eq (interior_subset (s := Θ)) isOpen_interior.measurableSet
    (fun _ hx => F.problem_information h π hi hρ hx) π.ae_interior loss

end SiteSample
end FormalDP
end
