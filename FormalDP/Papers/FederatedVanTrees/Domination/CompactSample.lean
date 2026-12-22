import FormalDP.Papers.FederatedVanTrees.Allocation.DomainAllocation
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.ScoreSample
import FormalDP.Statistics.DensityModels.CompactLikelihood
import FormalDP.Statistics.VanTrees.CompactDomain

/-!
# Compact product models in the original coordinates

The laws and information matrices are defined directly from the raw
likelihoods. The normalized kernel is only a proof device. Its score,
information and law agree with the original ones at every interior point,
and at prior-almost every parameter.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Filter

abbrev CompactSample {p : ℕ} {ι : Type*} (Θ : Set (E p)) (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] (n : ι → ℕ) :=
  (i : ι) → Fin (n i) → CompactLikelihood Θ (X i)

namespace CompactSample
variable {p d : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {Θ : Set (E p)}
    (F : CompactSample Θ X n) (π : CompactPrior Θ)

def law (θ : E p) (i : ι) : Measure (Dataset (X i) (n i)) :=
  Measure.pi (fun j => (F i j).law θ)

def siteGradient (θ : E p) (i : ι) (x : Dataset (X i) (n i)) :=
  ∑ j, (F i j).logGradient θ (x j)

/-- Each site information is the sum of its literal record information
operators. Its norm is the operator norm in Assumption 1(iii). -/
def siteInformation (θ : E p) (i : ι) := ∑ j, (F i j).information θ

def info (θ : E p) (i : ι) := operatorMatrix p (F.siteInformation θ i)

variable (h : (interior Θ).Nonempty)

def scores : ScoreSample p X n where
  record i j := ((F i j).experiment h).law
  score θ i j := ((F i j).experiment h).score θ
  measurable i j := ((F i j).experiment h).measurable_score

theorem scores_law {θ : E p} (hθ : θ ∈ interior Θ) : (F.scores h).law θ = F.law θ := by
  funext i
  apply congrArg Measure.pi
  funext j
  exact (F i j).experiment_law h hθ

theorem scores_gradient {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    ((F.scores h).siteScore θ i).toFun =ᵐ[F.law θ i] F.siteGradient θ i := by
  letI (j : Fin (n i)) : IsProbabilityMeasure ((F i j).law θ) :=
    (F i j).probability θ (interior_subset hθ)
  have he (j : Fin (n i)) : ∀ᵐ x ∂F.law θ i,
      (((F i j).experiment h).score θ).toFun (x j) = (F i j).logGradient θ (x j) :=
    (Measure.quasiMeasurePreserving_eval (fun j => (F i j).law θ) j).ae
      ((F i j).experiment_score h hθ)
  filter_upwards [ae_all_iff.mpr he] with x hx
  change (∑ j, (((F i j).experiment h).score θ).toFun (x j)) = ∑ j, (F i j).logGradient θ (x j)
  exact Finset.sum_congr rfl fun j _ => hx j

theorem scores_information {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    fisherInformation ((F.scores h).siteScore θ i) = F.siteInformation θ i := by
  refine (independentScore_fisher (fun j => (F.scores h).record i j θ)
    ((F.scores h).score θ i)).trans ?_
  unfold siteInformation
  exact Finset.sum_congr rfl fun j _ => (F i j).experiment_fisher h hθ

/-- Raw-score regularity for the client score at every interior point. -/
theorem site_regular {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    (∫ x, F.siteGradient θ i x ∂F.law θ i) = 0 ∧
      scoreInformation (F.law θ i) (F.siteGradient θ i) = F.siteInformation θ i := by
  let h' : (interior Θ).Nonempty := ⟨θ,hθ⟩
  have ha := F.scores_gradient h' hθ i
  rw [← F.scores_law h' hθ] at ha ⊢
  rw [← integral_congr_ae ha, ← fisher_eq_scoreInformation ((F.scores h').siteScore θ i) ha]
  exact ⟨((F.scores h').siteScore θ i).centered,F.scores_information h' hθ i⟩

variable (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)
include hi

theorem scores_integrable (i) :
    Integrable (fun θ => ‖fisherInformation ((F.scores π.nonempty).siteScore θ i)‖) π.law := by
  refine (hi i).congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  rw [F.scores_information _ hθ]

variable [Fintype ι]

def problem (hρ : ∀ i, 0 ≤ ρ i) : AllocationData (E p) ι p :=
  (F.scores π.nonempty).problem π.density π.smooth π.energy hρ (F.scores_integrable π hi)

theorem input_identity :
    let R := F.scores π.nonempty
    BayesScoreIdentity R.input π.score R.inputScore := by
  let R := F.scores π.nonempty
  let G (i : ι) (j : Fin (n i)) := (F i j).experiment π.nonempty
  let Y := fun i => Dataset (X i) (n i)
  let K (i : ι) : RegularExperiment (interior Θ) (Y i) :=
    RegularExperiment.independent (G i)
  have he (i) : (K i).BoundedOnPrior π.density :=
    RegularExperiment.independent_bounded (G i)
      (fun j => (F i j).experiment_bounded π.nonempty π.compact π.density)
  exact (RegularExperiment.independent K).bayes_identity π.density π.smooth π.energy
    π.inside (RegularExperiment.independent_bounded K he)
    (R.input_integrable π.density (F.scores_integrable π hi))

variable (hρ : ∀ i, 0 ≤ ρ i)
include hρ

/-- All allocations and their integrals are now expressed using only
the original parameter set and the given likelihoods. -/
def total (B : E p → ι → Matrix (Fin p) (Fin p) ℝ) :=
  allocationInformation π.law π.information F.info B

omit [Fintype ι] in
theorem problem_information {θ : E p} (hθ : θ ∈ interior Θ) (i) :
    (F.problem π hi hρ).J θ i = F.info θ i :=
  congrArg (operatorMatrix p) (F.scores_information π.nonempty hθ i)

theorem totals :
    let D := F.problem π hi hρ
    D.total '' D.feasible = F.total π '' {B | IsAllocationOn Θ F.info n ρ B} := by
  intro D
  have he : π.information = D.J₀ := π.fisher.symm
  unfold total
  rw [he]
  exact D.totals_domain_eq (interior_subset (s := Θ)) isOpen_interior.measurableSet
    (fun _ hx => F.problem_information π hi hρ hx) π.ae_interior

theorem value {α : Type*} [CompleteLattice α] (loss : Matrix (Fin p) (Fin p) ℝ → α) :
    let D := F.problem π hi hρ
    (⨅ B, ⨅ _ : B ∈ D.feasible, loss (D.total B)) =
      ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, loss (F.total π B) := by
  intro D
  have he : π.information = D.J₀ := π.fisher.symm
  unfold total
  rw [he]
  exact D.value_domain_eq (interior_subset (s := Θ)) isOpen_interior.measurableSet
    (fun _ hx => F.problem_information π hi hρ hx) π.ae_interior loss


end CompactSample
end FormalDP
end
