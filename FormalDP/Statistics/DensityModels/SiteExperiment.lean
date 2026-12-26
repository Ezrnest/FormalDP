import FormalDP.Statistics.DensityModels.DominatedSite

/-!
# A regular experiment for independent, heterogeneous records

The regular versions are used only on the interior of the parameter set.
There the original product law, sum of raw scores and Fisher operator
are retained. No finiteness of the original reference measures is needed.
-/

noncomputable section
open MeasureTheory
namespace FormalDP.DominatedSite

variable {p : ℕ} {Θ : Set (E p)} {ι : Type*} [Fintype ι]
    {D : ι → Type*} [∀ j, MeasurableSpace (D j)]
    (F : DominatedSite Θ D) (h : F.HasFiniteInformation)
    (hΘ : MeasurableSet Θ) (hne : (interior Θ).Nonempty)

def recordExperiment (j : ι) : RegularExperiment (interior Θ) (D j) :=
  ((F.record h j).compactModel hΘ).experiment hne

def experiment : RegularExperiment (interior Θ) (∀ j, D j) :=
  RegularExperiment.independent (F.recordExperiment h hΘ hne)

variable {θ : E p} (hθ : θ ∈ interior Θ)
include hθ

theorem recordExperiment_law (j : ι) :
    (F.recordExperiment h hΘ hne j).law θ = F.recordLaw θ j :=
  (((F.record h j).compactModel hΘ).experiment_law hne hθ).trans
    ((F.record h j).compactModel_law hΘ (interior_subset hθ))

theorem recordExperiment_score (j : ι) :
    ((F.recordExperiment h hΘ hne j).score θ).toFun =ᵐ[F.recordLaw θ j]
      F.recordGradient θ j := by
  let M := F.record h j
  have hu := (M.compactModel hΘ).experiment_score hne hθ
  rw [M.compactModel_law hΘ (interior_subset hθ)] at hu
  exact hu.trans (M.compactModel_score hΘ hθ)

theorem experiment_law :
    (F.experiment h hΘ hne).law θ = F.law θ :=
  congrArg Measure.pi (funext (F.recordExperiment_law h hΘ hne hθ))

theorem experiment_score :
    ((F.experiment h hΘ hne).score θ).toFun =ᵐ[F.law θ] F.gradientSum θ := by
  have (j : ι) : IsProbabilityMeasure (F.recordLaw θ j) :=
    F.probability j θ (interior_subset hθ)
  have ha (j) := (Measure.quasiMeasurePreserving_eval (F.recordLaw θ) j).ae_eq_comp
    (F.recordExperiment_score h hΘ hne hθ j)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact Finset.sum_congr rfl fun j _ => hx j

theorem experiment_information :
    fisherInformation ((F.experiment h hΘ hne).score θ) = F.information θ := by
  have hs := F.experiment_score h hΘ hne hθ
  rw [← F.experiment_law h hΘ hne hθ] at hs
  unfold information
  rw [← F.experiment_law h hΘ hne hθ]
  exact fisher_eq_scoreInformation _ hs

end FormalDP.DominatedSite
end
