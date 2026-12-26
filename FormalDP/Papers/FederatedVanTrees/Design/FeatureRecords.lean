import FormalDP.Statistics.Models.SignExperiment
import FormalDP.PrivateStatistics.Mechanisms.GaussianMeanMoments
import FormalDP.Papers.FederatedVanTrees.Allocation.BalancedCoverage
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.Rates

/-!
# Independent signs on observed coordinates

The data type contains exactly the observed coordinates. A deterministic
embedding into the ambient space is used to evaluate a vector statistic.
We also allow clients with a parameter-independent sampling law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior
namespace FeatureRecords
variable {p : ℕ} (S : Finset (Fin p))

abbrev Record := S → Bool

def law (θ : E p) : Measure (Record S) :=
  Measure.pi fun j : S => SignExperiment.law (θ j)

instance (θ : E p) : IsProbabilityMeasure (law S θ) := by unfold law; infer_instance

def value (x : Record S) : E p :=
  WithLp.toLp 2 fun j => if hj : j ∈ S then SignExperiment.value (x ⟨j,hj⟩) else 0

theorem measurable_value : Measurable (value S) := measurable_of_countable _

theorem diameter : DiameterLE (value S) (2 * Real.sqrt S.card) := by
  intro x y
  have hn (z : Record S) : ‖value S z‖ ≤ Real.sqrt S.card := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ = ∑ j : Fin p, if j ∈ S then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S
        · simp only [value, WithLp.ofLp_toLp, dite_eq_left hj, ite_eq_left hj]
          rw [← sq_abs, SignExperiment.abs_value, one_pow]
        · simp [value,hj]
      _ ≤ _ := by simp
  exact (norm_sub_le _ _).trans (by linarith [hn x, hn y])

theorem coordinate_moments (θ : E p) (hθ : θ ∈ cube p (1/2)) (j : Fin p) (hj : j ∈ S) :
    MeanVariance (law S θ) (fun x => value S x j) (θ j) 1 := by
  have h : MeanVariance (SignExperiment.law (θ j)) SignExperiment.value (θ j) 1 := by
    refine ⟨MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_,
      SignExperiment.mean (hθ j), ?_⟩
    · exact Filter.Eventually.of_forall fun b => (SignExperiment.abs_value b).le
    · rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
        SignExperiment.mean (hθ j), SignExperiment.variance (hθ j)]
      exact sub_le_self _ (sq_nonneg _)
  simp only [value, WithLp.ofLp_toLp, dite_eq_left hj]
  exact h.comp (measurePreserving_eval (fun k : S => SignExperiment.law (θ k)) ⟨j,hj⟩)

def axis (j : Fin p) := EuclideanSpace.basisFun (Fin p) ℝ j

theorem axis_inner (j : Fin p) (θ : E p) : ⟪axis j, θ⟫ = θ j := by
  rw [axis, real_inner_comm, EuclideanSpace.inner_basisFun_real]

def experiment : RegularExperiment (cube p (1/2)) (Record S) :=
  RegularExperiment.independent fun j : S =>
    SignExperiment.experiment (axis j) (fun θ hθ => by rw [axis_inner]; exact hθ j)

theorem experiment_law (θ : E p) : (experiment S).law θ = law S θ := by
  change Measure.pi (fun j : S => SignExperiment.law ⟪axis j, θ⟫) = _
  simp only [axis_inner, law]

theorem mask_eq : coordinateMask S = ∑ j : S, directionMatrix (axis j) := by
  ext i k
  rw [Matrix.sum_apply, coordinateMask, Matrix.diagonal_apply]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single (⟨i,hi⟩ : S)]
    · simp [directionMatrix_apply,axis,EuclideanSpace.basisFun_apply,hi,eq_comm]
    · intro j _ hj
      have hh : (j : Fin p) ≠ i := fun h => hj (Subtype.ext h)
      simp [directionMatrix_apply,axis,EuclideanSpace.basisFun_apply,Ne.symm hh]
    · simp
  · have hh (j : S) : (j : Fin p) ≠ i := fun h => hi (h ▸ j.property)
    simp [hi,directionMatrix_apply,axis,EuclideanSpace.basisFun_apply,hh]

theorem fisher (θ : E p) (hθ : θ ∈ cube p (1/2)) :
    operatorMatrix p (fisherInformation ((experiment S).score θ)) =
      ∑ j : S, (1 - (θ j)^2)⁻¹ • directionMatrix (axis j) := by
  rw [experiment, RegularExperiment.independent_fisher, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [SignExperiment.fisher _ _ _ hθ, axis_inner]

theorem fisher_bound (θ : E p) (hθ : θ ∈ cube p (1/2)) :
    ((4/3 : ℝ) • coordinateMask S -
      operatorMatrix p (fisherInformation ((experiment S).score θ))).PosSemidef := by
  rw [mask_eq, fisher S θ hθ, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro j _
  rw [← sub_smul]
  exact (directionMatrix_posSemidef _).smul (sub_nonneg.mpr (SignExperiment.information_bounds (hθ j)).2)

/-- Local interface for a site observing a set of features. Empty sets
also permit arbitrary parameter-independent records. -/
structure Site {p : ℕ} (S : Finset (Fin p)) (X : Type*) [MeasurableSpace X] where
  model : RegularExperiment (cube p (1/2)) X
  stat : X → E p
  measurable : Measurable stat
  diameter : DiameterLE stat (2 * Real.sqrt S.card)
  moments : ∀ θ ∈ cube p (1/2), ∀ j ∈ S, MeanVariance (model.law θ) (fun x => stat x j) (θ j) 1
  bound : ∀ θ ∈ cube p (1/2), ((4/3 : ℝ) • coordinateMask S -
    operatorMatrix p (fisherInformation (model.score θ))).PosSemidef

def signs : Site S (Record S) where
  model := experiment S
  stat := value S
  measurable := measurable_value S
  diameter := diameter S
  moments θ hθ j hj := by rw [experiment_law]; exact coordinate_moments S θ hθ j hj
  bound := fisher_bound S

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- An empty feature set may carry a nontrivial ancillary experiment.
This record may take values in an arbitrary measurable space. -/
def ancillary : Site (∅ : Finset (Fin p)) X where
  model := {
    ref := ν
    law := Kernel.const _ ν
    score := fun _ => ⟨fun _ => 0, memLp_const _, by simp⟩
    measurable_score := measurable_const
    density := fun _ _ => 1
    measurable_density := measurable_const
    withDensity := by intro θ; simp
    deriv := by
      intro θ _ x b
      simp only [HasLineDerivAt, inner_zero_left, mul_zero]
      exact hasDerivAt_const _ _
  }
  stat := fun _ => 0
  measurable := measurable_const
  diameter := by intro x y; simp
  moments := by simp
  bound := by
    intro θ _
    rw [← secondMoment_score]
    have he : coordinateMask (∅ : Finset (Fin p)) = 0 := by ext i j; simp [coordinateMask]
    rw [he, smul_zero, zero_sub]
    convert! Matrix.PosSemidef.zero using 1
    ext i j
    rw [Matrix.neg_apply, secondMoment_matrix_apply]
    simp

end FeatureRecords
end FormalDP
end
