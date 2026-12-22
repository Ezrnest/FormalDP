import FormalDP.Statistics.Models.SmoothBinary
import FormalDP.Papers.FederatedVanTrees.Likelihood.ApplicationRegularity
import FormalDP.Papers.FederatedVanTrees.Design.CoupledExperiment
import FormalDP.Papers.FederatedVanTrees.Design.FeatureLower
import FormalDP.Papers.FederatedVanTrees.Comparisons.BradleyLower

/-!
# Actual transcript likelihoods for the finite experiments

Verify the smooth-extension hypothesis on the exact samples used in
III.7 and IV.3, IV.6 and IV.7. The likelihood theorem consequently
applies on the full parameter sets including the faces of the cubes.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior Directional
variable {p : ℕ} {ι : Type*} {V : Type*} [MeasurableSpace V]

namespace FeatureRecords

theorem signs_smooth (S : Finset (Fin p)) : (experiment S).Smooth :=
  RegularExperiment.independent_smooth _ (fun _ => SignExperiment.smooth _ _)

theorem sample_smooth (S : ι → Finset (Fin p)) (n : ι → ℕ) :
    (sample S (fun i => signs (S i)) n).Smooth :=
  fun i _ => signs_smooth (S i)

/-- IV.3 without a balance condition. The informative clients in C.1
are obtained by taking the full set of coordinates. -/
theorem regularity [Fintype ι] (S : ι → Finset (Fin p)) (n : ι → ℕ)
    (π : CompactPrior (cube p (1/2)))
    (K : Kernel ((i : ι) → Dataset (Record (S i)) (n i)) V) [IsMarkovKernel K] :
    ((sample S (fun i => signs (S i)) n).smoothRecords (sample_smooth S n)).Regularity π K := by
  let M := fun i => signs (S i)
  refine (sample S M n).finite_regularity (sample_smooth S n) π (fun i => ?_) K
  exact (sample S M n).integrable_info_of_ae_bound π.law i
    ((4/3 * (n i : ℝ)) • coordinateMask (S i))
    (π.concentrated.mono fun θ hθ => info_bound S M n θ hθ i)

end FeatureRecords

namespace RankOne

theorem sample_smooth [Fintype ι] [Nonempty ι] (u : ι → E p) (n : ι → ℕ) {a : ℝ}
    (ha : 0 < a) (hu : a * maxLength u ≤ 1/2) : (sample u n ha hu).Smooth :=
  fun _ _ => SignExperiment.smooth _ _

/-- IV.6 for arbitrary directions satisfying the stated range bound. -/
theorem regularity [Fintype ι] [Nonempty ι] (u : ι → E p) (n : ι → ℕ)
    {a : ℝ} (ha : 0 < a) (hu : a * maxLength u ≤ 1/2) (π : CompactPrior (cube p a))
    (K : Kernel ((i : ι) → Dataset Bool (n i)) V) [IsMarkovKernel K] :
    ((sample u n ha hu).smoothRecords (sample_smooth u n ha hu)).Regularity π K := by
  refine (sample u n ha hu).finite_regularity (sample_smooth u n ha hu) π (fun i => ?_) K
  exact (sample u n ha hu).integrable_info_of_ae_bound π.law i
    ((4/3 * (n i : ℝ)) • directionMatrix (u i))
    (π.concentrated.mono fun θ hθ => info u n ha hu θ hθ i)

end RankOne

namespace ComparisonGraph

theorem sample_smooth [Fintype ι] (e : ι → Edge p) (n : ι → ℕ) (ρ : ι → ℝ) (U : Set (E p)) :
    (experiment e n ρ U).Smooth :=
  fun _ _ => BinaryExperiment.logistic_smooth _ _

/-- IV.7 for the comparison data in the centered chart. -/
theorem regularity [Fintype ι] (e : ι → Edge p) (n : ι → ℕ) (ρ : ι → ℝ)
    {U : Set (E p)} (π : CompactPrior U)
    (K : Kernel ((i : ι) → Dataset Bool (n i)) V) [IsMarkovKernel K] :
    ((experiment e n ρ U).smoothRecords (sample_smooth e n ρ U)).Regularity π K := by
  refine (experiment e n ρ U).finite_regularity (sample_smooth e n ρ U) π (fun i => ?_) K
  exact (experiment e n ρ U).integrable_info_of_ae_bound π.law i
    ((1/4 * (n i : ℝ)) • directionMatrix (vector e (weights n ρ) (e i)))
    (Filter.Eventually.of_forall fun θ => info e n U θ i)

end ComparisonGraph

namespace InformationExamples
namespace Coupled

theorem sample_smooth (N : ℕ) : (sample N).Smooth :=
  fun _ _ => SignExperiment.smooth _ _

def data (N : ℕ) := (sample N).smoothRecords (sample_smooth N)

theorem data_law (N : ℕ) (θ : E 2) (i : Unit) :
    (data N).law θ i = iidLaw (SignExperiment.law (θ 0)) N := by
  rw [data, FederatedSample.smoothRecords_law, sample_law]

theorem data_information (N : ℕ) (θ : E 2) (hθ : θ ∈ region) (i : Unit) :
    (data N).info θ i = ((N:ℝ) * (1 - (θ 0)^2)⁻¹) • first := by
  rw [data, FederatedSample.smoothRecords_info _ _ hθ, raw_information N θ i hθ]

theorem full_regularity (N : ℕ)
    (K : Kernel (Unit → Dataset Bool N) V) [IsMarkovKernel K] : (data N).Regularity prior K :=
  (sample N).finite_regularity (sample_smooth N) prior (integrable_info N) K

/-- Every part of the likelihood and integrability interface for this
experiment, for any randomized observation including the noisy mean.
The score and its Fisher identity are available at all boundary points. -/
theorem regularity (N : ℕ) {V : Type*} [MeasurableSpace V]
    (K : Kernel (Unit → Dataset Bool N) V) [IsMarkovKernel K] :
    (data N).HasFiniteInformation ∧
      (∀ i, Integrable (fun θ => ‖(data N i).information θ‖) prior.law) ∧
      (∀ θ ∈ region, (data N).RegularAt θ) ∧
      ∃ L : (data N).Likelihood K, IsProbabilityMeasure L.ref ∧
        Measurable (fun z : E 2 × V => L.density z.1 z.2) ∧
        ∀ θ ∈ region, L.Differentiable θ ∧ L.Projects θ ∧
          let R := Measure.pi ((data N).law θ) ⊗ₘ K
          L.information θ = operatorMatrix 2 (scoreInformation R
            (R[(data N).fullGradient θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd
              ‹MeasurableSpace V›])) := by
  have h := full_regularity N K
  obtain ⟨L,hν,hm,_,hl⟩ := h.observed
  refine ⟨h.finite,h.integrable,h.regular,L,hν,hm,fun θ hθ => ?_⟩
  exact ⟨Filter.Eventually.of_forall (hl θ hθ).1, (hl θ hθ).2⟩

end Coupled
end InformationExamples
end FormalDP
end
