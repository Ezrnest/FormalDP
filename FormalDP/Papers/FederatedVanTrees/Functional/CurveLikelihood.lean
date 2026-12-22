import FormalDP.Papers.FederatedVanTrees.Functional.CurveInformation
import FormalDP.Papers.FederatedVanTrees.Likelihood.ApplicationRegularity

/-!
# Marginal likelihoods for an entire discretely observed curve

Realize each marginal as a smooth experiment on the data actually
observed. Neither the auxiliary coefficient noise nor the latent path
appears in the record passed to the private protocol.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior RandomCurve
variable {p : ℕ} {U : Set (E p)}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

namespace Resolution
namespace Lift
variable {Y : Type*} [MeasurableSpace Y] {ν : E p → Measure Y} {b : ℝ}

/-- Integrating out latent variables retains the information bound
and gives a likelihood envelope on the observed space. -/
theorem marginal (L : Lift Set.univ ν b) [StandardBorelSpace L.Z]
    (he : L.experiment.Enveloped) (U : Set (E p)) :
    ∃ G : RegularExperiment U Y, G.Enveloped ∧ (∀ θ, G.law θ = ν θ) ∧
      ∀ θ, operatorMatrix p (fisherInformation (G.score θ)) ≤ b • (1 : Mat) := by
  obtain ⟨G,hg,hl,hi⟩ := L.experiment.observed_map he U L.measurable
  refine ⟨G,hg,fun θ => (hl θ).trans (L.law θ (Set.mem_univ _)),fun θ => ?_⟩
  exact le_trans (sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr
    ((loewnerLE_iff_matrix _ _).mp (hi θ)))) (L.bound θ (Set.mem_univ _))

end Lift
end Resolution

namespace CurveExperiments
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    (W : OrthonormalFeatures μ p) {a c : ℝ} (ha : 0 < a)

/-- The density of the noisy evaluations on a fixed grid. All points
of the grid are allowed to coincide. -/
theorem common_experiment (U : Set (E p)) (t : Fin k → X) :
    ∃ G : RegularExperiment U (Dataset (E 1) k), G.Enveloped ∧
      (∀ θ, G.law θ = (perturbed W ha θ).common t) ∧
      ∀ θ, operatorMatrix p (fisherInformation (G.score θ)) ≤ information a • (1 : Mat) := by
  let L := publicLocation W ha Set.univ t (le_refl (information a))
  letI : StandardBorelSpace L.Z :=
    inferInstanceAs (StandardBorelSpace (E p × Dataset (E 1) k))
  exact L.marginal ((CosineLocation.enveloped ha Set.univ).withSeed (noise k)) U

variable [StandardBorelSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (hc : 0 ≤ c) (hQ : Q ≤ ENNReal.ofReal c • μ)

include hc hQ in
/-- The measured locations remain part of the private curve. Its one
actual likelihood satisfies the expected Gram and curve bounds. -/
theorem independent_experiment (U : Set (E p)) (k : ℕ) :
    ∃ G : RegularExperiment U (Dataset (X × E 1) k), G.Enveloped ∧
      (∀ θ, G.law θ = (perturbed W ha θ).independent Q k) ∧
      ∀ θ ∈ U, operatorMatrix p (fisherInformation (G.score θ)) ≤
          (∫ t, (design W t)ᵀ * design W t ∂iidLaw Q k) ∧
        operatorMatrix p (fisherInformation (G.score θ)) ≤
          min (k * c) (information a) • (1 : Mat) := by
  let L := privateLocation W ha Set.univ Q k (le_refl (information a))
  letI : StandardBorelSpace L.Z :=
    inferInstanceAs (StandardBorelSpace (E p × Dataset (X × E 1) k))
  obtain ⟨G,hg,hl,_⟩ := L.marginal
    ((CosineLocation.enveloped ha Set.univ).withSeed (iidLaw (FeatureRegression.input Q 1) k)) U
  refine ⟨G,hg,hl,fun θ hθ => ?_⟩
  obtain ⟨r,hr,hg',_,hb,_⟩ := independent_information W ha Q hc hQ k θ
  rw [(hg.testScore hθ).fisher_eq hr (Filter.Eventually.of_forall hl)]
  exact ⟨hg',hb⟩

universe v
variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, StandardBorelSpace (Y i)]

private theorem records (ν : E p → (i : ι) → Measure (Y i)) (b : ι → ℝ)
    (n : ι → ℕ)
    (h : ∀ i, ∃ G : RegularExperiment U (Y i), G.Enveloped ∧
      (∀ θ, G.law θ = ν θ i) ∧ ∀ θ ∈ U,
        operatorMatrix p (fisherInformation (G.score θ)) ≤ b i • (1 : Mat)) :
    ∃ F : RecordSample U (fun i (_ : Fin (n i)) => Y i),
      (∀ θ i, F.law θ i = iidLaw (ν θ i) (n i)) ∧
      (∀ θ ∈ U, ∀ i, F.info θ i ≤ ((n i : ℝ) * b i) • (1 : Mat)) ∧
      ∀ (π : CompactPrior U) {V : Type v} [MeasurableSpace V]
        (K : Kernel ((i : ι) → Dataset (Y i) (n i)) V) [IsMarkovKernel K],
        F.Regularity π K := by
  choose G he hl hb using h
  let A : FederatedSample U Y n := fun i _ => G i
  have hae : A.Enveloped := fun i _ => he i
  have hai (θ) (hθ : θ ∈ U) (i : ι) : A.info θ i ≤ ((n i : ℝ) * b i) • (1 : Mat) := by
    rw [FederatedSample.info_eq_sum]
    simp only [A,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← smul_smul]
    exact smul_le_smul_of_nonneg_left (hb i θ hθ) (Nat.cast_nonneg _)
  have hi (π : CompactPrior U) (i) := A.integrable_info_of_ae_bound π.law i (((n i : ℝ) * b i) • (1 : Mat))
    (π.concentrated.mono fun θ hθ => Matrix.nonneg_iff_posSemidef.mp
      (sub_nonneg.mpr (hai θ hθ i)))
  refine ⟨A.smoothRecords (A.enveloped_smooth hae), fun θ i => ?_,
    fun θ hθ i => ?_, fun π _ _ K _ => A.enveloped_regularity π (hi π) K hae⟩
  · rw [FederatedSample.smoothRecords_law]
    simp only [FederatedSample.law,A,hl,iidLaw]
  · rw [FederatedSample.smoothRecords_info _ _ hθ]
    exact hai θ hθ i

omit [StandardBorelSpace X] in
/-- IV.10 before applying the privacy bound. A record is the vector
of k noisy responses at the common grid, with k possibly zero. -/
theorem common_regularity (t : Fin k → X) (n : ι → ℕ) (U : Set (E p)) :
    ∃ F : RecordSample U (fun i (_ : Fin (n i)) => Dataset (E 1) k),
      (∀ θ i, F.law θ i = iidLaw ((perturbed W ha θ).common t) (n i)) ∧
      (∀ θ ∈ U, ∀ i, F.info θ i ≤ ((n i : ℝ) * information a) • (1 : Mat)) ∧
      ∀ (π : CompactPrior U) {V : Type v} [MeasurableSpace V]
        (K : Kernel ((i : ι) → Dataset (Dataset (E 1) k) (n i)) V) [IsMarkovKernel K],
        F.Regularity π K := by
  obtain ⟨G,he,hl,hi⟩ := common_experiment W ha U t
  exact records (Y := fun _ => Dataset (E 1) k)
    (fun θ _ => (perturbed W ha θ).common t) (fun _ => information a)
    n (fun _ => ⟨G,he,hl,fun θ _ => hi θ⟩)

/-- IV.9 on the actual records, with site-specific locations and
measurement counts. The bound uses the minimum inside each site. -/
theorem independent_regularity (Q : ι → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    (hc : 0 ≤ c) (hQ : ∀ i, Q i ≤ ENNReal.ofReal c • μ) (k n : ι → ℕ) (U : Set (E p)) :
    ∃ F : RecordSample U (fun i (_ : Fin (n i)) => Dataset (X × E 1) (k i)),
      (∀ θ i, F.law θ i = iidLaw ((perturbed W ha θ).independent (Q i) (k i)) (n i)) ∧
      (∀ θ ∈ U, ∀ i, F.info θ i ≤
        ((n i : ℝ) * min (k i * c) (information a)) • (1 : Mat)) ∧
      ∀ (π : CompactPrior U) {V : Type v} [MeasurableSpace V]
        (K : Kernel ((i : ι) → Dataset (Dataset (X × E 1) (k i)) (n i)) V) [IsMarkovKernel K],
        F.Regularity π K := by
  refine records (Y := fun i => Dataset (X × E 1) (k i))
    (fun θ i => (perturbed W ha θ).independent (Q i) (k i))
    (fun i => min (k i * c) (information a)) n (fun i => ?_)
  obtain ⟨G,he,hl,hi⟩ := independent_experiment W ha (Q i) hc (hQ i) U (k i)
  exact ⟨G,he,hl,fun θ hθ => (hi θ hθ).2⟩

end CurveExperiments
end FormalDP
end
