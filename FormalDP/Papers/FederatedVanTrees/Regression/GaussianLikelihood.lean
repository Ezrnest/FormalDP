import FormalDP.Statistics.Models.GaussianEnvelope
import FormalDP.Papers.FederatedVanTrees.Likelihood.ApplicationRegularity
import FormalDP.Papers.FederatedVanTrees.Regression.TargetRegression
import FormalDP.Papers.FederatedVanTrees.Regression.SobolevRegression

/-!
# Actual transcript likelihoods for Gaussian applications

These statements concern any output kernel, before imposing privacy.
They require positive noise scales and second design moments only.
The matrices and laws are those of the original sampling models.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {p r : ℕ} {ι : Type*} {n : ι → ℕ} {U : Set (E p)}
    {V : Type*} [MeasurableSpace V]

namespace FederatedSample
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (F : FederatedSample U X n)

theorem restrict_enveloped (h : F.Enveloped) {W : Set (E r)} (L : E r →L[ℝ] E p)
    (hL : Set.MapsTo L W U) : (F.restrictParameter L hL).Enveloped :=
  fun i j => (h i j).submodel L hL

theorem constant_regularity [Fintype ι] [∀ i, StandardBorelSpace (X i)]
    (h : F.Enveloped) (π : CompactPrior U)
    (hc : ∀ θ ∈ U, F.info θ = F.info 0)
    (K : Kernel ((i : ι) → Dataset (X i) (n i)) V) [IsMarkovKernel K] :
    (F.smoothRecords (F.enveloped_smooth h)).Regularity π K := by
  refine F.enveloped_regularity π (fun i => ?_) K h
  exact (integrable_const (F.info 0 i)).congr
    (π.concentrated.mono fun θ hθ => congrFun (hc θ hθ).symm i)

end FederatedSample

namespace FedGaussian
variable {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    (P : (i : ι) → Fin (n i) → Measure (E p)) [∀ i j, IsProbabilityMeasure (P i j)]
    (hP : ∀ i j, MemLp id 2 (P i j))

def meanSample (n : ι → ℕ) (U : Set (E p)) : FederatedSample U (fun _ => E p) n :=
  fun i _ => RegularExperiment.gaussianLocation (hσ i) U

theorem mean_enveloped (n : ι → ℕ) (U : Set (E p)) : (meanSample hσ n U).Enveloped :=
  fun i _ => RegularExperiment.gaussianLocation_enveloped (hσ i) U

theorem mean_law (n : ι → ℕ) (U : Set (E p)) (θ : E p) (i : ι) :
    (meanSample hσ n U).law θ i = iidLaw (gaussianLocationLaw θ (σ i)) (n i) := rfl

theorem mean_info (n : ι → ℕ) (U : Set (E p)) (θ : E p) (i : ι) :
    (meanSample hσ n U).info θ i =
      ((n i : ℝ) * (σ i)⁻¹^2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  simp only [FederatedSample.info_eq_sum,meanSample,RegularExperiment.gaussianLocation_fisher,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]

theorem regression_enveloped (U : Set (E p)) : (regressionSample P hP hσ U).Enveloped :=
  fun i j => RegularExperiment.gaussianRegression_enveloped (hσ i) (P i j) (hP i j) U

theorem regression_law (U : Set (E p)) (θ : E p) :
    (regressionSample P hP hσ U).law θ = regressionLaw P σ θ := rfl

variable [Fintype ι]

/-- IV.1, allowing different positive scales at every site. -/
theorem mean_regularity (n : ι → ℕ) (π : CompactPrior U)
    (K : Kernel ((i : ι) → Dataset (E p) (n i)) V) [IsMarkovKernel K] :
    let F := meanSample hσ n U
    (F.smoothRecords (F.enveloped_smooth (mean_enveloped hσ n U))).Regularity π K := by
  refine FederatedSample.constant_regularity _ (mean_enveloped hσ n U) π ?_ K
  intro θ _
  funext i
  rw [mean_info,mean_info]

/-- IV.2 and IV.4 with arbitrary record-specific square-integrable
design laws. The matrices may be singular, even at every site. -/
theorem regression_regularity (π : CompactPrior U)
    (K : Kernel ((i : ι) → Dataset (E p × E 1) (n i)) V) [IsMarkovKernel K] :
    let F := regressionSample P hP hσ U
    (F.smoothRecords (F.enveloped_smooth (regression_enveloped hσ P hP U))).Regularity π K := by
  refine FederatedSample.constant_regularity _ (regression_enveloped hσ P hP U) π ?_ K
  intro θ _
  funext i
  rw [regression_info,regression_info]

/-- IV.5 after restricting to the target coordinates. No injectivity
of the embedding or invertibility of the restricted Gram matrices is
needed for the likelihood calculation. -/
theorem target_regularity {W : Set (E r)} (L : E r →L[ℝ] E p) (hL : Set.MapsTo L W U)
    (π : CompactPrior W)
    (K : Kernel ((i : ι) → Dataset (E p × E 1) (n i)) V) [IsMarkovKernel K] :
    let F := regressionSample P hP hσ U
    let G := F.restrictParameter L hL
    (G.smoothRecords (G.enveloped_smooth
      (F.restrict_enveloped (regression_enveloped hσ P hP U) L hL))).Regularity π K := by
  refine FederatedSample.constant_regularity _ ((regressionSample P hP hσ U).restrict_enveloped (regression_enveloped hσ P hP U) L hL) π ?_ K
  intro θ _
  funext i
  rw [FederatedSample.restrict_info,FederatedSample.restrict_info,
    regression_info,regression_info]

end FedGaussian


namespace SobolevRegression
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (W : OrthonormalFeatures μ p) {σ : ℝ} (hσ : 0 < σ)
    (Q : ι → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    (hm : ∀ i, MemLp W.v 2 (Q i))

section
variable (D : (i : ι) → Fin (n i) → Measure X) [∀ i j, IsProbabilityMeasure (D i j)]
    (hmD : ∀ i j, MemLp W.v 2 (D i j))

theorem recordSample_enveloped (U : Set (E p)) :
    (recordSample hσ W D hmD U).Enveloped :=
  fun i j => FeatureRegression.experiment_enveloped hσ (D i j) W.v W.measurable (hmD i j) U

/-- Each observation may have its own design law. The likelihood of any
parameter-independent transcript still satisfies the regularity conditions. -/
theorem record_regularity [Fintype ι] [StandardBorelSpace X]
    (π : CompactPrior U)
    (K : Kernel ((i : ι) → Dataset (X × E 1) (n i)) V) [IsMarkovKernel K] :
    let F := recordSample hσ W D hmD U
    (F.smoothRecords (F.enveloped_smooth
      (recordSample_enveloped W hσ D hmD U))).Regularity π K := by
  refine FederatedSample.constant_regularity _
    (recordSample_enveloped W hσ D hmD U) π ?_ K
  intro θ _
  funext i
  rw [recordSample_info,recordSample_info]

end

/-- Each observation consists of the original location and a scalar
Gaussian response. The location need not be determined by the features. -/
def sample (n : ι → ℕ) (U : Set (E p)) : FederatedSample U (fun _ => X × E 1) n :=
  recordSample hσ W (fun i _ => Q i) (fun i _ => hm i) U

theorem sample_enveloped (n : ι → ℕ) (U : Set (E p)) :
    (sample W hσ Q hm n U).Enveloped :=
  recordSample_enveloped W hσ (fun i (_ : Fin (n i)) => Q i) (fun i _ => hm i) U

theorem sample_law (n : ι → ℕ) (U : Set (E p)) (θ : E p) (i : ι) :
    (sample W hσ Q hm n U).law θ i =
      iidLaw (FeatureRegression.law (Q i) σ (W.regression θ).eval) (n i) := rfl

theorem sample_info (n : ι → ℕ) (U : Set (E p)) (θ : E p) (i : ι) :
    (sample W hσ Q hm n U).info θ i =
      ((n i : ℝ) * σ⁻¹^2) • designMoment ((Q i).map W.v) := by
  simp only [sample,recordSample_info,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]

/-- IV.8 for an arbitrary finite-dimensional block of features. -/
theorem regularity [Fintype ι] [StandardBorelSpace X]
    (n : ι → ℕ) (π : CompactPrior U)
    (K : Kernel ((i : ι) → Dataset (X × E 1) (n i)) V) [IsMarkovKernel K] :
    let F := sample W hσ Q hm n U
    (F.smoothRecords (F.enveloped_smooth (sample_enveloped W hσ Q hm n U))).Regularity π K := by
  exact record_regularity W hσ (fun i (_ : Fin (n i)) => Q i) (fun i _ => hm i) π K

end SobolevRegression
end FormalDP
end
