import FormalDP.Statistics.Models.GaussianRegression
import FormalDP.Statistics.DensityModels.RegularSubmodel

/-!
# Gaussian observations and random-design regression as regular experiments

The information formula for regression uses the design second moment,
without centering, invertibility or a Gaussian assumption on the design.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ} {σ : ℝ} (hσ : 0 < σ)

theorem gaussianLocationDensity_joint (p : ℕ) (σ : ℝ) :
    Measurable (fun z : E p × E p => gaussianLocationDensity z.1 σ z.2) := by
  apply measurable_coe_nnreal_real_iff.mp
  change Measurable (fun z : E p × E p => gaussianLocationPDF z.1 σ z.2)
  simp_rw [gaussianLocationPDF_eq_radial]
  fun_prop

include hσ in
theorem gaussianLocationLaw_measurable (p : ℕ) :
    Measurable (fun θ : E p => gaussianLocationLaw θ σ) :=
  measurable_of_density _ _ (gaussianLocationDensity_joint p σ)
    (fun θ => gaussianLocationDensity_law θ hσ)

namespace RegularExperiment
variable (U : Set (E p))

def gaussianLocation : RegularExperiment U (E p) where
  ref := gaussianLocationReference p
  law := ⟨fun θ => gaussianLocationLaw θ σ, gaussianLocationLaw_measurable hσ p⟩
  markov := ⟨fun θ => gaussianLocationLaw_isProbability θ σ⟩
  score θ := gaussianLocationScore θ σ hσ
  measurable_score := by simp only [gaussianLocationScore]; fun_prop
  density θ := gaussianLocationDensity θ σ
  measurable_density := gaussianLocationDensity_joint p σ
  withDensity θ := gaussianLocationDensity_law θ hσ
  deriv θ _ x b := (gaussianLocationPDF_hasFDerivAt θ hσ x).hasLineDerivAt b

theorem gaussianLocation_fisher (θ) :
    operatorMatrix p (fisherInformation ((gaussianLocation hσ U).score θ)) =
      σ⁻¹^2 • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  change operatorMatrix p (fisherInformation (gaussianLocationScore θ σ hσ)) = _
  rw [gaussianLocationScore_fisher_all θ hσ, map_smul,
    show operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 from LinearMap.toMatrix_id _]

end RegularExperiment

theorem gaussianRegressionDensity_joint (p : ℕ) (σ : ℝ) :
    Measurable (fun z : E p × E p × E 1 => gaussianRegressionDensity σ z.1 z.2) := by
  apply (gaussianLocationDensity_joint 1 σ).comp
    (f := fun z : E p × E p × E 1 => (linearRegressionPredictor z.2.1 z.1, z.2.2))
  simp only [linearRegressionPredictor, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  fun_prop

include hσ in
theorem gaussianRegressionDensity_deriv (θ : E p) (z : E p × E 1) (b : E p) :
    HasLineDerivAt ℝ (fun x => (gaussianRegressionDensity σ x z : ℝ))
      ((gaussianRegressionDensity σ θ z : ℝ) * ⟪gaussianRegressionScoreValue σ θ z, b⟫) θ b := by
  rcases z with ⟨x,y⟩
  have h := (gaussianLocationPDF_hasFDerivAt (linearRegressionPredictor x θ) hσ y).comp
    θ (linearRegressionPredictor x).hasFDerivAt
  have he (v : E 1) : ⟪v, linearRegressionPredictor x b⟫ = ⟪v 0 • x, b⟫ := by
    rw [real_inner_smul_left]
    simp [PiLp.inner_apply, linearRegressionPredictor_apply, mul_comm]
  change HasLineDerivAt ℝ ((fun t => gaussianLocationPDF t σ y) ∘ linearRegressionPredictor x)
    (gaussianLocationPDF (linearRegressionPredictor x θ) σ y *
      ⟪gaussianRegressionScoreValue σ θ (x,y), b⟫) θ b
  rw [gaussianRegressionScoreValue_coordinate hσ, ← he]
  exact h.hasLineDerivAt b

variable (P : Measure (E p)) [IsProbabilityMeasure P] (hP : MemLp id 2 P)

/-- The matrix of raw second moments, including singular designs. -/
def designMoment : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => ∫ x, x i * x j ∂P

omit [IsProbabilityMeasure P] in
include hP in
theorem designMoment_posSemidef : (designMoment P).PosSemidef := by
  have h : designMoment P = operatorMatrix p (secondMoment id hP) := by
    ext i j
    rw [secondMoment_matrix_apply]
    rfl
  rw [h, operatorMatrix_posSemidef_iff]
  exact secondMoment_positiveSemidefinite _ _

namespace RegularExperiment

def gaussianRegression (U : Set (E p)) : RegularExperiment U (E p × E 1) where
  ref := gaussianRegressionReference P
  law := ⟨gaussianRegressionLaw P σ,
    measurable_of_density (ν := gaussianRegressionReference P) _ _
      (gaussianRegressionDensity_joint p σ) (fun _ => rfl)⟩
  markov := ⟨gaussianRegressionLaw_probability hσ P⟩
  score θ := ⟨gaussianRegressionScoreValue σ θ, gaussianRegressionScoreValue_memLp hσ P hP θ,
    gaussianRegressionScoreValue_centered hσ P hP θ⟩
  measurable_score := by unfold gaussianRegressionScoreValue; fun_prop
  density := gaussianRegressionDensity σ
  measurable_density := gaussianRegressionDensity_joint p σ
  withDensity _ := rfl
  deriv θ _ z b := gaussianRegressionDensity_deriv hσ θ z b

theorem gaussianRegression_fisher (U : Set (E p)) (θ) :
    operatorMatrix p (fisherInformation ((gaussianRegression hσ P hP U).score θ)) =
      σ⁻¹^2 • designMoment P := by
  ext i j
  rw [← secondMoment_score, secondMoment_matrix_apply, Matrix.smul_apply, smul_eq_mul]
  have h := (gaussianRegressionScoreValue_identDistrib hσ P θ).comp
    (show Measurable (fun v : E p => v i * v j) by fun_prop)
  refine h.integral_eq.trans ?_
  have he : (fun v : E p => v i * v j) ∘
      (fun z : E p × E 1 => (z.2 0 / σ^2) • z.1) =
      fun z => (z.1 i * z.1 j) * (gaussianRegressionAmplitude σ z.2)^2 := by
    funext z
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, gaussianRegressionAmplitude]
    ring
  rw [he]
  erw [integral_prod_mul (fun x : E p => x i * x j)
    (fun y => (gaussianRegressionAmplitude σ y)^2), gaussianRegressionAmplitude_secondMoment hσ, mul_comm]
  rfl

end RegularExperiment
end FormalDP
end
