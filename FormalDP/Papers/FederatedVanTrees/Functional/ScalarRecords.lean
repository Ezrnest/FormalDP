import FormalDP.PrivateStatistics.PublicMinimax
import FormalDP.Statistics.Models.ScalarObservation
import FormalDP.Papers.FederatedVanTrees.Regression.TargetRegression
import FormalDP.Papers.FederatedVanTrees.Regression.SobolevRegression
import FormalDP.Papers.FederatedVanTrees.Functional.IndependentCurves
import FormalDP.Papers.FederatedVanTrees.Functional.GridObstruction

/-!
# Regression and curve bounds on real-valued records

Use the real responses of Section IV and allow the original protocol to
release any public observation. The common grid remains in the record.
For each curve one replacement changes the entire vector of pairs.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open scoped Matrix Resolution
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {p r k : ℕ}

namespace FedGaussian
variable (P : (i : ι) → Fin (n i) → Measure (E p)) [∀ i j, IsProbabilityMeasure (P i j)]
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
include hρ hσ

/-- IV.2, IV.4 and any target of the regression experiment. -/
theorem regression_eq_real {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] (U : Set (E p)) (ψ : E p → Y) :
    federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ U (regressionLaw P σ) ψ =
      publicMinimaxRisk (D := fun i (_ : Fin (n i)) => E p × ℝ) ρ U
        (fun θ i => Measure.pi fun j =>
          ScalarObservation.regression (P i j) (σ i) (fun x => ⟪x,θ⟫)) ψ :=
  federatedMinimaxRisk_encode_product (X := fun _ => E p × E 1)
    (D := fun i (_ : Fin (n i)) => E p × ℝ) U ψ hρ
    (fun θ i j => gaussianRegressionLaw (P i j) (σ i) θ)
    (fun θ i j => ScalarObservation.regression (P i j) (σ i) (fun x => ⟪x,θ⟫))
    (fun _ _ => ScalarObservation.pair (E p))
    (fun θ _ i j => gaussianRegressionLaw_probability (hσ i) (P i j) θ)
    (fun θ _ i j => ScalarObservation.linear_map (P i j) (hσ i) θ)

/-- IV.5 with ambient estimates and the projected loss. -/
theorem projected_eq_real (U : Set (E p)) (L : E r →L[ℝ] E p)
    (hL : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = 1) :
    projectedMinimaxRisk (X := fun _ => E p × E 1) n ρ U (regressionLaw P σ) L.adjoint =
      publicMinimaxRisk (D := fun i (_ : Fin (n i)) => E p × ℝ) ρ U
        (fun θ i => Measure.pi fun j =>
          ScalarObservation.regression (P i j) (σ i) (fun x => ⟪x,θ⟫)) L.adjoint :=
  (projectedMinimaxRisk_eq _ _ _ _ L hL).trans (regression_eq_real hρ P hσ U L.adjoint)

end FedGaussian

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Set (RegressionFunction μ))
include hρ

namespace SobolevRegression

/-- IV.8 with independent design laws allowed to vary across records. -/
theorem recordMinimax_eq_real (Q : (i : ι) → Fin (n i) → Measure X)
    [∀ i j, IsProbabilityMeasure (Q i j)] (σ : ℝ) :
    recordMinimax n ρ Q σ S =
      publicMinimaxRisk (D := fun i (_ : Fin (n i)) => X × ℝ) ρ S
        (fun f i => Measure.pi fun j => ScalarObservation.regression (Q i j) σ f.eval)
        (fun f => f.toLp) :=
  federatedMinimaxRisk_encode_product (X := fun _ => X × E 1)
    (D := fun i (_ : Fin (n i)) => X × ℝ) S (fun f => f.toLp) hρ
    (fun f i j => FeatureRegression.law (Q i j) σ f.eval)
    (fun f i j => ScalarObservation.regression (Q i j) σ f.eval)
    (fun _ _ => ScalarObservation.pair X)
    (fun f _ _ _ =>
      (Measure.isProbabilityMeasure_map_iff (FeatureRegression.observe_measurable f.measurable).aemeasurable).mpr inferInstance)
    (fun f _ i j => ScalarObservation.regression_map (Q i j) σ f.measurable)

end SobolevRegression
end

namespace CurveRates
open RandomCurve
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : Set (RegressionFunction μ))
include hρ

/-- Private location-response records in the spatial L² model. -/
theorem independentRiskOn_eq_real (B : ℝ) (Q : ι → Measure X) [∀ i, IsProbabilityMeasure (Q i)]
    (k : ι → ℕ) :
    independentRiskOn S B Q k n ρ =
      publicMinimaxRisk (D := fun i (_ : Fin (n i)) => Dataset (X × ℝ) (k i)) ρ
        (admissible S B) (fun P i => iidLaw (ScalarObservation.independent P (Q i) (k i)) (n i))
        (fun P => P.mean.toLp) :=
  federatedMinimaxRisk_encode_product (X := fun i => Dataset (X × E 1) (k i))
    (D := fun i (_ : Fin (n i)) => Dataset (X × ℝ) (k i)) (admissible S B)
    (fun P => P.mean.toLp) hρ (fun P i _ => P.independent (Q i) (k i))
    (fun P i _ => ScalarObservation.independent P (Q i) (k i))
    (fun i _ => ScalarObservation.curve X (k i)) (fun _ _ _ _ => inferInstance)
    (fun P _ i _ => ScalarObservation.independent_map P (Q i) (k i))

/-- The spatial L² model gives the same value with or without the fixed locations.
A decoder that discards locations is defined even away from the grid. -/
theorem commonRiskOn_eq_real (B : ℝ) (t : Fin k → X) :
    commonRiskOn S B t n ρ =
      publicMinimaxRisk (D := fun i (_ : Fin (n i)) => Dataset (X × ℝ) k) ρ
        (admissible S B) (fun P i => iidLaw (ScalarObservation.common P t) (n i))
        (fun P => P.mean.toLp) :=
  federatedMinimaxRisk_encode_product (X := fun _ => Dataset (E 1) k)
    (D := fun i (_ : Fin (n i)) => Dataset (X × ℝ) k) (admissible S B)
    (fun P => P.mean.toLp) hρ (fun P _ _ => P.common t) (fun P _ _ => ScalarObservation.common P t)
    (fun _ _ => ScalarObservation.grid t) (fun _ _ _ _ => inferInstance)
    (fun P _ _ _ => ScalarObservation.common_map P t)

end CurveRates
end FormalDP
end
