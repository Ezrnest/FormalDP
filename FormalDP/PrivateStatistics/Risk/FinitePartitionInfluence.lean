import FormalDP.Statistics.Experiments.FinitePartitionInfluence
import FormalDP.PrivateStatistics.Risk.ProfileNoise

/-!
# Actual finite-partition influence releases

The finite-sample three-term identity in `lem:influence-estimator-attainment`
and `eq:finite-alphabet-risk-decomposition`. The query, iid sample law, and
independent centered noise are actual objects. Privacy calibration and the
manuscript's asymptotic budget scales are supplied in the paper layer.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace Matrix
namespace FormalDP

attribute [local instance] Classical.propDecidable

variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {P : Measure X} {p m : ℕ}

/-- Release the actual empirical influence, scaled by c, with independent
noise scaled by r. This definition alone makes no privacy claim. -/
def finitePartitionInfluenceRelease (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (n : ℕ)
    (N : FiniteDimensionalCenteredNoise m) (c r : ℝ) : EstimatorKernel X n m :=
  (N.scaledNoise r).mechanism (fun S => c • finitePartitionEmpiricalInfluence s f J n S)
    ((finitePartitionEmpiricalInfluence_measurable s f hf J n).const_smul c)

/-- The release is exactly the manuscript's centered-count readout on every
dataset, not merely almost everywhere under the reference law. -/
theorem finitePartitionInfluenceRelease_kernel_centered_counts [IsProbabilityMeasure P]
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ b, P (f ⁻¹' {b}) ≠ 0)
    (n : ℕ) (N : FiniteDimensionalCenteredNoise m) (c r : ℝ) (S : Dataset X n) :
    (finitePartitionInfluenceRelease s f hf J n N c r).kernel S =
      (N.scaledNoise r).translatedLaw ((c * (n : ℝ)⁻¹) • WithLp.toLp 2
        (finitePartitionReadout s f J *ᵥ
          (fun b => (datasetCounts (fun i => f (S i)) b : ℝ) - n * P.real (f ⁻¹' {b})))) := by
  rw [finitePartitionInfluenceRelease, FiniteDimensionalCenteredNoise.mechanism_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply]
  rw [finitePartitionEmpiricalInfluence_eq_readout s f hf J hp, smul_smul]

/-- Exact weighted risk under every alternative law. The covariance uses
that law's cell probabilities, not the reference probabilities used to
choose the readout. Singular weights, rank-deficient targets, and zero
output dimension are retained. -/
theorem finitePartitionInfluenceRelease_risk (s : Score P p) (f : X → C)
    (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (Q : Measure X) [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n)
    (N : FiniteDimensionalCenteredNoise m) (c r : ℝ)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let T := finitePartitionReadout s f J
    let π := fun b => Q.real (f ⁻¹' {b})
    mechanismRisk (finitePartitionInfluenceRelease s f hf J n N c r)
        (iidLaw Q n) (quadraticLoss W a) =
      ENNReal.ofReal (c ^ 2 * (n : ℝ)⁻¹ *
          Matrix.trace (operatorMatrix m W * (T *
            (Matrix.diagonal π - Matrix.vecMulVec π π) * T.transpose)) +
        r ^ 2 * N.weightedSecondMoment W +
        ⟪a - c • WithLp.toLp 2 (T *ᵥ π), W (a - c • WithLp.toLp 2 (T *ᵥ π))⟫) := by
  classical
  dsimp only
  rw [finitePartitionInfluenceRelease,
    N.mechanismRisk_scaled_noise_quadratic_of_mean W hW (iidLaw Q n)
      (finitePartitionEmpiricalInfluence s f J n)
      (finitePartitionEmpiricalInfluence_measurable s f hf J n)
      (finitePartitionEmpiricalInfluence_memLp s f hf J Q n 2)
      (∫ x, finitePartitionInfluence s f J x ∂Q)
      (finitePartitionEmpiricalInfluence_integral s f hf J Q hn)]
  rw [finitePartitionEmpiricalInfluence_covariance s f hf J Q hn,
    Matrix.mul_smul, Matrix.trace_smul]
  have hmean : (∫ x, finitePartitionInfluence s f J x ∂Q) =
      WithLp.toLp 2 (finitePartitionReadout s f J *ᵥ (fun b => Q.real (f ⁻¹' {b}))) :=
    WithLp.ofLp_injective 2 (finitePartitionInfluence_integral s f hf J Q)
  rw [hmean]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- The risk of the original centered-count query. Centering at the reference
law contributes no readout term, because Tπ₀ = 0. -/
theorem finitePartitionInfluenceRelease_risk_centered_counts [IsProbabilityMeasure P]
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ b, P (f ⁻¹' {b}) ≠ 0)
    (Q : Measure X) [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n)
    (N : FiniteDimensionalCenteredNoise m) (c r : ℝ)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let T := finitePartitionReadout s f J
    let π := fun b => Q.real (f ⁻¹' {b})
    let π₀ := fun b => P.real (f ⁻¹' {b})
    mechanismRisk (finitePartitionInfluenceRelease s f hf J n N c r)
        (iidLaw Q n) (quadraticLoss W a) =
      ENNReal.ofReal (c ^ 2 * (n : ℝ)⁻¹ *
          Matrix.trace (operatorMatrix m W * (T *
            (Matrix.diagonal π - Matrix.vecMulVec π π) * T.transpose)) +
        r ^ 2 * N.weightedSecondMoment W +
        ⟪a - c • WithLp.toLp 2 (T *ᵥ (π - π₀)),
          W (a - c • WithLp.toLp 2 (T *ᵥ (π - π₀)))⟫) := by
  dsimp only
  rw [Matrix.mulVec_sub, finitePartitionReadout_centered s f hf J hp, sub_zero]
  exact finitePartitionInfluenceRelease_risk s f hf J Q hn N c r W hW a

/-- At the reference law the three terms reduce to inverse Fisher sampling
energy, actual noise energy, and the target displacement. -/
theorem finitePartitionInfluenceRelease_risk_center [IsProbabilityMeasure P]
    (s : Score P p) (f : X → C) (hf : Measurable f)
    (J : Matrix (Fin m) (Fin p) ℝ) (hp : ∀ b, P (f ⁻¹' {b}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef) {n : ℕ} (hn : 0 < n)
    (N : FiniteDimensionalCenteredNoise m) (c r : ℝ)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    mechanismRisk (finitePartitionInfluenceRelease s f hf J n N c r)
        (iidLaw P n) (quadraticLoss W a) =
      ENNReal.ofReal (c ^ 2 * (n : ℝ)⁻¹ *
          Matrix.trace (operatorMatrix m W *
            (J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose)) +
        r ^ 2 * N.weightedSecondMoment W + ⟪a, W a⟫) := by
  rw [finitePartitionInfluenceRelease_risk s f hf J P hn N c r W hW a]
  rw [finitePartitionReadout_covariance s f hf J hp hI,
    finitePartitionReadout_centered s f hf J hp]
  simp

end FormalDP
