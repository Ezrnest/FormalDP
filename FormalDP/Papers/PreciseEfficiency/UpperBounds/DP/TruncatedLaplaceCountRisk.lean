import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountProfileRiskMoving
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceRisk
import FormalDP.Privacy.ProfileNoise
/-!
# Actual finite-budget truncated noise in the count experiment

The same additive mechanism is identified with a postprocessed scalar release
for privacy and with an independent count-plus-noise law for distribution and
quadratic risk limits. Budget shares include both endpoints; each finite budget
is positive. Uniform parameter-window attainment is a separate obligation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Actual positive-budget truncated noise added to moving counts has the
unbounded Gaussian-plus-noise risk limit in every share regime. -/
theorem dpTruncatedLaplaceCount_iidQuadraticRisk_tendsto
    (q : ℕ → CategoricalParameter 1) (q₀ : CategoricalParameter 1)
    (hq : Tendsto q atTop (𝓝 q₀))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E 1 →L[ℝ] E 1)
    (hA : ∀ t : E 1, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (W : E 1 →L[ℝ] E 1) (θ : E 1) (hW : PositiveSemidefinite W) :
    Tendsto (fun n => (mechanismRisk
      (normalizedCategoricalCountNoiseMechanism
        (dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n)) q n)
      (iidLaw (categoricalLaw (q n)) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((∫⁻ z, quadraticLoss W θ z ∂((stdGaussian (E 1)).map A).bind
        (dpTruncatedLaplaceLimitNoise κ hκ hκ1).noiseKernel).toReal)) := by
  obtain ⟨C, hC, hbound⟩ := dpTruncatedLaplaceNormalizedNoise_lintegral_norm_four_uniformly_bounded
    ε δ hεpos hδpos hε0 hshare hκ hκ1
  exact normalizedCategoricalCountNoiseMechanism_iidQuadraticRisk_tendsto
    q q₀ hq
    (fun n => dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n))
    (dpTruncatedLaplaceLimitNoise κ hκ hκ1)
    (dpTruncatedLaplaceNormalizedNoise_tendsto_limitNoise ε δ hεpos hδpos hε0 hshare hκ hκ1)
    C hC hbound (dpTruncatedLaplaceLimitNoise_fourthMoment_ne_top κ hκ hκ1) A hA W θ hW


/-- Numerical calibration certifies privacy of the same count-plus-noise
mechanism used in the output and quadratic-risk limits. -/
theorem dpTruncatedLaplaceCount_isApproxDP_of_numeric_calibration
    (q : ℕ → CategoricalParameter 1) (n : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hcal : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt 2 ≤
      dpGamma ε δ * min (dpTruncatedLaplaceRadius ε δ) 1) :
    IsApproxDP (normalizedCategoricalCountNoiseMechanism
      (dpTruncatedLaplaceNormalizedNoise ε δ hε hδ) q n) ε δ := by
  let f : Dataset (Option (Fin 1)) n → ℝ :=
    fun S => normalizedCategoricalCountVectorVarying q n S 0
  have hf : Measurable f := measurable_of_countable _
  have hid : (fun S => scalarE1 (f S)) = normalizedCategoricalCountVectorVarying q n := by
    funext S
    apply PiLp.ext
    intro i
    fin_cases i
    simp [f, scalarE1, EuclideanSpace.basisFun_apply]
  have hsens : ∀ S T, Adjacent S T → |f S - f T| ≤
      dpGamma ε δ * min (dpTruncatedLaplaceRadius ε δ) 1 := by
    intro S T hST
    have hcoord := PiLp.norm_apply_le
      (normalizedCategoricalCountVectorVarying q n S -
        normalizedCategoricalCountVectorVarying q n T) 0
    have hh : |f S - f T| ≤ dist (normalizedCategoricalCountVectorVarying q n S)
        (normalizedCategoricalCountVectorVarying q n T) := by
      simpa [f, dist_eq_norm, Real.norm_eq_abs] using hcoord
    exact hh.trans ((normalizedCategoricalCountVectorVarying_adjacent_dist_le q n S T hST).trans hcal)
  have h := dpTruncatedLaplaceNormalizedNoise_isApproxDP_of_sensitivity hε hδ f hf hsens
  simpa only [hid, normalizedCategoricalCountNoiseMechanism] using h

/-- The actual iid output distribution also converges for the finite-budget
family; its limit uses the same regime noise as the quadratic risk. -/
theorem dpTruncatedLaplaceCount_iidOutputLaw_tendsto
    (q : ℕ → CategoricalParameter 1) (q₀ : CategoricalParameter 1)
    (hq : Tendsto q atTop (𝓝 q₀))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E 1 →L[ℝ] E 1)
    (hA : ∀ t : E 1, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫) :
    Tendsto (β := ProbabilityMeasure (E 1))
      (fun n => (⟨iidOutputLaw (normalizedCategoricalCountNoiseMechanism
        (dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n)) q n)
        (categoricalLaw (q n)), by infer_instance⟩ : ProbabilityMeasure (E 1))) atTop
      (@nhds (ProbabilityMeasure (E 1)) ProbabilityMeasure.instTopologicalSpace
        (additiveNoiseBindProbabilityMeasure
          (⟨(stdGaussian (E 1)).map A, (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩)
          (centeredNoiseProbabilityMeasure (dpTruncatedLaplaceLimitNoise κ hκ hκ1)))) := by
  exact normalizedCategoricalCountNoiseMechanism_iidOutputLaw_tendsto q q₀ hq
    (fun n => dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n))
    (dpTruncatedLaplaceLimitNoise κ hκ hκ1)
    (dpTruncatedLaplaceNormalizedNoise_tendsto_limitNoise ε δ hεpos hδpos hε0 hshare hκ hκ1)
    A hA

end FormalDP
