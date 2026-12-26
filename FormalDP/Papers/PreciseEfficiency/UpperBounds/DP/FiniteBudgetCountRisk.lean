import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetRelease
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetNoise
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceCountRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.UniformEndpointNoise
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.LaplaceEndpointNoise

/-!
# Count releases for all nonnegative finite budgets

The doubly zero budget replaces the entire release by a fixed output. All
positive-total-budget releases use the actual normalized finite-budget noise.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP

/-- Actual count release with the data-independent convention at the doubly
zero budget in the finite-budget noise construction. -/
def dpFiniteBudgetCountMechanism (q : ℕ → CategoricalParameter 1) (n : ℕ)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    Mechanism (Option (Fin 1)) (E 1) n :=
  if dpGamma ε δ = 0 then Mechanism.deterministic (fun _ => 0) measurable_const
  else normalizedCategoricalCountNoiseMechanism
    (dpFiniteBudgetNormalizedNoise ε δ hε hδ) q n

theorem dpFiniteBudgetCountMechanism_of_gamma_ne_zero
    (q : ℕ → CategoricalParameter 1) (n : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    dpFiniteBudgetCountMechanism q n ε δ hε hδ =
      normalizedCategoricalCountNoiseMechanism
        (dpFiniteBudgetNormalizedNoise ε δ hε hδ) q n := by
  simp [dpFiniteBudgetCountMechanism, hγ]

/-- The zero-budget branch is genuinely private because its entire output is
constant; no nonconstant query is released with a degenerate noise law. -/
theorem dpFiniteBudgetCountMechanism_zero_isApproxDP
    (q : ℕ → CategoricalParameter 1) (n : ℕ) :
    IsApproxDP (dpFiniteBudgetCountMechanism q n 0 0 le_rfl le_rfl) 0 0 := by
  simpa [dpFiniteBudgetCountMechanism, dpGamma] using
    (isApproxDP_constant (X := Option (Fin 1)) (n := n) (0 : E 1) 0 0 le_rfl le_rfl)

/-- Numerical calibration certifies the actual count release in every branch,
including the constant release when both budgets vanish. -/
theorem dpFiniteBudgetCountMechanism_isApproxDP_of_numeric_calibration
    (q : ℕ → CategoricalParameter 1) (n : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : dpGamma ε δ ≠ 0 → (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt 2 ≤
      dpFiniteBudgetSensitivity ε δ) :
    IsApproxDP (dpFiniteBudgetCountMechanism q n ε δ hε hδ) ε δ := by
  by_cases hγ : dpGamma ε δ = 0
  · simp only [dpFiniteBudgetCountMechanism, ite_eq_left hγ]
    exact isApproxDP_constant 0 ε δ hε hδ
  rw [dpFiniteBudgetCountMechanism_of_gamma_ne_zero q n hε hδ hγ]
  let f : Dataset (Option (Fin 1)) n → ℝ :=
    fun S => normalizedCategoricalCountVectorVarying q n S 0
  have hf : Measurable f := measurable_of_countable _
  have hid : (fun S => scalarE1 (f S)) = normalizedCategoricalCountVectorVarying q n := by
    funext S
    apply PiLp.ext
    intro i
    fin_cases i
    simp [f, scalarE1, EuclideanSpace.basisFun_apply]
  have hsens : ∀ S T, Adjacent S T → |f S - f T| ≤ dpFiniteBudgetSensitivity ε δ := by
    intro S T hST
    have hcoord := PiLp.norm_apply_le
      (normalizedCategoricalCountVectorVarying q n S -
        normalizedCategoricalCountVectorVarying q n T) 0
    have hh : |f S - f T| ≤ dist (normalizedCategoricalCountVectorVarying q n S)
        (normalizedCategoricalCountVectorVarying q n T) := by
      simpa [f, dist_eq_norm, Real.norm_eq_abs] using hcoord
    exact hh.trans ((normalizedCategoricalCountVectorVarying_adjacent_dist_le q n S T hST).trans
      (hcal hγ))
  have h := dpFiniteBudgetNormalizedNoise_isApproxDP_of_sensitivity hε hδ hγ f hf hsens
  simpa only [hid, normalizedCategoricalCountNoiseMechanism] using h

/-! ## Totalized output and risk limits -/

/-- The actual all-budget count release has the same iid output-law limit as
the normalized additive-noise release.  The finite doubly-zero prefix is
absorbed by eventual equality of the mechanisms. -/
theorem dpFiniteBudgetCountMechanism_iidOutputLaw_tendsto
    (q : ℕ → CategoricalParameter 1) (q₀ : CategoricalParameter 1)
    (hq : Tendsto q atTop (𝓝 q₀))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E 1 →L[ℝ] E 1)
    (hA : ∀ t : E 1, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫) :
    Tendsto (β := ProbabilityMeasure (E 1))
      (fun n => (⟨iidOutputLaw
        (dpFiniteBudgetCountMechanism q n (ε n) (δ n) (hε n) (hδ n))
        (categoricalLaw (q n)), by infer_instance⟩ : ProbabilityMeasure (E 1))) atTop
      (@nhds (ProbabilityMeasure (E 1)) ProbabilityMeasure.instTopologicalSpace
        (additiveNoiseBindProbabilityMeasure
          (⟨(stdGaussian (E 1)).map A,
            (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩)
          (centeredNoiseProbabilityMeasure
            (dpTruncatedLaplaceLimitNoise κ hκ hκ1)))) := by
  have hN := dpFiniteBudgetNormalizedNoise_tendsto_of_eventually_gamma_ne_zero
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  have h := normalizedCategoricalCountNoiseMechanism_iidOutputLaw_tendsto
    q q₀ hq
    (fun n => dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n))
    (dpTruncatedLaplaceLimitNoise κ hκ hκ1) hN A hA
  apply h.congr'
  filter_upwards [hγ] with n hγn
  apply Subtype.ext
  rw [dpFiniteBudgetCountMechanism_of_gamma_ne_zero q n (hε n) (hδ n) hγn]

/-- The actual all-budget count release has the normalized Gaussian-plus-noise
quadratic-risk limit.  The finite doubly-zero prefix does not affect the
limit, while the uniform fourth-moment theorem controls all indices. -/
theorem dpFiniteBudgetCountMechanism_iidQuadraticRisk_tendsto
    (q : ℕ → CategoricalParameter 1) (q₀ : CategoricalParameter 1)
    (hq : Tendsto q atTop (𝓝 q₀))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (A : E 1 →L[ℝ] E 1)
    (hA : ∀ t : E 1, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (W : E 1 →L[ℝ] E 1) (θ : E 1) (hW : PositiveSemidefinite W) :
    Tendsto (fun n => (mechanismRisk
      (dpFiniteBudgetCountMechanism q n (ε n) (δ n) (hε n) (hδ n))
      (iidLaw (categoricalLaw (q n)) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((∫⁻ z, quadraticLoss W θ z ∂
        ((stdGaussian (E 1)).map A).bind
          (dpTruncatedLaplaceLimitNoise κ hκ hκ1).noiseKernel).toReal)) := by
  obtain ⟨C, hC, hbound⟩ := dpFiniteBudgetNormalizedNoise_fourthMoment_uniformly_bounded
    ε δ hε hδ hε0 hshare hκ hκ1
  have hN := dpFiniteBudgetNormalizedNoise_tendsto_of_eventually_gamma_ne_zero
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  have h := normalizedCategoricalCountNoiseMechanism_iidQuadraticRisk_tendsto
    q q₀ hq
    (fun n => dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n))
    (dpTruncatedLaplaceLimitNoise κ hκ hκ1) hN C hC hbound
    (dpTruncatedLaplaceLimitNoise_fourthMoment_ne_top κ hκ hκ1) A hA W θ hW
  apply h.congr'
  filter_upwards [hγ] with n hγn
  rw [dpFiniteBudgetCountMechanism_of_gamma_ne_zero q n (hε n) (hδ n) hγn]

/-- The output-law limit is automatic under the manuscript's diverging
privacy scale, since `τₙ → ∞` eventually excludes the doubly-zero branch. -/
theorem dpFiniteBudgetCountMechanism_iidOutputLaw_tendsto_of_tau_atTop
    (q : ℕ → CategoricalParameter 1) (q₀ : CategoricalParameter 1)
    (hq : Tendsto q atTop (𝓝 q₀))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (A : E 1 →L[ℝ] E 1)
    (hA : ∀ t : E 1, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫) :
    Tendsto (β := ProbabilityMeasure (E 1))
      (fun n => (⟨iidOutputLaw
        (dpFiniteBudgetCountMechanism q n (ε n) (δ n) (hε n) (hδ n))
        (categoricalLaw (q n)), by infer_instance⟩ : ProbabilityMeasure (E 1))) atTop
      (@nhds (ProbabilityMeasure (E 1)) ProbabilityMeasure.instTopologicalSpace
        (additiveNoiseBindProbabilityMeasure
          (⟨(stdGaussian (E 1)).map A,
            (Measure.isProbabilityMeasure_map_iff A.measurable.aemeasurable).mpr inferInstance⟩)
          (centeredNoiseProbabilityMeasure
            (dpTruncatedLaplaceLimitNoise κ hκ hκ1)))) := by
  exact dpFiniteBudgetCountMechanism_iidOutputLaw_tendsto q q₀ hq ε δ hε hδ
    (dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ)
    hε0 hshare hκ hκ1 A hA

/-- The quadratic-risk limit is automatic under the manuscript's diverging
privacy scale, including a finite prefix of doubly-zero releases. -/
theorem dpFiniteBudgetCountMechanism_iidQuadraticRisk_tendsto_of_tau_atTop
    (q : ℕ → CategoricalParameter 1) (q₀ : CategoricalParameter 1)
    (hq : Tendsto q atTop (𝓝 q₀))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (A : E 1 →L[ℝ] E 1)
    (hA : ∀ t : E 1, ‖A.adjoint t‖ ^ 2 =
      ⟪t, categoricalCountCovarianceOperator q₀ t⟫)
    (W : E 1 →L[ℝ] E 1) (θ : E 1) (hW : PositiveSemidefinite W) :
    Tendsto (fun n => (mechanismRisk
      (dpFiniteBudgetCountMechanism q n (ε n) (δ n) (hε n) (hδ n))
      (iidLaw (categoricalLaw (q n)) n) (quadraticLoss W θ)).toReal) atTop
      (𝓝 ((∫⁻ z, quadraticLoss W θ z ∂
        ((stdGaussian (E 1)).map A).bind
          (dpTruncatedLaplaceLimitNoise κ hκ hκ1).noiseKernel).toReal)) := by
  exact dpFiniteBudgetCountMechanism_iidQuadraticRisk_tendsto q q₀ hq ε δ hε hδ
    (dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ)
    hε0 hshare hκ hκ1 A hA W θ hW

end FormalDP
