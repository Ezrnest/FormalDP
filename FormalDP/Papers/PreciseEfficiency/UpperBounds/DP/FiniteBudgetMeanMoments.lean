import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMean

/-!
# Fourth moments of the actual finite-budget mean

Population-uniform moment control for the same mean release used in the
privacy and second-moment theorems. This controls subsequent projection errors.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X]

/-- Finite-sample fourth error moment of the actual release. -/
theorem dpFiniteBudgetMeanMechanism_fourthRisk_le
    (Φ : UnitDiameterStatistic X (E 1)) (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 4)) ≤
      8 * (ENNReal.ofReal (3 * (n : ℝ)⁻¹ ^ 2) +
        ENNReal.ofReal ((dpTau n ε δ)⁻¹ ^ 4) *
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).fourthMoment) := by
  rw [dpFiniteBudgetMeanMechanism_of_positive_scale Φ hn hε hδ hγ]
  simpa only [Nat.cast_one, one_pow, mul_one] using
    (dpFiniteBudgetNormalizedNoise ε δ hε hδ).empiricalMean_noise_fourthRisk_le
      (dpTau n ε δ)⁻¹ P Φ hn

/-- A finite normalized noise moment gives a population-uniform fourth risk
of order sigma to the fourth power. -/
theorem dpFiniteBudgetMeanMechanism_fourthRisk_le_sigma
    (Φ : UnitDiameterStatistic X (E 1)) (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {ε δ C : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) (hC : 0 ≤ C)
    (hN : (dpFiniteBudgetNormalizedNoise ε δ hε hδ).fourthMoment ≤ ENNReal.ofReal C) :
    mechanismRisk (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 4)) ≤
      ENNReal.ofReal (8 * (3 + C) * (dpSigmaSq n ε δ) ^ 2) := by
  apply (dpFiniteBudgetMeanMechanism_fourthRisk_le Φ P hn hε hδ hγ).trans
  have hn0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have ht0 : 0 ≤ (dpTau n ε δ)⁻¹ ^ 2 := sq_nonneg _
  have hsample : (n : ℝ)⁻¹ ^ 2 ≤ (dpSigmaSq n ε δ) ^ 2 := by
    unfold dpSigmaSq
    nlinarith [mul_nonneg hn0 ht0]
  have hnoise : (dpTau n ε δ)⁻¹ ^ 4 ≤ (dpSigmaSq n ε δ) ^ 2 := by
    unfold dpSigmaSq
    nlinarith [mul_nonneg hn0 ht0, sq_nonneg (n : ℝ)⁻¹]
  calc
    _ ≤ 8 * (ENNReal.ofReal (3 * (n : ℝ)⁻¹ ^ 2) +
        ENNReal.ofReal ((dpTau n ε δ)⁻¹ ^ 4) * ENNReal.ofReal C) :=
      mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hN))
    _ = ENNReal.ofReal (8 * (3 * (n : ℝ)⁻¹ ^ 2 + (dpTau n ε δ)⁻¹ ^ 4 * C)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8)]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hnoise hC])

/-- One constant controls the actual fourth risk for all populations and all
positive scales along an arbitrary interleaving of budget regimes. -/
theorem dpFiniteBudgetMeanMechanism_fourthRisk_uniformly_bounded
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 0 < n → dpGamma (ε n) (δ n) ≠ 0 →
      ∀ (Φ : UnitDiameterStatistic X (E 1)) (P : Measure X), IsProbabilityMeasure P →
        mechanismRisk (dpFiniteBudgetMeanMechanism Φ n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw P n) (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 4)) ≤
          ENNReal.ofReal (C * (dpSigmaSq n (ε n) (δ n)) ^ 2) := by
  obtain ⟨B, hB, hN⟩ := dpFiniteBudgetNormalizedNoise_fourthMoment_uniformly_bounded
    ε δ hε hδ hε0 hshare hκ hκ1
  refine ⟨8 * (3 + B.toReal), by positivity, ?_⟩
  intro n hn hγ Φ P hP
  letI := hP
  apply dpFiniteBudgetMeanMechanism_fourthRisk_le_sigma Φ P hn (hε n) (hδ n) hγ
    ENNReal.toReal_nonneg
  simpa only [ENNReal.ofReal_toReal hB] using hN n

end FormalDP
