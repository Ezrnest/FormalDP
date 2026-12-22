import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceEndpoint
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.UniformRisk
import FormalDP.PrivateStatistics.Risk.ScalarProfileConstant

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / ScalarProfileLimit

The budget-specific moment limits use the same scalar profile constant as the
endpoint and interior kernel interfaces.  These wrappers only identify the
already proved limits with `scalarProfileMoment`; they do not assert profile
minimax optimality.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

theorem dpTruncatedLaplace_scaled_secondMoment_tendsto_scalarProfileMoment
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ᶠ n in atTop, 0 < ε n)
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκpos : 0 < κ) (hκlt : κ < 1) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n))))
      atTop (𝓝 (scalarProfileMoment κ)) := by
  have h := dpTruncatedLaplace_scaled_secondMoment_tendsto
    ε δ hεpos hδpos hε0 hδ0 hshare hκpos hκlt
  simpa [scalarProfileMoment, scalarProfileInteriorThreshold,
    (ne_of_gt hκpos), (ne_of_lt hκlt)] using h

theorem dpTruncatedLaplace_constant_risk_scaled_tendsto_scalarProfileMoment
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n)
    (hδpos : ∀ n, 0 < δ n)
    (hLpos : ∀ n, 0 < dpTruncatedLaplaceRadius (ε n) (δ n))
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκpos : 0 < κ) (hκlt : κ < 1) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (mechanismRisk
          (truncatedLaplaceRelease (fun _ : Dataset X m => θ)
            measurable_const (ε n)
            (dpTruncatedLaplaceRadius (ε n) (δ n))
            (hεpos n) (hLpos n)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal)
      atTop (𝓝 (scalarProfileMoment κ)) := by
  have h := dpTruncatedLaplace_constant_risk_scaled_secondMoment_tendsto
    P θ ε δ hεpos hδpos hLpos hε0 hδ0 hshare hκpos hκlt
  simpa [scalarProfileMoment, scalarProfileInteriorThreshold,
    (ne_of_gt hκpos), (ne_of_lt hκlt)] using h

theorem dpTruncatedLaplace_scaled_secondMoment_tendsto_scalarProfileMoment_one
    (κ γ L : ℕ → ℝ)
    (hκpos : ∀ᶠ n in atTop, 0 < κ n)
    (hγne : ∀ᶠ n in atTop, γ n ≠ 0)
    (hLpos : ∀ᶠ n in atTop, 0 < L n)
    (hprod : Tendsto (fun n => κ n * L n) atTop atTop)
    (hratio : Tendsto (fun n => κ n / γ n) atTop (𝓝 1)) :
    Tendsto
      (fun n => (γ n) ^ 2 *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κ n) (L n)))
      atTop (𝓝 (scalarProfileMoment 1)) := by
  have h := dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_product_atTop
    κ γ L hκpos hγne hLpos hprod hratio
  simpa using h

theorem uniformRelease_constant_normalizedRisk_tendsto_scalarProfileMoment_zero
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) :
    Tendsto
      (fun k => (dpGamma 0 (δ k)) ^ 2 *
        (mechanismRisk
          (uniformRelease (fun _ : Dataset X m => θ) measurable_const
            (1 / δ k)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal)
      atTop (𝓝 (scalarProfileMoment 0)) := by
  simpa using uniformRelease_constant_normalizedRisk_tendsto P θ δ hδ

end FormalDP
