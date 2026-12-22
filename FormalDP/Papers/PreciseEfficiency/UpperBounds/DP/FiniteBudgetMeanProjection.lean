import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMeanMoments
import FormalDP.Statistics.Decision.ProjectionRisk
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits

/-!
# Negligible interior projection error for the actual mean release

A fixed positive distance to the projection boundary and the actual uniform
fourth moments make projection negligible at the common DP risk scale.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X]

/-- Projection changes the actual mean risk by at most a fourth-moment bound
on the output divided by the squared distance to the boundary. -/
theorem dpFiniteBudgetMeanMechanism_projectionRisk_sub_le
    (Φ : UnitDiameterStatistic X (E 1)) (P : Measure X) [IsProbabilityMeasure P]
    (l r : ℝ) (hlr : l ≤ r) {d : ℝ} (hd : 0 < d)
    (hdl : d ≤ (∫ x, Φ.toFun x ∂P) 0 - l)
    (hdr : d ≤ r - (∫ x, Φ.toFun x ∂P) 0)
    (n : ℕ) {ε δ C : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h4 : mechanismRisk (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 4)) ≤ ENNReal.ofReal C) :
    |(mechanismRisk (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) (iidLaw P n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 2))).toReal -
      (mechanismRisk (dpFiniteBudgetProjectedMeanMechanism Φ l r hlr n ε δ hε hδ)
        (iidLaw P n) (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 2))).toReal| ≤
      C / d ^ 2 := by
  have he : scalarE1 ((∫ x, Φ.toFun x ∂P) 0) = ∫ x, Φ.toFun x ∂P := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [scalarE1, EuclideanSpace.basisFun_apply]
  have hθ : (∫ x, Φ.toFun x ∂P) 0 ∈ Set.Icc l r := by constructor <;> linarith
  have hh := scalarIntervalProjection_quadraticRisk_toReal_sub_le
    (iidOutputLaw (dpFiniteBudgetMeanMechanism Φ n ε δ hε hδ) P)
    l r hlr hθ hd hdl hdr (ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (by rw [he, ← mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)]; exact h4)
  rw [he, ENNReal.toReal_ofReal hC] at hh
  unfold dpFiniteBudgetProjectedMeanMechanism
  rw [mechanismRisk_postprocess _ _ _ _ _ (by fun_prop)]
  rw [mechanismRisk_iidOutputLaw _ _ _ (by fun_prop),
    mechanismRisk_iidOutputLaw _ _ _ ((show Measurable (fun z : E 1 =>
      ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 2)) by fun_prop).comp
        (scalarIntervalProjection_measurable l r hlr))]
  exact hh

/-- Along any budget interleaving, projection has vanishing normalized effect
for population means with a common interior margin. -/
theorem dpFiniteBudgetMeanMechanism_normalized_projectionRisk_sub_tendsto_zero
    (Φ : UnitDiameterStatistic X (E 1))
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)]
    (l r : ℝ) (hlr : l ≤ r) {d : ℝ} (hd : 0 < d)
    (hmargin : ∀ᶠ n in atTop,
      d ≤ (∫ x, Φ.toFun x ∂P n) 0 - l ∧ d ≤ r - (∫ x, Φ.toFun x ∂P n) 0)
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ *
      |(mechanismRisk (dpFiniteBudgetMeanMechanism Φ n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (P n) n) (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P n‖ ^ 2))).toReal -
        (mechanismRisk (dpFiniteBudgetProjectedMeanMechanism Φ l r hlr n
          (ε n) (δ n) (hε n) (hδ n)) (iidLaw (P n) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P n‖ ^ 2))).toReal|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, h4⟩ := dpFiniteBudgetMeanMechanism_fourthRisk_uniformly_bounded
    (X := X) ε δ hε hδ hε0 hshare hκ hκ1
  have hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
    filter_upwards [hτ.eventually_gt_atTop 0] with n hn hz
    simp [dpTau, hz] at hn
  have hb : ∀ᶠ n in atTop, (dpSigmaSq n (ε n) (δ n))⁻¹ *
      |(mechanismRisk (dpFiniteBudgetMeanMechanism Φ n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (P n) n) (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P n‖ ^ 2))).toReal -
        (mechanismRisk (dpFiniteBudgetProjectedMeanMechanism Φ l r hlr n
          (ε n) (δ n) (hε n) (hδ n)) (iidLaw (P n) n)
          (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P n‖ ^ 2))).toReal| ≤
        C * dpSigmaSq n (ε n) (δ n) / d ^ 2 := by
    filter_upwards [hmargin, hγ, eventually_gt_atTop (0 : ℕ)] with n hm hg hn
    have hs := dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hg
    have hh := dpFiniteBudgetMeanMechanism_projectionRisk_sub_le Φ (P n)
      l r hlr hd hm.1 hm.2 n (hε n) (hδ n)
      (show 0 ≤ C * dpSigmaSq n (ε n) (δ n) ^ 2 by positivity)
      (h4 n hn hg Φ (P n) inferInstance)
    have hm := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs.le)
    calc
      _ ≤ (dpSigmaSq n (ε n) (δ n))⁻¹ *
          (C * dpSigmaSq n (ε n) (δ n) ^ 2 / d ^ 2) := hm
      _ = ((dpSigmaSq n (ε n) (δ n))⁻¹ * dpSigmaSq n (ε n) (δ n)) *
          (C * dpSigmaSq n (ε n) (δ n) / d ^ 2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hs.ne', one_mul]
  have hz : Tendsto (fun n => C * dpSigmaSq n (ε n) (δ n) / d ^ 2) atTop (𝓝 0) := by
    simpa using ((dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ).const_mul C).div_const (d ^ 2)
  apply squeeze_zero' _ hb hz
  exact Filter.Eventually.of_forall (fun n => mul_nonneg (inv_nonneg.mpr (by
    unfold dpSigmaSq
    positivity)) (abs_nonneg _))

/-- Interior projection preserves the exact normalized risk limit of the actual release. -/
theorem dpFiniteBudgetProjectedMeanMechanism_normalized_squaredRisk_tendsto
    (Φ : UnitDiameterStatistic X (E 1))
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)] {V : ℝ}
    (hV : Tendsto (fun n => Matrix.trace (statisticCovarianceMatrix Φ (P n))) atTop (𝓝 V))
    (a b : ℝ) (hab : a ≤ b) {d : ℝ} (hd : 0 < d)
    (hmargin : ∀ᶠ n in atTop,
      d ≤ (∫ x, Φ.toFun x ∂P n) 0 - a ∧ d ≤ b - (∫ x, Φ.toFun x ∂P n) 0)
    (ε δ : ℕ → ℝ) {κ l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ * (mechanismRisk
      (dpFiniteBudgetProjectedMeanMechanism Φ a b hab n (ε n) (δ n) (hε n) (hδ n)) (iidLaw (P n) n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P n‖ ^ 2))).toReal) atTop
      (𝓝 ((l * V + scalarProfileMoment κ) / (1 + l))) := by
  have hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
    filter_upwards [hτ.eventually_gt_atTop 0] with n hn hz
    simp [dpTau, hz] at hn
  have hraw := dpFiniteBudgetMeanMechanism_normalized_squaredRisk_tendsto Φ P hV ε δ hε hδ hγ hε0 hshare hκ hκ1 hl
  apply hraw.congr_dist
  have hdiff := dpFiniteBudgetMeanMechanism_normalized_projectionRisk_sub_tendsto_zero
    Φ P a b hab hd hmargin ε δ hε hδ hε0 hshare hκ hκ1 hτ
  convert hdiff using 1
  funext n
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg]
  exact inv_nonneg.mpr (by unfold dpSigmaSq; positivity)

/-- Interior projection preserves the exact normalized risk limit of the actual release. -/
theorem dpFiniteBudgetProjectedMeanMechanism_normalized_squaredRisk_tendsto_sampling
    (Φ : UnitDiameterStatistic X (E 1))
    (P : ℕ → Measure X) [∀ n, IsProbabilityMeasure (P n)] {V : ℝ}
    (hV : Tendsto (fun n => Matrix.trace (statisticCovarianceMatrix Φ (P n))) atTop (𝓝 V))
    (a b : ℝ) (hab : a ≤ b) {d : ℝ} (hd : 0 < d)
    (hmargin : ∀ᶠ n in atTop,
      d ≤ (∫ x, Φ.toFun x ∂P n) 0 - a ∧ d ≤ b - (∫ x, Φ.toFun x ∂P n) 0)
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ * (mechanismRisk
      (dpFiniteBudgetProjectedMeanMechanism Φ a b hab n (ε n) (δ n) (hε n) (hδ n)) (iidLaw (P n) n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P n‖ ^ 2))).toReal) atTop (𝓝 V) := by
  have hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
    filter_upwards [hτ.eventually_gt_atTop 0] with n hn hz
    simp [dpTau, hz] at hn
  have hraw := dpFiniteBudgetMeanMechanism_normalized_squaredRisk_tendsto_sampling Φ P hV ε δ hε hδ hγ hε0 hshare hκ hκ1 hl
  apply hraw.congr_dist
  have hdiff := dpFiniteBudgetMeanMechanism_normalized_projectionRisk_sub_tendsto_zero
    Φ P a b hab hd hmargin ε δ hε hδ hε0 hshare hκ hκ1 hτ
  convert hdiff using 1
  funext n
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg]
  exact inv_nonneg.mpr (by unfold dpSigmaSq; positivity)

end FormalDP
