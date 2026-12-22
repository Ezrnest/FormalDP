import FormalDP.Papers.PreciseEfficiency.UpperBounds.MomentInverse
import FormalDP.PrivateStatistics.Risk.Comparison
import FormalDP.Analysis.Asymptotics
import FormalDP.Papers.PreciseEfficiency.Setup.Scales
import FormalDP.Papers.PreciseEfficiency.Geometry.Optimization

/-!
# Papers / PreciseEfficiency / UpperBounds / Local

Maximal-risk bounds on shrinking windows give local minimax upper bounds.
-/

section

/-! Extended maximal-risk and minimax upper bounds for shrinking parameter windows.
This retains the actual supremum and the infimum over globally private kernels. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The diagonal sequence attains the upper bound for the actual extended maximal risk. -/
theorem exists_private_maxRisk_limsup
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (A : ℕ → Set U) (ρ : ℕ → ℝ)
    (hA : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n, t ∈ V)
    (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    ∃ K : (n : ℕ) → EstimatorKernel X n p,
      (∀ n, 0 < ρ n → IsZCDP (K n) (ρ n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hm : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm) ∧
      limsup (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) (((n : ℝ) * Real.sqrt (ρ n)) ^ 2))⁻¹) *
        worstCaseQuadraticRisk (fun t : U => μ.withDensity (fun x => M.density t.val x))
          Subtype.val (K n) W (A n)) atTop ≤
        unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ := by
  obtain ⟨K, hp, hrep, hf, hu⟩ := M.exists_private_diagonal_uniformRisk hC1 θ₀ W hW hβ hI
    A ρ hA hρ hs hshare
  refine ⟨K, hp, hrep, ?_⟩
  have hpos : ∀ᶠ n : ℕ in atTop,
      0 < commonVarianceScale (n : ℝ) (((n : ℝ) * Real.sqrt (ρ n)) ^ 2) := by
    filter_upwards [hρ, eventually_gt_atTop 0] with n hn hn0
    apply commonVarianceScale_pos <;> positivity
  have hb := normalized_iSup_limsup_le_of_uniform
    (fun n (t : U) => quadraticRisk (K n)
      (iidLaw (μ.withDensity (fun x => M.density t.val x)) n) W t.val) A
    (fun n : ℕ => commonVarianceScale (n : ℝ) (((n : ℝ) * Real.sqrt (ρ n)) ^ 2))
    (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ).toReal hf hpos hu
  rw [ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top (M.score θ₀)
    ((operatorMatrix_posSemidef_iff W).mpr hW) hβ hI)] at hb
  exact hb

/-- Taking the private infimum preserves the attainable extended limsup upper bound. -/
theorem privateMinimax_limsup_upper
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (A : ℕ → Set U) (ρ : ℕ → ℝ)
    (hA : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n, t ∈ V)
    (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    limsup (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) (((n : ℝ) * Real.sqrt (ρ n)) ^ 2))⁻¹) *
      privateMinimaxRisk (fun t : U => μ.withDensity (fun x => M.density t.val x))
        Subtype.val n (ρ n) W (A n)) atTop ≤
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ := by
  obtain ⟨K, hp, _, hu⟩ := M.exists_private_maxRisk_limsup hC1 θ₀ W hW hβ hI
    A ρ hA hρ hs hshare
  apply le_trans (limsup_le_limsup ?_) hu
  filter_upwards [hρ] with n hn
  exact mul_le_mul_right (privateMinimaxRisk_le _ _ (K n) (hp n hn) W (A n)) _
end FormalDP.DQMDensityModel
end

end

section

/-! The manuscript's unified budget regime and affine local windows.
No moment bounds, covariance continuity or window certificates are inputs here. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP
variable {p : ℕ}

namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Actual moment-inverse estimators attain the unified upper constant on the
manuscript's local windows, with privacy at every sample size. -/
theorem exists_unifiedLocal_private_upper
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (ρ R : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β))
    (hradius : Tendsto (fun n : ℕ => R n * Real.sqrt
      (commonVarianceScale (n : ℝ) ((n : ℝ) ^ 2 * ρ n))) atTop (𝓝 0)) :
    ∃ K : (n : ℕ) → EstimatorKernel X n p,
      (∀ n, IsZCDP (K n) (ρ n)) ∧
      (∀ n, ∃ (Φ : UnitDiameterStatistic X (E p)) (F : E p → E p) (hm : Measurable F),
        M.IsStatisticMeanInverse θ₀ Φ F ∧
        K n = (gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm) ∧
      limsup (fun n : ℕ => ENNReal.ofReal
        ((commonVarianceScale (n : ℝ) ((n : ℝ) ^ 2 * ρ n))⁻¹) *
        worstCaseQuadraticRisk (fun t : U => μ.withDensity (fun x => M.density t.val x))
          Subtype.val (K n) W
          {t : U | ∃ u : E p, ‖u‖ ≤ R n ∧ t.val = θ₀.val +
            Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ) ^ 2 * ρ n)) • u}) atTop ≤
        unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ := by
  have he (n : ℕ) : ((n : ℝ) * Real.sqrt (ρ n)) ^ 2 = (n : ℝ) ^ 2 * ρ n := by
    rw [mul_pow, Real.sq_sqrt (hρ n).le]
  have hs := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
  have hA := affineParameterWindows_shrink θ₀ R
    (fun n => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ) ^ 2 * ρ n)))
    (fun n => Real.sqrt_nonneg _) hradius
  have hb : Tendsto (fun n : ℕ => samplingShare (n : ℝ) ((n : ℝ) ^ 2 * ρ n)) atTop (𝓝 β) := by
    simpa only [samplingShare_budget_eq _ (hρ _).le] using hshare
  obtain ⟨K, hp, hrep, hu⟩ := M.exists_private_maxRisk_limsup hC1 θ₀ W hW hβ hI _ ρ hA
    (Eventually.of_forall hρ) hs (by simpa only [he] using hb)
  exact ⟨K, fun n => hp n (hρ n), hrep, by simpa only [he] using hu⟩

/-- Unified local minimax limsup upper bound on the manuscript's affine windows.
The upper bound only needs R_n σ_n→0; R_n→∞ is used by the matching lower bound. -/
theorem unifiedLocal_minimax_upper_of_C1
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (ρ R : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ρ n) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β))
    (hradius : Tendsto (fun n : ℕ => R n * Real.sqrt
      (commonVarianceScale (n : ℝ) ((n : ℝ) ^ 2 * ρ n))) atTop (𝓝 0)) :
    limsup (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ) ^ 2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun t : U => μ.withDensity (fun x => M.density t.val x))
        Subtype.val n (ρ n) W
        {t : U | ∃ u : E p, ‖u‖ ≤ R n ∧ t.val = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ) ^ 2 * ρ n)) • u}) atTop ≤
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ := by
  obtain ⟨K, hp, _, hu⟩ := M.exists_unifiedLocal_private_upper hC1 θ₀ W hW hβ hI
    ρ R hρ hbudget hshare hradius
  apply le_trans (limsup_le_limsup ?_) hu
  exact Eventually.of_forall fun n =>
    mul_le_mul_right (privateMinimaxRisk_le _ _ (K n) (hp n) W _) _
end DQMDensityModel
end FormalDP
end

end

section

/-! Fixed-statistic moment-inverse risk on the original unified local windows.
Manuscript: `thm:bounded-stat-upper`, `eq:unified-fixed-stat-risk`.
The supremum is extended-valued, so unbounded initial errors are not discarded. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- A fixed p-dimensional statistic with nonsingular mean derivative admits one
actual local inverse, chosen before budgets, windows and PSD weights. Its actual
risk has the manuscript's uniform absolute-error supremum limit and covariance. -/
theorem exists_fixedStatistic_local_upper
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) (Φ : UnitDiameterStatistic X (E p))
    (hA : (statisticScoreMatrix (M.score θ₀) Φ).det ≠ 0) :
    ∃ (F : E p → E p) (hFm : Measurable F),
      M.IsStatisticMeanInverse θ₀ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : U) (W : E p →L[ℝ] E p), PositiveSemidefinite W →
        quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm)
          (iidLaw (μ.withDensity fun x => M.density θ.val x) n) W θ.val ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ) *
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0) →
        ∀ β : ℝ, Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β) →
        ∀ W : E p →L[ℝ] E p, PositiveSemidefinite W →
        Tendsto (fun n : ℕ => ⨆ θ : {θ : E p | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧
          θ = θ₀.val + Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u},
          ENNReal.ofReal |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hFm)
            (iidLaw (μ.withDensity fun x => M.density θ.val x) n) W θ.val).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) -
            Matrix.trace (operatorMatrix p W * ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹ *
              mixedCovariance (statisticCovarianceMatrix Φ
                (μ.withDensity fun x => M.density θ₀.val x)) β *
              ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹).conjTranspose))|) atTop (𝓝 0) := by
  obtain ⟨F, K, B, hproj, hF, hm, hleft, hd, hB, hp⟩ := M.exists_private_momentInverse hC1 θ₀ Φ hA
  refine ⟨F, hm, ⟨K, B, hF, hleft, hd, hproj⟩, ?_, ?_, ?_⟩
  · intro n ρ hρ
    exact (hp n ρ hρ).choose_spec
  · intro n ρ θ W hW
    exact gaussianEstimator_quadraticRisk_ne_top Φ n ρ hF hm W hW θ.val
  · intro R ρ hρ hbudget hradius β hshare W hW
    let σ := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
    let A := fun n => {θ : U | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ.val = θ₀.val + σ n • u}
    have he (n : ℕ) : ((n : ℝ) * Real.sqrt (ρ n))^2 = (n : ℝ)^2 * ρ n := by
      rw [mul_pow, Real.sq_sqrt (hρ n).le]
    have hs := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hbudget
    have hβ : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
        (((n : ℝ) * Real.sqrt (ρ n))^2)) atTop (𝓝 β) := by
      simpa only [he, samplingShare_budget_eq _ (hρ _).le] using hshare
    have hwin := affineParameterWindows_shrink θ₀ (fun n => (R n : ℝ)) σ
      (fun _ => Real.sqrt_nonneg _) hradius
    have hu := M.momentInverse_quadraticRisk_uniform Φ B θ₀ hF hm hleft hd W hW
      A ρ β hwin (Eventually.of_forall hρ) hs hβ
    have hdomain := affineParameterWindows_eventually_subset M.open_domain θ₀.val θ₀.property
      (fun n => (R n : ℝ)) σ (fun _ => Real.sqrt_nonneg _) hradius
    let c := Matrix.trace (operatorMatrix p W * ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹ *
      mixedCovariance (statisticCovarianceMatrix Φ
        (μ.withDensity fun x => M.density θ₀.val x)) β *
      ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹).conjTranspose))
    let f := fun (n : ℕ) (θ : E p) =>
      (quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
        (iidLaw (μ.withDensity fun x => M.density θ x) n) W θ).toReal /
        commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) - c
    let S := fun n => {θ : E p | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val + σ n • u}
    change Tendsto (fun n => ⨆ θ : S n, ENNReal.ofReal |f n θ.val|) atTop (𝓝 0)
    apply iSup_abs_ofReal_tendsto_zero_of_uniform f S
    intro ε hε
    filter_upwards [hu ε hε, hdomain] with n hn hd
    intro θ hθ
    obtain ⟨u, hu, hθeq⟩ := hθ
    have hθU : θ ∈ U := by rw [hθeq]; exact hd u hu
    have hb := hn ⟨θ, hθU⟩ ⟨u, hu, hθeq⟩
    simpa only [he, hB, f, c] using hb

/-- The original real-supremum formulation of `thm:bounded-stat-upper`, for
the same globally private moment-inverse construction and exact covariance. -/
theorem exists_fixedStatistic_local_upper_real
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U) (θ₀ : U) (Φ : UnitDiameterStatistic X (E p))
    (hA : (statisticScoreMatrix (M.score θ₀) Φ).det ≠ 0) :
    ∃ (F : E p → E p) (hFm : Measurable F),
      M.IsStatisticMeanInverse θ₀ Φ F ∧
      (∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
        IsZCDP ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm) ρ) ∧
      (∀ (n : ℕ) (ρ : ℝ) (θ : U) (W : E p →L[ℝ] E p), PositiveSemidefinite W →
        quadraticRisk ((gaussianEmpiricalMean Φ n ρ).postprocess F hFm)
          (iidLaw (μ.withDensity fun x => M.density θ.val x) n) W θ.val ≠ ⊤) ∧
      ∀ (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n) →
        Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop →
        Tendsto (fun n : ℕ => (R n : ℝ) *
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0) →
        ∀ β : ℝ, Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β) →
        ∀ W : E p →L[ℝ] E p, PositiveSemidefinite W →
        Tendsto (fun n : ℕ => ⨆ θ : {θ : E p | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧
          θ = θ₀.val + Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u},
          |(quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hFm)
            (iidLaw (μ.withDensity fun x => M.density θ.val x) n) W θ.val).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) -
            Matrix.trace (operatorMatrix p W * ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹ *
              mixedCovariance (statisticCovarianceMatrix Φ
                (μ.withDensity fun x => M.density θ₀.val x)) β *
              ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹).conjTranspose))|) atTop (𝓝 0) := by
  obtain ⟨F, hm, hInv, hp, hf, hu⟩ := M.exists_fixedStatistic_local_upper hC1 θ₀ Φ hA
  refine ⟨F, hm, hInv, hp, hf, ?_⟩
  intro R ρ hρ hbudget hradius β hshare W hW
  have ht := hu R ρ hρ hbudget hradius β hshare W hW
  let σ := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
  let c := Matrix.trace (operatorMatrix p W * ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹ *
    mixedCovariance (statisticCovarianceMatrix Φ
    (μ.withDensity fun x => M.density θ₀.val x)) β *
    ((statisticScoreMatrix (M.score θ₀) Φ)⁻¹).conjTranspose))
  let f := fun (n : ℕ) (θ : E p) =>
    (quadraticRisk ((gaussianEmpiricalMean Φ n (ρ n)).postprocess F hm)
    (iidLaw (μ.withDensity fun x => M.density θ x) n) W θ).toReal /
    commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) - c
  let S := fun n => {θ : E p | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val + σ n • u}
  exact ciSup_abs_tendsto_zero_of_extended f S ht

end FormalDP.DQMDensityModel
end

end

section

/-! A common upper-bound interface on the original ambient local windows.
Domain restriction and shrinking-window transport are shared by all regimes. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Unified information-scale upper bound on ambient τ-local windows, for any
limiting sampling share, including both endpoints and initial zero budgets. -/
theorem localWindow_minimax_upper_of_C1 (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hτ : Tendsto (fun n : ℕ => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n : ℕ => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    limsup (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) (privacyLocalRate n (ρ n)^2))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop ≤
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ := by
  let A := fun n : ℕ => {t : U | t.val ∈ localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n))}
  let s := fun n : ℕ => commonVarianceScale (n : ℝ) (privacyLocalRate n (ρ n) ^ 2)
  let r := fun n : ℕ => privateMinimaxRisk
    (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id n (ρ n) W
      (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))
  have hA : ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop, ∀ t ∈ A n, t ∈ V := by
    have hw := affineParameterWindows_shrink θ₀ (fun n : ℕ => (R n : ℝ))
      (fun n : ℕ => (privacyLocalRate n (ρ n))⁻¹)
      (fun n : ℕ => inv_nonneg.mpr (privacyLocalRate_nonneg n (ρ n)))
      (by simpa only [div_eq_mul_inv] using hlocal)
    exact hw
  have hs : Tendsto s atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (privacyLocalRate n (ρ n))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hτ
    simpa only [s, commonVarianceScale, inv_pow, zero_pow (by decide : 2 ≠ 0), add_zero]
      using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add (ht.pow 2)
  have hu := M.privateMinimax_limsup_upper hC1 θ₀ W hW
    hβ hI A ρ hA
    hρ hs hshare
  have hwindow := localParameterWindow_eventually_subset M.open_domain θ₀.val θ₀.property R
    (fun n : ℕ => privacyPriorRate n (ρ n))
    ((hτ.eventually (eventually_gt_atTop 0)).mono fun n hn => by
      have he : (privacyPriorRate n (ρ n) : ℝ) ≠ 0 := hn.ne'
      exact_mod_cast he) hlocal
  have heq : (fun n : ℕ => ENNReal.ofReal ((s n)⁻¹) * r n) =ᶠ[atTop]
      (fun n : ℕ => ENNReal.ofReal ((s n)⁻¹) * privateMinimaxRisk
        (fun t : U => μ.withDensity (fun x => M.density t.val x)) Subtype.val n (ρ n) W (A n)) := by
    filter_upwards [hwindow] with n hn
    congr 1
    exact (privateMinimaxRisk_subtype
      (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id n (ρ n) W hn).symm
  have hu' : limsup (fun n : ℕ => ENNReal.ofReal ((s n)⁻¹) * r n) atTop ≤
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ := by
    rw [limsup_congr heq]
    exact hu
  exact hu'
end FormalDP.DQMDensityModel
end

end

section

/-! Privacy-dominated upper bound in the same ambient-window and τ² normalization
as the already proved local lower bound. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP

namespace DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Actual privacy-normalized minimax upper bound on the original ambient windows.
It uses nρ→0 to match the privacy constant and the lower bound's normalization. -/
theorem privateLocal_minimax_upper_of_C1 (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n : ℕ => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    limsup (fun n : ℕ => ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id
        n (ρ n) W (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop ≤
      privateEfficiencyConstant (M.score θ₀) (operatorMatrix p W) := by
  have hb : Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 (0 : ℝ)) := by
    have he (n : ℕ) : ((n : ℝ) * Real.sqrt (ρ n)) ^ 2 = (n : ℝ) ^ 2 * ρ n := by
      rw [mul_pow, Real.sq_sqrt (hρ n).le]
    simp only [he, samplingShare_budget_eq _ (hρ _).le]
    convert! hratio.div (hratio.const_add 1) (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1
    norm_num
  have hu' := M.localWindow_minimax_upper_of_C1 θ₀ hC1 W hW hI
    (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1) R ρ
    (Eventually.of_forall hρ) hτ hlocal hb
  rw [unifiedEfficiencyConstant_zero] at hu'
  have ha : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + (n : ℝ) * ρ n)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ) * ρ n) atTop (𝓝 1) := by simpa using hratio.const_add 1
    convert! (ENNReal.continuous_ofReal.tendsto 1).comp ht using 1
    norm_num
  have hh := limsup_mul_tendsto_one_le _ _ ha hu'
  apply le_trans (le_of_eq (limsup_congr ?_)) hh
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnonneg : 0 ≤ 1 + (n : ℝ) * ρ n := by
    have := (hρ n).le
    positivity
  conv_lhs =>
    rw [privacy_commonScale_conversion hn (hρ n), ENNReal.ofReal_mul hnonneg, mul_assoc]
end DQMDensityModel
end FormalDP
end

end

section

/-! The attainable n-normalized upper bound on the same ambient windows as the
finite-transition lower bound. Initial zero budgets are allowed. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Finite-transition upper bound on the exact local lower-bound windows. -/
theorem transitionLocal_minimax_upper (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hlocal : Tendsto (fun n : ℕ => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    {lam β : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam))
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (he : β = lam / (1 + lam)) :
    limsup (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop ≤
      ENNReal.ofReal β⁻¹ * unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ := by
  have hscales := finiteTransition_scales ρ hρ hlam hnρ he
  have hpos := privacyBudget_eventually_positive ρ hscales.1
  have hu := M.localWindow_minimax_upper_of_C1 θ₀ hC1 W hW hI hβ R ρ
    hpos hscales.1 hlocal hscales.2.2
  have hβpos : 0 < β := by rw [he]; positivity
  have ha := ENNReal.continuous_ofReal.tendsto β⁻¹ |>.comp
    (transition_commonScale_factor_tendsto ρ hlam hnρ he)
  have hh := limsup_mul_tendsto_le _ _
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hβpos)) ENNReal.ofReal_ne_top ha hu
  apply le_trans (le_of_eq (limsup_congr ?_)) hh
  filter_upwards [hpos, eventually_gt_atTop (0 : ℕ)] with n hρn hn
  conv_lhs =>
    rw [transition_commonScale_conversion hn hρn,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ((n : ℝ) * ρ n)⁻¹), mul_assoc]
  rfl
end FormalDP.DQMDensityModel
end

end
