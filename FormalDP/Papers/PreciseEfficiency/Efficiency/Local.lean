import FormalDP.Papers.PreciseEfficiency.LowerBounds.PrivacyDominated
import FormalDP.Papers.PreciseEfficiency.UpperBounds.Local
import FormalDP.Papers.PreciseEfficiency.Setup.Scales
import FormalDP.Papers.PreciseEfficiency.LowerBounds.Transition
import FormalDP.Papers.PreciseEfficiency.LowerBounds.Sampling

/-!
# Papers / PreciseEfficiency / Efficiency / Local

Local minimax risk limits cover the privacy, transition and sampling regimes.
-/

section

/-! Exact privacy-dominated local minimax efficiency, manuscript `thm:private-minimax`.
Upper and lower bounds use the same actual ambient windows, kernel class and scale. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP

/-- In the privacy-dominated regime the privacy budget itself vanishes. -/
theorem privacyBudget_tendsto_zero (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0)) :
    Tendsto ρ atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall hρ) _ hratio
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [hρ n]

/-- The actual local rate diverges when n²ρ diverges. -/
theorem privacyLocalRate_tendsto_atTop_of_budget (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ρ n) atTop atTop) :
    Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop := by
  have he (n : ℕ) : Real.sqrt ((n : ℝ) ^ 2 * ρ n) = privacyLocalRate n (ρ n) := by
    have hs : privacyLocalRate n (ρ n) ^ 2 = (n : ℝ) ^ 2 * ρ n := by
      rw [privacyLocalRate, mul_pow, Real.sq_sqrt (hρ n)]
    rw [← hs, Real.sqrt_sq (privacyLocalRate_nonneg _ _)]
  exact (Real.tendsto_sqrt_atTop.comp hbudget).congr' (Eventually.of_forall he)

namespace DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Exact local minimax efficiency under the manuscript's privacy-dominated regime.
Includes zero-dimensional models and singular or zero PSD weights. -/
theorem privateLocal_minimax_tendsto_of_C1 (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (privacyLocalRate n (ρ n)^2) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => (M.density θ x : ℝ≥0∞))) id
        n (ρ n) W (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (privateEfficiencyConstant (M.score θ₀) (operatorMatrix p W))) := by
  have hρnonneg := fun n => (hρ n).le
  exact tendsto_of_le_liminf_of_limsup_le
    (M.privateLocal_minimax_lower_of_C1 θ₀ hC1 W hW R ρ hρnonneg hR
      (privacyBudget_tendsto_zero ρ hρnonneg hratio) hτ hlocal)
    (M.privateLocal_minimax_upper_of_C1 θ₀ hC1 W hW hI R ρ hρ hratio hτ hlocal)
end DQMDensityModel
end FormalDP
end

end

section

/-! Exact local minimax efficiency in the finite positive transition regime.
Upper and lower bounds share the same model, ambient windows and mechanism class. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Exact transition local minimax limit in the n normalization of
`thm:trans-local-lower`, retaining arbitrary allowed radii and PSD weights. -/
theorem transitionLocal_minimax_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hlocal : Tendsto (fun n : ℕ => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    {lam β : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam))
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (he : β = lam / (1 + lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (ENNReal.ofReal β⁻¹ * unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) :=
  tendsto_of_le_liminf_of_limsup_le
    (M.transitionLocal_minimax_lower hC1 θ₀ W hW R ρ hρ hR
      (finiteTransition_scales ρ hρ hlam hnρ he).2.1 hlocal hlam hnρ hβ he)
    (M.transitionLocal_minimax_upper θ₀ hC1 W hW hI R ρ hρ hlocal hlam hnρ hβ he)
/-- The same actual minimax experiment converges to the unified efficiency
constant under the common information normalization. -/
theorem transitionLocal_minimax_commonScale_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hlocal : Tendsto (fun n : ℕ => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0))
    {lam β : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam))
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (he : β = lam / (1 + lam)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) (privacyLocalRate n (ρ n)^2))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) := by
  have ht := M.transitionLocal_minimax_tendsto θ₀ hC1 W hW hI R ρ hρ hR hlocal hlam hnρ hβ he
  have hscales := finiteTransition_scales ρ hρ hlam hnρ he
  have hb := ENNReal.continuous_ofReal.tendsto β |>.comp hscales.2.2
  have hβpos : 0 < β := by rw [he]; positivity
  have hh := ENNReal.Tendsto.mul hb (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hβpos)) ht
    (Or.inr ENNReal.ofReal_ne_top)
  have hid : ENNReal.ofReal β * (ENNReal.ofReal β⁻¹ *
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ) =
      unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hβpos.le, mul_inv_cancel₀ hβpos.ne']
    simp
  rw [hid] at hh
  apply hh.congr'
  filter_upwards [privacyBudget_eventually_positive ρ hscales.1,
    eventually_gt_atTop (0 : ℕ)] with n hρn hn
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [commonInformationScale_eq_samplingShare_mul hnp (by
      unfold privacyLocalRate; positivity),
    ENNReal.ofReal_mul (by unfold samplingShare; positivity), mul_assoc]
  rfl
/-- The interior-share case of `thm:local-minimax` on the original unified
σ-windows, with the unified constant and all admissible diverging radii. -/
theorem transitionUnifiedLocal_minimax_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) ⟨hβ.1.le, hβ.2.le⟩)) := by
  let lam := β / (1 - β)
  have hlam : 0 < lam := div_pos hβ.1 (sub_pos.mpr hβ.2)
  have hnρ := budgetRatio_tendsto_of_share ρ hρ hβ.2 hshare
  have he : β = lam / (1 + lam) := by
    dsimp only [lam]
    have hd := (sub_pos.mpr hβ.2).ne'
    field_simp
    ring
  have hscales := finiteTransition_scales ρ hρ hlam hnρ he
  obtain ⟨R', hR', hlocal, hwindows⟩ :=
    exists_localWindow_rescaling θ₀.val R ρ hρ hR hscales.1 hradius
  have ht := M.transitionLocal_minimax_commonScale_tendsto θ₀ hC1 W hW hI
    R' ρ hρ hR' hlocal hlam hnρ ⟨hβ.1.le, hβ.2.le⟩ he
  apply ht.congr'
  filter_upwards [hwindows] with n hn
  rw [hn, privacyLocalRate, mul_pow, Real.sq_sqrt (hρ n)]
end FormalDP.DQMDensityModel
end

end

section

/-! Exact unified local efficiency for every limiting share β < 1, including
β = 0. The sampling endpoint and the complete theorem are in LocalEfficiency. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- Privacy-dominated efficiency in common information normalization, on the
same τ-windows as the original private efficiency theorem. -/
theorem privateLocal_minimax_commonScale_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0))
    (hτ : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop)
    (hlocal : Tendsto (fun n => (R n : ℝ) / privacyLocalRate n (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) (privacyLocalRate n (ρ n)^2))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        (localParameterWindow θ₀.val (R n) (privacyPriorRate n (ρ n)))) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W)
        (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1))) := by
  rw [unifiedEfficiencyConstant_zero]
  have ht := M.privateLocal_minimax_tendsto_of_C1 θ₀ hC1 W hW hI R ρ hρ hR hratio hτ hlocal
  have ha : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 + (n : ℝ) * ρ n)⁻¹)) atTop (𝓝 1) := by
    have hi := (hratio.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hi' : Tendsto (fun n : ℕ => (1 + (n : ℝ) * ρ n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using hi
    have hh := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hi'
    simpa only [Function.comp_def, ENNReal.ofReal_one] using hh
  have hh := ENNReal.Tendsto.mul ha (Or.inl one_ne_zero) ht (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hc : 0 < 1 + (n : ℝ) * ρ n := by have := (hρ n).le; positivity
  have he : (1 + (n : ℝ) * ρ n)⁻¹ * privacyLocalRate n (ρ n)^2 =
      (commonVarianceScale (n : ℝ) (privacyLocalRate n (ρ n)^2))⁻¹ := by
    calc
      _ = (1 + (n : ℝ) * ρ n)⁻¹ * ((1 + (n : ℝ) * ρ n) *
          (commonVarianceScale (n : ℝ) (privacyLocalRate n (ρ n)^2))⁻¹) :=
        congrArg (fun t => (1 + (n : ℝ) * ρ n)⁻¹ * t) (privacy_commonScale_conversion hn (hρ n))
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), he]

/-- The β = 0 branch of unified local efficiency on the exact σ-windows,
with the original budget-divergence and arbitrary-radius assumptions. -/
theorem privateUnifiedLocal_minimax_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W)
        (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1))) := by
  have hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 0) := by
    simpa using budgetRatio_tendsto_of_share ρ (fun n => (hρ n).le) (by norm_num) hshare
  have hτ := privacyLocalRate_tendsto_atTop_of_budget ρ (fun n => (hρ n).le) hbudget
  obtain ⟨R', hR', hlocal, hwindows⟩ := exists_localWindow_rescaling θ₀.val R ρ
    (fun n => (hρ n).le) hR hτ hradius
  have ht := M.privateLocal_minimax_commonScale_tendsto θ₀ hC1 W hW hI
    R' ρ hρ hR' hnρ hτ hlocal
  apply ht.congr'
  filter_upwards [hwindows] with n hn
  rw [hn, privacyLocalRate, mul_pow, Real.sq_sqrt (hρ n).le]

/-- Unified local minimax efficiency for all β in [0,1), retaining the β = 0
endpoint. The β = 1 sampling theorem is deliberately not assumed here. -/
theorem unifiedLocal_minimax_tendsto_of_lt_one (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβlt : β < 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) := by
  rcases eq_or_lt_of_le hβ.1 with hz | hp
  · subst β
    exact M.privateUnifiedLocal_minimax_tendsto θ₀ hC1 W hW hI R ρ hρ hR hbudget hradius hshare
  · exact M.transitionUnifiedLocal_minimax_tendsto θ₀ hC1 W hW hI R ρ
      (fun n => (hρ n).le) hR hradius ⟨hp, hβlt⟩ hshare
end FormalDP.DQMDensityModel
end

end

section

/-! Unified local minimax efficiency, including the sampling endpoint.
The statement uses the manuscript's original common scale and affine windows.
Manuscript: `thm:local-minimax`. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The sampling lower bound on the exact ambient unified windows and σ⁻² scale.
No L¹-C¹ or Fisher-continuity assumption is needed for this lower bound. -/
theorem samplingUnifiedLocal_minimax_lower (θ₀ : U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 1)) :
    unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W)
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) ≤
    liminf (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop := by
  let σ := fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))
  let S := fun n : ℕ => {θ : E p | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val + σ n • u}
  let P := fun θ : E p => μ.withDensity fun x => M.density θ x
  let risk := fun n : ℕ => ENNReal.ofReal (n : ℝ) * privateMinimaxRisk P id n (ρ n) W (S n)
  have hwide : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * ((R n : ℝ) * σ n)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hR
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hh := one_le_sqrt_sampling_mul_commonScale (n := (n : ℝ)) (by exact_mod_cast hn)
      (show 0 < (n : ℝ)^2 * ρ n by have := hρ n; positivity)
    have hb := mul_le_mul_of_nonneg_left hh (R n).coe_nonneg
    dsimp only [σ]
    nlinarith
  have hl := M.sampling_expandingWindow_minimax_lower θ₀ W hW
    ((operatorMatrix_posDef_iff _).mp hI) (fun n => (R n : ℝ) * σ n) ρ
    (fun n => (hρ n).le) hwide
  have hball : ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
      (operatorMatrix p (fisherInformation (M.score θ₀)))) ≤ liminf risk atTop := by
    apply hl.trans
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply mul_le_mul_right
    apply privateMinimaxRisk_mono_set
    intro θ hθ
    have hs : 0 < σ n := Real.sqrt_pos.mpr (commonVarianceScale_pos
      (by exact_mod_cast hn) (by have := hρ n; positivity))
    refine ⟨(σ n)⁻¹ • (θ - θ₀.val), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      calc
        _ ≤ (σ n)⁻¹ * ((R n : ℝ) * σ n) := mul_le_mul_of_nonneg_left hθ.2 (inv_nonneg.mpr hs.le)
        _ = _ := by field_simp
    · simp only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hβ : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.tendsto 1 |>.comp hshare
  have hmul := ENNReal.le_liminf_mul (u := fun n : ℕ => ENNReal.ofReal
    ((n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n))) (v := risk) (f := atTop)
  rw [hβ.liminf_eq, one_mul] at hmul
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher (M.score θ₀)
    ((operatorMatrix_posSemidef_iff _).mpr hW) hI]
  apply (hball.trans hmul).trans_eq
  apply liminf_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have htpos : 0 < (n : ℝ)^2 * ρ n := by have := hρ n; positivity
  change ENNReal.ofReal ((n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) * risk n = _
  rw [commonInformationScale_eq_samplingShare_mul hnpos htpos,
    samplingShare_budget_eq n (hρ n).le, ENNReal.ofReal_mul (by have := hρ n; positivity), mul_assoc]

/-- Exact sampling endpoint of unified local efficiency, on the original affine
windows. The lower bound uses pointwise DQM; L¹-C¹ is needed for attainability. -/
theorem samplingUnifiedLocal_minimax_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 (1 : ℝ))) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W)
        (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1))) := by
  apply tendsto_of_le_liminf_of_limsup_le
    (M.samplingUnifiedLocal_minimax_lower θ₀ W hW hI R ρ hρ hR hshare)
  have hu := M.unifiedLocal_minimax_upper_of_C1 hC1 θ₀ W hW
    (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hI ρ
    (fun n => (R n : ℝ)) hρ hbudget hshare hradius
  apply le_trans (le_of_eq (limsup_congr ?_)) hu
  filter_upwards [affineParameterWindows_eventually_subset M.open_domain θ₀.val θ₀.property
    (fun n => (R n : ℝ))
    (fun n : ℕ => Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))
    (fun _ => Real.sqrt_nonneg _) hradius] with n hn
  congr 1
  symm
  have he := privateMinimaxRisk_subtype (fun θ : E p => μ.withDensity fun x => M.density θ x)
    id n (ρ n) W (U := U)
    (T := {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) (by
        rintro θ ⟨u, hu, rfl⟩
        exact hn u hu)
  simpa only [id_eq, Set.mem_ofPred_eq] using he

/-- The complete unified local minimax theorem `thm:local-minimax`, for every
β∈[0,1], including both endpoints, with the original scales and arbitrary
admissible diverging radii. No Fisher continuity assumption is introduced. -/
theorem unifiedLocal_minimax_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) := by
  rcases eq_or_lt_of_le hβ.2 with he | hlt
  · subst β
    exact M.samplingUnifiedLocal_minimax_tendsto θ₀ hC1 W hW hI R ρ hρ hR hbudget hradius hshare
  · exact M.unifiedLocal_minimax_tendsto_of_lt_one θ₀ hC1 W hW hI R ρ hρ hR hbudget hradius hβ hlt hshare

/-- Sampling-dominated corollary `cor:sampling-dominated-local-minimax`:
the exact n-normalized risk on the same original unified windows. -/
theorem samplingLocal_minimax_tendsto (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ) *
      privateMinimaxRisk (fun θ => μ.withDensity (fun x => M.density θ x)) id n (ρ n) W
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}) atTop
      (𝓝 (ENNReal.ofReal (finiteInverseLoss (operatorMatrix p W)
        (operatorMatrix p (fisherInformation (M.score θ₀)))))) := by
  have hshare := samplingShare_tendsto_one_of_budgetRatio ρ (fun n => (hρ n).le) hnρ
  have ht := M.samplingUnifiedLocal_minimax_tendsto θ₀ hC1 W hW hI R ρ hρ hR hbudget hradius hshare
  rw [unifiedEfficiencyConstant_one_eq_finite_fisher (M.score θ₀)
    ((operatorMatrix_posSemidef_iff _).mpr hW) hI] at ht
  have hi := hshare.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have ha : Tendsto (fun n : ℕ => ENNReal.ofReal
      (((n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n))⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.tendsto (1 : ℝ)⁻¹ |>.comp hi
  have hh := ENNReal.Tendsto.mul ha (Or.inl one_ne_zero) ht (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hb : 0 < (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n) := by
    have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
    have := hρ n
    positivity
  have he : ((n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n))⁻¹ *
      (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹ = (n : ℝ) := by
    rw [commonInformationScale_eq_samplingShare_mul (by exact_mod_cast hn)
      (by have := hρ n; positivity), samplingShare_budget_eq n (hρ n).le,
      ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), he]

end FormalDP.DQMDensityModel
end

end

open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace FormalDP.DQMDensityModel
variable {p : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {U : Set (E p)} (M : DQMDensityModel μ U)
/-- Manuscript `prop:common-efficiency`: disjoint optimizer sets preclude one
private sequence attaining both local constants on the same original windows. -/
theorem no_common_unifiedLocal_efficiency (θ₀ : U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    (W V : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (hV : PositiveSemidefinite V)
    (hI : (operatorMatrix p (fisherInformation (M.score θ₀))).PosDef)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β))
    (hdisjoint : ¬ ∃ J ∈ unifiedInformationRegion (M.score θ₀) hβ,
      IsMinOn (extendedInverseLoss (operatorMatrix p W)) (unifiedInformationRegion (M.score θ₀) hβ) J ∧
      IsMinOn (extendedInverseLoss (operatorMatrix p V)) (unifiedInformationRegion (M.score θ₀) hβ) J) :
    let P := fun θ => μ.withDensity (fun x => M.density θ x)
    let T := fun n : ℕ => {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀.val +
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u}
    let a := fun n : ℕ => ENNReal.ofReal ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹)
    ¬ ∃ K : ∀ n, EstimatorKernel X n p,
      (∀ n, IsZCDP (K n) (ρ n)) ∧
      Tendsto (fun n => a n * worstCaseQuadraticRisk P id (K n) W (T n)) atTop
        (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p W) hβ)) ∧
      Tendsto (fun n => a n * worstCaseQuadraticRisk P id (K n) V (T n)) atTop
        (𝓝 (unifiedEfficiencyConstant (M.score θ₀) (operatorMatrix p V) hβ)) := by
  dsimp only
  rintro ⟨K, hK, hw, hv⟩
  have hWm := (operatorMatrix_posSemidef_iff W).mpr hW
  have hVm := (operatorMatrix_posSemidef_iff V).mpr hV
  have hWV : PositiveSemidefinite (W + V) := by
    apply (operatorMatrix_posSemidef_iff _).mp
    simpa only [map_add] using hWm.add hVm
  have hmin := M.unifiedLocal_minimax_tendsto θ₀ hC1 (W + V) hWV hI
    R ρ hρ hR hbudget hradius hβ hshare
  have hle := minimax_limit_le_add_of_common_risk_limits _ id W V hW hV ρ _ _ K hK hmin hw hv
  rw [map_add] at hle
  apply hdisjoint
  apply (unifiedEfficiencyConstant_add_eq_iff_common_min (M.score θ₀) hWm hVm hβ hI).mp
  exact le_antisymm hle (unifiedEfficiencyConstant_superadditive (M.score θ₀) hWm hVm hβ)
end FormalDP.DQMDensityModel
