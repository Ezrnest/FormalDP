import FormalDP.Papers.PreciseEfficiency.Setup.Scales
import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.Charts
import FormalDP.PrivateStatistics.Risk.Minimax
import FormalDP.Privacy.Composition
import FormalDP.Privacy.GDP.Composition
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import Mathlib.Data.Fin.Embedding
import FormalDP.Statistics.Decision.Risk
import FormalDP.PrivateStatistics.Risk.Comparison

/-!
# Papers / PreciseEfficiency / UpperBounds / Localization / TwoStage

A preliminary estimate selects a chart for the estimator based on the remaining records.
-/

section

/-! Actual preliminary localization under the manuscript's quarter allocation.
A positive initial-budget fallback leaves the prescribed allocation unchanged
eventually and makes the existing all-index localization theorem applicable. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FormalDP

def preliminaryFraction (ρ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹)^(-1/4 : ℝ)

def preliminarySamples (ρ : ℕ → ℝ) (n : ℕ) : ℕ := ⌊preliminaryFraction ρ n * (n : ℝ)⌋₊

def preliminaryBudget (ρ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 0 < preliminaryFraction ρ n * ρ n then preliminaryFraction ρ n * ρ n else ρ n

theorem preliminaryBudget_pos (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (n : ℕ) :
    0 < preliminaryBudget ρ n := by
  unfold preliminaryBudget
  split_ifs with h
  · exact h
  · exact hρ n

theorem preliminaryBudget_eventually_eq (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    ∀ᶠ n in atTop, preliminaryBudget ρ n = preliminaryFraction ρ n * ρ n := by
  filter_upwards [(common_information_resource_bounds ρ hρ hb).1.eventually_gt_atTop 0] with n hn
  have hp : 0 < preliminaryFraction ρ n := Real.rpow_pos_of_pos hn _
  exact ite_eq_left (mul_pos hp (hρ n))

/-- The positive-budget version has the same two super-logarithmic resources
as the original allocation. -/
theorem preliminaryAllocation_growth (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    let a := fun n : ℕ => Real.sqrt ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹)
    Tendsto a atTop atTop ∧
    Tendsto (fun n => (preliminarySamples ρ n : ℝ) / Real.log (a n)) atTop atTop ∧
    Tendsto (fun n => (preliminarySamples ρ n : ℝ)^2 * preliminaryBudget ρ n /
      Real.log (a n)) atTop atTop := by
  obtain ⟨_, _, hm, hbud⟩ := common_scale_quarter_allocation ρ hρ hb
  refine ⟨Real.tendsto_sqrt_atTop.comp (common_information_resource_bounds ρ hρ hb).1, hm, ?_⟩
  apply hbud.congr'
  filter_upwards [preliminaryBudget_eventually_eq ρ hρ hb] with n hn
  simp only [hn]
  rfl

def secondStageSamples (ρ : ℕ → ℝ) (n : ℕ) : ℕ := n - preliminarySamples ρ n

def secondStageBudget (ρ : ℕ → ℝ) (n : ℕ) : ℝ := ρ n - preliminaryBudget ρ n

/-- The actual preliminary allocation and its remainder have the required
calibrated scale, share, and eventual exact sample/budget identities. -/
theorem allocated_secondStage_resources (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    {β : ℝ} (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    (∀ᶠ n in atTop, 0 < secondStageSamples ρ n ∧ 0 < secondStageBudget ρ n ∧
      preliminarySamples ρ n + secondStageSamples ρ n = n ∧
      preliminaryBudget ρ n + secondStageBudget ρ n = ρ n) ∧
    Tendsto (fun n => commonVarianceScale (secondStageSamples ρ n : ℝ)
      (((secondStageSamples ρ n : ℝ) * Real.sqrt (secondStageBudget ρ n))^2)) atTop (𝓝 0) ∧
    Tendsto (fun n => samplingShare (secondStageSamples ρ n : ℝ)
      (((secondStageSamples ρ n : ℝ) * Real.sqrt (secondStageBudget ρ n))^2)) atTop (𝓝 β) ∧
    Tendsto (fun n => commonVarianceScale (secondStageSamples ρ n : ℝ)
      (((secondStageSamples ρ n : ℝ) * Real.sqrt (secondStageBudget ρ n))^2) /
      commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) atTop (𝓝 1) := by
  obtain ⟨hv, _, _, hn, hbudget, hratio, hβ⟩ := common_scale_quarter_second_stage ρ hρ hb hshare
  have he := preliminaryBudget_eventually_eq ρ hρ hb
  have hvalid : ∀ᶠ n in atTop, 0 < secondStageSamples ρ n ∧ 0 < secondStageBudget ρ n ∧
      preliminarySamples ρ n + secondStageSamples ρ n = n ∧
      preliminaryBudget ρ n + secondStageBudget ρ n = ρ n := by
    filter_upwards [hv, he] with n hn he
    change preliminarySamples ρ n < n ∧ 0 < ρ n - preliminaryFraction ρ n * ρ n at hn
    refine ⟨Nat.sub_pos_of_lt hn.1, ?_, Nat.add_sub_of_le hn.1.le, ?_⟩
    · simpa [secondStageBudget, he] using hn.2
    · simp [secondStageBudget]
  have hbe : Tendsto (fun n => (secondStageSamples ρ n : ℝ)^2 * secondStageBudget ρ n) atTop atTop := by
    apply hbudget.congr'
    filter_upwards [he] with n hn
    simp only [secondStageBudget, hn]
    rfl
  have hn' : Tendsto (fun n => (secondStageSamples ρ n : ℝ)) atTop atTop := hn
  have hs : Tendsto (fun n => commonVarianceScale (secondStageSamples ρ n : ℝ)
      ((secondStageSamples ρ n : ℝ)^2 * secondStageBudget ρ n)) atTop (𝓝 0) := by
    simpa only [commonVarianceScale, Function.comp_def, add_zero] using
      (tendsto_inv_atTop_zero.comp hn').add (tendsto_inv_atTop_zero.comp hbe)
  refine ⟨hvalid, ?_, ?_, ?_⟩
  · apply hs.congr'
    filter_upwards [hvalid] with n hn
    rw [mul_pow, Real.sq_sqrt hn.2.1.le]
  · apply hβ.congr'
    filter_upwards [hvalid, he] with n hn he
    rw [mul_pow, Real.sq_sqrt hn.2.1.le, samplingShare_budget_eq _ hn.2.1.le]
    simp only [secondStageBudget, he]
    rfl
  · apply hratio.congr'
    filter_upwards [hvalid, he] with n hn he
    rw [mul_pow, Real.sq_sqrt hn.2.1.le]
    simp only [secondStageBudget, he]
    rfl

/-- Changing a readout to its K-valued version preserves its actual failure
probability; the event orientation matches the chart-selection interface. -/
theorem subtype_preliminary_error_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {p n : ℕ} {K : Set (E p)} (Q : Mechanism X Y n) (P : Measure X)
    (F : Y → K) (hF : Measurable F) (θ : E p) (r : ℝ) :
    iidOutputLaw (Q.postprocess F hF) P {t : K | r < dist θ t.val} =
      iidOutputLaw (Q.postprocess (fun y => (F y).val) (measurable_subtypeVal.comp hF)) P
        {z | r < dist z θ} := by
  have hA : MeasurableSet {t : K | r < dist θ t.val} :=
    (isOpen_lt continuous_const (continuous_const.dist continuous_subtypeVal)).measurableSet
  have hB : MeasurableSet {z : E p | r < dist z θ} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  rw [iidOutputLaw_event _ _ _ hA, iidOutputLaw_event _ _ _ hB]
  apply lintegral_congr
  intro S
  rw [Mechanism.postprocess_event _ _ _ _ hA, Mechanism.postprocess_event _ _ _ _ hB]
  congr 1
  ext y
  simp only [mem_preimage, mem_ofPred_eq, dist_comm]

/-- The original model and original total budget yield one K-valued Gaussian
preliminary readout with uniform o(total variance) failure probabilities. -/
theorem DQMDensityModel.exists_allocated_private_localization
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} (M : DQMDensityModel μ U)
    (hC1 : ContDiffOn ℝ 1 M.densityL1Map U)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U)
    (hI : ∀ θ : U, θ.val ∈ K → (operatorMatrix p (fisherInformation (M.score θ))).PosDef)
    (hid : InjOn (fun θ => μ.withDensity (fun x => M.density θ x)) K)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    ∃ d : ℕ, ∃ Φ : UnitDiameterStatistic X (E d), ∃ F : E d → K, ∃ hF : Measurable F,
      (∀ n, IsZCDP ((gaussianEmpiricalMean Φ (preliminarySamples ρ n)
        (preliminaryBudget ρ n)).postprocess F hF) (preliminaryBudget ρ n)) ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ θ : U, θ.val ∈ K →
          (iidOutputLaw ((gaussianEmpiricalMean Φ (preliminarySamples ρ n)
            (preliminaryBudget ρ n)).postprocess F hF)
            (μ.withDensity (fun x => M.density θ.val x)) {t : K | r < dist θ.val t.val}).toReal /
            commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) < ε := by
  classical
  obtain ⟨d, Φ, F, hF, hFK, _, _, hrate⟩ := M.exists_private_localization hC1 hK hne hKU hI hid
  let G : E d → K := fun y => ⟨F y, hFK y⟩
  have hG : Measurable G := hF.subtype_mk
  refine ⟨d, Φ, G, hG, fun n => gaussianEmpiricalMean_postprocess_isZCDP Φ _ _
    (preliminaryBudget_pos ρ hρ n) G hG, ?_⟩
  intro r hr ε hε
  let s := fun n : ℕ => commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)
  let a := fun n => Real.sqrt ((s n)⁻¹)
  obtain ⟨ha, hm, hbud⟩ := preliminaryAllocation_growth ρ hρ hb
  have ht := hrate a (preliminarySamples ρ) (preliminaryBudget ρ) ha
    (preliminaryBudget_pos ρ hρ) hm hbud r hr
  have hs : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hρn := hρ n
    dsimp [s, commonVarianceScale]
    positivity
  filter_upwards [hs, ht.eventually (eventually_lt_nhds hε)] with n hsn hn
  intro θ hθ
  let err := fun θ : K => (iidOutputLaw ((gaussianEmpiricalMean Φ (preliminarySamples ρ n)
    (preliminaryBudget ρ n)).postprocess F hF)
    (μ.withDensity (fun x => M.density θ.val x))).real {z | r < dist z θ.val}
  have hbounded : BddAbove (range err) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    letI := M.probability ⟨t.val, hKU t.property⟩
    simp [err]
  have he := mul_le_mul_of_nonneg_left (le_ciSup hbounded (⟨θ.val, hθ⟩ : K)) (sq_nonneg (a n))
  have heq : (a n)^2 = (s n)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hsn.le)
  rw [heq] at he hn
  rw [subtype_preliminary_error_eq _ _ G hG θ.val r]
  change err ⟨θ.val, hθ⟩ / s n < ε
  simpa only [div_eq_mul_inv, mul_comm] using he.trans_lt hn
end FormalDP
end

end

section

/-! Actual two-stage chart estimator on disjoint record blocks.
This implements the release in `eq:compact-two-stage-estimator`; asymptotic
risk and the final diagonal choice remain separate obligations. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p J : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- The actual Gaussian second-stage mechanism with its projected inverse. -/
def NearOptimalChart.estimator (c : M.NearOptimalChart K W hβ η) (n : ℕ) (ρ : ℝ) :
    Mechanism X (E p) n :=
  (gaussianEmpiricalMean c.statistic n ρ).postprocess c.geometry.readout
    c.readout_properties.1.continuous.measurable

theorem NearOptimalChart.estimator_isZCDP (c : M.NearOptimalChart K W hβ η)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : IsZCDP (c.estimator n ρ) ρ :=
  gaussianEmpiricalMean_postprocess_isZCDP c.statistic n ρ hρ c.geometry.readout
    c.readout_properties.1.continuous.measurable

/-- The same Gaussian release followed by a C¹ target on the chart domain. -/
def NearOptimalChart.targetEstimator (c : M.NearOptimalChart K W hβ η) {d : ℕ}
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ U) (n : ℕ) (ρ : ℝ) : Mechanism X (E d) n :=
  (gaussianEmpiricalMean c.statistic n ρ).postprocess (c.geometry.targetReadout ψ)
    (c.geometry.targetReadout_properties hψ).choose_spec.1.continuous.measurable

/-- The actual target estimator is private on all input datasets. -/
theorem NearOptimalChart.targetEstimator_isZCDP (c : M.NearOptimalChart K W hβ η) {d : ℕ}
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ U) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsZCDP (c.targetEstimator ψ hψ n ρ) ρ :=
  gaussianEmpiricalMean_postprocess_isZCDP c.statistic n ρ hρ (c.geometry.targetReadout ψ)
    (c.geometry.targetReadout_properties hψ).choose_spec.1.continuous.measurable

/-- The same chart inverse estimator has the calibrated GDP guarantee. -/
theorem NearOptimalChart.estimator_isGDP (c : M.NearOptimalChart K W hβ η)
    (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : IsGDP (c.estimator n ρ) (Real.sqrt (2 * ρ)) :=
  (gaussianEmpiricalMean_isGDP_sqrt c.statistic n ρ hρ).postprocess _ c.geometry.readout
    c.readout_properties.1.continuous.measurable

theorem NearOptimalChart.targetEstimator_isGDP (c : M.NearOptimalChart K W hβ η) {d : ℕ}
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ U) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsGDP (c.targetEstimator ψ hψ n ρ) (Real.sqrt (2 * ρ)) :=
  (gaussianEmpiricalMean_isGDP_sqrt c.statistic n ρ hρ).postprocess _ (c.geometry.targetReadout ψ)
    (c.geometry.targetReadout_properties hψ).choose_spec.1.continuous.measurable

/-- Joint transcript: preliminary output on the first block, followed by the
selected Gaussian chart estimator on the second block. -/
def twoStageChartTranscript {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.NearOptimalChart K W hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) : Mechanism X (K × E p) (n₁ + n₂) :=
  adaptiveMechanism (M₀.restrictRecords (Fin.castAddEmb n₂))
    (selectedMechanismKernel (fun i => (c i).estimator n₂ ρ₂ |>.restrictRecords (Fin.natAddEmb n₁)) j hj)

/-- Only the final parameter estimate is released. -/
def twoStageChartEstimator {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.NearOptimalChart K W hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) : EstimatorKernel X (n₁ + n₂) p :=
  (twoStageChartTranscript M₀ c ρ₂ j hj).postprocess Prod.snd measurable_snd

theorem twoStageChartEstimator_isZCDP {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.NearOptimalChart K W hβ η)
    (j : K → Fin J) (hj : Measurable j) {ρ₁ ρ₂ : ℝ}
    (h₁ : IsZCDP M₀ ρ₁) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂) :
    IsZCDP (twoStageChartEstimator (n₂ := n₂) M₀ c ρ₂ j hj) (ρ₁ + ρ₂) := by
  apply IsZCDP.postprocess _ _ Prod.snd measurable_snd
  exact selectedMechanism_isZCDP _ _ j hj
    (h₁.restrictRecords M₀ hρ₁ (Fin.castAddEmb n₂))
    (fun i => ((c i).estimator_isZCDP n₂ hρ₂).restrictRecords _ hρ₂.le (Fin.natAddEmb n₁))

/-- GDP of the actual adaptive chart estimator at its original resource split. -/
theorem twoStageChartEstimator_isGDP {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.NearOptimalChart K W hβ η)
    (j : K → Fin J) (hj : Measurable j) {ρ₁ ρ₂ : ℝ}
    (h₁ : IsGDP M₀ (Real.sqrt (2 * ρ₁))) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂) :
    IsGDP (twoStageChartEstimator (n₂ := n₂) M₀ c ρ₂ j hj)
      (Real.sqrt (2 * (ρ₁ + ρ₂))) := by
  have hh := selectedMechanism_isGDP _ _ j hj
    (h₁.restrictRecords M₀ (Fin.castAddEmb n₂))
    (fun i => ((c i).estimator_isGDP n₂ hρ₂).restrictRecords _ (Fin.natAddEmb n₁))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← mul_add] at hh
  exact hh.postprocess _ Prod.snd measurable_snd

/-- Exact conditional output law on every deterministic dataset. This exposes
the independent second-stage randomization used by the later iid risk proof. -/
theorem twoStageChartTranscript_apply {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.NearOptimalChart K W hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) (S : Dataset X (n₁ + n₂)) :
    (twoStageChartTranscript (n₂ := n₂) M₀ c ρ₂ j hj).kernel S =
      M₀.kernel (S ∘ Fin.castAddEmb n₂) ⊗ₘ
        (selectedMechanismKernel
          (fun i => (c i).estimator n₂ ρ₂ |>.restrictRecords (Fin.natAddEmb n₁)) j hj).comap
          (fun t => (S, t)) (by fun_prop) := by
  rw [twoStageChartTranscript, adaptiveMechanism_apply]
  rfl

/-- Exact iid risk mixture for the final estimator, for every nonnegative
measurable loss. The second-stage law is the actual fixed-chart iid law. -/
theorem twoStageChartEstimator_iid_lintegral {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.NearOptimalChart K W hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) (P : Measure X) [IsProbabilityMeasure P]
    (loss : E p → ℝ≥0∞) (hloss : Measurable loss) :
    (∫⁻ y, loss y ∂iidOutputLaw (twoStageChartEstimator (n₂ := n₂) M₀ c ρ₂ j hj) P) =
      ∫⁻ t, (∫⁻ y, loss y ∂iidOutputLaw ((c (j t)).estimator n₂ ρ₂) P)
        ∂iidOutputLaw M₀ P := by
  have he := selectedSplit_iid_lintegral M₀ (fun i => (c i).estimator n₂ ρ₂)
    j hj P (fun q => loss q.2) (hloss.comp measurable_snd)
  rw [twoStageChartEstimator, iidOutputLaw, Mechanism.postprocess,
    ← Measure.map_comp _ _ measurable_snd, lintegral_map hloss measurable_snd]
  exact he

/-- One compact set contains every chart readout, including wrongly selected
charts. This is the uniform bound needed on failed-localization events. -/
theorem finite_chart_readouts_compact (c : Fin J → M.NearOptimalChart K W hβ η) :
    IsCompact (⋃ i, range (c i).geometry.readout) :=
  isCompact_iUnion (fun i => (c i).readout_properties.2.1)

/-- The whole two-stage construction uses actual Gaussian empirical releases
when the preliminary readout is any measurable K-valued localization map. -/
def gaussianTwoStageChartEstimator {d n₁ n₂ : ℕ} (Φ : UnitDiameterStatistic X (E d))
    (F : E d → K) (hF : Measurable F)
    (c : Fin J → M.NearOptimalChart K W hβ η) (ρ₁ ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) : EstimatorKernel X (n₁ + n₂) p :=
  twoStageChartEstimator ((gaussianEmpiricalMean Φ n₁ ρ₁).postprocess F hF) c ρ₂ j hj

theorem gaussianTwoStageChartEstimator_isZCDP {d n₁ n₂ : ℕ} (Φ : UnitDiameterStatistic X (E d))
    (F : E d → K) (hF : Measurable F)
    (c : Fin J → M.NearOptimalChart K W hβ η) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (j : K → Fin J) (hj : Measurable j) :
    IsZCDP (gaussianTwoStageChartEstimator (n₁ := n₁) (n₂ := n₂) Φ F hF c ρ₁ ρ₂ j hj)
      (ρ₁ + ρ₂) :=
  twoStageChartEstimator_isZCDP _ c j hj
    (gaussianEmpiricalMean_postprocess_isZCDP Φ n₁ ρ₁ hρ₁ F hF) hρ₁.le hρ₂
/-- Both original Gaussian releases satisfy GDP with the total allocated budget. -/
theorem gaussianTwoStageChartEstimator_isGDP {d n₁ n₂ : ℕ} (Φ : UnitDiameterStatistic X (E d))
    (F : E d → K) (hF : Measurable F)
    (c : Fin J → M.NearOptimalChart K W hβ η) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (j : K → Fin J) (hj : Measurable j) :
    IsGDP (gaussianTwoStageChartEstimator (n₁ := n₁) (n₂ := n₂) Φ F hF c ρ₁ ρ₂ j hj)
      (Real.sqrt (2 * (ρ₁ + ρ₂))) :=
  twoStageChartEstimator_isGDP _ c j hj
    ((gaussianEmpiricalMean_isGDP_sqrt Φ n₁ ρ₁ hρ₁).postprocess _ F hF) hρ₁.le hρ₂

/-- A finite covering chart family produces one measurable robust selector and
actual private two-stage Gaussian estimators for every positive resource split. -/
theorem exists_robust_gaussianTwoStageChartEstimator (hK : IsCompact K)
    (c : Fin J → M.NearOptimalChart K W hβ η)
    (hcover : K ⊆ ⋃ i, (c i).geometry.source) :
    ∃ r > 0, ∃ j : K → Fin J, ∃ hj : Measurable j,
      (∀ t : K, ∀ θ ∈ K, dist θ t.val ≤ r → θ ∈ (c (j t)).geometry.source) ∧
      ∀ (d n₁ n₂ : ℕ) (Φ : UnitDiameterStatistic X (E d)) (F : E d → K) (hF : Measurable F)
        (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → 0 < ρ₂ →
        IsZCDP (gaussianTwoStageChartEstimator (n₁ := n₁) (n₂ := n₂)
          Φ F hF c ρ₁ ρ₂ j hj) (ρ₁ + ρ₂) := by
  obtain ⟨r, hr, j, hj, _, _, hloc⟩ := exists_robust_measurable_chart_selection hK
    (fun i => (c i).geometry.source) (fun i => (c i).geometry.open_source) hcover
  exact ⟨r, hr, j, hj, hloc, fun _ _ _ Φ F hF _ _ h₁ h₂ =>
    gaussianTwoStageChartEstimator_isZCDP Φ F hF c h₁ h₂ j hj⟩
end FormalDP.DQMDensityModel
end

end

section

/-! Actual two-stage quadratic risk: a uniformly bounded bad-localization term
and the risk of fixed charts on the good event. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p J : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- One finite loss bound covers every parameter in K, every chart, and every
possible Gaussian output, including incorrect chart selections. -/
theorem finite_chart_quadraticLoss_bound (hK : IsCompact K)
    (c : Fin J → M.NearOptimalChart K W hβ η) (L : E p →L[ℝ] E p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ K, ∀ i, ∀ y,
      quadraticLoss L θ ((c i).geometry.readout y) ≤ ENNReal.ofReal B := by
  let C := ⋃ i, range (c i).geometry.readout
  have hC : IsCompact C := finite_chart_readouts_compact c
  have hf : Continuous (fun q : E p × E p => ⟪q.2 - q.1, L (q.2 - q.1)⟫) := by fun_prop
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp ((hK.prod hC).image hf).isBounded
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro θ hθ i y
  apply ENNReal.ofReal_le_ofReal
  have hh := hB _ ⟨(θ, (c i).geometry.readout y),
    ⟨hθ, mem_iUnion.mpr ⟨i, mem_range_self y⟩⟩, rfl⟩
  exact (le_abs_self _).trans (hh.trans (le_max_left _ _))

/-- The same finite constant bounds every fixed-chart iid quadratic risk,
uniformly over sample size and budget. -/
theorem finite_chart_iid_risk_bound (hK : IsCompact K)
    (c : Fin J → M.NearOptimalChart K W hβ η) (L : E p →L[ℝ] E p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : U, θ.val ∈ K → ∀ i n ρ,
      (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw ((c i).estimator n ρ)
        (μ.withDensity (fun x => M.density θ.val x))) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, hb⟩ := finite_chart_quadraticLoss_bound hK c L
  refine ⟨B, hB, ?_⟩
  intro θ hθ i n ρ
  letI := M.probability θ
  exact iidOutputLaw_postprocess_risk_le _ _ _ _ _ (measurable_quadraticLoss L θ.val) _
    (hb θ.val hθ i)
/-- Actual two-stage risk bound at a center: good localization uses a fixed-chart
risk bound, and the complement costs only B times its actual probability. -/
theorem twoStageChartEstimator_risk_le {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.NearOptimalChart K W hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) (θ : U) (L : E p →L[ℝ] E p)
    (r : ℝ) (C B : ℝ≥0∞)
    (hloc : ∀ t : K, dist θ.val t.val ≤ r → θ.val ∈ (c (j t)).geometry.source)
    (hgood : ∀ i, θ.val ∈ (c i).geometry.source →
      (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw ((c i).estimator n₂ ρ₂)
        (μ.withDensity (fun x => M.density θ.val x))) ≤ C)
    (hbound : ∀ i,
      (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw ((c i).estimator n₂ ρ₂)
        (μ.withDensity (fun x => M.density θ.val x))) ≤ B) :
    (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw
      (twoStageChartEstimator (n₂ := n₂) M₀ c ρ₂ j hj)
      (μ.withDensity (fun x => M.density θ.val x))) ≤
        C + B * iidOutputLaw M₀ (μ.withDensity (fun x => M.density θ.val x))
          {t : K | r < dist θ.val t.val} := by
  rw [twoStageChartEstimator_iid_lintegral _ _ _ _ _ _ _ (measurable_quadraticLoss L θ.val)]
  have hA : MeasurableSet {t : K | dist θ.val t.val ≤ r} :=
    (isClosed_le (continuous_const.dist continuous_subtypeVal) continuous_const).measurableSet
  simpa only [compl_setOf, not_le] using lintegral_le_good_add_bad
    (iidOutputLaw M₀ (μ.withDensity (fun x => M.density θ.val x)))
    (fun t => ∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw ((c (j t)).estimator n₂ ρ₂)
      (μ.withDensity (fun x => M.density θ.val x))) hA C B
    (fun t ht => hgood (j t) (hloc t ht)) (fun t => hbound (j t))

/-- A single finite B works for the actual two-stage inequality at all centers,
all splits and all budgets. Only the good-chart risk remains to be supplied. -/
theorem exists_twoStage_uniform_risk_bound (hK : IsCompact K)
    (c : Fin J → M.NearOptimalChart K W hβ η) (L : E p →L[ℝ] E p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n₁ n₂ : ℕ) (M₀ : Mechanism X K n₁) (ρ₂ : ℝ)
      (j : K → Fin J) (hj : Measurable j) (θ : U), θ.val ∈ K →
      ∀ (r : ℝ) (C : ℝ≥0∞),
      (∀ t : K, dist θ.val t.val ≤ r → θ.val ∈ (c (j t)).geometry.source) →
      (∀ i, θ.val ∈ (c i).geometry.source →
        (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw ((c i).estimator n₂ ρ₂)
          (μ.withDensity (fun x => M.density θ.val x))) ≤ C) →
      (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw
        (twoStageChartEstimator (n₂ := n₂) M₀ c ρ₂ j hj)
        (μ.withDensity (fun x => M.density θ.val x))) ≤
          C + ENNReal.ofReal B * iidOutputLaw M₀ (μ.withDensity (fun x => M.density θ.val x))
            {t : K | r < dist θ.val t.val} := by
  obtain ⟨B, hB, hb⟩ := finite_chart_iid_risk_bound hK c L
  exact ⟨B, hB, fun _ _ M₀ ρ₂ j hj θ hθ r C hloc hgood =>
    twoStageChartEstimator_risk_le M₀ c ρ₂ j hj θ L r C (ENNReal.ofReal B)
      hloc hgood (fun i => hb θ hθ i _ _)⟩
end FormalDP.DQMDensityModel
end

end

section

/-! Uniform asymptotic risk transfer for the actual two-stage chart mechanism.
Good-chart risk and localization rate are explicit inputs, to be discharged by
fixed-chart expansion and the preliminary-estimator resource construction. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p J : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- The actual extended maximal relative-risk limsup is bounded by the
uniform good-chart constant, once localization is negligible at the risk scale.
Both sample-block sizes may vary arbitrarily with n. -/
theorem twoStageChartEstimator_relativeRisk_limsup
    (hK : IsCompact K) (c : Fin J → M.NearOptimalChart K W hβ η)
    (n₁ n₂ : ℕ → ℕ) (M₀ : ∀ n, Mechanism X K (n₁ n)) (ρ₂ : ℕ → ℝ)
    (j : K → Fin J) (hj : Measurable j) (r : ℝ)
    (hloc : ∀ θ ∈ K, ∀ t : K, dist θ t.val ≤ r → θ ∈ (c (j t)).geometry.source)
    (L : E p →L[ℝ] E p) (s : ℕ → ℝ) (C : U → ℝ)
    {c₀ a : ℝ} (hc₀ : 0 < c₀) (hC : ∀ θ : U, θ.val ∈ K → c₀ ≤ C θ)
    (ha : 0 ≤ a) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ K →
      ∀ i, θ.val ∈ (c i).geometry.source →
      (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw ((c i).estimator (n₂ n) (ρ₂ n))
        (μ.withDensity (fun x => M.density θ.val x))) ≤ ENNReal.ofReal (s n * C θ * (a + ε)))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ K →
      (iidOutputLaw (M₀ n) (μ.withDensity (fun x => M.density θ.val x))
        {t : K | r < dist θ.val t.val}).toReal / s n < ε) :
    limsup (fun n => ⨆ θ : {θ : U | θ.val ∈ K},
      ENNReal.ofReal ((s n * C θ.val)⁻¹) *
        (∫⁻ y, quadraticLoss L θ.val.val y ∂iidOutputLaw
          (twoStageChartEstimator (n₂ := n₂ n) (M₀ n) c (ρ₂ n) j hj)
          (μ.withDensity (fun x => M.density θ.val.val x)))) atTop ≤ ENNReal.ofReal a := by
  obtain ⟨B, hB, hb⟩ := exists_twoStage_uniform_risk_bound hK c L
  let risk := fun n (θ : U) => ∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw
    (twoStageChartEstimator (n₂ := n₂ n) (M₀ n) c (ρ₂ n) j hj)
    (μ.withDensity (fun x => M.density θ.val x))
  let failure := fun n (θ : U) => iidOutputLaw (M₀ n)
    (μ.withDensity (fun x => M.density θ.val x)) {t : K | r < dist θ.val t.val}
  apply relativeRisk_sup_limsup_of_localization {θ : U | θ.val ∈ K}
    risk failure s C hc₀ hC hB ha hs
  · intro n θ
    exact measure_ne_top _ _
  · intro ε hε
    filter_upwards [hgood ε hε] with n hn
    intro θ hθ
    exact hb (n₁ n) (n₂ n) (M₀ n) (ρ₂ n) j hj θ hθ r
      (ENNReal.ofReal (s n * C θ * (a + ε))) (hloc θ.val hθ) (hn θ hθ)
  · exact htail
end FormalDP.DQMDensityModel
end

end
