import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.TwoStage
import FormalDP.Papers.PreciseEfficiency.UpperBounds.TargetRisk

/-!
# Two-stage estimation of differentiable targets

Actual adaptive target mechanisms, exact iid risk mixtures, compact readout
bounds, and the relative-risk transfer from successful localization.
Target regularity is needed only on the designated neighborhood N.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace FormalDP.DQMDensityModel.TargetCharts
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p d J : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K N : Set (E p)}
    {W : U → Matrix (Fin p) (Fin p) ℝ} {β : ℝ}
    {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- Joint transcript: preliminary output on the first block, followed by the
selected Gaussian chart estimator on the second block. -/
def twoStageChartTranscript
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) : Mechanism X (K × E d) (n₁ + n₂) :=
  adaptiveMechanism (M₀.restrictRecords (Fin.castAddEmb n₂))
    (selectedMechanismKernel (fun i => (c i).targetEstimator ψ hψ n₂ ρ₂ |>.restrictRecords (Fin.natAddEmb n₁)) j hj)

/-- Only the final target estimate is released. -/
def twoStageChartEstimator
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) : EstimatorKernel X (n₁ + n₂) d :=
  (twoStageChartTranscript ψ hψ M₀ c ρ₂ j hj).postprocess Prod.snd measurable_snd

theorem twoStageChartEstimator_isZCDP
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.VaryingWeightChart K W N hβ η)
    (j : K → Fin J) (hj : Measurable j) {ρ₁ ρ₂ : ℝ}
    (h₁ : IsZCDP M₀ ρ₁) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂) :
    IsZCDP (twoStageChartEstimator ψ hψ (n₂ := n₂) M₀ c ρ₂ j hj) (ρ₁ + ρ₂) := by
  apply IsZCDP.postprocess _ _ Prod.snd measurable_snd
  exact selectedMechanism_isZCDP _ _ j hj
    (h₁.restrictRecords M₀ hρ₁ (Fin.castAddEmb n₂))
    (fun i => ((c i).targetEstimator_isZCDP ψ hψ n₂ hρ₂).restrictRecords _ hρ₂.le (Fin.natAddEmb n₁))

/-- GDP of the actual target transcript readout at the original resource split. -/
theorem twoStageChartEstimator_isGDP
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.VaryingWeightChart K W N hβ η)
    (j : K → Fin J) (hj : Measurable j) {ρ₁ ρ₂ : ℝ}
    (h₁ : IsGDP M₀ (Real.sqrt (2 * ρ₁))) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂) :
    IsGDP (twoStageChartEstimator ψ hψ (n₂ := n₂) M₀ c ρ₂ j hj)
      (Real.sqrt (2 * (ρ₁ + ρ₂))) := by
  have hh := selectedMechanism_isGDP _ _ j hj
    (h₁.restrictRecords M₀ (Fin.castAddEmb n₂))
    (fun i => ((c i).targetEstimator_isGDP ψ hψ n₂ hρ₂).restrictRecords _ (Fin.natAddEmb n₁))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← mul_add] at hh
  exact hh.postprocess _ Prod.snd measurable_snd

/-- Exact conditional output law on every deterministic dataset. This exposes
the independent second-stage randomization used by the later iid risk proof. -/
theorem twoStageChartTranscript_apply
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) (S : Dataset X (n₁ + n₂)) :
    (twoStageChartTranscript ψ hψ (n₂ := n₂) M₀ c ρ₂ j hj).kernel S =
      M₀.kernel (S ∘ Fin.castAddEmb n₂) ⊗ₘ
        (selectedMechanismKernel
          (fun i => (c i).targetEstimator ψ hψ n₂ ρ₂ |>.restrictRecords (Fin.natAddEmb n₁)) j hj).comap
          (fun t => (S, t)) (by fun_prop) := by
  rw [twoStageChartTranscript, adaptiveMechanism_apply]
  rfl

/-- Exact iid risk mixture for the final estimator, for every nonnegative
measurable loss. The second-stage law is the actual fixed-chart iid law. -/
theorem twoStageChartEstimator_iid_lintegral
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) (P : Measure X) [IsProbabilityMeasure P]
    (loss : E d → ℝ≥0∞) (hloss : Measurable loss) :
    (∫⁻ y, loss y ∂iidOutputLaw (twoStageChartEstimator ψ hψ (n₂ := n₂) M₀ c ρ₂ j hj) P) =
      ∫⁻ t, (∫⁻ y, loss y ∂iidOutputLaw ((c (j t)).targetEstimator ψ hψ n₂ ρ₂) P)
        ∂iidOutputLaw M₀ P := by
  have he := selectedSplit_iid_lintegral M₀ (fun i => (c i).targetEstimator ψ hψ n₂ ρ₂)
    j hj P (fun q => loss q.2) (hloss.comp measurable_snd)
  rw [twoStageChartEstimator, iidOutputLaw, Mechanism.postprocess,
    ← Measure.map_comp _ _ measurable_snd, lintegral_map hloss measurable_snd]
  exact he

/-- One compact set contains every chart readout, including wrongly selected
charts. This is the uniform bound needed on failed-localization events. -/
theorem finite_chart_readouts_compact
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) :
    IsCompact (⋃ i, range ((c i).geometry.targetReadout ψ)) :=
  isCompact_iUnion (fun i => ((c i).geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.2.1)

/-- The whole two-stage construction uses actual Gaussian empirical releases
when the preliminary readout is any measurable K-valued localization map. -/
def gaussianTwoStageChartEstimator
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {q n₁ n₂ : ℕ} (Φ : UnitDiameterStatistic X (E q))
    (F : E q → K) (hF : Measurable F)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (ρ₁ ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) : EstimatorKernel X (n₁ + n₂) d :=
  twoStageChartEstimator ψ hψ ((gaussianEmpiricalMean Φ n₁ ρ₁).postprocess F hF) c ρ₂ j hj

theorem gaussianTwoStageChartEstimator_isZCDP
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {q n₁ n₂ : ℕ} (Φ : UnitDiameterStatistic X (E q))
    (F : E q → K) (hF : Measurable F)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (j : K → Fin J) (hj : Measurable j) :
    IsZCDP (gaussianTwoStageChartEstimator ψ hψ (n₁ := n₁) (n₂ := n₂) Φ F hF c ρ₁ ρ₂ j hj)
      (ρ₁ + ρ₂) :=
  twoStageChartEstimator_isZCDP ψ hψ _ c j hj
    (gaussianEmpiricalMean_postprocess_isZCDP Φ n₁ ρ₁ hρ₁ F hF) hρ₁.le hρ₂
/-- The original two Gaussian stages retain GDP for the target readout. -/
theorem gaussianTwoStageChartEstimator_isGDP
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {q n₁ n₂ : ℕ} (Φ : UnitDiameterStatistic X (E q))
    (F : E q → K) (hF : Measurable F)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (j : K → Fin J) (hj : Measurable j) :
    IsGDP (gaussianTwoStageChartEstimator ψ hψ (n₁ := n₁) (n₂ := n₂) Φ F hF c ρ₁ ρ₂ j hj)
      (Real.sqrt (2 * (ρ₁ + ρ₂))) :=
  twoStageChartEstimator_isGDP ψ hψ _ c j hj
    ((gaussianEmpiricalMean_isGDP_sqrt Φ n₁ ρ₁ hρ₁).postprocess _ F hF) hρ₁.le hρ₂

/-- A finite covering chart family produces one measurable robust selector and
actual private two-stage Gaussian estimators for every positive resource split. -/
theorem exists_robust_gaussianTwoStageChartEstimator
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hK : IsCompact K)
    (c : Fin J → M.VaryingWeightChart K W N hβ η)
    (hcover : K ⊆ ⋃ i, (c i).geometry.source) :
    ∃ r > 0, ∃ j : K → Fin J, ∃ hj : Measurable j,
      (∀ t : K, ∀ θ ∈ K, dist θ t.val ≤ r → θ ∈ (c (j t)).geometry.source) ∧
      ∀ (q n₁ n₂ : ℕ) (Φ : UnitDiameterStatistic X (E q)) (F : E q → K) (hF : Measurable F)
        (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → 0 < ρ₂ →
        IsZCDP (gaussianTwoStageChartEstimator ψ hψ (n₁ := n₁) (n₂ := n₂)
          Φ F hF c ρ₁ ρ₂ j hj) (ρ₁ + ρ₂) := by
  obtain ⟨r, hr, j, hj, _, _, hloc⟩ := exists_robust_measurable_chart_selection hK
    (fun i => (c i).geometry.source) (fun i => (c i).geometry.open_source) hcover
  exact ⟨r, hr, j, hj, hloc, fun _ _ _ Φ F hF _ _ h₁ h₂ =>
    gaussianTwoStageChartEstimator_isZCDP ψ hψ Φ F hF c h₁ h₂ j hj⟩
/-- One finite loss bound covers every parameter in K, every chart, and every
possible Gaussian output, including incorrect chart selections. -/
theorem finite_chart_quadraticLoss_bound
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hK : IsCompact K) (hKN : K ⊆ N)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (L : E d →L[ℝ] E d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ K, ∀ i, ∀ y,
      quadraticLoss L (ψ θ) (((c i).geometry.targetReadout ψ) y) ≤ ENNReal.ofReal B := by
  let C := ⋃ i, range ((c i).geometry.targetReadout ψ)
  have hC : IsCompact C := finite_chart_readouts_compact ψ hψ c
  have hf : Continuous (fun q : E d × E d => ⟪q.2 - q.1, L (q.2 - q.1)⟫) := by fun_prop
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (((hK.image_of_continuousOn (hψ.continuousOn.mono hKN)).prod hC).image hf).isBounded
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro θ hθ i y
  apply ENNReal.ofReal_le_ofReal
  have hh := hB _ ⟨(ψ θ, ((c i).geometry.targetReadout ψ) y),
    ⟨⟨θ, hθ, rfl⟩, mem_iUnion.mpr ⟨i, mem_range_self y⟩⟩, rfl⟩
  exact (le_abs_self _).trans (hh.trans (le_max_left _ _))

/-- The same finite constant bounds every fixed-chart iid quadratic risk,
uniformly over sample size and budget. -/
theorem finite_chart_iid_risk_bound
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hK : IsCompact K) (hKN : K ⊆ N)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (L : E d →L[ℝ] E d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : U, θ.val ∈ K → ∀ i n ρ,
      (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw ((c i).targetEstimator ψ hψ n ρ)
        (μ.withDensity (fun x => M.density θ.val x))) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, hb⟩ := finite_chart_quadraticLoss_bound ψ hψ hK hKN c L
  refine ⟨B, hB, ?_⟩
  intro θ hθ i n ρ
  letI := M.probability θ
  exact iidOutputLaw_postprocess_risk_le _ _ _ _ _ (measurable_quadraticLoss L (ψ θ.val)) _
    (hb θ.val hθ i)
/-- Actual two-stage risk bound at a center: good localization uses a fixed-chart
risk bound, and the complement costs only B times its actual probability. -/
theorem twoStageChartEstimator_risk_le
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    {n₁ n₂ : ℕ} (M₀ : Mechanism X K n₁)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (ρ₂ : ℝ)
    (j : K → Fin J) (hj : Measurable j) (θ : U) (L : E d →L[ℝ] E d)
    (r : ℝ) (C B : ℝ≥0∞)
    (hloc : ∀ t : K, dist θ.val t.val ≤ r → θ.val ∈ (c (j t)).geometry.source)
    (hgood : ∀ i, θ.val ∈ (c i).geometry.source →
      (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw ((c i).targetEstimator ψ hψ n₂ ρ₂)
        (μ.withDensity (fun x => M.density θ.val x))) ≤ C)
    (hbound : ∀ i,
      (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw ((c i).targetEstimator ψ hψ n₂ ρ₂)
        (μ.withDensity (fun x => M.density θ.val x))) ≤ B) :
    (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw
      (twoStageChartEstimator ψ hψ (n₂ := n₂) M₀ c ρ₂ j hj)
      (μ.withDensity (fun x => M.density θ.val x))) ≤
        C + B * iidOutputLaw M₀ (μ.withDensity (fun x => M.density θ.val x))
          {t : K | r < dist θ.val t.val} := by
  rw [twoStageChartEstimator_iid_lintegral ψ hψ _ _ _ _ _ _ _ (measurable_quadraticLoss L (ψ θ.val))]
  have hA : MeasurableSet {t : K | dist θ.val t.val ≤ r} :=
    (isClosed_le (continuous_const.dist continuous_subtype_val) continuous_const).measurableSet
  simpa only [compl_setOf, not_le] using lintegral_le_good_add_bad
    (iidOutputLaw M₀ (μ.withDensity (fun x => M.density θ.val x)))
    (fun t => ∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw ((c (j t)).targetEstimator ψ hψ n₂ ρ₂)
      (μ.withDensity (fun x => M.density θ.val x))) hA C B
    (fun t ht => hgood (j t) (hloc t ht)) (fun t => hbound (j t))

/-- A single finite B works for the actual two-stage inequality at all centers,
all splits and all budgets. Only the good-chart risk remains to be supplied. -/
theorem exists_twoStage_uniform_risk_bound
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hK : IsCompact K) (hKN : K ⊆ N)
    (c : Fin J → M.VaryingWeightChart K W N hβ η) (L : E d →L[ℝ] E d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n₁ n₂ : ℕ) (M₀ : Mechanism X K n₁) (ρ₂ : ℝ)
      (j : K → Fin J) (hj : Measurable j) (θ : U), θ.val ∈ K →
      ∀ (r : ℝ) (C : ℝ≥0∞),
      (∀ t : K, dist θ.val t.val ≤ r → θ.val ∈ (c (j t)).geometry.source) →
      (∀ i, θ.val ∈ (c i).geometry.source →
        (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw ((c i).targetEstimator ψ hψ n₂ ρ₂)
          (μ.withDensity (fun x => M.density θ.val x))) ≤ C) →
      (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw
        (twoStageChartEstimator ψ hψ (n₂ := n₂) M₀ c ρ₂ j hj)
        (μ.withDensity (fun x => M.density θ.val x))) ≤
          C + ENNReal.ofReal B * iidOutputLaw M₀ (μ.withDensity (fun x => M.density θ.val x))
            {t : K | r < dist θ.val t.val} := by
  obtain ⟨B, hB, hb⟩ := finite_chart_iid_risk_bound ψ hψ hK hKN c L
  exact ⟨B, hB, fun _ _ M₀ ρ₂ j hj θ hθ r C hloc hgood =>
    twoStageChartEstimator_risk_le ψ hψ M₀ c ρ₂ j hj θ L r C (ENNReal.ofReal B)
      hloc hgood (fun i => hb θ hθ i _ _)⟩
/-- The actual extended maximal relative-risk limsup is bounded by the
uniform good-chart constant, once localization is negligible at the risk scale.
Both sample-block sizes may vary arbitrarily with n. -/
theorem twoStageChartEstimator_relativeRisk_limsup
    (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ N)
    (hK : IsCompact K) (hKN : K ⊆ N) (c : Fin J → M.VaryingWeightChart K W N hβ η)
    (n₁ n₂ : ℕ → ℕ) (M₀ : ∀ n, Mechanism X K (n₁ n)) (ρ₂ : ℕ → ℝ)
    (j : K → Fin J) (hj : Measurable j) (r : ℝ)
    (hloc : ∀ θ ∈ K, ∀ t : K, dist θ t.val ≤ r → θ ∈ (c (j t)).geometry.source)
    (L : E d →L[ℝ] E d) (s : ℕ → ℝ) (C : U → ℝ)
    {c₀ a : ℝ} (hc₀ : 0 < c₀) (hC : ∀ θ : U, θ.val ∈ K → c₀ ≤ C θ)
    (ha : 0 ≤ a) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ K →
      ∀ i, θ.val ∈ (c i).geometry.source →
      (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw ((c i).targetEstimator ψ hψ (n₂ n) (ρ₂ n))
        (μ.withDensity (fun x => M.density θ.val x))) ≤ ENNReal.ofReal (s n * C θ * (a + ε)))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ K →
      (iidOutputLaw (M₀ n) (μ.withDensity (fun x => M.density θ.val x))
        {t : K | r < dist θ.val t.val}).toReal / s n < ε) :
    limsup (fun n => ⨆ θ : {θ : U | θ.val ∈ K},
      ENNReal.ofReal ((s n * C θ.val)⁻¹) *
        (∫⁻ y, quadraticLoss L (ψ θ.val.val) y ∂iidOutputLaw
          (twoStageChartEstimator ψ hψ (n₂ := n₂ n) (M₀ n) c (ρ₂ n) j hj)
          (μ.withDensity (fun x => M.density θ.val.val x)))) atTop ≤ ENNReal.ofReal a := by
  obtain ⟨B, hB, hb⟩ := exists_twoStage_uniform_risk_bound ψ hψ hK hKN c L
  let risk := fun n (θ : U) => ∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw
    (twoStageChartEstimator ψ hψ (n₂ := n₂ n) (M₀ n) c (ρ₂ n) j hj)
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
/-- Actual good-chart risk on the total-resource scale, uniformly across the
finite family and all relevant parameter centers. -/
theorem finite_chart_risk_total_scale
    (ψ : E p → E d) (hN : IsOpen N) (hψ : ContDiffOn ℝ 1 ψ N)
    (c : Fin J → M.VaryingWeightChart K W N hβ η)
    (L : E d →L[ℝ] E d) (hL : PositiveSemidefinite L) (hLW : ∀ θ : U, θ.val ∈ K →
      operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L) = W θ)
    (hη : 0 ≤ η) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : ∀ θ : U, θ.val ∈ K → C₀ ≤ (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : ∀ᶠ n in atTop, 0 < s n)
    (hs₂ : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β))
    (hratio : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2) / s n) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ∀ θ : U,
      θ.val ∈ closure (c i).geometry.source ∩ K →
      (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw ((c i).targetEstimator ψ hψ (m n) (ρ n))
        (μ.withDensity (fun x => M.density θ.val x))) ≤
        ENNReal.ofReal (s n * (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal * (1 + η + ε)) := by
  let A : Set (Fin J × U) := {q | q.2.val ∈ closure (c q.1).geometry.source ∩ K}
  have hh := uniform_risk_scale_transfer A
    (fun n q => ∫⁻ y, quadraticLoss L (ψ q.2.val) y ∂iidOutputLaw ((c q.1).targetEstimator ψ hψ (m n) (ρ n))
      (μ.withDensity (fun x => M.density q.2.val x)))
    (fun q => (unifiedEfficiencyConstant (M.score q.2) (W q.2) hβ).toReal)
    (fun n => commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) s
    (fun _ _ => ENNReal.toReal_nonneg) hs hratio (by
      intro ε hε
      filter_upwards [finite_target_chart_risk_uniform ψ hN hψ c L hL hLW hη hC₀ hC m ρ hm hρ hs₂ hb ε hε]
        with n hn
      exact fun q hq => hn q.1 q.2 hq)
  intro ε hε
  filter_upwards [hh ε hε] with n hn
  exact fun i θ hθ => hn (i, θ) hθ

/-- The good-chart assumption has been discharged: only the actual preliminary
localization rate and resource limits remain for the two-stage upper bound. -/
theorem nearOptimal_twoStage_relativeRisk_limsup
    (ψ : E p → E d) (hN : IsOpen N) (hψ : ContDiffOn ℝ 1 ψ N)
    (hK : IsCompact K) (hKN : K ⊆ N) (c : Fin J → M.VaryingWeightChart K W N hβ η)
    (n₁ n₂ : ℕ → ℕ) (M₀ : ∀ n, Mechanism X K (n₁ n)) (ρ₂ : ℕ → ℝ)
    (j : K → Fin J) (hj : Measurable j) (r : ℝ)
    (hloc : ∀ θ ∈ K, ∀ t : K, dist θ t.val ≤ r → θ ∈ (c (j t)).geometry.source)
    (L : E d →L[ℝ] E d) (hL : PositiveSemidefinite L) (hLW : ∀ θ : U, θ.val ∈ K →
      operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L) = W θ)
    (hη : 0 ≤ η) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : ∀ θ : U, θ.val ∈ K → C₀ ≤ (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal)
    (s : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hm : ∀ᶠ n in atTop, 0 < n₂ n) (hρ : ∀ᶠ n in atTop, 0 < ρ₂ n)
    (hs₂ : Tendsto (fun n => commonVarianceScale (n₂ n : ℝ)
      (((n₂ n : ℝ) * Real.sqrt (ρ₂ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (n₂ n : ℝ)
      (((n₂ n : ℝ) * Real.sqrt (ρ₂ n)) ^ 2)) atTop (𝓝 β))
    (hratio : Tendsto (fun n => commonVarianceScale (n₂ n : ℝ)
      (((n₂ n : ℝ) * Real.sqrt (ρ₂ n)) ^ 2) / s n) atTop (𝓝 1))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ K →
      (iidOutputLaw (M₀ n) (μ.withDensity (fun x => M.density θ.val x))
        {t : K | r < dist θ.val t.val}).toReal / s n < ε) :
    limsup (fun n => ⨆ θ : {θ : U | θ.val ∈ K},
      ENNReal.ofReal ((s n * (unifiedEfficiencyConstant (M.score θ.val) (W θ.val) hβ).toReal)⁻¹) *
        (∫⁻ y, quadraticLoss L (ψ θ.val.val) y ∂iidOutputLaw
          (twoStageChartEstimator ψ hψ (n₂ := n₂ n) (M₀ n) c (ρ₂ n) j hj)
          (μ.withDensity (fun x => M.density θ.val.val x)))) atTop ≤ ENNReal.ofReal (1 + η) := by
  apply twoStageChartEstimator_relativeRisk_limsup ψ hψ hK hKN c n₁ n₂ M₀ ρ₂ j hj r hloc L s
    (fun θ => (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal) hC₀ hC (by linarith) hs
  · intro ε hε
    filter_upwards [finite_chart_risk_total_scale ψ hN hψ c L hL hLW hη hC₀ hC n₂ ρ₂ s hm hρ hs hs₂ hb hratio ε hε]
      with n hn
    intro θ hθ i hi
    exact hn i θ ⟨subset_closure hi, hθ⟩
  · exact htail
end FormalDP.DQMDensityModel.TargetCharts
end
