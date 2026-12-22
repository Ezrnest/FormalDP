import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FixedPartitionRiskTransfer
import FormalDP.Statistics.DensityModels.CentralL1FromDQM
import FormalDP.Statistics.Experiments.FinitePartition

/-!
# Fixed-partition risk transfer from the actual density model

The fixed-partition model for
`lem:fixed-partition-risk-transfer`.

The categorical chart and the conditional reconstruction laws below come from
one positive-cell partition of the original DQM model. Its actual frozen
product TV estimate is imported in the same local coordinates as the risk
comparison. No frozen-law identity, output limit, risk lower bound, or finite
original risk is supplied by the caller. The fixed window here is Euclidean;
score-window inclusion and partition refinement are subsequent operations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP
namespace CentralDQMDensityModel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p k d : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)

/-- The actual partition chart and conditional laws satisfy the frozen-product
TV bound uniformly on a fixed Euclidean local window. The chart's fallback is
irrelevant because that entire window eventually lies in the original domain. -/
theorem partition_frozen_windowTV_limsup_le
    (f : X → Option (Fin k)) (hf : Measurable f)
    (hp : ∀ a, (M.toCentralL1).centerLaw (f ⁻¹' {a}) ≠ 0)
    (ε δ : ℕ → ℝ) (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    letI : ∀ a, IsProbabilityMeasure ((M.toCentralL1).centerLaw[|f ⁻¹' {a}]) :=
      fun a => cond_isProbabilityMeasure (hp a)
    limsup (fun n => ⨆ h : {h : E p // ‖h‖ ≤ R},
      probabilityTV
        (iidLaw ((M.toCentralL1).modelProbability
          (M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val) : Measure X) n)
        (iidLaw (cellKernel (fun a => (M.toCentralL1).centerLaw[|f ⁻¹' {a}]) ∘ₘ
          categoricalLaw ((M.toCentralL1).partitionParameter f hf hp
            (M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val))) n)) atTop ≤
      ENNReal.ofReal ((1 / 2) * Real.sqrt (∫ x, ‖M.score.toFun x
        - M.scoreCellMean f (f x)‖ ^ 2 ∂(M.toCentralL1).centerLaw)
        * (R * Real.sqrt ((1 + lam) / lam))) := by
  letI : ∀ a, IsProbabilityMeasure ((M.toCentralL1).centerLaw[|f ⁻¹' {a}]) :=
    fun a => cond_isProbabilityMeasure (hp a)
  let M₀ := M.toCentralL1
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let q := M₀.partitionParameter f hf hp
  let Q := fun a => M₀.centerLaw[|f ⁻¹' {a}]
  haveI : ∀ a, IsProbabilityMeasure (Q a) := fun a => cond_isProbabilityMeasure (hp a)
  have hpos : ∀ a, M.frozenCellMass f M.centerPoint a ≠ 0 := fun a =>
    (M.frozenCellMass_ne_zero_iff f M.centerPoint a).mpr (hp a)
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hnear : {θ | θ ∈ U ∧ (M₀.modelProbability θ : Measure X).map f =
      categoricalLaw (q θ)} ∈ 𝓝 M.center := by
    filter_upwards [M.open_domain.mem_nhds M.center_mem,
      M₀.partitionParameter_eventually_law f hf hp] with θ hθ hq
    exact ⟨hθ, hq⟩
  have hwin := affineWindow_eventually_subset M.center (fun _ => R) σ
    (fun _ => Real.sqrt_nonneg _) (by simpa using hσ.const_mul R) hnear
  have hper : ∀ᶠ n in atTop,
      (⨆ h : {h : E p // ‖h‖ ≤ R},
        probabilityTV (iidLaw (M₀.modelProbability (M.center + σ n • h.val) : Measure X) n)
          (iidLaw (cellKernel Q ∘ₘ categoricalLaw (q (M.center + σ n • h.val))) n)) ≤
      ⨆ (θ : U) (_ : ‖θ.val - M.center‖ ≤ R * σ n),
        probabilityTV (iidLaw ((DQMComparisonData.ofCentralModel M).law θ) n)
          (iidLaw ((M.frozenComparisonData f hf (fun a _ => hpos a)).law θ) n) := by
    filter_upwards [hwin] with n hn
    refine iSup_le fun h => ?_
    have hθ := hn ⟨h.val, h.property, rfl⟩
    let θ : U := ⟨M.center + σ n • h.val, hθ.1⟩
    have hactual : (M₀.modelProbability (M.center + σ n • h.val) : Measure X) =
        (DQMComparisonData.ofCentralModel M).law θ := by
      rw [M₀.modelProbability_coe_of_mem hθ.1]
      rfl
    have hfrozen : cellKernel Q ∘ₘ categoricalLaw (q (M.center + σ n • h.val)) =
        (M.frozenComparisonData f hf (fun a _ => hpos a)).law θ := by
      change _ = μ.withDensity (fun x => (M.frozenDensity f M.centerPoint θ x : ENNReal))
      haveI : ∀ a, IsProbabilityMeasure
          ((μ.withDensity (fun x => (M.density M.center x : ENNReal)))[|f ⁻¹' {a}]) :=
        fun a => M.isProbabilityMeasure_cond_of_frozenCellMass_ne_zero f M.centerPoint (hpos a)
      rw [M.withDensity_frozenDensity_eq_frozenLaw hf M.centerPoint hpos θ,
        frozenLaw_eq_comp, ← hθ.2, hactual]
      rfl
    simp only [probabilityTV, hactual, hfrozen]
    apply le_iSup_of_le θ
    have hdist : ‖θ.val - M.center‖ ≤ R * σ n := by
      simpa only [θ, σ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_comm] using
        mul_le_mul_of_nonneg_left h.property (Real.sqrt_nonneg (dpSigmaSq n (ε n) (δ n)))
    exact le_iSup_of_le hdist le_rfl
  exact (limsup_le_limsup hper (by isBoundedDefault) (by isBoundedDefault)).trans
    (M.frozenIID_frozenProduct_tv_limsup_le_scoreResidual f hf
      (fun a _ => hpos a) ε δ hlam_pos hlam R hR)

/-- Fixed-partition lower transfer with all statistical objects supplied by the
original DQM model. The projection radius depends only on `R`, `J`, and `W`;
the partition enters the error only through its L² score residual. This is the
fixed Euclidean-window form of `eq:fixed-partition-risk-transfer`. -/
theorem fixedPartition_modelRisk_lower
    (f : X → Option (Fin k)) (hf : Measurable f)
    (hp : ∀ a, (M.toCentralL1).centerLaw (f ⁻¹' {a}) ≠ 0)
    (N : ∀ n, Mechanism X (E d) n)
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J M.center)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (R : ℝ) (hR : 0 ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1
    let q := M₀.partitionParameter f hf hp
    let r := Real.sqrt ‖W‖ * (‖J‖ * R) + 1
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q M.center))
        lam (Real.sqrt (1 + lam)) (M₀.partitionDerivative f hf h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ R} ≤
    liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      ⨆ h : {h : E p // ‖h‖ ≤ R}, quadraticRisk (N n)
        (iidLaw (M₀.modelProbability (M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val)
          : Measure X) n)
        W (ψ (M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val))) atTop
      + ENNReal.ofReal (4 * r ^ 2) *
        ENNReal.ofReal ((1 / 2) * Real.sqrt (∫ x, ‖M.score.toFun x
          - M.scoreCellMean f (f x)‖ ^ 2 ∂M₀.centerLaw)
          * (R * Real.sqrt ((1 + lam) / lam))) := by
  let M₀ := M.toCentralL1
  let q := M₀.partitionParameter f hf hp
  let Q := fun a => M₀.centerLaw[|f ⁻¹' {a}]
  let r := Real.sqrt ‖W‖ * (‖J‖ * R) + 1
  haveI : ∀ a, IsProbabilityMeasure (Q a) := fun a => cond_isProbabilityMeasure (hp a)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hmargin : ∃ η : ℝ, 0 < η ∧ ∀ h, ‖h‖ ≤ R → weightedNorm W (J h) + η ≤ r := by
    refine ⟨1, by norm_num, ?_⟩
    intro h hh
    have hb : weightedNorm W (J h) ≤ Real.sqrt ‖W‖ * (‖J‖ * R) :=
      (weightedNorm_le_opNorm W (J h)).trans
        (mul_le_mul_of_nonneg_left ((J.le_opNorm h).trans
          (mul_le_mul_of_nonneg_left hh (norm_nonneg J))) (Real.sqrt_nonneg _))
    dsimp [r]
    linarith
  apply fixedPartition_modelRisk_lower_of_tv q M.center (M₀.partitionDerivative f hf)
    (M₀.partitionParameter_hasFDerivAt f hf hp) N Q ψ J hψ W hW R r hR hr hmargin
    ε δ hε hδ hN hτ hlam hk
    (fun n h => (M₀.modelProbability (M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)
      : Measure X)) (fun _ _ => inferInstance) (by positivity)
  exact M.partition_frozen_windowTV_limsup_le f hf hp ε δ hτ hlam_pos hlam R hR

end CentralDQMDensityModel

namespace DQMDensityModel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p k d : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U)

/-- The actual partition chart and conditional laws satisfy the frozen-product
TV bound uniformly on a fixed Euclidean local window. The chart's fallback is
irrelevant because that entire window eventually lies in the original domain. -/
theorem partition_frozen_windowTV_limsup_le
    (f : X → Option (Fin k)) (hf : Measurable f) (θ₀ : U)
    (hp : ∀ a, (M.toCentralL1 θ₀).centerLaw (f ⁻¹' {a}) ≠ 0)
    (ε δ : ℕ → ℝ) (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    letI : ∀ a, IsProbabilityMeasure ((M.toCentralL1 θ₀).centerLaw[|f ⁻¹' {a}]) :=
      fun a => cond_isProbabilityMeasure (hp a)
    limsup (fun n => ⨆ h : {h : E p // ‖h‖ ≤ R},
      probabilityTV
        (iidLaw ((M.toCentralL1 θ₀).modelProbability
          (θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val) : Measure X) n)
        (iidLaw (cellKernel (fun a => (M.toCentralL1 θ₀).centerLaw[|f ⁻¹' {a}]) ∘ₘ
          categoricalLaw ((M.toCentralL1 θ₀).partitionParameter f hf hp
            (θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val))) n)) atTop ≤
      ENNReal.ofReal ((1 / 2) * Real.sqrt (∫ x, ‖(M.score θ₀).toFun x
        - M.scoreCellMean f θ₀ (f x)‖ ^ 2 ∂(M.toCentralL1 θ₀).centerLaw)
        * (R * Real.sqrt ((1 + lam) / lam))) := by
  exact CentralDQMDensityModel.partition_frozen_windowTV_limsup_le
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (hp := hp) (ε := ε) (δ := δ) (hτ := hτ) (lam := lam)
    (hlam_pos := hlam_pos) (hlam := hlam) (R := R) (hR := hR)

/-- Fixed-partition lower transfer with all statistical objects supplied by the
original DQM model. The projection radius depends only on `R`, `J`, and `W`;
the partition enters the error only through its L² score residual. This is the
fixed Euclidean-window form of `eq:fixed-partition-risk-transfer`. -/
theorem fixedPartition_modelRisk_lower
    (f : X → Option (Fin k)) (hf : Measurable f) (θ₀ : U)
    (hp : ∀ a, (M.toCentralL1 θ₀).centerLaw (f ⁻¹' {a}) ≠ 0)
    (N : ∀ n, Mechanism X (E d) n)
    (ψ : E p → E d) (J : E p →L[ℝ] E d) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (R : ℝ) (hR : 0 ≤ R)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1 θ₀
    let q := M₀.partitionParameter f hf hp
    let r := Real.sqrt ‖W‖ * (‖J‖ * R) + 1
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀.val))
        lam (Real.sqrt (1 + lam)) (M₀.partitionDerivative f hf h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ R} ≤
    liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      ⨆ h : {h : E p // ‖h‖ ≤ R}, quadraticRisk (N n)
        (iidLaw (M₀.modelProbability (θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val)
          : Measure X) n)
        W (ψ (θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h.val))) atTop
      + ENNReal.ofReal (4 * r ^ 2) *
        ENNReal.ofReal ((1 / 2) * Real.sqrt (∫ x, ‖(M.score θ₀).toFun x
          - M.scoreCellMean f θ₀ (f x)‖ ^ 2 ∂M₀.centerLaw)
          * (R * Real.sqrt ((1 + lam) / lam))) := by
  exact CentralDQMDensityModel.fixedPartition_modelRisk_lower
    (M := M.toCentralDQM θ₀) (f := f) (hf := hf) (hp := hp) (N := N) (ψ := ψ) (J := J) (hψ := hψ) (W := W)
    (hW := hW) (R := R) (hR := hR) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hN := hN) (hτ := hτ) (lam := lam)
    (κ := κ) (hlam_pos := hlam_pos) (hlam := hlam) (hk := hk)

end DQMDensityModel
end FormalDP
