import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountChannelModelRisk
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FiniteWindowCountTransfer
import FormalDP.PrivateStatistics.DPExpandingWindowConcrete
import FormalDP.Analysis.Asymptotics
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectiveSampling
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# Expanding-window finite-alphabet efficiency

This module assembles `prop:finite-alphabet-efficiency` and
`eq:finite-alphabet-minimax-risk` from the actual count-channel lower bound
and calibrated count-release upper bound. The probability map and target
need only be differentiable at the center. The input space is the complete
zero-sum count space with its half-L¹ norm, including directions outside
`range B`.

The full count value is also identified with the canonical model constant by
the recoverable singleton observation. This proves both endpoints in
`lem:finite-alphabet-risk-endpoints`: the ambient privacy constant at zero
and convergence of the constants themselves to the Fisher trace as λ→∞.
Only center differentiability is needed to construct the actual DQM model.

The lower bound holds on every diverging window. A common slow diagonal
chooses the window and an original-budget private sequence attaining the
full Gaussian count value. A local-law interface preserves the original
model even when its interior categorical representation is only local.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

/-- The full Gaussian count value bounds every diverging original half-L¹
window, for the entire original-budget private mechanism class. -/
theorem finiteAlphabet_expandingWindow_minimax_liminf
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) Set.univ ≤
    liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W
        ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
          {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop := by
  apply (approxDPMinimax_liminf_iff_sequences (fun θ => categoricalLaw (q θ)) ψ
    ε δ hε hδ W _ _ _).mpr
  intro N
  apply countChannelModel_value_le_sequence_liminf q θ₀ B hq ψ J hψ W hW
    ε δ hε hδ hτ hlam hk (fun n => (N n).val) (fun n => (N n).property) Set.univ
  intro h _
  filter_upwards [hR.eventually_ge_atTop ‖countStateCenteredEmbedding (B h)‖] with n hn
  exact ⟨h, hn, rfl⟩

/-- `prop:finite-alphabet-efficiency` and `eq:finite-alphabet-minimax-risk`.
The same calibrated count sequence attains the full count-channel value on
one original half-L¹ expanding window. Only central differentiability is
required; all finite λ, both κ endpoints and zero-budget prefixes are retained. -/
theorem exists_finiteAlphabet_efficiency_attaining_sequence
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀) (hB : Function.Injective B)
    {U : Set (E p)} (hU : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let C := dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) Set.univ
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel (Option (Fin d)) n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (N n) W
          ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop (𝓝 C) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W
          ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop (𝓝 C) := by
  classical
  intro C
  let A := (countStateCenteredLinearEmbedding (d := d)).comp B
  have hA : Function.Injective A := by
    intro x y hxy
    exact hB (countStateCenteredEquiv.injective hxy)
  let H := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
  have hcompact (j : ℕ) : IsCompact (H j) := by
    obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le A.continuous.norm continuous_const
    · have hb := hK.isBounded_preimage
        (Metric.isBounded_closedBall (x := (0 : CountChannelCentered (Option (Fin d))))
          (r := (j : ℝ) + 1))
      change Bornology.IsBounded {h : E p | dist (A h) 0 ≤ (j : ℝ) + 1} at hb
      simpa only [dist_zero_right] using hb
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ : 0 ≤ κ := ge_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hWpsd : PositiveSemidefinite W := ⟨hW.1, fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hW.2 x hx).le⟩
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  let input := fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
    lam (Real.sqrt (1 + lam)) (B h)).map countStateCenteredEmbedding_measurable.aemeasurable
  have hradii : ∀ j : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
      ∃ η > 0, ∀ h ∈ H j, weightedNorm W (J h - 0) ≤ ρ - η := by
    intro j
    obtain ⟨D, hD⟩ := ((hcompact j).image J.continuous).isBounded.exists_norm_le
    let c := Real.sqrt ‖W‖ * max D 0
    have hc : 0 ≤ c := by dsimp [c]; positivity
    refine ⟨c + 1, by linarith, 1, zero_lt_one, fun h hh => ?_⟩
    simpa only [sub_zero, add_sub_cancel_right] using
      (weightedNorm_le_opNorm W (J h)).trans
        (mul_le_mul_of_nonneg_left ((hD _ ⟨h, hh, rfl⟩).trans (le_max_left D 0))
          (Real.sqrt_nonneg _))
  choose ρ hρ hmargin using hradii
  have hnear : ∀ j : ℕ, ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m),
      dpExpandingWindowRisk κ K input (fun h z => quadraticLoss W (J h) z) (H j) ≤
        C + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    by_cases hC : C = ⊤
    · exact ⟨ProfileKernel.constant κ (Measure.dirac (0 : E m)) hκ, by simp [hC]⟩
    · have hlt : C < C + ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
        ENNReal.lt_add_right hC (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      obtain ⟨K, hK⟩ := dpExpandingWindow_exists_risk_lt
        ((dpExpandingWindowValue_mono (κ := κ) (input := input)
          (loss := fun h z => quadraticLoss W (J h) z) (Set.subset_univ (H j))).trans_lt hlt)
      exact ⟨K, hK.le⟩
  choose K hK using hnear
  let est := fun j n => countChannelModelEstimator (n := n) (K j) (q θ₀) id measurable_id
    (dpCalibratedEta κ (ε n) (δ n)) W 0 (ρ j) (ψ θ₀) (σ n)
  let T := fun (r : ℕ → ℝ) n =>
    (fun h => θ₀ + σ n • h) '' {h | ‖A h‖ ≤ r n}
  let risk := fun j n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (est j n) W
      ((fun h => θ₀ + σ n • h) '' H j)
  have hrisk (j : ℕ) : limsup (risk j) atTop ≤ C + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    have hu := countChannelModelEstimator_worstCase_limsup_le (K j) hκ hκ1
      (fun θ => (⟨categoricalLaw (q θ), inferInstance⟩ : ProbabilityMeasure (Option (Fin d))))
      id measurable_id q θ₀ B (Eventually.of_forall fun θ => by simp) hq
      (categoricalCountCovarianceFactor (q θ₀)) (categoricalCountCovarianceFactor_spec _)
      (hcompact j) ε δ hε hδ hτ hlam hshare W hWpsd (hρ j) ψ J hψ (hmargin j)
    exact hu.trans (hK j)
  have hevent (j : ℕ) : ∀ᶠ n in atTop, risk j n ≤ C + ENNReal.ofReal (2 / ((j : ℝ) + 1)) := by
    by_cases hC : C = ⊤
    · simp [hC]
    · apply (eventually_lt_of_limsup_lt ((hrisk j).trans_lt ?_)).mono fun _ h => h.le
      apply ENNReal.add_lt_add_left hC
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (div_lt_div_of_pos_right (by norm_num) (by positivity))
  have hdomain (j : ℕ) : ∀ᶠ n in atTop, (fun h => θ₀ + σ n • h) '' H j ⊆ U := by
    obtain ⟨D, hD⟩ := (hcompact j).isBounded.exists_norm_le
    have hh := affineWindow_eventually_subset θ₀ (fun _ => D) σ
      (fun _ => Real.sqrt_nonneg _) (by simpa using hσ.const_mul D) (hU.mem_nhds hθ₀)
    filter_upwards [hh] with n hn θ hθ
    obtain ⟨h, hmem, rfl⟩ := hθ
    exact hn ⟨h, hD h hmem, rfl⟩
  have hQ (j : ℕ) : ∀ᶠ n in atTop,
      risk j n ≤ C + ENNReal.ofReal (2 / ((j : ℝ) + 1)) ∧
      ((j : ℝ) + 1) * σ n ≤ 1 / ((j : ℝ) + 1) ∧
      (fun h => θ₀ + σ n • h) '' H j ⊆ U := by
    have hs := (hσ.const_mul ((j : ℝ) + 1)).eventually
      (gt_mem_nhds (show ((j : ℝ) + 1) * 0 < 1 / ((j : ℝ) + 1) by
        simp only [mul_zero]; positivity))
    filter_upwards [hevent j, hs, hdomain j] with n hr hs hu
    exact ⟨hr, hs.le, hu⟩
  obtain ⟨k, hk, hd⟩ := exists_eventual_diagonal _ hQ
  let r := fun n => (k n : ℝ) + 1
  let N := fun n => est (k n) n
  have hr : Tendsto r atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds
  have hslow : Tendsto (fun n => r n * σ n) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (hd.mono fun _ h => h.2.1) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk)
  have hN (n : ℕ) : IsApproxDP (N n) (ε n) (δ n) :=
    countChannelModelEstimator_isApproxDP (K (k n)) (q θ₀) id measurable_id hκ hκ1
      (hε n) (hδ n) W 0 (ρ (k n)) (ψ θ₀) (σ n)
  have hup : limsup (fun n => risk (k n) n) atTop ≤ C := by
    have he : Tendsto (fun n => ENNReal.ofReal (2 / ((k n : ℝ) + 1))) atTop (𝓝 0) := by
      have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).comp hk
      simpa only [Function.comp_def, mul_one_div, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    have hv : Tendsto (fun n => C + ENNReal.ofReal (2 / ((k n : ℝ) + 1))) atTop (𝓝 C) := by
      simpa only [add_zero] using tendsto_const_nhds.add he
    exact (limsup_le_limsup (hd.mono fun _ h => h.1)
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq hv.limsup_eq
  have hlow := finiteAlphabet_expandingWindow_minimax_liminf q θ₀ B hq ψ J hψ W hW
    ε δ hε hδ hτ hlam hshare r hr
  have hcompare (n : ℕ) : ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W (T r n) ≤
      risk (k n) n :=
    mul_le_mul_right (approxDPMinimaxRisk_le (fun θ => categoricalLaw (q θ)) ψ
      (N n) (hN n) W _) _
  have hactual := tendsto_of_le_liminf_of_limsup_le
    (hlow.trans (liminf_le_liminf (Eventually.of_forall hcompare)
      (by isBoundedDefault) (by isBoundedDefault))) hup
    (by isBoundedDefault) (by isBoundedDefault)
  have hminimax := tendsto_of_le_liminf_of_limsup_le hlow
    ((limsup_le_limsup (Eventually.of_forall hcompare)
      (by isBoundedDefault) (by isBoundedDefault)).trans hup)
    (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hd.mono fun _ h => h.2.2)
  let R := fun n => if n₀ ≤ n then r n else 0
  have heq : R =ᶠ[atTop] r := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [R, if_pos hn]
  refine ⟨R, N, ?_, hr.congr' heq.symm, ?_, hN, ?_, ?_, ?_⟩
  · intro n
    dsimp [R, r]
    split <;> positivity
  · apply hslow.congr'
    filter_upwards [heq] with n hn
    rw [hn]
  · intro n
    by_cases hn : n₀ ≤ n
    · simpa only [R, if_pos hn, H, r, σ, A, ContinuousLinearMap.comp_apply,
        countStateCenteredLinearEmbedding_apply] using hn₀ n hn
    · rintro θ ⟨h, hh, rfl⟩
      change ‖A h‖ ≤ R n at hh
      simp only [R, if_neg hn] at hh
      have hz : A h = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
      have hh0 : h = 0 := hA (hz.trans A.map_zero.symm)
      simpa only [hh0, smul_zero, add_zero] using hθ₀
  · apply hactual.congr'
    filter_upwards [heq] with n hn
    simp only [risk, H, r, N, hn, σ, A, ContinuousLinearMap.comp_apply,
      countStateCenteredLinearEmbedding_apply]
  · apply hminimax.congr'
    filter_upwards [heq] with n hn
    simp only [hn]

/-- The same original-law risk limits require agreement with an interior
category chart only near the center. No positivity or model regularity is
imposed outside that neighborhood. Every selected window remains in U. -/
theorem exists_finiteAlphabet_efficiency_of_localLaw
    {p d m : ℕ} (P : E p → Measure (Option (Fin d)))
    (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀) (hB : Function.Injective B)
    (hP : ∀ᶠ θ in 𝓝 θ₀, P θ = categoricalLaw (q θ))
    {U : Set (E p)} (hU : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let C := dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) Set.univ
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel (Option (Fin d)) n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk P ψ (N n) W
          ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop (𝓝 C) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk P ψ n (ε n) (δ n) W
          ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop (𝓝 C) := by
  intro C
  obtain ⟨V, hV, hVo, hθV⟩ := mem_nhds_iff.mp hP
  obtain ⟨R, N, hR0, hR, hslow, hN, hdomain, hactual, hminimax⟩ :=
    exists_finiteAlphabet_efficiency_attaining_sequence q θ₀ B hq hB
      (hU.inter hVo) ⟨hθ₀, hθV⟩ ψ J hψ W hW ε δ hε hδ hτ hlam hshare
  refine ⟨R, N, hR0, hR, hslow, hN, fun n θ hθ => (hdomain n hθ).1, ?_, ?_⟩
  · apply hactual.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    congr 1
    unfold worstCaseQuadraticRisk
    apply iSup_congr
    intro θ
    unfold iidQuadraticRisk
    rw [hV (hdomain n θ.property).2]
  · apply hminimax.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    congr 1
    symm
    apply approxDPMinimaxRisk_congr_law
    intro θ hθ
    exact hV (hdomain n hθ).2


private theorem categoricalCentral_countDerivative
    {p d : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p)
    (B : E p →L[ℝ] E d) (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀) :
    (categoricalCentralSubmodelDQM q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq).toCentralL1.partitionDerivative
      id measurable_id = B := by
  classical
  apply ContinuousLinearMap.ext
  intro h
  apply PiLp.ext
  intro i
  rw [CentralL1DensityModel.partitionDerivative_apply]
  change (∫ x in id ⁻¹' {some i},
    ⟪(categoricalCentralSubmodelDQM q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq).score.toFun x, h⟫
      ∂categoricalLaw (q θ₀)) = B h i
  rw [Set.preimage_id, integral_singleton]
  simp only [smul_eq_mul, Measure.real, categoricalLaw_singleton,
    ENNReal.toReal_ofReal (categoricalWeight_pos (q θ₀) (some i)).le]
  rw [categoricalCentralSubmodelDQM_weight_score]
  rw [← Matrix.mulVec_mulVec, rectangularOperatorMatrix_mulVec, categoricalBaselineMatrix_mulVec]
  rfl

/-- The full finite-alphabet count value is the canonical original-model value.
Only differentiability of the probability map at the center is used. -/
theorem finiteAlphabet_countValue_eq_canonical
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p)
    (B : E p →L[ℝ] E d) (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (lam : ℝ≥0) (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) :
    let M := (categoricalCentralSubmodelDQM q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq).toCentralL1
    let A := dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + (lam : ℝ))) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) Set.univ =
    dpCanonicalProjectiveConstant M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W := by
  intro M A
  have hlaw : M.centerLaw.map id = categoricalLaw (q θ₀) := by
    change (categoricalLaw (q θ₀)).map id = categoricalLaw (q θ₀)
    rw [Measure.map_id]
  have he := M.canonicalProjectiveConstant_eq_countValue_of_recoverable id measurable_id
    id (Eventually.of_forall fun _ => rfl) (q θ₀) hlaw A hκ hκ1 lam J W hW
  rw [categoricalCentral_countDerivative q θ₀ B hq] at he
  exact he.symm

/-- `lem:finite-alphabet-risk-endpoints`, privacy endpoint: the full count
experiment at λ=0 has exactly the finite model's ambient privacy constant. -/
theorem finiteAlphabet_countValue_zero
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p)
    (B : E p →L[ℝ] E d) (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (hB : Function.Injective B) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) :
    let M := (categoricalCentralSubmodelDQM q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq).toCentralL1
    let A := dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered
    dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        0 (Real.sqrt (1 + (0 : ℝ))) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) Set.univ =
    ambientProfileConstant κ A J W := by
  intro M A
  exact (finiteAlphabet_countValue_eq_canonical q θ₀ B hq hκ hκ1 0 J W hW).trans
    (canonicalProjective_zero_eq_ambientProfileConstant_of_fisher_pos _
    (categoricalCentralSubmodelDQM q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq).score
    (categoricalCentralSubmodelDQM_fisher_posDef q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq hB)
    κ hκ hκ1 J W hW)

/-- `lem:finite-alphabet-risk-endpoints`, sampling endpoint: the constants
of the full finite count experiment converge as λ→∞, not merely the risks
along a fixed sampling-budget sequence. -/
theorem finiteAlphabet_countValue_sampling_tendsto
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p)
    (B : E p →L[ℝ] E d) (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (hB : Function.Injective B) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W) :
    Tendsto (fun lam : ℝ≥0 => dpExpandingWindowValue κ
      (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + (lam : ℝ))) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      (fun h z => quadraticLoss W (J h) z) Set.univ) atTop
      (𝓝 (ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
        (finiteProbabilityInformation (categoricalWeight (q θ₀).val)
          (categoricalBaselineMatrix d * rectangularOperatorMatrix B))⁻¹ *
            (rectangularOperatorMatrix J).transpose)))) := by
  let M := categoricalCentralSubmodelDQM q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq
  have hI := categoricalCentralSubmodelDQM_fisher_posDef q isOpen_univ θ₀
    (Set.mem_univ θ₀) B hq hB
  have ht := M.canonicalProjective_sampling_tendsto hI J W hW hκ hκ1
  dsimp only at ht
  have htarget := ht.congr (fun lam =>
    (finiteAlphabet_countValue_eq_canonical q θ₀ B hq hκ hκ1 lam J W hW).symm)
  simpa only [M, categoricalCentralSubmodelDQM_fisher] using htarget


end FormalDP
