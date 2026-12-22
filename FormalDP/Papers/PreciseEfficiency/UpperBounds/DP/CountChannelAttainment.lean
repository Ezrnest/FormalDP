import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountChannelModelRisk
import FormalDP.Analysis.Asymptotics

/-!
# Actual count estimators on expanding windows

The upper-bound construction in `subsec:finite-alphabet-efficiency`
selects near-optimal profile kernels
on fixed windows, and then uses a common slow index for the estimator and
the expanding window. All risks below concern the original model law and
the same globally private calibrated count estimator.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
namespace CentralL1DensityModel

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {a d p : ℕ} {U : Set (E a)} (M : CentralL1DensityModel μ U)

/-- A fixed profile kernel yields an actual estimator sequence whose worst
normalized risk on a compact window is bounded by that kernel's Gaussian
mixture risk. The same estimator is private at every finite sample size. -/
theorem countChannelEstimator_worstCase_limsup_le
    (f : Y → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ b, M.centerLaw (f ⁻¹' {b}) ≠ 0)
    {κ : ℝ} (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E a → E p) (J : E a →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J M.center)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - 0) ≤ ρ - η) :
    let q₀ := M.partitionParameter f hf hp M.center
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk M.modelLaw (fun θ : U => Ψ θ.val)
        (countChannelModelEstimator (n := n) K q₀ f hf (dpCalibratedEta κ (ε n) (δ n))
          W 0 ρ (Ψ M.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W
        {θ : U | θ.val ∈ (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H})
        atTop ≤
      dpExpandingWindowRisk κ K
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor q₀)
          lam (Real.sqrt (1 + lam)) (M.partitionDerivative f hf h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) H := by
  dsimp only
  let input := fun h => (countStateLimitLaw
    (categoricalCountCovarianceFactor (M.partitionParameter f hf hp M.center))
    lam (Real.sqrt (1 + lam)) (M.partitionDerivative f hf h)).map
      countStateCenteredEmbedding_measurable.aemeasurable
  have hr := M.countChannelEstimator_uniform_normalizedRisk f hf hp K hκ hκ1
    hHc ε δ hε hδ hτ hlam hshare W hW 0 hρ Ψ J hΨ hmargin
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hr (e : ℝ) (by exact_mod_cast he)] with n hn
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  refine iSup_le fun ⟨⟨θ, hθ⟩, hθH⟩ => ?_
  obtain ⟨h, hh, heq⟩ := hθH
  change M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h = θ at heq
  subst θ
  have hproj : profileRisk K (input h)
      (fun z => quadraticLoss W (J h) (weightedRadialClip W 0 ρ z)) ≤
      dpExpandingWindowPointRisk κ K input (fun h z => quadraticLoss W (J h) z) h := by
    rw [dpExpandingWindowPointRisk, ← profileRisk_eq_bind K _ _ (measurable_quadraticLoss W (J h))]
    obtain ⟨η, hη, hm⟩ := hmargin
    have hJ : weightedNorm W (J h - 0) ≤ ρ := (hm h hh).trans (by linarith)
    exact lintegral_mono fun _ => lintegral_mono
      (quadraticLoss_weightedRadialClip_le W hW 0 ρ hρ.le (J h) hJ)
  have hs := dpExpandingWindowPointRisk_le_risk (K := K) (input := input)
    (loss := fun h z => quadraticLoss W (J h) z) hh
  simpa only [iidQuadraticRisk, ENNReal.ofReal_coe_nnreal] using
    (hn h hh hθ).trans (add_le_add (hproj.trans hs) le_rfl)

/-- Choose one actual calibrated count sequence and one expanding local
window together. The full window eventually lies in the original domain,
its physical radius vanishes, and the same sequence has the optimal
finite-window-supremum upper bound. No optimal profile kernel, supplied
estimator, or supplied risk convergence is assumed. Infinite benchmark
values are retained. This theorem keeps the partition fixed. -/
theorem exists_countChannel_expanding_attainment
    (f : Y → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ b, M.centerLaw (f ⁻¹' {b}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (Ψ : E a → E p) (J : E a →L[ℝ] E p) (hΨ : HasFDerivAt Ψ J M.center) :
    let q₀ := M.partitionParameter f hf hp M.center
    let input := fun h => (countStateLimitLaw (categoricalCountCovarianceFactor q₀)
      lam (Real.sqrt (1 + lam)) (M.partitionDerivative f hf h)).map
        countStateCenteredEmbedding_measurable.aemeasurable
    let window := fun j : ℕ => (fun h : E a => ((j : ℝ) + 1) • h) '' H
    ∃ K : ℕ → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p),
      ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ ∃ k : ℕ → ℕ,
        Tendsto k atTop atTop ∧
        Tendsto (fun n => ((k n : ℝ) + 1) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
          atTop (𝓝 0) ∧
        (∀ᶠ n in atTop,
          (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n) ⊆ U) ∧
        (∀ n, IsApproxDP (countChannelModelEstimator (n := n) (K (k n)) q₀ f hf
          (dpCalibratedEta κ (ε n) (δ n)) W 0 (ρ (k n)) (Ψ M.center)
          (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) (ε n) (δ n)) ∧
        limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk M.modelLaw (fun θ : U => Ψ θ.val)
            (countChannelModelEstimator (n := n) (K (k n)) q₀ f hf
              (dpCalibratedEta κ (ε n) (δ n)) W 0 (ρ (k n)) (Ψ M.center)
              (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W
            {θ : U | θ.val ∈
              (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n)})
            atTop ≤
          ⨆ j : ℕ, dpExpandingWindowValue κ input (fun h z => quadraticLoss W (J h) z)
            (window j) := by
  classical
  intro q₀ input window
  let V := ⨆ j : ℕ, dpExpandingWindowValue κ input
    (fun h z => quadraticLoss W (J h) z) (window j)
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hcompact (j : ℕ) : IsCompact (window j) :=
    hHc.image (continuous_const.smul continuous_id)
  have hradii : ∀ j : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
      ∃ η > 0, ∀ h ∈ window j, weightedNorm W (J h - 0) ≤ ρ - η := by
    intro j
    obtain ⟨R, hR⟩ := ((hcompact j).image J.continuous).isBounded.exists_norm_le
    let C := Real.sqrt ‖W‖ * max R 0
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C + 1, by linarith, 1, zero_lt_one, ?_⟩
    intro h hh
    have hb := (weightedNorm_le_opNorm W (J h)).trans
      (mul_le_mul_of_nonneg_left ((hR _ ⟨h, hh, rfl⟩).trans (le_max_left R 0))
        (Real.sqrt_nonneg ‖W‖))
    simpa only [sub_zero, add_sub_cancel_right] using hb
  choose ρ hρ hmargin using hradii
  have hnear : ∀ j : ℕ, ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p),
      dpExpandingWindowRisk κ K input (fun h z => quadraticLoss W (J h) z) (window j) ≤
        V + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    by_cases hV : V = ⊤
    · exact ⟨ProfileKernel.constant κ (Measure.dirac (0 : E p)) hκ, by simp [hV]⟩
    · have hlt : V < V + ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
        ENNReal.lt_add_right hV (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      obtain ⟨K, hK⟩ := dpExpandingWindow_exists_risk_lt
        ((le_iSup (fun j : ℕ => dpExpandingWindowValue κ input
          (fun h z => quadraticLoss W (J h) z) (window j)) j).trans_lt
            hlt)
      exact ⟨K, hK.le⟩
  choose K hK using hnear
  let est := fun j n => countChannelModelEstimator (n := n) (K j) q₀ f hf
    (dpCalibratedEta κ (ε n) (δ n)) W 0 (ρ j) (Ψ M.center) (σ n)
  let risk := fun j n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    worstCaseQuadraticRisk M.modelLaw (fun θ : U => Ψ θ.val) (est j n) W
      {θ : U | θ.val ∈ (fun h => M.center + σ n • h) '' window j}
  have hrisk (j : ℕ) : limsup (risk j) atTop ≤ V + ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
    (M.countChannelEstimator_worstCase_limsup_le f hf hp (K j) hκ hκ1 (hcompact j)
      ε δ hε hδ hτ hlam hshare W hW (hρ j) Ψ J hΨ (hmargin j)).trans (hK j)
  have hevent (j : ℕ) : ∀ᶠ n in atTop,
      risk j n ≤ V + ENNReal.ofReal (2 / ((j : ℝ) + 1)) := by
    by_cases hV : V = ⊤
    · simp [hV]
    · apply (eventually_lt_of_limsup_lt ((hrisk j).trans_lt ?_)).mono fun _ h => h.le
      apply ENNReal.add_lt_add_left hV
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hQ (j : ℕ) : ∀ᶠ n in atTop,
      risk j n ≤ V + ENNReal.ofReal (2 / ((j : ℝ) + 1)) ∧
      ((j : ℝ) + 1) * σ n ≤ 1 / ((j : ℝ) + 1) ∧
      (fun h => M.center + σ n • h) '' window j ⊆ U := by
    have hsmall := (hσ.const_mul ((j : ℝ) + 1)).eventually
      (gt_mem_nhds (show ((j : ℝ) + 1) * 0 < 1 / ((j : ℝ) + 1) by
        simp only [mul_zero]
        positivity))
    filter_upwards [hevent j, hsmall, M.countWindow_eventually_subset (hcompact j) hσ]
      with n hr hs hu
    exact ⟨hr, hs.le, hu⟩
  obtain ⟨k, hk, hd⟩ := exists_eventual_diagonal _ hQ
  refine ⟨K, ρ, hρ, k, hk, ?_, hd.mono (fun _ h => h.2.2), ?_, ?_⟩
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
    exact squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (hd.mono fun _ h => h.2.1) ht
  · intro n
    exact countChannelModelEstimator_isApproxDP (K (k n)) q₀ f hf hκ hκ1
      (hε n) (hδ n) W 0 (ρ (k n)) (Ψ M.center) (σ n)
  · have he : Tendsto (fun n => ENNReal.ofReal (2 / ((k n : ℝ) + 1))) atTop (𝓝 0) := by
      have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).comp hk
      simpa only [Function.comp_def, mul_one_div, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    have hv : Tendsto (fun n => V + ENNReal.ofReal (2 / ((k n : ℝ) + 1))) atTop (𝓝 V) := by
      simpa only [add_zero] using tendsto_const_nhds.add he
    exact (limsup_le_limsup (hd.mono fun _ h => h.1)
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq hv.limsup_eq

end CentralL1DensityModel
end FormalDP
