import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectiveSampling

/-!
# DP efficiency across all privacy and sampling regimes

`cor:all-regime-efficiency` and `eq:all-regime-minimax-risk`. The finite
canonical partition constant is extended at infinity by the Fisher value;
`canonicalProjective_sampling_tendsto` proves this is its actual endpoint.
The same selected window and private sequence give both risk limits. The
arbitrary-window converse and `eq:fixed-window-minimax-characterization`
retain the estimator infimum inside the sample-size risk.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP.CentralDQMDensityModel
attribute [local instance] Classical.propDecidable

/-- The canonical DP efficiency constant for finite or infinite λ. The
infinite branch agrees with the proved limit of the finite partition constant. -/
def allRegimeEfficiencyConstant
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U) (κ : ℝ) (lam : ℝ≥0∞)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) : ℝ≥0∞ :=
  let M₀ := M.toCentralL1
  let A := dpAmbientScoreMap M₀.centerLaw M₀.score
    (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
  if lam = ⊤ then
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose))
  else dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
    (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam.toNNReal A J W

@[simp] theorem allRegimeEfficiencyConstant_coe
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U) (κ : ℝ) (lam : ℝ≥0)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    M.allRegimeEfficiencyConstant  κ lam J W =
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W := by
  simp [allRegimeEfficiencyConstant]

@[simp] theorem allRegimeEfficiencyConstant_top
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U) (κ : ℝ)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    M.allRegimeEfficiencyConstant  κ ⊤ J W =
      ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
        (operatorMatrix p (fisherInformation M.score))⁻¹ *
          (rectangularOperatorMatrix J).transpose)) := by
  simp [allRegimeEfficiencyConstant]

/-- The extended value at infinity is the genuine sampling endpoint, not
only a case definition. -/
theorem allRegimeEfficiencyConstant_sampling_tendsto
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun lam : ℝ≥0 => M.allRegimeEfficiencyConstant  κ lam J W) atTop
      (𝓝 (M.allRegimeEfficiencyConstant  κ ⊤ J W)) := by
  simpa only [allRegimeEfficiencyConstant_coe, allRegimeEfficiencyConstant_top] using
    M.canonicalProjective_sampling_tendsto  hI J W hW hκ hκ1

/-- At λ = 0 the same extended constant equals the full ambient profile
constant, with identifiability supplied by Fisher positivity. -/
theorem allRegimeEfficiencyConstant_zero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    M.allRegimeEfficiencyConstant  κ 0 J W = ambientProfileConstant κ A J W := by
  intro M₀ A
  rw [show (0 : ℝ≥0∞) = ((0 : ℝ≥0) : ℝ≥0∞) from rfl,
    allRegimeEfficiencyConstant_coe]
  exact canonicalProjective_zero_eq_ambientProfileConstant_of_fisher_pos
    M₀.centerLaw M.score hI κ hκ hκ1 J W hW

/-- `cor:all-regime-efficiency`: one original-budget private estimator sequence
and one sufficiently slow original q₀ window attain the same extended constant
as the full global DP minimax problem. Includes λ = 0, finite positive λ,
λ = ∞, κ endpoints, rank-deficient targets and every finite fallback index. -/
theorem exists_allRegime_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := M.allRegimeEfficiencyConstant  κ lam J W
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel X n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖A h‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop (𝓝 C) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop (𝓝 C) := by
  classical
  by_cases htop : lam = ⊤
  · subst lam
    have hWpsd : PositiveSemidefinite W := by
      refine ⟨hW.1, fun x => ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · exact (hW.2 x hx).le
    simpa only [allRegimeEfficiencyConstant_top] using
      M.exists_sampling_efficiency_attaining_sequence  hI ψ J hψ W hWpsd
        ε δ hε hδ hγ0 hτ hshare (ENNReal.tendsto_ofReal_nhds_top.mp hlam)
  · have hlreal : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop
        (𝓝 (lam.toNNReal : ℝ)) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _),
        ENNReal.coe_toNNReal_eq_toReal] using
        (ENNReal.tendsto_toReal htop).comp hlam
    simpa only [allRegimeEfficiencyConstant, ite_eq_right htop] using
      M.exists_projective_efficiency_attaining_sequence  hI ψ J hψ W hW
        ε δ hε hδ hτ lam.toNNReal hlreal hshare

private theorem zeroLambda_q0_sequence_liminf
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (N : ∀ n, EstimatorKernel X n m)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ambientProfileConstant κ A J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  intro M₀ A
  let τ := fun n => dpTau n (ε n) (δ n)
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let T := fun n => {θ : U | θ.val ∈
    (fun h => M.center + σ n • h) '' {h | ‖A h‖ ≤ R n}}
  let risk := fun n => worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W (T n)
  have hscale : Tendsto (fun n => τ n * σ n) atTop (𝓝 1) := by
    simpa only [add_zero, Real.sqrt_one] using
      dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlam
  have hpos := hscale.eventually (lt_mem_nhds zero_lt_one)
  have hinv : Tendsto (fun n => (τ n * σ n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hscale.inv₀ one_ne_zero
  have hT (h : E p) : ∀ᶠ n in atTop,
      localParameterLine ⟨M₀.center, M₀.center_mem⟩ h (τ n)⁻¹ ∈ T n := by
    have heq := (tendsto_inv_atTop_zero.comp hτ).eventually (M₀.parameterLine_eventually_eq h)
    filter_upwards [heq, hpos, hinv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hR.eventually_ge_atTop (2 * ‖A h‖)] with n heq hn hi hRn
    refine ⟨(τ n * σ n)⁻¹ • h, ?_, ?_⟩
    · change ‖A ((τ n * σ n)⁻¹ • h)‖ ≤ R n
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
      exact (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)).trans hRn
    · change (localParameterLine ⟨M₀.center, M₀.center_mem⟩ h (τ n)⁻¹).val =
        M₀.center + (τ n)⁻¹ • h at heq
      change M.center + σ n • ((τ n * σ n)⁻¹ • h) = _
      rw [heq, smul_smul]
      congr 1
      congr 1
      have hs := (mul_ne_zero_iff.mp hn.ne').2
      field_simp [hs]
  have hraw := M₀.ambientProfileConstant_le_sequence_liminf N ψ J hψ W hW ε δ
    hN hε hδ hτ hshare hκ hκ1 T hT
  have hc : Tendsto (fun n => ENNReal.ofReal (((τ n * σ n)^2)⁻¹)) atTop (𝓝 1) := by
    have ht := (hscale.pow 2).inv₀ (by norm_num : (1 : ℝ)^2 ≠ 0)
    simpa only [one_pow, inv_one, ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hmul := ENNReal.le_liminf_mul
    (u := fun n => ENNReal.ofReal (((τ n * σ n)^2)⁻¹))
    (v := fun n => ENNReal.ofReal ((τ n)^2) * risk n) (f := atTop)
  rw [hc.liminf_eq, one_mul] at hmul
  apply (hraw.trans hmul).trans_eq
  apply liminf_congr
  filter_upwards [hpos] with n hn
  have ht := (mul_ne_zero_iff.mp hn.ne').1
  have hsq : σ n ^ 2 = dpSigmaSq n (ε n) (δ n) :=
    Real.sq_sqrt (by unfold dpSigmaSq; positivity)
  change ENNReal.ofReal (((τ n * σ n)^2)⁻¹) *
    (ENNReal.ofReal ((τ n)^2) * risk n) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_pow, hsq]
  field_simp [ht]

/-- The all-regime constant bounds every original-budget private sequence
on every diverging q₀ window. Only the parameter-domain intersection is used;
no slow-window target remainder or uniform risk hypothesis is supplied. -/
theorem allRegime_q0_sequence_liminf
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (N : ∀ n, EstimatorKernel X n m)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    M.allRegimeEfficiencyConstant  κ lam J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  by_cases htop : lam = ⊤
  · subst lam
    have hWpsd : PositiveSemidefinite W := by
      refine ⟨hW.1, fun x => ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · exact (hW.2 x hx).le
    simpa only [allRegimeEfficiencyConstant_top] using
      M.sampling_q0_sequence_liminf hI ψ J hψ W hWpsd ε δ hε hδ hτ
        (ENNReal.tendsto_ofReal_nhds_top.mp hlam) R hR N
  · have hlreal : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop
        (𝓝 (lam.toNNReal : ℝ)) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _),
        ENNReal.coe_toNNReal_eq_toReal] using (ENNReal.tendsto_toReal htop).comp hlam
    by_cases hz : lam = 0
    · subst lam
      have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
      have hκ : 0 ≤ κ := ge_of_tendsto hshare
        (hγ.mono fun n hn => dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
      have hκ1 : κ ≤ 1 := le_of_tendsto hshare
        (hγ.mono fun n hn => dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
      simpa only [M.allRegimeEfficiencyConstant_zero  hI J W hW hκ hκ1] using
        M.zeroLambda_q0_sequence_liminf N ψ J hψ W hW ε δ hε hδ hN hτ
          (by simpa only [ENNReal.toNNReal_zero, NNReal.coe_zero] using hlreal)
          hshare hκ hκ1 R hR
    · have hpos : 0 < lam.toNNReal := by
        exact ENNReal.toNNReal_pos hz htop
      simpa only [allRegimeEfficiencyConstant, ite_eq_right htop] using
        M.canonicalProjective_le_q0_sequence_liminf hI N ψ J hψ W hW
          ε δ hε hδ hN hτ lam.toNNReal hpos hlreal hshare R hR

/-- The arbitrary-window converse for the entire global DP minimax class,
with the estimator infimum kept inside each sample-size risk. -/
theorem allRegime_q0_minimax_liminf
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    M.allRegimeEfficiencyConstant  κ lam J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  intro M₀ A
  apply (approxDPMinimax_liminf_iff_sequences M₀.modelLaw (fun θ : U => ψ θ.val)
    ε δ hε hδ W _ _ _).mpr
  intro N
  exact M.allRegime_q0_sequence_liminf hI (fun n => (N n).val) ψ J hψ W hW
    ε δ hε hδ (fun n => (N n).property) hτ lam hlam hshare R hR

/-- `eq:fixed-window-minimax-characterization`: first take the sample-size
liminf at each fixed finite radius, then take the radius supremum. The lower
bound uses a diverging diagonal; the upper bound uses the same actual attained
minimax limit. The infimum over global DP estimators stays inside each risk. -/
theorem allRegime_fixedWindow_minimax_characterization
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    (⨆ R : ℝ≥0, liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ (R : ℝ)}}) atTop) =
      M.allRegimeEfficiencyConstant  κ lam J W := by
  intro M₀ A
  let value := fun (R : ℝ) n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
      {θ : U | θ.val ∈
        (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
          {h | ‖A h‖ ≤ R}}
  change (⨆ R : ℝ≥0, liminf (value R) atTop) = _
  apply le_antisymm
  · obtain ⟨S, N, _, hS, _, _, _, _, hmin⟩ :=
      M.exists_allRegime_efficiency_attaining_sequence  hI ψ J hψ W hW
        ε δ hε hδ hγ0 hτ lam hlam hshare
    apply iSup_le
    intro R
    have hc : ∀ᶠ n in atTop, value R n ≤ value (S n) n := by
      filter_upwards [hS.eventually_ge_atTop (R : ℝ)] with n hn
      apply mul_le_mul_right
      apply approxDPMinimaxRisk_mono_set
      rintro θ ⟨h, hh, he⟩
      exact ⟨h, hh.trans hn, he⟩
    exact (liminf_le_liminf hc (by isBoundedDefault) (by isBoundedDefault)).trans_eq hmin.liminf_eq
  · have hdiag : M.allRegimeEfficiencyConstant  κ lam J W ≤
        ⨆ j : ℕ, liminf (value (j : ℝ)) atTop := by
      apply le_iSup_liminf_of_diverging_diagonal_lower
      intro k hk
      exact M.allRegime_q0_minimax_liminf hI ψ J hψ W hW
        ε δ hε hδ hτ lam hlam hshare (fun n => (k n : ℝ))
          (tendsto_natCast_atTop_atTop.comp hk)
    exact hdiag.trans (iSup_le fun j => le_iSup (fun R : ℝ≥0 => liminf (value R) atTop) (j : ℝ≥0))

end FormalDP.CentralDQMDensityModel

namespace FormalDP.DQMDensityModel
attribute [local instance] Classical.propDecidable

/-- The canonical DP efficiency constant for finite or infinite λ. The
infinite branch agrees with the proved limit of the finite partition constant. -/
def allRegimeEfficiencyConstant
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U) (κ : ℝ) (lam : ℝ≥0∞)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) : ℝ≥0∞ :=
  let M₀ := M.toCentralL1 θ₀
  let A := dpAmbientScoreMap M₀.centerLaw M₀.score
    (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
  if lam = ⊤ then
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose))
  else dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
    (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam.toNNReal A J W

@[simp] theorem allRegimeEfficiencyConstant_coe
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U) (κ : ℝ) (lam : ℝ≥0)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    M.allRegimeEfficiencyConstant θ₀ κ lam J W =
      dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W := by
  simp [allRegimeEfficiencyConstant]

@[simp] theorem allRegimeEfficiencyConstant_top
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U) (κ : ℝ)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) :
    M.allRegimeEfficiencyConstant θ₀ κ ⊤ J W =
      ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
        (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
          (rectangularOperatorMatrix J).transpose)) := by
  simp [allRegimeEfficiencyConstant]

/-- The extended value at infinity is the genuine sampling endpoint, not
only a case definition. -/
theorem allRegimeEfficiencyConstant_sampling_tendsto
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun lam : ℝ≥0 => M.allRegimeEfficiencyConstant θ₀ κ lam J W) atTop
      (𝓝 (M.allRegimeEfficiencyConstant θ₀ κ ⊤ J W)) := by
  exact CentralDQMDensityModel.allRegimeEfficiencyConstant_sampling_tendsto
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (J := J) (W := W)
    (hW := hW) (κ := κ) (hκ := hκ) (hκ1 := hκ1)

/-- At λ = 0 the same extended constant equals the full ambient profile
constant, with identifiability supplied by Fisher positivity. -/
theorem allRegimeEfficiencyConstant_zero
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    M.allRegimeEfficiencyConstant θ₀ κ 0 J W = ambientProfileConstant κ A J W := by
  exact CentralDQMDensityModel.allRegimeEfficiencyConstant_zero
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (J := J) (W := W)
    (hW := hW) (κ := κ) (hκ := hκ) (hκ1 := hκ1)

/-- `cor:all-regime-efficiency`: one original-budget private estimator sequence
and one sufficiently slow original q₀ window attain the same extended constant
as the full global DP minimax problem. Includes λ = 0, finite positive λ,
λ = ∞, κ endpoints, rank-deficient targets and every finite fallback index. -/
theorem exists_allRegime_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := M.allRegimeEfficiencyConstant θ₀ κ lam J W
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel X n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖A h‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop (𝓝 C) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop (𝓝 C) := by
  exact CentralDQMDensityModel.exists_allRegime_efficiency_attaining_sequence
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hγ0 := hγ0) (hτ := hτ) (lam := lam)
    (hlam := hlam) (κ := κ) (hshare := hshare)

private theorem zeroLambda_q0_sequence_liminf
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (N : ∀ n, EstimatorKernel X n m)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ambientProfileConstant κ A J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  intro M₀ A
  let τ := fun n => dpTau n (ε n) (δ n)
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let T := fun n => {θ : U | θ.val ∈
    (fun h => θ₀.val + σ n • h) '' {h | ‖A h‖ ≤ R n}}
  let risk := fun n => worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W (T n)
  have hscale : Tendsto (fun n => τ n * σ n) atTop (𝓝 1) := by
    simpa only [add_zero, Real.sqrt_one] using
      dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlam
  have hpos := hscale.eventually (lt_mem_nhds zero_lt_one)
  have hinv : Tendsto (fun n => (τ n * σ n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hscale.inv₀ one_ne_zero
  have hT (h : E p) : ∀ᶠ n in atTop,
      localParameterLine ⟨M₀.center, M₀.center_mem⟩ h (τ n)⁻¹ ∈ T n := by
    have heq := (tendsto_inv_atTop_zero.comp hτ).eventually (M₀.parameterLine_eventually_eq h)
    filter_upwards [heq, hpos, hinv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hR.eventually_ge_atTop (2 * ‖A h‖)] with n heq hn hi hRn
    refine ⟨(τ n * σ n)⁻¹ • h, ?_, ?_⟩
    · change ‖A ((τ n * σ n)⁻¹ • h)‖ ≤ R n
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
      exact (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)).trans hRn
    · change (localParameterLine ⟨M₀.center, M₀.center_mem⟩ h (τ n)⁻¹).val =
        M₀.center + (τ n)⁻¹ • h at heq
      change θ₀.val + σ n • ((τ n * σ n)⁻¹ • h) = _
      rw [heq, smul_smul]
      congr 1
      congr 1
      have hs := (mul_ne_zero_iff.mp hn.ne').2
      field_simp [hs]
  have hraw := M₀.ambientProfileConstant_le_sequence_liminf N ψ J hψ W hW ε δ
    hN hε hδ hτ hshare hκ hκ1 T hT
  have hc : Tendsto (fun n => ENNReal.ofReal (((τ n * σ n)^2)⁻¹)) atTop (𝓝 1) := by
    have ht := (hscale.pow 2).inv₀ (by norm_num : (1 : ℝ)^2 ≠ 0)
    simpa only [one_pow, inv_one, ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hmul := ENNReal.le_liminf_mul
    (u := fun n => ENNReal.ofReal (((τ n * σ n)^2)⁻¹))
    (v := fun n => ENNReal.ofReal ((τ n)^2) * risk n) (f := atTop)
  rw [hc.liminf_eq, one_mul] at hmul
  apply (hraw.trans hmul).trans_eq
  apply liminf_congr
  filter_upwards [hpos] with n hn
  have ht := (mul_ne_zero_iff.mp hn.ne').1
  have hsq : σ n ^ 2 = dpSigmaSq n (ε n) (δ n) :=
    Real.sq_sqrt (by unfold dpSigmaSq; positivity)
  change ENNReal.ofReal (((τ n * σ n)^2)⁻¹) *
    (ENNReal.ofReal ((τ n)^2) * risk n) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_pow, hsq]
  field_simp [ht]

/-- The all-regime constant bounds every original-budget private sequence
on every diverging q₀ window. Only the parameter-domain intersection is used;
no slow-window target remainder or uniform risk hypothesis is supplied. -/
theorem allRegime_q0_sequence_liminf
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (N : ∀ n, EstimatorKernel X n m)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    M.allRegimeEfficiencyConstant θ₀ κ lam J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  exact CentralDQMDensityModel.allRegime_q0_sequence_liminf
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (N := N) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hN := hN) (hτ := hτ) (lam := lam)
    (hlam := hlam) (κ := κ) (hshare := hshare) (R := R) (hR := hR)

/-- The arbitrary-window converse for the entire global DP minimax class,
with the estimator infimum kept inside each sample-size risk. -/
theorem allRegime_q0_minimax_liminf
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    M.allRegimeEfficiencyConstant θ₀ κ lam J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  exact CentralDQMDensityModel.allRegime_q0_minimax_liminf
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hτ := hτ) (lam := lam)
    (hlam := hlam) (κ := κ) (hshare := hshare) (R := R) (hR := hR)

/-- `eq:fixed-window-minimax-characterization`: first take the sample-size
liminf at each fixed finite radius, then take the radius supremum. The lower
bound uses a diverging diagonal; the upper bound uses the same actual attained
minimax limit. The infimum over global DP estimators stays inside each risk. -/
theorem allRegime_fixedWindow_minimax_characterization
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    (⨆ R : ℝ≥0, liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ (R : ℝ)}}) atTop) =
      M.allRegimeEfficiencyConstant θ₀ κ lam J W := by
  exact CentralDQMDensityModel.allRegime_fixedWindow_minimax_characterization
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hγ0 := hγ0) (hτ := hτ) (lam := lam)
    (hlam := hlam) (κ := κ) (hshare := hshare)

end FormalDP.DQMDensityModel
