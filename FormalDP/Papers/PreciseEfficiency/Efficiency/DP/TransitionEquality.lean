import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.CountPartitionRisk
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.PrivacyRegimeEquality

/-!
# General approximate-DP transition efficiency

`thm:projective-efficiency`, every finite `0 ≤ λ < ∞`.
Positive finite-partition L² approximation removes the uniform residual in the
original q₀-window lower bound. The resulting projective lower bound is matched
by one actual count estimator sequence and one sufficiently slow window.
At λ = 0, the privacy-regime sequence is kept unchanged while its radius is
converted by the exact factor τσ. Both risks are then expressed on the same
σ scale and the canonical zero-endpoint constant is identified.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP.CentralDQMDensityModel

/-- The canonical projective value bounds every globally private sequence on
any diverging original score window. The partition infimum is taken separately
for each fixed radius, before the radius supremum. -/
theorem canonicalProjective_le_q0_sequence_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (N : ∀ n, Mechanism X (E m) n)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0) (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (Rn : ℕ → ℝ) (hRn : Tendsto Rn atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ Rn n}}) atTop := by
  classical
  intro M₀ A
  unfold dpCanonicalProjectiveConstant dpProjectiveProfileConstant
  refine iSup_le fun R => ?_
  obtain ⟨C, hC, hpart⟩ := M.fixedPartition_q0Risk_lower  hI N ψ J hψ W hW
    ε δ hε hδ hN hτ lam hlam_pos hlam hk R Rn hRn
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  have hCp : 0 < C + 1 := by linarith
  obtain ⟨k, f, hf, hp, herr⟩ := exists_option_positive_partition_cellMean_L2
    (P := M₀.centerLaw) M.score.toFun M.score.memLp
    (div_pos (show 0 < (η : ℝ) from hη) hCp)
  have hlow := hpart k f hf hp
  have hcost : ENNReal.ofReal (C * Real.sqrt (∫ x, ‖M.score.toFun x
      - M.scoreCellMean f (f x)‖ ^ 2 ∂M₀.centerLaw)) ≤ (η : ENNReal) := by
    change Real.sqrt (∫ x, ‖M.score.toFun x
      - M.scoreCellMean f (f x)‖ ^ 2 ∂M₀.centerLaw) < (η : ℝ) / (C + 1) at herr
    have hlt := (lt_div_iff₀ hCp).mp herr
    have hnonneg := Real.sqrt_nonneg (∫ x, ‖M.score.toFun x
      - M.scoreCellMean f (f x)‖ ^ 2 ∂M₀.centerLaw)
    calc
      _ ≤ ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = _ := ENNReal.ofReal_coe_nnreal
  exact iInf_le_of_le (⟨k, f, hf⟩ : DPFinitePartition X)
    (hlow.trans (add_le_add le_rfl hcost))

/-- The transition-regime lower bound for the original global DP mechanism
class, with the minimax infimum inside the sample-size limit. -/
theorem canonicalProjective_le_q0_minimax_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0) (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (Rn : ℕ → ℝ) (hRn : Tendsto Rn atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ Rn n}}) atTop := by
  intro M₀ A
  apply (approxDPMinimax_liminf_iff_sequences M₀.modelLaw (fun θ : U => ψ θ.val)
    ε δ hε hδ W _ _ _).mpr
  intro N
  exact M.canonicalProjective_le_q0_sequence_liminf hI (fun n => (N n).val)
    ψ J hψ W hW ε δ hε hδ (fun n => (N n).property) hτ lam hlam_pos hlam hk Rn hRn

/-- `thm:projective-efficiency` and `lem:projective-risk-attainment` for finite
positive λ: one actual globally private estimator and one original q₀ window
attain the canonical projective constant, as does the full minimax risk.
The window is contained in the model domain at every sample size; finite zero
budget prefixes, κ = 0 or 1, zero dimensions, and infinite limits are retained. -/
theorem exists_transition_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0) (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W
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
  intro M₀ A C
  have hκ0 : 0 ≤ κ := ge_of_tendsto hshare
    ((dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ).mono fun n hn =>
      dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare
    ((dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ).mono fun n hn =>
      dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hWpsd : PositiveSemidefinite W := by
    refine ⟨hW.1, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (hW.2 x hx).le
  obtain ⟨par, hp, _href, K, ρ, hρ, k, _hmono, hk, hσ, hU, hDP, hup⟩ :=
    M.exists_canonicalProjective_expanding_attainment  hI hκ0 hκ1
      ε δ hε hδ hτ lam hlam hshare W hWpsd ψ J hψ
  let r := fun n => (k n : ℝ) + 1
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let q₀ := fun j => M₀.partitionParameter (par j).f (par j).measurable_f (hp j) M₀.center
  let N : ∀ n, EstimatorKernel X n m := fun n =>
    countChannelModelEstimator (n := n) (K (k n)) (q₀ (k n))
      (par (k n)).f (par (k n)).measurable_f (dpCalibratedEta κ (ε n) (δ n))
      W 0 (ρ (k n)) (ψ M₀.center) (σ n)
  let T := fun (R : ℕ → ℝ) n => {θ : U | θ.val ∈
    (fun h => M.center + σ n • h) '' {h | ‖A h‖ ≤ R n}}
  have hN (n : ℕ) : IsApproxDP (N n) (ε n) (δ n) := hDP n
  have hr : Tendsto r atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds
  have hlow := M.canonicalProjective_le_q0_minimax_liminf hI ψ J hψ W hW
    ε δ hε hδ hτ lam hlam_pos hlam hshare r hr
  have hcompare (n : ℕ) :
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W (T r n) ≤
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W (T r n) :=
    mul_le_mul_right (approxDPMinimaxRisk_le M₀.modelLaw (fun θ : U => ψ θ.val)
      (N n) (hN n) W _) _
  have hactual : Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W (T r n))
      atTop (𝓝 C) :=
    tendsto_of_le_liminf_of_limsup_le
      (hlow.trans (liminf_le_liminf (Filter.Eventually.of_forall hcompare)
        (by isBoundedDefault) (by isBoundedDefault))) hup
      (by isBoundedDefault) (by isBoundedDefault)
  have hminimax := tendsto_of_le_liminf_of_limsup_le hlow
    ((limsup_le_limsup (Filter.Eventually.of_forall hcompare)
      (by isBoundedDefault) (by isBoundedDefault)).trans hup)
    (by isBoundedDefault) (by isBoundedDefault)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hU
  let R := fun n => if n₀ ≤ n then r n else 0
  have heq : R =ᶠ[atTop] r := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [R, ite_eq_left hn]
  have hident : Function.Injective A :=
    dpAmbientScoreMap_injective_of_fisher_pos _ M.score hI
  refine ⟨R, N, ?_, hr.congr' heq.symm, ?_, hN, ?_, ?_, ?_⟩
  · intro n
    dsimp [R, r]
    split <;> positivity
  · apply hσ.congr'
    filter_upwards [heq] with n hn
    rw [hn]
  · intro n
    by_cases hn : n₀ ≤ n
    · have hdomain : (fun h => M.center + σ n • h) '' {h | ‖A h‖ ≤ r n} ⊆ U :=
        hn₀ n hn
      simpa only [R, ite_eq_left hn] using hdomain
    · rintro θ ⟨h, hh, rfl⟩
      change ‖A h‖ ≤ R n at hh
      simp only [R, ite_eq_right hn] at hh
      have hz : A h = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
      have hh0 : h = 0 := hident (hz.trans A.map_zero.symm)
      simpa only [hh0, smul_zero, add_zero] using M.center_mem
  · apply hactual.congr'
    filter_upwards [heq] with n hn
    simp only [T, hn, σ]
  · apply hminimax.congr'
    filter_upwards [heq] with n hn
    simp only [M₀, A, hn]

/-- `thm:projective-efficiency` in its full finite-λ range, including λ = 0.
The zero branch changes only the radius and normalization of the already
constructed privacy-regime sequence. The exact window identity and scale
factor τσ → 1 preserve both the actual and full minimax risk limits. -/
theorem exists_projective_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W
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
  by_cases hlam0 : lam = 0
  swap
  · exact M.exists_transition_efficiency_attaining_sequence  hI ψ J hψ W hW
      ε δ hε hδ hτ lam (pos_iff_ne_zero.mpr hlam0) hlam hshare
  subst lam
  intro M₀ A C
  have hκ0 : 0 ≤ κ := ge_of_tendsto hshare
    ((dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ).mono fun n hn =>
      dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare
    ((dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ).mono fun n hn =>
      dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hident : Function.Injective A :=
    dpAmbientScoreMap_injective_of_fisher_pos _ M.score hI
  obtain ⟨S, N, hSnn, hS, hslow, hDP, hU, hactual, hminimax⟩ :=
    M₀.exists_privacyRegime_efficiency_attaining_sequence hident ψ J hψ W hW
      ε δ hε hδ hτ hlam hκ0 hκ1 hshare
  let τ := fun n => dpTau n (ε n) (δ n)
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let R := fun n => if 0 < τ n * σ n then S n / (τ n * σ n) else 0
  have hτnn (n : ℕ) : 0 ≤ τ n := dpTau_nonneg n (hε n) (hδ n)
  have hscale : Tendsto (fun n => τ n * σ n) atTop (𝓝 1) := by
    simpa only [NNReal.coe_zero, zero_add, add_zero, Real.sqrt_one] using
      dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlam
  have hpos : ∀ᶠ n in atTop, 0 < τ n * σ n := hscale.eventually (lt_mem_nhds zero_lt_one)
  have hτpos (n : ℕ) (hz : 0 < τ n * σ n) : 0 < τ n :=
    (mul_pos_iff.mp hz).elim (fun h => h.1)
      (fun h => False.elim ((not_lt_of_ge (hτnn n)) h.1))
  have hsigpos (n : ℕ) (hz : 0 < τ n * σ n) : 0 < σ n :=
    (mul_pos_iff_of_pos_left (hτpos n hz)).mp hz
  have heq : R =ᶠ[atTop] (fun n => S n / (τ n * σ n)) := by
    filter_upwards [hpos] with n hn
    simp only [R, ite_eq_left hn]
  have hR : Tendsto R atTop atTop := by
    have hi : Tendsto (fun n => (τ n * σ n)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hscale.inv₀ one_ne_zero
    have hr := hS.atTop_mul_pos zero_lt_one hi
    exact (show Tendsto (fun n => S n / (τ n * σ n)) atTop atTop from
      by simpa only [div_eq_mul_inv] using hr).congr' heq.symm
  have hset (n : ℕ) (hz : 0 < τ n * σ n) :
      (fun h => M.center + σ n • h) '' {h | ‖A h‖ ≤ R n} =
      (fun h => M.center + (τ n)⁻¹ • h) '' {h | ‖A h‖ ≤ S n} := by
    have ht := hτpos n hz
    have hs := hsigpos n hz
    simp only [R, ite_eq_left hz]
    ext θ
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨(τ n * σ n) • h, ?_, ?_⟩
      · change ‖A ((τ n * σ n) • h)‖ ≤ S n
        rw [map_smul, norm_smul, Real.norm_of_nonneg hz.le]
        simpa only [mul_comm] using (le_div_iff₀ hz).mp hh
      · dsimp only
        congr 1
        rw [smul_smul]
        congr 1
        field_simp [ht.ne']
    · rintro ⟨h, hh, rfl⟩
      refine ⟨(τ n * σ n)⁻¹ • h, ?_, ?_⟩
      · change ‖A ((τ n * σ n)⁻¹ • h)‖ ≤ S n / (τ n * σ n)
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le),
          div_eq_mul_inv, mul_comm (S n)]
        exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hz.le)
      · dsimp only
        congr 1
        rw [smul_smul]
        congr 1
        field_simp [ht.ne', hs.ne']
  let T := fun n => {θ : U | θ.val ∈
    (fun h => M.center + σ n • h) '' {h | ‖A h‖ ≤ R n}}
  have hsets : ∀ᶠ n in atTop, T n = M₀.scoreHalfTangentWindow S τ n := by
    filter_upwards [hpos] with n hn
    ext θ
    change θ.val ∈ (fun h => M.center + σ n • h) '' {h | ‖A h‖ ≤ R n} ↔ _
    rw [hset n hn]
    change (∃ h, ‖A h‖ ≤ S n ∧ M.center + (τ n)⁻¹ • h = θ.val) ↔
      ∃ h, ‖A h‖ ≤ S n ∧ θ.val = M.center + (τ n)⁻¹ • h
    simp only [eq_comm]
  have hC : C = ambientProfileConstant κ M₀.scoreHalfTangentCoordinate J W :=
    canonicalProjective_zero_eq_ambientProfileConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered hident
      κ hκ0 hκ1 J W hW
  have htransfer (a : ℕ → ℝ≥0∞)
      (ha : Tendsto (fun n => ENNReal.ofReal ((τ n)^2) * a n) atTop
        (𝓝 (ambientProfileConstant κ M₀.scoreHalfTangentCoordinate J W))) :
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) * a n)
        atTop (𝓝 C) := by
    have ht : Tendsto (fun n => ((τ n * σ n)^2)⁻¹) atTop (𝓝 1) := by
      simpa only [one_pow, inv_one] using (hscale.pow 2).inv₀ (by norm_num)
    have hc : Tendsto (fun n => ENNReal.ofReal (((τ n * σ n)^2)⁻¹)) atTop (𝓝 1) := by
      simpa only [ENNReal.ofReal_one, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    have hm := ENNReal.Tendsto.mul hc (Or.inl one_ne_zero) ha (Or.inr ENNReal.one_ne_top)
    rw [one_mul, ← hC] at hm
    apply hm.congr'
    filter_upwards [hpos] with n hn
    have ht := hτpos n hn
    have hspos : 0 < dpSigmaSq n (ε n) (δ n) := Real.sqrt_pos.mp (hsigpos n hn)
    have hsq : σ n ^ 2 = dpSigmaSq n (ε n) (δ n) := Real.sq_sqrt hspos.le
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [mul_pow, hsq]
    field_simp [ht.ne', hspos.ne']
  refine ⟨R, N, ?_, hR, ?_, hDP, ?_, ?_, ?_⟩
  · intro n
    dsimp [R]
    split
    · exact div_nonneg (hSnn n) (le_of_lt ‹0 < τ n * σ n›)
    · exact le_refl _
  · apply hslow.congr'
    filter_upwards [hpos] with n hn
    have ht := hτpos n hn
    have hs := hsigpos n hn
    dsimp [R]
    rw [ite_eq_left hn]
    change S n / τ n = S n / (τ n * σ n) * σ n
    field_simp [ht.ne', hs.ne']
  · intro n
    by_cases hn : 0 < τ n * σ n
    · rw [hset n hn]
      exact hU n
    · rintro θ ⟨h, hh, rfl⟩
      change ‖A h‖ ≤ R n at hh
      simp only [R, ite_eq_right hn] at hh
      have hz : A h = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
      have hh0 : h = 0 := hident (hz.trans A.map_zero.symm)
      simpa only [hh0, smul_zero, add_zero] using M.center_mem
  · apply (htransfer _ hactual).congr'
    filter_upwards [hsets] with n hn
    change ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
        (M₀.scoreHalfTangentWindow S τ n) =
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W (T n)
    rw [hn]
  · apply (htransfer _ hminimax).congr'
    filter_upwards [hsets] with n hn
    change ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
        (M₀.scoreHalfTangentWindow S τ n) =
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W (T n)
    rw [hn]

end FormalDP.CentralDQMDensityModel

namespace FormalDP.DQMDensityModel

/-- The canonical projective value bounds every globally private sequence on
any diverging original score window. The partition infimum is taken separately
for each fixed radius, before the radius supremum. -/
theorem canonicalProjective_le_q0_sequence_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (N : ∀ n, Mechanism X (E m) n)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hN : ∀ n, IsApproxDP (N n) (ε n) (δ n))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0) (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (Rn : ℕ → ℝ) (hRn : Tendsto Rn atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ Rn n}}) atTop := by
  exact CentralDQMDensityModel.canonicalProjective_le_q0_sequence_liminf
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (N := N) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hN := hN) (hτ := hτ) (lam := lam)
    (hlam_pos := hlam_pos) (hlam := hlam) (κ := κ) (hk := hk) (Rn := Rn) (hRn := hRn)

/-- The transition-regime lower bound for the original global DP mechanism
class, with the minimax infimum inside the sample-size limit. -/
theorem canonicalProjective_le_q0_minimax_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0) (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (Rn : ℕ → ℝ) (hRn : Tendsto Rn atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ Rn n}}) atTop := by
  exact CentralDQMDensityModel.canonicalProjective_le_q0_minimax_liminf
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hτ := hτ) (lam := lam)
    (hlam_pos := hlam_pos) (hlam := hlam) (κ := κ) (hk := hk) (Rn := Rn) (hRn := hRn)

/-- `thm:projective-efficiency` and `lem:projective-risk-attainment` for finite
positive λ: one actual globally private estimator and one original q₀ window
attain the canonical projective constant, as does the full minimax risk.
The window is contained in the model domain at every sample size; finite zero
budget prefixes, κ = 0 or 1, zero dimensions, and infinite limits are retained. -/
theorem exists_transition_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0) (hlam_pos : 0 < lam)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W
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
  exact CentralDQMDensityModel.exists_transition_efficiency_attaining_sequence
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hτ := hτ) (lam := lam)
    (hlam_pos := hlam_pos) (hlam := hlam) (κ := κ) (hshare := hshare)

/-- `thm:projective-efficiency` in its full finite-λ range, including λ = 0.
The zero branch changes only the radius and normalization of the already
constructed privacy-regime sequence. The exact window identity and scale
factor τσ → 1 preserve both the actual and full minimax risk limits. -/
theorem exists_projective_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W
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
  exact CentralDQMDensityModel.exists_projective_efficiency_attaining_sequence
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hτ := hτ) (lam := lam)
    (hlam := hlam) (κ := κ) (hshare := hshare)

end FormalDP.DQMDensityModel
