import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.SamplingAttainment
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectiveEndpoints
import FormalDP.Papers.PreciseEfficiency.LowerBounds.ApproximateDP
import FormalDP.Papers.PreciseEfficiency.Setup.DPBudgetLimit

/-!
# General approximate-DP sampling efficiency

`thm:sampling-efficiency` and `eq:sampling-minimax-risk`. The nonprivate
general-target Fisher lower bound is transported to every expanding original
q₀ window and the common σ normalization. The actual influence sequence then
attains the same limit as the entire global approximate-DP minimax class.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace FormalDP.CentralDQMDensityModel

/-- A positive limiting sampling share multiplies the Fisher lower bound on
any expanding original q₀ window. The actual estimator sequence is arbitrary.
This includes finite positive transition regimes as well as the sampling
endpoint; no expanding-window nonlinear remainder is assumed. -/
theorem q0_sequence_fisher_liminf_of_samplingShare
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {β : ℝ} (hβ : 0 < β)
    (hshare : Tendsto (fun n => dpSamplingShare n (ε n) (δ n)) atTop (𝓝 β))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (N : ∀ n, EstimatorKernel X n m) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal β * ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  classical
  intro M₀ A
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let C := ‖A‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let r := fun n => σ n * R n / C
  let P := fun θ : E p => μ.withDensity fun x => M.density θ x
  let S := fun n => {θ : E p | θ ∈ U ∧ ‖θ - M.center‖ ≤ r n}
  let T := fun n => {θ : U | θ.val ∈
    (fun h => M.center + σ n • h) '' {h | ‖A h‖ ≤ R n}}
  let risk := fun n => worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W (T n)
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) * dpSigmaSq n (ε n) (δ n))
      atTop (𝓝 (1 / β)) := by
    have ht : Tendsto (fun n => 1 / dpSamplingShare n (ε n) (δ n))
        atTop (𝓝 (1 / β)) := tendsto_const_nhds.div hshare hβ.ne'
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
    exact (dpSigmaSq_mul_nat_eq_one_div_samplingShare hn (hε n) (hδ n) hgn.ne').symm
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * σ n) atTop (𝓝 (Real.sqrt (1 / β))) := by
    simpa only [Function.comp_def, Real.sqrt_one, Real.sqrt_mul (Nat.cast_nonneg _), σ] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hscale
  have hr : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * r n) atTop atTop := by
    have ht := (hroot.div_const C).pos_mul_atTop (div_pos (Real.sqrt_pos.mpr (one_div_pos.mpr hβ)) hC) hR
    convert ht using 1
    funext n
    dsimp only [r]
    ring
  have hraw := M.sampling_expandingWindow_target_risk_liminf ψ J hψ W hW hI r hr N
  rw [finiteInverseLoss_pullback_eq_target_trace] at hraw
  have hcompare : ∀ᶠ n in atTop,
      worstCaseQuadraticRisk P ψ (N n) W (S n) ≤ risk n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγ, hR.eventually_ge_atTop 0]
      with n hn hγn hRn
    have hσ : 0 < σ n := Real.sqrt_pos.mpr
      (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn.ne')
    rw [← worstCaseQuadraticRisk_subtype P ψ (N n) W (show S n ⊆ U from fun _ h => h.1)]
    change worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
      {θ : U | θ.val ∈ S n} ≤ risk n
    apply worstCaseQuadraticRisk_mono_set
    intro θ hθ
    let h := (σ n)⁻¹ • (θ.val - M.center)
    have hh : ‖h‖ ≤ R n / C := by
      dsimp only [h]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ)]
      apply (mul_le_mul_of_nonneg_left hθ.2 (inv_nonneg.mpr hσ.le)).trans_eq
      dsimp only [r]
      field_simp
    refine ⟨h, ?_, ?_⟩
    · change ‖A h‖ ≤ R n
      calc
        _ ≤ ‖A‖ * ‖h‖ := A.le_opNorm h
        _ ≤ ‖A‖ * (R n / C) := mul_le_mul_of_nonneg_left hh (ContinuousLinearMap.opNorm_nonneg A)
        _ ≤ C * (R n / C) := mul_le_mul_of_nonneg_right
          (by dsimp [C]; linarith) (div_nonneg hRn hC.le)
        _ = R n := by field_simp
    · dsimp only [h]
      rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      abel
  have hlower := hraw.trans (liminf_le_liminf (hcompare.mono fun n hn =>
    mul_le_mul_right hn (ENNReal.ofReal (n : ℝ))) (by isBoundedDefault) (by isBoundedDefault))
  have hβlim : Tendsto (fun n => ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)))
      atTop (𝓝 (ENNReal.ofReal β)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hshare
  have hmul := ENNReal.le_liminf_mul
    (u := fun n => ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)))
    (v := fun n => ENNReal.ofReal (n : ℝ) * risk n) (f := atTop)
  rw [hβlim.liminf_eq] at hmul
  apply ((mul_le_mul_right hlower (ENNReal.ofReal β)).trans hmul).trans_eq
  apply liminf_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hβnn : 0 ≤ dpSamplingShare n (ε n) (δ n) := by
    unfold dpSamplingShare dpSigmaSq
    positivity
  have hcancel : dpSamplingShare n (ε n) (δ n) * (n : ℝ) =
      (dpSigmaSq n (ε n) (δ n))⁻¹ := by
    unfold dpSamplingShare
    field_simp
  change ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)) *
    (ENNReal.ofReal (n : ℝ) * risk n) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul hβnn, hcancel]


/-- The Fisher lower bound on any expanding original q₀ window. The estimator
sequence is arbitrary: privacy is not used. Neither ambient shrinking nor a
uniform target remainder on the expanding window is required for this bound. -/
theorem sampling_q0_sequence_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (N : ∀ n, EstimatorKernel X n m) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  have hshare := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ
    (dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ) hlam
  simpa only [ENNReal.ofReal_one, one_mul] using
    M.q0_sequence_fisher_liminf_of_samplingShare hI ψ J hψ W hW
      ε δ hε hδ hτ zero_lt_one hshare R hR N

/-- The original-window sampling lower bound for the full global DP minimax
class, with the infimum taken separately at each sample size. -/
theorem sampling_q0_minimax_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  intro M₀ A
  apply (approxDPMinimax_liminf_iff_sequences M₀.modelLaw (fun θ : U => ψ θ.val)
    ε δ hε hδ W _ _ _).mpr
  intro N
  exact M.sampling_q0_sequence_liminf hI ψ J hψ W hW ε δ hε hδ hτ hlam R hR
    (fun n => (N n).val)

/-- `thm:sampling-efficiency`: one actual original-budget private influence
sequence and one sufficiently slow original q₀ window attain the Fisher
constant, as does the entire global approximate-DP minimax class. All windows
lie in the domain, every index is private, and the actual finite constant
prefix from the attaining construction is retained. PSD loss, rank-deficient
target derivatives, zero dimensions, and κ endpoints are allowed. -/
theorem exists_sampling_efficiency_attaining_sequence_with_construction
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose))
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
              {h | ‖A h‖ ≤ R n}}) atTop (𝓝 C) ∧
      IsDPInfluenceSequence M.score (rectangularOperatorMatrix J) κ ε δ (ψ M.center) R N := by
  intro M₀ A C
  obtain ⟨R, N, hRnn, hR, hσR, hN, hU, hup, hconstruction⟩ :=
    M.exists_sampling_influence_attaining_sequence_with_construction hI ψ J hψ W hW
      ε δ hε hδ hγ0 hτ hshare hlam
  have hlow := M.sampling_q0_minimax_liminf hI ψ J hψ W hW
    ε δ hε hδ hτ hlam R hR
  have hcompare (n : ℕ) := mul_le_mul_right
    (approxDPMinimaxRisk_le M₀.modelLaw (fun θ : U => ψ θ.val) (N n) (hN n) W
      {θ : U | θ.val ∈
        (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
          {h | ‖A h‖ ≤ R n}}) (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹))
  refine ⟨R, N, hRnn, hR, hσR, hN, hU, ?_, ?_, hconstruction⟩
  · exact tendsto_of_le_liminf_of_limsup_le
      (hlow.trans (liminf_le_liminf (Eventually.of_forall hcompare)
        (by isBoundedDefault) (by isBoundedDefault))) hup
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le hlow
      ((limsup_le_limsup (Eventually.of_forall hcompare)
        (by isBoundedDefault) (by isBoundedDefault)).trans hup)
      (by isBoundedDefault) (by isBoundedDefault)
/-- Compatibility interface that forgets only the explicit construction witness. -/
theorem exists_sampling_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose))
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
  obtain ⟨R, N, hR0, hR, hslow, hN, hdomain, hactual, hminimax, _⟩ :=
    M.exists_sampling_efficiency_attaining_sequence_with_construction
      hI ψ J hψ W hW ε δ hε hδ hγ0 hτ hshare hlam
  exact ⟨R, N, hR0, hR, hslow, hN, hdomain, hactual, hminimax⟩

end FormalDP.CentralDQMDensityModel


namespace FormalDP.DQMDensityModel

/-- A positive limiting sampling share multiplies the Fisher lower bound on
any expanding original q₀ window. The actual estimator sequence is arbitrary.
This includes finite positive transition regimes as well as the sampling
endpoint; no expanding-window nonlinear remainder is assumed. -/
theorem q0_sequence_fisher_liminf_of_samplingShare
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {β : ℝ} (hβ : 0 < β)
    (hshare : Tendsto (fun n => dpSamplingShare n (ε n) (δ n)) atTop (𝓝 β))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (N : ∀ n, EstimatorKernel X n m) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal β * ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  exact (M.toCentralDQM θ₀).q0_sequence_fisher_liminf_of_samplingShare hI ψ J hψ W hW ε δ hε hδ hτ hβ hshare R hR N

/-- The Fisher lower bound on any expanding original q₀ window. The estimator
sequence is arbitrary: privacy is not used. Neither ambient shrinking nor a
uniform target remainder on the expanding window is required for this bound. -/
theorem sampling_q0_sequence_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (N : ∀ n, EstimatorKernel X n m) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_q0_sequence_liminf hI ψ J hψ W hW ε δ hε hδ hτ hlam R hR N

/-- The original-window sampling lower bound for the full global DP minimax
class, with the infimum taken separately at each sample size. -/
theorem sampling_q0_minimax_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose)) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk M₀.modelLaw (fun θ : U => ψ θ.val) n (ε n) (δ n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop := by
  exact (M.toCentralDQM θ₀).sampling_q0_minimax_liminf hI ψ J hψ W hW ε δ hε hδ hτ hlam R hR

/-- `thm:sampling-efficiency`: one actual original-budget private influence
sequence and one sufficiently slow original q₀ window attain the Fisher
constant, as does the entire global approximate-DP minimax class. All windows
lie in the domain, every index is private, and the actual finite constant
prefix from the attaining construction is retained. PSD loss, rank-deficient
target derivatives, zero dimensions, and κ endpoints are allowed. -/
theorem exists_sampling_efficiency_attaining_sequence_with_construction
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose))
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
              {h | ‖A h‖ ≤ R n}}) atTop (𝓝 C) ∧
      IsDPInfluenceSequence (M.score θ₀) (rectangularOperatorMatrix J) κ ε δ (ψ θ₀.val) R N := by
  exact (M.toCentralDQM θ₀).exists_sampling_efficiency_attaining_sequence_with_construction
    hI ψ J hψ W hW ε δ hε hδ hγ0 hτ hshare hlam
/-- Compatibility interface that forgets only the explicit construction witness. -/
theorem exists_sampling_efficiency_attaining_sequence
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀.val)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    let C := ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose))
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
  obtain ⟨R, N, hR0, hR, hslow, hN, hdomain, hactual, hminimax, _⟩ :=
    M.exists_sampling_efficiency_attaining_sequence_with_construction θ₀
      hI ψ J hψ W hW ε δ hε hδ hγ0 hτ hshare hlam
  exact ⟨R, N, hR0, hR, hslow, hN, hdomain, hactual, hminimax⟩

end FormalDP.DQMDensityModel
