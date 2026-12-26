import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.InfluenceModelRisk
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectivePartition
import FormalDP.Statistics.DensityModels.CentralL1FromDQM
import FormalDP.PrivateStatistics.Risk.Minimax

/-!
# Actual sampling-endpoint attaining sequences

`lem:influence-estimator-attainment`: positive refining score partitions and
the actual original-budget influence releases share one slow schedule with
the expanding original q₀ window. Every window lies in the model domain;
the finite initial block uses a constant estimator and radius zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP
namespace CentralL1DensityModel

/-- General sampling attainment from central L¹ differentiability and a
matching L² score. The partitions, their risks, and the common slow schedule
are constructed internally. This is an upper bound, not a minimax equality. -/
theorem exists_sampling_influence_attaining_sequence_with_construction
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (s : Score M.centerLaw p) (hs : M.score = s.toFun)
    (hI : PositiveDefinite (fisherInformation s))
    (ψ : E p → E m) (J : Matrix (Fin m) (Fin p) ℝ)
    (hψ : HasFDerivAt ψ J.toEuclideanLin.toContinuousLinearMap M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    let A := dpAmbientScoreMap M.centerLaw s.toFun
      (s.memLp.integrable (by norm_num)) s.centered
    let V := Matrix.trace (operatorMatrix m W * J *
      (operatorMatrix p (fisherInformation s))⁻¹ * J.transpose)
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel X n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖A h‖ ≤ R n} ⊆ U) ∧
      limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop ≤ ENNReal.ofReal V ∧
      IsDPInfluenceSequence s J κ ε δ (ψ M.center) R N := by
  classical
  intro A V
  have hκ : 0 ≤ κ := ge_of_tendsto hshare
    ((dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ).mono fun n hn =>
      dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare
    ((dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ).mono fun n hn =>
      dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  obtain ⟨d, f, hf, hp, hpart, hrefine, hL2, _, hinfo, _, htrace⟩ :=
    exists_nonsingular_score_partitions s hI
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let window := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
  let val := fun j => Matrix.trace (operatorMatrix m W * J *
    (finitePartitionInformationMatrix s (f j))⁻¹ * J.transpose)
  let est := fun j n => dpPartitionInfluenceEstimator s (f j) (hf j) J n κ
    (ε n) (δ n) (σ n) (ψ M.center)
  let risk := fun j n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    worstCaseQuadraticRisk M.modelLaw (fun θ : U => ψ θ.val) (est j n) W
      {θ : U | θ.val ∈ (fun h => M.center + σ n • h) '' window j}
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hbounded (j : ℕ) : ∃ C : ℝ, ∀ h ∈ window j, ‖h‖ ≤ C :=
    (dpAmbientScoreMap_isCompact_ball_of_fisher_pos _ s hI ((j : ℝ) + 1)).isBounded.exists_norm_le
  have hQ (j : ℕ) : ∀ᶠ n in atTop,
      risk j n ≤ ENNReal.ofReal (val j + 1 / ((j : ℝ) + 1)) ∧
      ((j : ℝ) + 1) * σ n ≤ 1 / ((j : ℝ) + 1) ∧
      (fun h => M.center + σ n • h) '' window j ⊆ U := by
    have hr := M.dpPartitionInfluenceEstimator_uniform_normalizedRisk s hs
      (f j) (hf j) J (hp j) (hpart j) ψ hψ W hW ε δ hκ hκ1
      hε hδ hγ0 hτ hshare hlam (hbounded j) (1 / ((j : ℝ) + 1)) (by positivity)
    have hsmall := (hσ.const_mul ((j : ℝ) + 1)).eventually
      (gt_mem_nhds (show ((j : ℝ) + 1) * 0 < 1 / ((j : ℝ) + 1) by
        simp only [mul_zero]; positivity))
    filter_upwards [hr, hsmall] with n hn hsmall
    refine ⟨?_, hsmall.le, ?_⟩
    · dsimp only [risk]
      rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
      refine iSup_le fun θ => ?_
      obtain ⟨h, hh, hθ⟩ := θ.property
      have hb := (hn h hh).2
      have hscale : (σ n)⁻¹ ^ 2 = (dpSigmaSq n (ε n) (δ n))⁻¹ := by
        dsimp only [σ]
        rw [inv_pow, Real.sq_sqrt (show 0 ≤ dpSigmaSq n (ε n) (δ n) by
          unfold dpSigmaSq; positivity)]
      change ENNReal.ofReal ((σ n)⁻¹ ^ 2) * _ ≤ _ at hb
      change M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h = θ.val.val at hθ
      rw [hscale, hθ, M.modelProbability_coe_of_mem θ.val.property] at hb
      simpa only [iidQuadraticRisk, quadraticRisk, est, σ, val, Matrix.mul_assoc] using hb
    · rintro θ ⟨h, hh, rfl⟩
      exact (hn h hh).1
  obtain ⟨k, hk, hd⟩ := exists_eventual_diagonal _ hQ
  let r := fun n => (k n : ℝ) + 1
  have hr : Tendsto r atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds
  have hrs : Tendsto (fun n => r n * σ n) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by dsimp [r]; positivity) (Real.sqrt_nonneg _))
      (hd.mono fun _ h => h.2.1)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk)
  have hv : Tendsto (fun n => ENNReal.ofReal (val (k n) + 1 / ((k n : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal V)) := by
    have ht := ((htrace m J (operatorMatrix m W)).comp hk).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk)
    simpa only [add_zero, Function.comp_def, val, V] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  have hup : limsup (fun n => risk (k n) n) atTop ≤ ENNReal.ofReal V :=
    (limsup_le_limsup (hd.mono fun _ h => h.1)
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq hv.limsup_eq
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hd.mono fun _ h => h.2.2)
  let R := fun n => if n₀ ≤ n then r n else 0
  let N : ∀ n, EstimatorKernel X n m := fun n => if n₀ ≤ n then est (k n) n
    else Mechanism.deterministic (fun _ => ψ M.center) measurable_const
  have heq : R =ᶠ[atTop] r := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [R, ite_eq_left hn]
  refine ⟨R, N, ?_, hr.congr' heq.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp [R, r]
    split <;> positivity
  · apply hrs.congr'
    filter_upwards [heq] with n hn
    simp only [hn, σ]
  · intro n
    dsimp only [N]
    split
    · exact dpPartitionInfluenceEstimator_isApproxDP s (f (k n)) (hf (k n)) J n
        (σ n) (ψ M.center) hκ hκ1 (hε n) (hδ n)
    · exact isApproxDP_constant _ _ _ (hε n) (hδ n)
  · intro n
    by_cases hn : n₀ ≤ n
    · simpa only [R, ite_eq_left hn, r, window, σ] using hn₀ n hn
    · rintro θ ⟨h, hh, rfl⟩
      change ‖A h‖ ≤ R n at hh
      simp only [R, ite_eq_right hn] at hh
      have hz : A h = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
      have hh0 : h = 0 := (dpAmbientScoreMap_injective_of_fisher_pos _ s hI)
        (hz.trans A.map_zero.symm)
      simpa only [hh0, smul_zero, add_zero] using M.center_mem
  · apply le_trans (le_of_eq (limsup_congr ?_)) hup
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [R, N, ite_eq_left hn, risk, r, window, σ]
  · exact ⟨d, f, hf, hp, hpart, hrefine, hL2, hinfo, k, hk, n₀,
      (fun _ => rfl), (fun _ => rfl)⟩

/-- Compatibility interface that forgets only the explicit construction witness. -/
theorem exists_sampling_influence_attaining_sequence
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)} (M : CentralL1DensityModel μ U)
    (s : Score M.centerLaw p) (hs : M.score = s.toFun)
    (hI : PositiveDefinite (fisherInformation s))
    (ψ : E p → E m) (J : Matrix (Fin m) (Fin p) ℝ)
    (hψ : HasFDerivAt ψ J.toEuclideanLin.toContinuousLinearMap M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    let A := dpAmbientScoreMap M.centerLaw s.toFun
      (s.memLp.integrable (by norm_num)) s.centered
    let V := Matrix.trace (operatorMatrix m W * J *
      (operatorMatrix p (fisherInformation s))⁻¹ * J.transpose)
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel X n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖A h‖ ≤ R n} ⊆ U) ∧
      limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop ≤ ENNReal.ofReal V := by
  obtain ⟨R, N, hR0, hR, hslow, hN, hdomain, hrisk, _⟩ :=
    M.exists_sampling_influence_attaining_sequence_with_construction
      s hs hI ψ J hψ W hW ε δ hε hδ hγ0 hτ hshare hlam
  exact ⟨R, N, hR0, hR, hslow, hN, hdomain, hrisk⟩

end CentralL1DensityModel

namespace CentralDQMDensityModel

/-- `lem:influence-estimator-attainment` under the manuscript DQM assumptions.
The derivative is an arbitrary continuous linear map, and the loss may even
be semidefinite. The original score window, original iid laws and original
privacy budgets are retained, including every finite initial index. -/
theorem exists_sampling_influence_attaining_sequence_with_construction
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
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
    let V := Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose)
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel X n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖A h‖ ≤ R n} ⊆ U) ∧
      limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop ≤ ENNReal.ofReal V ∧
      IsDPInfluenceSequence M.score (rectangularOperatorMatrix J) κ ε δ (ψ M.center) R N := by
  have hJ : (rectangularOperatorMatrix J).toEuclideanLin.toContinuousLinearMap = J := by
    apply ContinuousLinearMap.coe_injective
    change Matrix.toEuclideanLin (rectangularOperatorMatrix J) = J.toLinearMap
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, rectangularOperatorMatrix,
      Matrix.toLin_toMatrix]
  exact (M.toCentralL1).exists_sampling_influence_attaining_sequence_with_construction
    M.score rfl hI ψ (rectangularOperatorMatrix J)
    (by simpa only [hJ, toCentralL1_center] using hψ)
    W hW ε δ hε hδ hγ0 hτ hshare hlam
/-- Compatibility interface that forgets only the explicit construction witness. -/
theorem exists_sampling_influence_attaining_sequence
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)} (M : CentralDQMDensityModel μ U)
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
    let V := Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation M.score))⁻¹ *
        (rectangularOperatorMatrix J).transpose)
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel X n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖A h‖ ≤ R n} ⊆ U) ∧
      limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop ≤ ENNReal.ofReal V := by
  obtain ⟨R, N, hR0, hR, hslow, hN, hdomain, hrisk, _⟩ :=
    M.exists_sampling_influence_attaining_sequence_with_construction
      hI ψ J hψ W hW ε δ hε hδ hγ0 hτ hshare hlam
  exact ⟨R, N, hR0, hR, hslow, hN, hdomain, hrisk⟩

end CentralDQMDensityModel

namespace DQMDensityModel

/-- `lem:influence-estimator-attainment` under the manuscript DQM assumptions.
The derivative is an arbitrary continuous linear map, and the loss may even
be semidefinite. The original score window, original iid laws and original
privacy budgets are retained, including every finite initial index. -/
theorem exists_sampling_influence_attaining_sequence_with_construction
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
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
    let V := Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose)
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel X n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖A h‖ ≤ R n} ⊆ U) ∧
      limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop ≤ ENNReal.ofReal V ∧
      IsDPInfluenceSequence (M.score θ₀) (rectangularOperatorMatrix J) κ ε δ (ψ θ₀.val) R N := by
  exact (M.toCentralDQM θ₀).exists_sampling_influence_attaining_sequence_with_construction
    hI ψ J hψ W hW ε δ hε hδ hγ0 hτ hshare hlam
/-- Compatibility interface that forgets only the explicit construction witness. -/
theorem exists_sampling_influence_attaining_sequence
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {μ : Measure X} {p m : ℕ} {U : Set (E p)} (M : DQMDensityModel μ U) (θ₀ : U)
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
    let V := Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (operatorMatrix p (fisherInformation (M.score θ₀)))⁻¹ *
        (rectangularOperatorMatrix J).transpose)
    ∃ (R : ℕ → ℝ) (N : ∀ n, EstimatorKernel X n m),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (N n) (ε n) (δ n)) ∧
      (∀ n, (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
        {h | ‖A h‖ ≤ R n} ⊆ U) ∧
      limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ R n}}) atTop ≤ ENNReal.ofReal V := by
  obtain ⟨R, N, hR0, hR, hslow, hN, hdomain, hrisk, _⟩ :=
    M.exists_sampling_influence_attaining_sequence_with_construction θ₀
      hI ψ J hψ W hW ε δ hε hδ hγ0 hτ hshare hlam
  exact ⟨R, N, hR0, hR, hslow, hN, hdomain, hrisk⟩

end DQMDensityModel
end FormalDP
