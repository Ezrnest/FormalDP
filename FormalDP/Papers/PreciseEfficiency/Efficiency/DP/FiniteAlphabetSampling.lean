import FormalDP.Statistics.Models.Categorical.Regularity
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.SamplingEquality
import FormalDP.Papers.PreciseEfficiency.Setup.DPCountStateLimit
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteAlphabetSampling

/-!
# Sampling efficiency for a centrally differentiable finite alphabet

The actual score norm is exactly the full-count half-L¹ norm. The central
DQM Fisher lower bound therefore gives the original expanding-window
minimax lower bound in `cor:finite-sampling-efficiency`, without imposing
neighborhood C¹ or an externally supplied DQM certificate. The same original
T_* count release, projected in the loss-weighted ball, attains this constant
on one common slowly expanding window. Local-law agreement allows boundary
probabilities away from the center.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix
namespace FormalDP
attribute [local instance] Classical.propDecidable

/-- The actual central score window is the original full-count half-L¹ window. -/
theorem categoricalCentralSubmodelDQM_scoreMap_norm
    {p d : ℕ} (q : E p → CategoricalParameter d) {U : Set (E p)}
    (hU : IsOpen U) (θ₀ : E p) (hθ₀ : θ₀ ∈ U) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀) (h : E p) :
    let M := (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).toCentralL1
    ‖dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered h‖ =
      ‖countStateCenteredEmbedding (B h)‖ := by
  intro M
  erw [dpAmbientScoreMap_norm]
  change (∫ a, |⟪(categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score.toFun a, h⟫|
    ∂categoricalLaw (q θ₀)) / 2 = _
  rw [categoricalCentralSubmodelDQM_score_halfNorm]
  change _ = CountChannelVector.halfL1Norm (countStateCenteredEmbedding (B h)).val
  unfold CountChannelVector.halfL1Norm
  rw [← Matrix.mulVec_mulVec, rectangularOperatorMatrix_mulVec,
    categoricalBaselineMatrix_mulVec, countStateCenteredEmbedding_val]
  simp_rw [categoricalBaselineMatrix_mulVec]
  ring

/-- At the sampling endpoint every diverging original count-score window has
the Fisher lower bound for the full original-budget mechanism class. -/
theorem finiteAlphabet_sampling_expandingWindow_minimax_liminf
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀) (hB : Function.Injective B)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (finiteProbabilityInformation (categoricalWeight (q θ₀).val)
        (categoricalBaselineMatrix d * rectangularOperatorMatrix B))⁻¹ *
          (rectangularOperatorMatrix J).transpose)) ≤
    liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W
        ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
          {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop := by
  let M := categoricalCentralSubmodelDQM q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq
  have hi := categoricalCentralSubmodelDQM_fisher_posDef q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq hB
  have hl := M.sampling_q0_minimax_liminf hi ψ J hψ W hW ε δ hε hδ hτ hlam R hR
  dsimp only at hl
  simp only [M, categoricalCentralSubmodelDQM_scoreMap_norm,
    categoricalCentralSubmodelDQM_fisher] at hl
  have he (n : ℕ) :
      approxDPMinimaxRisk M.toCentralL1.modelLaw (fun θ : (Set.univ : Set (E p)) => ψ θ.val)
        n (ε n) (δ n) W
        {θ : (Set.univ : Set (E p)) | θ.val ∈
          (fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n}} =
      approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W
        ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
          {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n}) := by
    exact approxDPMinimaxRisk_subtype (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W
      (Set.subset_univ _)
  have hc : (categoricalCentralSubmodelDQM q isOpen_univ θ₀ (Set.mem_univ θ₀) B hq).center = θ₀ := rfl
  simp only [hc] at hl
  apply le_trans hl
  apply le_of_eq
  congr 1
  funext n
  congr 1
  exact he n

/-- A centrally differentiable target has uniformly bounded normalized images
on each fixed bounded local window. The projection radius is fixed before n. -/
private theorem exists_normalizedTarget_weightedRadius
    {p m : ℕ} {ψ : E p → E m} {θ₀ : E p} {J : E p →L[ℝ] E m}
    (hψ : HasFDerivAt ψ J θ₀) (W : E m →L[ℝ] E m)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (hσpos : ∀ᶠ n in atTop, 0 < σ n)
    (hlim : Tendsto σ atTop (𝓝 0)) {H : Set (E p)}
    (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ h ∈ H,
      weightedNorm W ((σ n)⁻¹ • (ψ (θ₀ + σ n • h) - ψ θ₀)) ≤ ρ := by
  have hu := HasFDerivAt.normalized_affineWindow_tendstoUniformlyOn hψ σ hσ hσpos hlim hH
  obtain ⟨C, hC⟩ := hH
  let D := ‖J‖ * max C 0 + 1
  refine ⟨Real.sqrt ‖W‖ * D + 1, by dsimp [D]; positivity, ?_⟩
  have hh := (Metric.tendstoUniformlyOn_iff.mp hu) 1 zero_lt_one
  filter_upwards [hh] with n hn h hh
  have hnorm : ‖(σ n)⁻¹ • (ψ (θ₀ + σ n • h) - ψ θ₀)‖ ≤ D := by
    have hj := (J.le_opNorm h).trans
      (mul_le_mul_of_nonneg_left ((hC h hh).trans (le_max_left C 0)) (norm_nonneg _))
    have hd := hn h hh
    rw [dist_eq_norm] at hd
    have ht := norm_le_norm_add_norm_sub (J h)
      ((σ n)⁻¹ • (ψ (θ₀ + σ n • h) - ψ θ₀))
    dsimp [D]
    linarith [norm_sub_rev ((σ n)⁻¹ • (ψ (θ₀ + σ n • h) - ψ θ₀)) (J h)]
  exact (weightedNorm_le_opNorm W _).trans
    ((mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))


/-- `lem:finite-alphabet-sampling-attainment` and `cor:finite-sampling-efficiency`:
one original T_* count release with loss-weighted projection attains the Fisher
constant on one slowly expanding original half-L¹ window. The same window is
used for the actual maximum risk and the full DP minimax risk. -/
theorem exists_finiteAlphabet_sampling_projected_efficiency
    {p d m : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀) (hB : Function.Injective B)
    {U : Set (E p)} (hU : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    let s := (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score
    let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
    let C := ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (finiteProbabilityInformation (categoricalWeight (q θ₀).val)
        (categoricalBaselineMatrix d * rectangularOperatorMatrix B))⁻¹ *
          (rectangularOperatorMatrix J).transpose))
    ∃ (R ρ : ℕ → ℝ),
      (∀ n, 0 ≤ R n) ∧ (∀ n, 0 < ρ n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * σ n) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (dpPartitionInfluenceProjectedEstimator s id measurable_id
        (rectangularOperatorMatrix J) n κ (ε n) (δ n) (σ n) (ψ θ₀) W (ρ n)) (ε n) (δ n)) ∧
      (∀ n, (fun h => θ₀ + σ n • h) ''
        {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ
          (dpPartitionInfluenceProjectedEstimator s id measurable_id
            (rectangularOperatorMatrix J) n κ (ε n) (δ n) (σ n) (ψ θ₀) W (ρ n)) W
          ((fun h => θ₀ + σ n • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop (𝓝 C) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W
          ((fun h => θ₀ + σ n • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop (𝓝 C) := by
  classical
  intro s σ C
  let A := (countStateCenteredLinearEmbedding (d := d)).comp B
  have hA : Function.Injective A := by
    intro x y hxy
    exact hB (countStateCenteredEquiv.injective hxy)
  let H := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
  have hbounded (j : ℕ) : ∃ D : ℝ, ∀ h ∈ H j, ‖h‖ ≤ D := by
    obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
    have hb := hK.isBounded_preimage
      (Metric.isBounded_closedBall (x := (0 : CountChannelCentered (Option (Fin d))))
        (r := (j : ℝ) + 1))
    change Bornology.IsBounded {h : E p | dist (A h) 0 ≤ (j : ℝ) + 1} at hb
    simpa only [dist_zero_right] using hb.exists_norm_le
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ : 0 ≤ κ := ge_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hshare (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγne] with n hn hγ
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγ)
  have hJ : (rectangularOperatorMatrix J).toEuclideanLin.toContinuousLinearMap = J := by
    apply ContinuousLinearMap.coe_injective
    change Matrix.toEuclideanLin (rectangularOperatorMatrix J) = J.toLinearMap
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, rectangularOperatorMatrix, Matrix.toLin_toMatrix]
  have hrad (j : ℕ) := exists_normalizedTarget_weightedRadius hψ W σ
    (fun _ => Real.sqrt_nonneg _) hσpos hσ (hbounded j)
  choose ρ hρ hball using hrad
  let window := fun (r : ℕ → ℝ) (n : ℕ) => (fun h => θ₀ + σ n • h) ''
    {h | ‖A h‖ ≤ r n}
  let est := fun j n => dpPartitionInfluenceProjectedEstimator s id measurable_id
    (rectangularOperatorMatrix J) n κ (ε n) (δ n) (σ n) (ψ θ₀) W (ρ j)
  let risk := fun j n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    worstCaseQuadraticRisk (fun θ => categoricalLaw (q θ)) ψ (est j n) W
      ((fun h => θ₀ + σ n • h) '' H j)
  let V := Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
    (finiteProbabilityInformation (categoricalWeight (q θ₀).val)
      (categoricalBaselineMatrix d * rectangularOperatorMatrix B))⁻¹ *
        (rectangularOperatorMatrix J).transpose)
  have hQ (j : ℕ) : ∀ᶠ n in atTop,
      risk j n ≤ ENNReal.ofReal (V + 1 / ((j : ℝ) + 1)) ∧
      ((j : ℝ) + 1) * σ n ≤ 1 / ((j : ℝ) + 1) ∧
      (fun h => θ₀ + σ n • h) '' H j ⊆ U := by
    have hr := finiteAlphabet_sampling_estimator_uniform_normalizedRisk q θ₀ B hq hB hU hθ₀
      ψ (rectangularOperatorMatrix J) (by simpa only [hJ] using hψ)
      W hW ε δ hκ hκ1 hε hδ hγ0 hτ hshare hlam (hbounded j)
      (1 / ((j : ℝ) + 1)) (by positivity)
    have hsmall := (hσ.const_mul ((j : ℝ) + 1)).eventually
      (gt_mem_nhds (show ((j : ℝ) + 1) * 0 < 1 / ((j : ℝ) + 1) by
        simp only [mul_zero]; positivity))
    filter_upwards [hr, hsmall, hball j, hσpos] with n hn hsmall hbn hpos
    refine ⟨?_, hsmall.le, ?_⟩
    · dsimp only [risk]
      rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
      refine iSup_le fun θ => ?_
      obtain ⟨h, hh, hθ⟩ := θ.property
      have hp := dpPartitionInfluenceProjectedEstimator_normalizedRisk_le s id measurable_id
        (rectangularOperatorMatrix J) n κ (ε n) (δ n) (σ n) hpos.ne'
        (ψ θ₀) (ψ (θ₀ + σ n • h)) (iidLaw (categoricalLaw (q (θ₀ + σ n • h))) n)
        W hW (ρ j) (hρ j).le (hbn h hh)
      have hb := hp.trans (hn h hh).2
      have hscale : (σ n)⁻¹ ^ 2 = (dpSigmaSq n (ε n) (δ n))⁻¹ := by
        dsimp only [σ]
        rw [inv_pow, Real.sq_sqrt (show 0 ≤ dpSigmaSq n (ε n) (δ n) by
          unfold dpSigmaSq; positivity)]
      change θ₀ + σ n • h = θ.val at hθ
      rw [hscale, hθ] at hb
      simpa only [iidQuadraticRisk, quadraticRisk, est, V] using hb
    · rintro θ ⟨h, hh, rfl⟩
      exact (hn h hh).1
  obtain ⟨k, hk, hd⟩ := exists_eventual_diagonal _ hQ
  let r := fun n => (k n : ℝ) + 1
  let N := fun n => est (k n) n
  have hr : Tendsto r atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add tendsto_const_nhds
  have hslow : Tendsto (fun n => r n * σ n) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by dsimp [r]; positivity) (Real.sqrt_nonneg _))
      (hd.mono fun _ h => h.2.1) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk)
  have hN (n : ℕ) : IsApproxDP (N n) (ε n) (δ n) :=
    dpPartitionInfluenceProjectedEstimator_isApproxDP s id measurable_id
      (rectangularOperatorMatrix J) n (σ n) (ψ θ₀) W (ρ (k n)) hκ hκ1 (hε n) (hδ n)
  have hup : limsup (fun n => risk (k n) n) atTop ≤ C := by
    have hv : Tendsto (fun n => ENNReal.ofReal (V + 1 / ((k n : ℝ) + 1))) atTop (𝓝 C) := by
      have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => V) atTop (𝓝 V)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk)
      simpa only [add_zero, Function.comp_def, C, V] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    exact (limsup_le_limsup (hd.mono fun _ h => h.1)
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq hv.limsup_eq
  have hlow := finiteAlphabet_sampling_expandingWindow_minimax_liminf q θ₀ B hq hB
    ψ J hψ W hW ε δ hε hδ hτ hlam r hr
  have hcompare (n : ℕ) : ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W (window r n) ≤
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
    simp only [R, ite_eq_left hn]
  refine ⟨R, (fun n => ρ (k n)), ?_, (fun n => hρ (k n)), hr.congr' heq.symm,
    ?_, hN, ?_, ?_, ?_⟩
  · intro n
    dsimp only [R, r]
    split <;> positivity
  · apply hslow.congr'
    filter_upwards [heq] with n hn
    rw [hn]
  · intro n
    by_cases hn : n₀ ≤ n
    · simpa only [R, ite_eq_left hn, r, H, A, ContinuousLinearMap.comp_apply,
        countStateCenteredLinearEmbedding_apply] using hn₀ n hn
    · rintro θ ⟨h, hh, rfl⟩
      change ‖A h‖ ≤ R n at hh
      simp only [R, ite_eq_right hn] at hh
      have hz : A h = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
      have hh0 : h = 0 := hA (hz.trans A.map_zero.symm)
      simpa only [hh0, smul_zero, add_zero] using hθ₀
  · apply hactual.congr'
    filter_upwards [heq] with n hn
    simp only [hn, risk, est, r, H, A, ContinuousLinearMap.comp_apply,
      countStateCenteredLinearEmbedding_apply]
  · apply hminimax.congr'
    filter_upwards [heq] with n hn
    simp only [hn, σ]

/-- Only local agreement with the interior category chart is required. The
same specified projected influence mechanism attains both original-law risks,
with every selected window inside the original parameter domain. -/
theorem exists_finiteAlphabet_sampling_projected_efficiency_of_localLaw
    {p d m : ℕ} (P : E p → Measure (Option (Fin d)))
    (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀) (hB : Function.Injective B)
    (hP : ∀ᶠ θ in 𝓝 θ₀, P θ = categoricalLaw (q θ))
    {U : Set (E p)} (hU : IsOpen U) (hθ₀ : θ₀ ∈ U)
    (ψ : E p → E m) (J : E p →L[ℝ] E m) (hψ : HasFDerivAt ψ J θ₀)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    let s := (categoricalCentralSubmodelDQM q hU θ₀ hθ₀ B hq).score
    let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
    let C := ENNReal.ofReal (Matrix.trace (operatorMatrix m W * rectangularOperatorMatrix J *
      (finiteProbabilityInformation (categoricalWeight (q θ₀).val)
        (categoricalBaselineMatrix d * rectangularOperatorMatrix B))⁻¹ *
          (rectangularOperatorMatrix J).transpose))
    ∃ (R ρ : ℕ → ℝ),
      (∀ n, 0 ≤ R n) ∧ (∀ n, 0 < ρ n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n * σ n) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (dpPartitionInfluenceProjectedEstimator s id measurable_id
        (rectangularOperatorMatrix J) n κ (ε n) (δ n) (σ n) (ψ θ₀) W (ρ n)) (ε n) (δ n)) ∧
      (∀ n, (fun h => θ₀ + σ n • h) ''
        {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk P ψ
          (dpPartitionInfluenceProjectedEstimator s id measurable_id
            (rectangularOperatorMatrix J) n κ (ε n) (δ n) (σ n) (ψ θ₀) W (ρ n)) W
          ((fun h => θ₀ + σ n • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop (𝓝 C) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk P ψ n (ε n) (δ n) W
          ((fun h => θ₀ + σ n • h) ''
            {h | ‖countStateCenteredEmbedding (B h)‖ ≤ R n})) atTop (𝓝 C) := by
  intro s σ C
  obtain ⟨V, hV, hVo, hθV⟩ := mem_nhds_iff.mp hP
  obtain ⟨R, ρ, hR0, hρ, hR, hslow, hN, hdomain, hactual, hminimax⟩ :=
    exists_finiteAlphabet_sampling_projected_efficiency q θ₀ B hq hB
      (hU.inter hVo) ⟨hθ₀, hθV⟩ ψ J hψ W hW ε δ hε hδ hγ0 hτ hshare hlam
  refine ⟨R, ρ, hR0, hρ, hR, hslow, hN, fun n θ hθ => (hdomain n hθ).1, ?_, ?_⟩
  · apply hactual.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    apply congrArg (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) * ·)
    unfold worstCaseQuadraticRisk
    apply iSup_congr
    intro θ
    unfold iidQuadraticRisk
    rw [hV (hdomain n θ.property).2]
    rfl
  · apply hminimax.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    apply congrArg (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) * ·)
    symm
    apply approxDPMinimaxRisk_congr_law
    intro θ hθ
    exact hV (hdomain n hθ).2

end FormalDP
