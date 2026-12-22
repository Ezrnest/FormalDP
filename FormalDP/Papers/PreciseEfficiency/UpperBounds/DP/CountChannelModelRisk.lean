import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountChannelReleaseRiskUniform
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.PrivateStatistics.Risk.ApproximateDP
import FormalDP.PrivateStatistics.DPExpandingWindowCountRisk
import FormalDP.Statistics.Experiments.FinitePartition
import FormalDP.Statistics.DensityModels.CentralL1FromDQM

/-!
# Calibrated count risk for differentiable finite-alphabet models

The upper half of `lem:finite-window-count-transfer`
uses an arbitrary differentiable
cell-probability map, not only the identity chart of the categorical simplex.
Its normalized displacement converges uniformly to the derivative on every
compact parameter window. The uniform count-output estimates transfer along
this displacement without requiring a locally Lipschitz derivative or full
column rank. Parameter, count, and target dimensions remain independent.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology RealInnerProductSpace NNReal

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- Fixed-test uniform convergence survives an asymptotically uniform change
of local parameter. Equicontinuity is needed only for the prelimit outputs. -/
theorem CountChannelReleaseUniformOutputTest.comp_tendstoUniformlyOn
    {a d p : ℕ} {κ : ℝ} {K : ProfileKernel κ X (E p)}
    {D : Set (E d)} {H : Set (E a)}
    {P : ℕ → E d → ProbabilityMeasure X} {Q : E d → ProbabilityMeasure X}
    (hTest : CountChannelReleaseUniformOutputTest K D P Q)
    (hEqui : CountChannelReleaseUniformOutputEquicontinuity K D P)
    {v : ℕ → E a → E d} {B : E a → E d}
    (hv : TendstoUniformlyOn v B atTop H)
    (hvD : ∀ᶠ n in atTop, ∀ h ∈ H, v n h ∈ D)
    (hBD : ∀ h ∈ H, B h ∈ D) :
    CountChannelReleaseUniformOutputTest K H (fun n h => P n (v n h))
      (fun h => Q (B h)) := by
  intro F
  rw [Metric.tendstoUniformlyOn_iff] at hv ⊢
  intro e he
  obtain ⟨r, hr, hmod⟩ := hEqui ‖F‖ (norm_nonneg _) (e / 2) (by linarith)
  have hlim := (Metric.tendstoUniformlyOn_iff.mp (hTest F)) (e / 2) (by linarith)
  filter_upwards [hmod, hlim, hv r hr, hvD] with n hn htest hnear hmem h hh
  have hdiff := hn F (fun z => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm z)
    (B h) (hBD h hh) (v n h) (hmem h hh) (hnear h hh)
  have hbase := htest (B h) (hBD h hh)
  exact (dist_triangle _ _ _).trans_lt (add_lt_add hbase
    (show dist (∫ z, F z ∂(profileKernelOutputProbabilityMeasure K (P n (B h)) : Measure (E p)))
      (∫ z, F z ∂(profileKernelOutputProbabilityMeasure K (P n (v n h)) : Measure (E p))) < e / 2
      from by simpa only [Real.dist_eq] using hdiff)) |>.trans_eq (by ring)

omit [BorelSpace X] in
/-- The bounded-test equicontinuity modulus survives a uniformly convergent
change of local parameter whose limit is Lipschitz. No regularity of the
finite-stage maps is assumed. -/
theorem CountChannelReleaseUniformOutputEquicontinuity.comp_tendstoUniformlyOn
    {a d p : ℕ} {κ : ℝ} {K : ProfileKernel κ X (E p)}
    {D : Set (E d)} {H : Set (E a)}
    {P : ℕ → E d → ProbabilityMeasure X}
    (hEqui : CountChannelReleaseUniformOutputEquicontinuity K D P)
    {v : ℕ → E a → E d} {B : E a → E d} {L : ℝ≥0}
    (hB : LipschitzWith L B) (hv : TendstoUniformlyOn v B atTop H)
    (hvD : ∀ᶠ n in atTop, ∀ h ∈ H, v n h ∈ D) :
    CountChannelReleaseUniformOutputEquicontinuity K H (fun n h => P n (v n h)) := by
  intro C hC e he
  obtain ⟨r, hr, hmod⟩ := hEqui C hC e he
  have hL : 0 < (L : ℝ) + 1 := by positivity
  refine ⟨(r / 3) / ((L : ℝ) + 1), div_pos (by linarith) hL, ?_⟩
  have hnear := (Metric.tendstoUniformlyOn_iff.mp hv) (r / 3) (by linarith)
  filter_upwards [hmod, hnear, hvD] with n hn hnv hmem F hF h hh h' hh' hdist
  apply hn F hF (v n h) (hmem h hh) (v n h') (hmem h' hh')
  have hmid : dist (B h) (B h') < r / 3 := by
    calc dist (B h) (B h') ≤ (L : ℝ) * dist h h' := hB.dist_le_mul _ _
      _ ≤ ((L : ℝ) + 1) * dist h h' := by gcongr; linarith
      _ < r / 3 := by nlinarith [(lt_div_iff₀ hL).mp hdist]
  have hleft : dist (v n h) (B h) < r / 3 := by
    simpa only [dist_comm] using hnv h hh
  have hright := hnv h' hh'
  have htri := dist_triangle (v n h) (B h) (v n h')
  have htri' := dist_triangle (B h) (B h') (v n h')
  linarith

/-- A compact window and a uniformly convergent local displacement fit in
one fixed compact ball of count directions, eventually in the sample size. -/
theorem countChannelModel_exists_compact_directions {a d : ℕ}
    {H : Set (E a)} (hH : IsCompact H) (B : E a →L[ℝ] E d)
    {v : ℕ → E a → E d} (hv : TendstoUniformlyOn v B atTop H) :
    ∃ D : Set (E d), IsCompact D ∧ (∀ h ∈ H, B h ∈ D) ∧
      ∀ᶠ n in atTop, ∀ h ∈ H, v n h ∈ D := by
  obtain ⟨R, hR⟩ := (hH.image B.continuous).isBounded.exists_norm_le
  refine ⟨Metric.closedBall 0 (max R 0 + 1), isCompact_closedBall _ _, ?_, ?_⟩
  · intro h hh
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR _ ⟨h, hh, rfl⟩).trans (by linarith [le_max_left R 0])
  · filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hv) 1 zero_lt_one] with n hn h hh
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : ‖v n h - B h‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hn h hh
    have hb := hR _ ⟨h, hh, rfl⟩
    have ht := norm_add_le (v n h - B h) (B h)
    rw [sub_add_cancel] at ht
    linarith [le_max_left R 0]

/-- The normalized cell-probability displacement. The scale may vanish at
finitely many initial indices; exact reconstruction only uses nonzero scales. -/
def countChannelModelDirection {a d : ℕ} (q : E a → CategoricalParameter d)
    (θ₀ : E a) (σ : ℝ) (h : E a) : E d :=
  σ⁻¹ • ((q (θ₀ + σ • h)).val - (q θ₀).val)

/-- The canonical local categorical law at the normalized displacement is
exactly the original model law, not an asymptotic surrogate. -/
theorem countChannelModelDirection_reconstruct {a d : ℕ}
    (q : E a → CategoricalParameter d) (θ₀ : E a) {σ : ℝ} (hσ : σ ≠ 0) (h : E a) :
    countStateLocalParameter (q θ₀) σ (countChannelModelDirection q θ₀ σ h) =
      q (θ₀ + σ • h) := by
  have heq : (q θ₀).val + σ • countChannelModelDirection q θ₀ σ h =
      (q (θ₀ + σ • h)).val := by
    simp only [countChannelModelDirection, smul_smul, mul_inv_cancel₀ hσ, one_smul,
      add_sub_cancel]
  apply Subtype.ext
  rw [countStateLocalParameter_val_of_mem _ _ _ (heq ▸ (q (θ₀ + σ • h)).property), heq]

/-- Both output uniformity certificates for an arbitrary differentiable
finite-alphabet model. Only differentiability at the center is used: the
normalized displacement need not be Lipschitz at any finite sample size. -/
theorem countChannelModel_uniform_output
    {a d p : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    (T : E d → X) {LT : ℝ≥0} (hT : LipschitzWith LT T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (q : E a → CategoricalParameter d) (θ₀ : E a) (B : E a →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator (q θ₀) t⟫)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    let P := fun n h => (countStateLaw
      (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)) (q θ₀)
      (dpCalibratedEta κ (ε n) (δ n)) n).map hT.continuous.measurable.aemeasurable
    let Q := fun h => (countStateLimitLaw A lam (Real.sqrt (1 + lam)) (B h)).map
      hT.continuous.measurable.aemeasurable
    CountChannelReleaseUniformOutputTest K H P Q ∧
      CountChannelReleaseUniformOutputEquicontinuity K H P := by
  let σ : ℕ → ℝ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγ
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγ)
  let v := fun n => countChannelModelDirection q θ₀ (σ n)
  have hv : TendstoUniformlyOn v B atTop H :=
    countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn_of_eventually_pos
      hq (fun _ => Real.sqrt_nonneg _) hσpos hσ (countState_isBounded_of_isCompact hHc)
  obtain ⟨D, hDc, hBD, hvD⟩ := countChannelModel_exists_compact_directions hHc B hv
  obtain ⟨_, _, hmean⟩ := dpCalibratedEta_scale_limits ε δ hκ hκ1 hε hδ hτ hshare hlam
  have hEqui := countChannelReleaseUniform_outputEquicontinuity_of_scales_map
    K T hT hκ hκ1 (q θ₀) (countState_isBounded_of_isCompact hDc)
    σ (fun n => dpCalibratedEta κ (ε n) (δ n)) (fun _ => Real.sqrt_nonneg _)
    (fun n => dpCalibratedEta_nonneg hκ (hε n) (hδ n) hκ1) hσ hmean
  have hTest := countChannelReleaseUniform_outputTest_of_calibrated_budget_map
    K T hT hκ hκ1 (q θ₀) A hA hDc ε δ hε hδ hτ hlam hshare
  have ht := hTest.comp_tendstoUniformlyOn hEqui hv hvD hBD
  have he := hEqui.comp_tendstoUniformlyOn B.lipschitz hv hvD
  have heq (n : ℕ) (hn : 0 < σ n) (h : E a) :
      countStateLocalParameter (q θ₀) (σ n) (v n h) = q (θ₀ + σ n • h) :=
    countChannelModelDirection_reconstruct q θ₀ hn.ne' h
  constructor
  · intro F
    exact (ht F).congr (hσpos.mono fun n hn => fun h _ => by
      have hi := heq n hn h
      dsimp only [σ] at hi
      simp only [hi])
  · intro C hC e hepos
    obtain ⟨r, hr, hmod⟩ := he C hC e hepos
    refine ⟨r, hr, ?_⟩
    filter_upwards [hmod, hσpos] with n hn hpos F hF h hh h' hh' hdist
    have hi := hn F hF h hh h' hh' hdist
    simpa only [heq n hpos] using hi

/-- The projected count-release risk for a differentiable cell-probability
map and an independently differentiable target. The Gaussian shift is B h;
the target is J h, with no rank or dimension-matching assumption. -/
theorem countChannelModel_uniform_projectedRisk
    {a d p : ℕ} {κ : ℝ} (K : ProfileKernel κ X (E p))
    (T : E d → X) {LT : ℝ≥0} (hT : LipschitzWith LT T)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (q : E a → CategoricalParameter d) (θ₀ : E a) (B : E a →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator (q θ₀) t⟫)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E a → E p) (J : E a →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J θ₀)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      profileRisk K
          ((countStateLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)) (q θ₀)
            (dpCalibratedEta κ (ε n) (δ n)) n).map hT.continuous.measurable.aemeasurable)
          (fun z => quadraticLoss W
            ((Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ •
              (Ψ (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - Ψ θ₀))
            (weightedRadialClip W c ρ z)) ≤
        profileRisk K ((countStateLimitLaw A lam (Real.sqrt (1 + lam)) (B h)).map
          hT.continuous.measurable.aemeasurable)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) + ENNReal.ofReal e := by
  let σ : ℕ → ℝ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγ
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγ)
  have hw := countChannelReleaseUniform_targetRemainder_tendstoUniformlyOn_of_eventually_pos
    hΨ (fun _ => Real.sqrt_nonneg _) hσpos hσ (countState_isBounded_of_isCompact hHc)
  obtain ⟨η, hη, hJ⟩ := hmargin
  have hJball : ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ := by
    intro h hh
    exact (hJ h hh).trans (sub_le_self _ hη.le)
  have hwn := eventually_weightedNorm_le_of_uniform_margin W hW c J
    (fun n h => (σ n)⁻¹ • (Ψ (θ₀ + σ n • h) - Ψ θ₀)) H hJ
    ((countChannelReleaseUniform_weightedNorm_tendstoUniformlyOn_zero W hw hη).mono
      (fun n hn h hh => (hn h hh).le))
  obtain ⟨ht, he⟩ := countChannelModel_uniform_output K T hT hκ hκ1
    q θ₀ B hq A hA hHc ε δ hε hδ hτ hlam hshare
  have hproj := countChannelReleaseUniform_projectedTest_of_fixedTest_of_equicontinuous
    K hHc _ _ ht he W hW c hρ J hJball
    (CJ := Real.sqrt ‖W‖ * ‖J‖) (by positivity)
    (fun h _ h' _ => countChannelReleaseUniform_targetDeriv_lipschitz W J h h')
  exact countChannelReleaseUniform_projectedRisk_le K W hW c hρ _ _ _ J
    hproj hw hJball hwn

/-- The same original-budget half-L¹ estimator attains the uniform Gaussian
mixture risk bound in every differentiable finite-alphabet model, on the
original target scale. Finite zero-budget prefixes and PSD losses remain. -/
theorem countStateCenteredEstimator_uniform_normalizedRisk_of_model
    {a d p : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (q : E a → CategoricalParameter d) (θ₀ : E a) (B : E a →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator (q θ₀) t⟫)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E a → E p) (J : E a →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J θ₀)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        quadraticRisk (countStateCenteredEstimator K (q θ₀) (dpCalibratedEta κ (ε n) (δ n))
          W c ρ (Ψ θ₀) (Real.sqrt (dpSigmaSq n (ε n) (δ n))))
          (iidLaw (categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h))) n)
          W (Ψ (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)) ≤
        profileRisk K ((countStateLimitLaw A lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) + ENNReal.ofReal e := by
  have hr := countChannelModel_uniform_projectedRisk K countStateCenteredEmbedding
    countStateCenteredEmbedding_lipschitz hκ hκ1 q θ₀ B hq A hA hHc
    ε δ hε hδ hτ hlam hshare W hW c hρ Ψ J hΨ hmargin
  intro e he
  filter_upwards [hr e he, eventually_gt_atTop (0 : ℕ),
    dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hnpos hγ h hh
  have hσsq := dpSigmaSq_pos_of_pos hnpos (hε n) (hδ n) hγ
  have hσ : Real.sqrt (dpSigmaSq n (ε n) (δ n)) ≠ 0 := (Real.sqrt_pos.mpr hσsq).ne'
  have hi := countChannelEstimatorPostprocess_normalizedRisk
    (countStateCenteredRelease (n := n) K (q θ₀) (dpCalibratedEta κ (ε n) (δ n)))
    (iidLaw (categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h))) n)
    (weightedRadialClip W c ρ) (weightedRadialClip_measurable W c ρ)
    (Ψ θ₀) (Ψ (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h))
    (Real.sqrt (dpSigmaSq n (ε n) (δ n))) hσ W
  rw [countStateCenteredRelease_mechanismRisk K
    (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)) (q θ₀)
    (dpCalibratedEta κ (ε n) (δ n))
    (fun z => quadraticLoss W ((Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹ •
      (Ψ (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) - Ψ θ₀))
      (weightedRadialClip W c ρ z))
    ((measurable_quadraticLoss W _).comp (weightedRadialClip_measurable W c ρ))] at hi
  simpa only [inv_pow, Real.sq_sqrt hσsq.le, countStateCenteredEstimator] using
    hi.trans_le (hn h hh)

/-- Recordwise cell labels followed by the same centered-count estimator.
The partition is fixed before observing the dataset. -/
def countChannelModelEstimator {Y : Type*} [MeasurableSpace Y] {d p n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (q₀ : CategoricalParameter d) (f : Y → Option (Fin d)) (hf : Measurable f)
    (η : ℝ) (W : E p →L[ℝ] E p) (c : E p) (ρ : ℝ) (ψ₀ : E p) (σ : ℝ) :
    EstimatorKernel Y n p :=
  (countStateCenteredEstimator K q₀ η W c ρ ψ₀ σ).mapRecords f hf

/-- The actual partition estimator is globally private, even when different
original records have the same cell label, and at every zero-budget index. -/
theorem countChannelModelEstimator_isApproxDP
    {Y : Type*} [MeasurableSpace Y] {d p n : ℕ} {κ ε δ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (q₀ : CategoricalParameter d) (f : Y → Option (Fin d)) (hf : Measurable f)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (W : E p →L[ℝ] E p) (c : E p) (ρ : ℝ) (ψ₀ : E p) (σ : ℝ) :
    IsApproxDP (countChannelModelEstimator (n := n) K q₀ f hf
      (dpCalibratedEta κ ε δ) W c ρ ψ₀ σ) ε δ :=
  Mechanism.mapRecords_isApproxDP _ f hf hε hδ
    (countStateCenteredEstimator_isApproxDP K q₀ hκ hκ1 hε hδ W c ρ ψ₀ σ)

/-- Exact iid risk identification for a partition, valid before any limit and
without finite-risk assumptions. Only its actual one-record law is identified. -/
theorem countChannelModelEstimator_quadraticRisk
    {Y : Type*} [MeasurableSpace Y] {d p n : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (q q₀ : CategoricalParameter d) (f : Y → Option (Fin d)) (hf : Measurable f)
    (P : Measure Y) [IsProbabilityMeasure P] (hP : P.map f = categoricalLaw q)
    (η : ℝ) (W : E p →L[ℝ] E p) (c : E p) (ρ : ℝ) (ψ₀ θ : E p) (σ : ℝ) :
    quadraticRisk (countChannelModelEstimator (n := n) K q₀ f hf η W c ρ ψ₀ σ)
        (iidLaw P n) W θ =
      quadraticRisk (countStateCenteredEstimator K q₀ η W c ρ ψ₀ σ)
        (iidLaw (categoricalLaw q) n) W θ := by
  simp only [quadraticRisk, mechanismRisk_iidOutputLaw _ _ _ (measurable_quadraticLoss W θ)]
  rw [countChannelModelEstimator, iidOutputLaw, Mechanism.mapRecords_iidLaw, hP]
  rfl

/-- A local identity holds eventually on a whole bounded shrinking window. -/
private theorem eventually_forall_local_window {a : ℕ} {θ₀ : E a}
    {H : Set (E a)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0)) {S : Set (E a)} (hS : S ∈ 𝓝 θ₀) :
    ∀ᶠ n in atTop, ∀ h ∈ H, θ₀ + σ n • h ∈ S := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨R, hR⟩ := hH
  have ht : Tendsto (fun n => |σ n| * max R 0) atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using hσ.abs.mul_const (max R 0)
  filter_upwards [ht.eventually_lt_const hr] with n hn h hh
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((hR h hh).trans (le_max_left R 0))
    (abs_nonneg _)).trans_lt hn

/-- Uniform normalized risk for the same globally private estimator on the
original observation space. The categorical law need only identify the cell
probabilities in a neighborhood of the center; no output-law or risk limit is
assumed. In particular, no restriction is imposed on the model away from that
neighborhood. -/
theorem countChannelModelEstimator_uniform_normalizedRisk
    {Y : Type*} [MeasurableSpace Y] {a d p : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : E a → ProbabilityMeasure Y) (f : Y → Option (Fin d)) (hf : Measurable f)
    (q : E a → CategoricalParameter d) (θ₀ : E a) (B : E a →L[ℝ] E d)
    (hP : ∀ᶠ θ in 𝓝 θ₀, (P θ : Measure Y).map f = categoricalLaw (q θ))
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator (q θ₀) t⟫)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E a → E p) (J : E a →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J θ₀)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        quadraticRisk (countChannelModelEstimator K (q θ₀) f hf (dpCalibratedEta κ (ε n) (δ n))
          W c ρ (Ψ θ₀) (Real.sqrt (dpSigmaSq n (ε n) (δ n))))
          (iidLaw (P (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) : Measure Y) n)
          W (Ψ (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)) ≤
        profileRisk K ((countStateLimitLaw A lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) + ENNReal.ofReal e := by
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hlocal := eventually_forall_local_window (countState_isBounded_of_isCompact hHc) hσ hP
  have hr := countStateCenteredEstimator_uniform_normalizedRisk_of_model K hκ hκ1
    q θ₀ B hq A hA hHc ε δ hε hδ hτ hlam hshare W hW c hρ Ψ J hΨ hmargin
  intro e he
  filter_upwards [hr e he, hlocal] with n hn hcell h hh
  rw [countChannelModelEstimator_quadraticRisk K _ _ f hf _ (hcell h hh)]
  exact hn h hh

/-- One calibrated count estimator inherits the fixed kernel's full-window
Gaussian-mixture risk. The categorical map is only differentiable at the center. -/
theorem countChannelModelEstimator_worstCase_limsup_le
    {Y : Type*} [MeasurableSpace Y] {a d p : ℕ} {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : E a → ProbabilityMeasure Y) (f : Y → Option (Fin d)) (hf : Measurable f)
    (q : E a → CategoricalParameter d) (θ₀ : E a) (B : E a →L[ℝ] E d)
    (hP : ∀ᶠ θ in 𝓝 θ₀, (P θ : Measure Y).map f = categoricalLaw (q θ))
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator (q θ₀) t⟫)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E a → E p) (J : E a →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J θ₀)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - 0) ≤ ρ - η) :
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk (fun θ => (P θ : Measure Y)) Ψ
        (countChannelModelEstimator (n := n) K (q θ₀) f hf (dpCalibratedEta κ (ε n) (δ n))
          W 0 ρ (Ψ θ₀) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W
        ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H)) atTop ≤
      dpExpandingWindowRisk κ K
        (fun h => (countStateLimitLaw A lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) H := by
  let input := fun h => (countStateLimitLaw A lam (Real.sqrt (1 + lam)) (B h)).map
    countStateCenteredEmbedding_measurable.aemeasurable
  have hr := countChannelModelEstimator_uniform_normalizedRisk K hκ hκ1 P f hf
    q θ₀ B hP hq A hA hHc ε δ hε hδ hτ hlam hshare W hW 0 hρ Ψ J hΨ hmargin
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hr (e : ℝ) (by exact_mod_cast he)] with n hn
  rw [worstCaseQuadraticRisk, ENNReal.mul_iSup]
  refine iSup_le fun θ => ?_
  obtain ⟨h, hh, hθ⟩ := θ.property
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
  simpa only [iidQuadraticRisk, ← hθ, ENNReal.ofReal_coe_nnreal] using
    (hn h hh).trans (add_le_add (hproj.trans hs) le_rfl)

/-- The full upper half of `lem:finite-window-count-transfer`, for a fixed
finite observation map in an arbitrary model with differentiable positive
cell probabilities. The minimax infimum is over all globally private
estimators on the original observation space; the right side takes the
infimum over the entire half-L¹ profile class. Projection is chosen internally
and its risk is bounded by the unprojected Gaussian-mixture risk. No minimizer,
finite-risk assumption, full-column-rank condition, or external attaining
sequence is required. -/
theorem countChannelModel_minimax_limsup_le
    {Y : Type*} [MeasurableSpace Y] {a d p : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (P : E a → ProbabilityMeasure Y) (f : Y → Option (Fin d)) (hf : Measurable f)
    (q : E a → CategoricalParameter d) (θ₀ : E a) (B : E a →L[ℝ] E d)
    (hP : ∀ᶠ θ in 𝓝 θ₀, (P θ : Measure Y).map f = categoricalLaw (q θ))
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (A : E d →L[ℝ] E d)
    (hA : ∀ t : E d, ‖A.adjoint t‖ ^ 2 = ⟪t, categoricalCountCovarianceOperator (q θ₀) t⟫)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (Ψ : E a → E p) (J : E a →L[ℝ] E p) (hΨ : HasFDerivAt Ψ J θ₀) :
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => (P θ : Measure Y)) Ψ n (ε n) (δ n) W
        ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H)) atTop ≤
      dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw A lam (Real.sqrt (1 + lam)) (B h)).map
          countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) H := by
  let input := fun h => (countStateLimitLaw A lam (Real.sqrt (1 + lam)) (B h)).map
    countStateCenteredEmbedding_measurable.aemeasurable
  obtain ⟨R, hR⟩ := (hHc.image J.continuous).isBounded.exists_norm_le
  let C : ℝ := Real.sqrt ‖W‖ * max R 0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hJ : ∀ h ∈ H, weightedNorm W (J h - 0) ≤ C := by
    intro h hh
    rw [sub_zero]
    exact (weightedNorm_le_opNorm W (J h)).trans
      (mul_le_mul_of_nonneg_left ((hR _ ⟨h, hh, rfl⟩).trans (le_max_left R 0))
        (Real.sqrt_nonneg _))
  have hρ : 0 < C + 1 := by linarith
  have hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - 0) ≤ C + 1 - η :=
    ⟨1, zero_lt_one, fun h hh => by simpa using hJ h hh⟩
  change _ ≤ ⨅ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p),
    dpExpandingWindowRisk κ K input (fun h z => quadraticLoss W (J h) z) H
  refine le_iInf fun K => ?_
  have hu := countChannelModelEstimator_worstCase_limsup_le K hκ hκ1 P f hf
    q θ₀ B hP hq A hA hHc ε δ hε hδ hτ hlam hshare W hW hρ Ψ J hΨ hmargin
  refine (limsup_le_limsup (Eventually.of_forall fun n => ?_)
    (by isBoundedDefault) (by isBoundedDefault)).trans hu
  exact mul_le_mul_right (approxDPMinimaxRisk_le (fun θ => (P θ : Measure Y)) Ψ _
    (countChannelModelEstimator_isApproxDP K (q θ₀) f hf hκ hκ1 (hε n) (hδ n)
      W 0 (C + 1) (Ψ θ₀) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W _) _

/-! ## Automatic cell-law suppliers from the original density model -/

namespace CentralL1DensityModel

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {a d p : ℕ} {U : Set (E a)} (M : CentralL1DensityModel μ U)

/-- Restoring the baseline coordinate gives every cell of the manuscript's
`B_𝒫 h`, including the baseline cell. Centering of the original score is
exactly what makes this vector have zero total mass. -/
theorem countCenteredDerivative_apply
    (f : Y → Option (Fin d)) (hf : Measurable f) (h : E a) (b : Option (Fin d)) :
    (countStateCenteredEmbedding (M.partitionDerivative f hf h)).val b =
      ∫ x in f ⁻¹' {b}, ⟪M.score x, h⟫ ∂M.centerLaw := by
  cases b with
  | some i => exact M.partitionDerivative_apply f hf h i
  | none =>
    change -(∑ i, M.partitionDerivative f hf h i) = _
    simp_rw [M.partitionDerivative_apply f hf h]
    have hs : Integrable M.score M.centerLaw :=
      M.score_integrable.integrable (by norm_num)
    have hsum := setIntegral_finite_fibers f hf (fun x => ⟪M.score x, h⟫)
      (hs.inner_const h) Set.univ
    simp only [Set.preimage_univ, setIntegral_univ, Set.mem_univ,
      Finset.filter_true, Fintype.sum_option] at hsum
    have hzero : (∫ x, ⟪M.score x, h⟫ ∂M.centerLaw) = 0 := by
      rw [show (∫ x, ⟪M.score x, h⟫ ∂M.centerLaw) =
          ∫ x, ⟪h, M.score x⟫ ∂M.centerLaw from
        integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)]
      have hz : (∫ x, M.score x ∂M.centerLaw) = 0 := M.score_centered
      rw [integral_inner hs h, hz]
      simp
    rw [hzero] at hsum
    linarith

/-- A whole compact local window eventually lies in the original open
parameter domain; the totalized probability model is then never used outside
its actual statistical domain. -/
theorem countWindow_eventually_subset {H : Set (E a)} (hHc : IsCompact H)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (fun h => M.center + σ n • h) '' H ⊆ U := by
  filter_upwards [eventually_forall_local_window (countState_isBounded_of_isCompact hHc)
    hσ (M.open_domain.mem_nhds M.center_mem)] with n hn
  rintro _ ⟨h, hh, rfl⟩
  exact hn h hh

/-- For the same fixed partition estimator, central L¹ regularity supplies
the actual categorical laws, their derivative, the central covariance factor,
and the uniform risk bound. The displayed risk uses the original density on
its parameter domain. -/
theorem countChannelEstimator_uniform_normalizedRisk
    (f : Y → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ b, M.centerLaw (f ⁻¹' {b}) ≠ 0)
    {κ : ℝ} (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E p))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W) (c : E p)
    {ρ : ℝ} (hρ : 0 < ρ) (Ψ : E a → E p) (J : E a →L[ℝ] E p)
    (hΨ : HasFDerivAt Ψ J M.center)
    (hmargin : ∃ η > 0, ∀ h ∈ H, weightedNorm W (J h - c) ≤ ρ - η) :
    let q₀ := M.partitionParameter f hf hp M.center
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h ∈ H,
      ∀ hθ : M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h ∈ U,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        quadraticRisk (countChannelModelEstimator K q₀ f hf (dpCalibratedEta κ (ε n) (δ n))
          W c ρ (Ψ M.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n))))
          (iidLaw (M.modelLaw ⟨M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h, hθ⟩) n)
          W (Ψ (M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)) ≤
        profileRisk K ((countStateLimitLaw (categoricalCountCovarianceFactor q₀)
          lam (Real.sqrt (1 + lam)) (M.partitionDerivative f hf h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
          (fun z => quadraticLoss W (J h) (weightedRadialClip W c ρ z)) + ENNReal.ofReal e := by
  have hr := countChannelModelEstimator_uniform_normalizedRisk K hκ hκ1
    M.modelProbability f hf (M.partitionParameter f hf hp) M.center
    (M.partitionDerivative f hf) (M.partitionParameter_eventually_law f hf hp)
    (M.partitionParameter_hasFDerivAt f hf hp)
    (categoricalCountCovarianceFactor (M.partitionParameter f hf hp M.center))
    (categoricalCountCovarianceFactor_spec _) hHc ε δ hε hδ hτ hlam hshare
    W hW c hρ Ψ J hΨ hmargin
  dsimp only
  intro e he
  filter_upwards [hr e he] with n hn h hh hθ
  simpa only [M.modelProbability_coe_of_mem hθ] using hn h hh

/-- The fixed-partition finite-window minimax upper bound from the original
central L¹ model. No external cell map, derivative, covariance factor,
mechanism law, or risk certificate is required. The minimax risk is over the
original parameter domain and all globally private estimators. -/
theorem countChannel_minimax_limsup_le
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
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk M.modelLaw (fun θ : U => Ψ θ.val) n (ε n) (δ n) W
        {θ : U | θ.val ∈ (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H})
        atTop ≤
      dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor q₀)
          lam (Real.sqrt (1 + lam)) (M.partitionDerivative f hf h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) H := by
  have hu := countChannelModel_minimax_limsup_le hκ hκ1 M.modelProbability f hf
    (M.partitionParameter f hf hp) M.center (M.partitionDerivative f hf)
    (M.partitionParameter_eventually_law f hf hp) (M.partitionParameter_hasFDerivAt f hf hp)
    (categoricalCountCovarianceFactor (M.partitionParameter f hf hp M.center))
    (categoricalCountCovarianceFactor_spec _) hHc ε δ hε hδ hτ hlam hshare W hW Ψ J hΨ
  refine (limsup_le_limsup (Eventually.of_forall fun n => ?_)
    (by isBoundedDefault) (by isBoundedDefault)).trans hu
  apply mul_le_mul_right
  have hc := approxDPMinimaxRisk_precomp_le (fun θ => (M.modelProbability θ : Measure Y)) Ψ
    (fun θ : U => θ.val) n (ε n) (δ n) W
    ((fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H)
  have hid : (fun θ : U => (M.modelProbability θ.val : Measure Y)) = M.modelLaw :=
    funext fun θ => M.modelProbability_coe_of_mem θ.property
  rw [hid] at hc
  exact hc

end CentralL1DensityModel

/-- DQM supplies all central cell-law hypotheses automatically. The actual
law and the original parameter-domain window remain explicit in the result. -/
theorem DQMDensityModel.countChannel_minimax_limsup_le
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a d p : ℕ} {U : Set (E a)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (f : Y → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ b, (μ.withDensity fun x => M.density θ₀.val x) (f ⁻¹' {b}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {H : Set (E a)} (hHc : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E p →L[ℝ] E p) (hW : PositiveSemidefinite W)
    (Ψ : E a → E p) (J : E a →L[ℝ] E p) (hΨ : HasFDerivAt Ψ J θ₀.val) :
    let M₀ := M.toCentralL1 θ₀
    let q₀ := M₀.partitionParameter f hf hp θ₀.val
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ : U => μ.withDensity fun x => M.density θ.val x)
        (fun θ : U => Ψ θ.val) n (ε n) (δ n) W
        {θ : U | θ.val ∈ (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H})
        atTop ≤
      dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor q₀)
          lam (Real.sqrt (1 + lam)) (M₀.partitionDerivative f hf h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) H :=
  (M.toCentralL1 θ₀).countChannel_minimax_limsup_le f hf hp hκ hκ1 hHc
    ε δ hε hδ hτ hlam hshare W hW Ψ J hΨ

end FormalDP
