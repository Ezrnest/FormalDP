import FormalDP.Papers.PreciseEfficiency.Applications.CategoricalDP
import FormalDP.PrivateStatistics.Risk.ProfileLinearLocation
import FormalDP.Papers.PreciseEfficiency.Applications.CategoricalDPContrasts
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.CompactFinite
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.AllRegime
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import FormalDP.Statistics.Models.Categorical.Influence

/-!
# Exact local efficiency of categorical contrasts
Theorem `thm:categorical-contrast-efficiency` uses the actual half-L¹
categorical window and the same center-independent release in every regime.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace FormalDP

variable {d : ℕ}

/-- The neighborhood in the full zero-sum count space, including the baseline
category's contribution to the distance. -/
def dpCategoricalContrastWindow (q₀ : CategoricalParameter d) (r : ℝ) :
    Set (CategoricalParameter d) :=
  {q | ‖countStateCenteredEmbedding (q.val - q₀.val)‖ ≤ r}

private theorem categoricalContrast_count_norm (q₀ : CategoricalParameter d) (h : E d) :
    ‖countStateCenteredEmbedding h‖ = ‖(categoricalDPCentral q₀).scoreHalfTangentCoordinate h‖ := by
  rw [categoricalDPCentral_score_norm, ← dist_zero_right]
  have hz : countStateCenteredEmbedding (0 : E d) = 0 :=
    countStateCenteredLinearEmbedding.map_zero
  rw [← hz, countStateCenteredEmbedding_dist]
  simp only [PiLp.zero_apply, sub_zero]
  ring

private theorem dpCategoricalContrastWindow_euclidean_bound
    {q q₀ : CategoricalParameter d} {r : ℝ} (hq : q ∈ dpCategoricalContrastWindow q₀ r) :
    dist q q₀ ≤ ‖(countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap‖ * r := by
  let F := (countStateCenteredEquiv (d := d)).symm
  change ‖q.val - q₀.val‖ ≤ ‖F.toContinuousLinearMap‖ * r
  rw [← show F (countStateCenteredEmbedding (q.val - q₀.val)) = q.val - q₀.val from
    F.apply_symm_apply (q.val - q₀.val)]
  exact (F.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))

private theorem categoricalContrast_variance_continuous (c : Option (Fin d) → ℝ) :
    Continuous (fun q : CategoricalParameter d => variance c (categoricalLaw q)) := by
  simp_rw [categoricalContrast_variance, categoricalContrast_affine]
  apply continuous_finsetSum _ (fun j _ => ?_)
  have hw : Continuous (fun q : CategoricalParameter d => categoricalWeight q.val j) :=
    (categoricalWeight_contDiff j 1).continuous.comp continuous_subtype_val
  exact hw.mul ((continuous_const.sub (continuous_const.add
    ((categoricalContrastDerivative c).continuous.comp continuous_subtype_val))).pow 2)

/-- Common variance-scale limit, with a genuine infinite sampling endpoint. -/
def dpCategoricalContrastEfficiencyConstant (c : Option (Fin d) → ℝ)
    (q₀ : CategoricalParameter d) (κ : ℝ) (lam : ℝ≥0∞) : ℝ :=
  dpLimitSamplingShare lam * variance c (categoricalLaw q₀) +
    (1 - dpLimitSamplingShare lam) * scalarOscillation c ^ 2 * scalarProfileMoment κ

private theorem dpCategoricalContrast_normalized_risk
    (c : Option (Fin d) → ℝ) (q : CategoricalParameter d) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) *
      mechanismRisk (dpCategoricalContrastMechanism c n ε δ hε hδ)
        (iidLaw (categoricalLaw q) n)
        (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (categoricalContrast c q.val))) =
      ENNReal.ofReal (dpSamplingShare n ε δ * variance c (categoricalLaw q) +
        (1 - dpSamplingShare n ε δ) *
          (scalarOscillation c ^ 2 * (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment)) := by
  have hs : 0 ≤ dpSigmaSq n ε δ := (dpSigmaSq_pos_of_pos hn hε hδ hγ).le
  rw [dpCategoricalContrastMechanism_squaredRisk c q hn hε hδ hγ,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hs),
    ← dpNoiseWeight_eq_one_sub_dpSamplingShare hn hγ]
  congr 1
  unfold dpSamplingShare
  ring

/-- The same noisy coefficient mean attains its exact normalized worst risk
on every shrinking half-L¹ window, uniformly over the probabilities in it. -/
theorem dpCategoricalContrastMechanism_worstRisk_tendsto
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) (r : ℕ → ℝ)
    (hr0 : ∀ᶠ n in atTop, 0 ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) (ε δ : ℕ → ℝ) {κ : ℝ} (lam : ℝ≥0∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      worstCaseQuadraticRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
        (dpCategoricalContrastMechanism c n (ε n) (δ n) (hε n) (hδ n))
        (ContinuousLinearMap.id ℝ (E 1)) (dpCategoricalContrastWindow q₀ (r n)))
      atTop (𝓝 (ENNReal.ofReal (dpCategoricalContrastEfficiencyConstant c q₀ κ lam))) := by
  let u := fun n => dpSamplingShare n (ε n) (δ n)
  let v := fun n => (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)).secondMoment
  let B := variance c (categoricalLaw q₀)
  let D := scalarOscillation c ^ 2
  let g := fun (b : ℝ) n => u n * b + (1 - u n) * (D * v n)
  let L := dpCategoricalContrastEfficiencyConstant c q₀ κ lam
  have hgp := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have he0 : Tendsto ε atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hγ0 hε
    intro n
    have h := Real.add_one_le_exp (ε n)
    unfold dpGamma
    linarith [hδ n]
  have hu : Tendsto u atTop (𝓝 (dpLimitSamplingShare lam)) :=
    (dpCalibratedRiskWeights_tendsto ε δ lam hκ hκ1 hε hδ hγ0 hτ hshare hlam).1
  have hv := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto ε δ hε hδ
    (hgp.mono fun _ h => h.ne') he0 hshare hκ hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hv
  have hg (b : ℝ) : Tendsto (g b) atTop (𝓝 (dpLimitSamplingShare lam * b +
      (1 - dpLimitSamplingShare lam) * (D * scalarProfileMoment κ))) :=
    (hu.mul_const b).add ((tendsto_const_nhds.sub hu).mul (hv.const_mul D))
  have hBlim : Tendsto (fun n => ENNReal.ofReal (g B n)) atTop (𝓝 (ENNReal.ofReal L)) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hg B)
    simpa [Function.comp_def, L, dpCategoricalContrastEfficiencyConstant, B, D, mul_assoc] using h
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · rw [← hBlim.liminf_eq]
    apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hr0, hgp, eventually_gt_atTop (0 : ℕ)] with n hnr hgn hn
    have hq : q₀ ∈ dpCategoricalContrastWindow q₀ (r n) := by
      change ‖countStateCenteredEmbedding (q₀.val - q₀.val)‖ ≤ r n
      rw [sub_self, ← countStateCenteredLinearEmbedding_apply, map_zero, norm_zero]
      exact hnr
    rw [← dpCategoricalContrast_normalized_risk c q₀ hn (hε n) (hδ n) hgn.ne']
    apply mul_le_mul_right
    exact le_iSup (fun q : dpCategoricalContrastWindow q₀ (r n) =>
      mechanismRisk (dpCategoricalContrastMechanism c n (ε n) (δ n) (hε n) (hδ n))
        (iidLaw (categoricalLaw q.val) n)
        (quadraticLoss _ (scalarE1 (categoricalContrast c q.val.val)))) ⟨q₀, hq⟩
  · have hbound (s : ℝ) (hs : 0 < s) :
        limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          worstCaseQuadraticRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
            (dpCategoricalContrastMechanism c n (ε n) (δ n) (hε n) (hδ n))
            (ContinuousLinearMap.id ℝ (E 1)) (dpCategoricalContrastWindow q₀ (r n))) atTop
        ≤ ENNReal.ofReal (dpLimitSamplingShare lam * (B + s) +
          (1 - dpLimitSamplingShare lam) * (D * scalarProfileMoment κ)) := by
      obtain ⟨a, ha, hvar⟩ := Metric.continuousAt_iff.mp
        ((categoricalContrast_variance_continuous c).continuousAt (x := q₀)) s hs
      have hva := (hr.const_mul ‖(countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap‖)
      have he : ∀ᶠ n in atTop, ‖(countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap‖ *
          r n < a := by simpa using hva.eventually (gt_mem_nhds (by simpa using ha))
      have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hg (B + s))
      rw [← hlim.limsup_eq]
      apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [he, hgp, eventually_gt_atTop (0 : ℕ)] with n hnr hgn hn
      unfold worstCaseQuadraticRisk
      rw [ENNReal.mul_iSup]
      apply iSup_le
      intro q
      unfold iidQuadraticRisk quadraticRisk
      rw [dpCategoricalContrast_normalized_risk c q.val hn (hε n) (hδ n) hgn.ne']
      apply ENNReal.ofReal_le_ofReal
      have hdiff := hvar ((dpCategoricalContrastWindow_euclidean_bound q.property).trans_lt hnr)
      rw [Real.dist_eq] at hdiff
      have hle : variance c (categoricalLaw q.val) ≤ B + s := by
        have hh := (abs_lt.mp hdiff).2
        dsimp only [B]
        linarith
      have hu0 : 0 ≤ u n := by unfold u dpSamplingShare dpSigmaSq; positivity
      exact add_le_add_left (mul_le_mul_of_nonneg_left hle hu0) _
    have hz : Tendsto (fun j : ℕ => B + 1 / ((j : ℝ) + 1)) atTop (𝓝 B) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht := (hz.const_mul (dpLimitSamplingShare lam)).add_const
      ((1 - dpLimitSamplingShare lam) * (D * scalarProfileMoment κ))
    have ht' : Tendsto (fun n : ℕ => ENNReal.ofReal (dpLimitSamplingShare lam *
        (B + 1 / ((n : ℝ) + 1)) +
          (1 - dpLimitSamplingShare lam) * (D * scalarProfileMoment κ))) atTop
        (𝓝 (ENNReal.ofReal L)) := by
      simpa [Function.comp_def, L, dpCategoricalContrastEfficiencyConstant, B, D, mul_assoc] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    apply ge_of_tendsto ht'
    filter_upwards [] with n
    exact hbound (1 / ((n : ℝ) + 1)) (by positivity)

/-- The contrast derivative in the scalar Euclidean action space. -/
def dpCategoricalContrastTarget (c : Option (Fin d) → ℝ) : E d →L[ℝ] E 1 :=
  (categoricalContrastDerivative c).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0)

private theorem dpCategoricalContrastTarget_apply (c : Option (Fin d) → ℝ) (h : E d) :
    dpCategoricalContrastTarget c h = scalarE1 (categoricalContrastDerivative c h) := rfl

private theorem dpCategoricalContrastTarget_hasFDerivAt (c : Option (Fin d) → ℝ) (q : E d) :
    HasFDerivAt (fun q => scalarE1 (categoricalContrast c q)) (dpCategoricalContrastTarget c) q := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  exact A.hasFDerivAt.comp q (categoricalContrast_hasFDerivAt c q)

private theorem dpCategoricalContrastTarget_norm_sq (c : Option (Fin d) → ℝ) (q : E d) :
    ‖dpCategoricalContrastTarget c q‖ ^ 2 = (categoricalContrastDerivative c q) ^ 2 := by
  rw [dpCategoricalContrastTarget_apply, scalarE1, norm_smul,
    (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]

private theorem categoricalContrastDerivative_indicator (c : Option (Fin d) → ℝ)
    (a : Option (Fin d)) : categoricalContrastDerivative c (categoricalIndicatorVector a) =
      c a - c none := by
  cases a <;> simp [categoricalContrastDerivative_apply, categoricalIndicatorVector, categoricalIndicator]


private theorem categoricalContrast_covariance_trace
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) :
    Matrix.trace (rectangularOperatorMatrix (dpCategoricalContrastTarget c) *
      categoricalCovariance q₀.val * (rectangularOperatorMatrix (dpCategoricalContrastTarget c)).transpose) =
      variance c (categoricalLaw q₀) := by
  rw [← categoricalCenteredIndicator_secondMoment q₀, ← secondMoment_rectangular_linearMap_trace,
    variance_eq_integral ((categoricalLaw_memLp q₀ c 2).aestronglyMeasurable.aemeasurable),
    categoricalContrast_mean c q₀]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [dpCategoricalContrastTarget_norm_sq]
  unfold categoricalCenteredIndicator
  rw [map_sub, categoricalContrastDerivative_indicator, categoricalContrast_affine]
  ring

private theorem categoricalContrast_sampling_constant
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) (κ : ℝ) :
    (categoricalDQM d).allRegimeEfficiencyConstant q₀ κ ∞
        (dpCategoricalContrastTarget c) (ContinuousLinearMap.id ℝ (E 1)) =
      ENNReal.ofReal (dpCategoricalContrastEfficiencyConstant c q₀ κ ∞) := by
  rw [DQMDensityModel.allRegimeEfficiencyConstant_top, categoricalDQM_fisher_inv,
    show operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 from LinearMap.toMatrix_id _,
    Matrix.one_mul, categoricalContrast_covariance_trace]
  simp [dpCategoricalContrastEfficiencyConstant, dpLimitSamplingShare]

private theorem dpCategoricalContrast_q0_window
    (q₀ : CategoricalParameter d) {s R : ℝ} (hs : 0 < s) :
    dpCategoricalContrastWindow q₀ (R * s) =
      {q : CategoricalParameter d | q.val ∈
        (fun h => q₀.val + s • h) '' {h | ‖(categoricalDPCentral q₀).scoreHalfTangentCoordinate h‖ ≤ R}} := by
  ext q
  change (‖countStateCenteredEmbedding (q.val - q₀.val)‖ ≤ R * s) ↔
    ∃ h : E d, ‖(categoricalDPCentral q₀).scoreHalfTangentCoordinate h‖ ≤ R ∧ q₀.val + s • h = q.val
  constructor
  · intro hh
    refine ⟨s⁻¹ • (q.val - q₀.val), ?_, ?_⟩
    · rw [← categoricalContrast_count_norm, countStateCenteredEmbedding_smul,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_eq_div]
      exact (div_le_iff₀ hs).mpr hh
    · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      abel
  · rintro ⟨h, hh, he⟩
    rw [← he, add_sub_cancel_left, countStateCenteredEmbedding_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs, categoricalContrast_count_norm, mul_comm R s]
    exact mul_le_mul_of_nonneg_left hh hs.le

private theorem dpCategoricalContrast_sampling_minimax_liminf
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 ∞)) :
    ENNReal.ofReal (dpCategoricalContrastEfficiencyConstant c q₀ κ ∞) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
          n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (dpCategoricalContrastWindow q₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop := by
  let W := ContinuousLinearMap.id ℝ (E 1)
  have hW : PositiveDefinite W := by
    constructor
    · simp [W]
    · intro z hz
      simp [W, hz, norm_pos_iff]
  have hI := (operatorMatrix_posDef_iff _).mp (categoricalDQM_fisher_posDef q₀)
  have h := (categoricalDQM d).allRegime_q0_minimax_liminf q₀ hI _
    (dpCategoricalContrastTarget c) (dpCategoricalContrastTarget_hasFDerivAt c q₀.val)
    W hW ε δ hε hδ hτ ∞ hlam hshare R hR
  dsimp only at h
  rw [categoricalContrast_sampling_constant] at h
  apply h.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγ
  apply mul_le_mul_right
  rw [dpCategoricalContrast_q0_window q₀
    (Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγ.ne'))]
  exact le_rfl

/-- Unrestricted profile minimax risk on the full categorical Gaussian count experiment. -/
def dpCategoricalContrastCountValue (c : Option (Fin d) → ℝ)
    (q₀ : CategoricalParameter d) (κ l : ℝ) : ℝ≥0∞ :=
  dpExpandingWindowValue κ
    (dpCompactCountInput (fun _ : Unit => q₀) (fun _ => ContinuousLinearMap.id ℝ (E d)) l ())
    (fun h => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (dpCategoricalContrastTarget c h)) univ

private theorem dpCategoricalContrast_count_minimax_liminf
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (ε δ : ℕ → ℝ) {κ l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    dpCategoricalContrastCountValue c q₀ κ l ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
          n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (dpCategoricalContrastWindow q₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let W := ContinuousLinearMap.id ℝ (E 1)
  let ψ := fun q : E d => scalarE1 (categoricalContrast c q)
  let T : ℕ → Set (E d) := fun n => {q | q ∈ openCategoricalSimplex d ∧
    ‖countStateCenteredEmbedding (q - q₀.val)‖ ≤ R n * σ n}
  have hW : PositiveDefinite W := by
    constructor
    · simp [W]
    · intro z hz
      simp [W, hz, norm_pos_iff]
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have ht (h : E d) : ∀ᶠ n in atTop, q₀.val + σ n • h ∈ T n := by
    have hq : Tendsto (fun n => q₀.val + σ n • h) atTop (𝓝 q₀.val) := by
      simpa using (tendsto_const_nhds (x := q₀.val)).add (hσ.smul_const h)
    filter_upwards [hq.eventually ((openCategoricalSimplex_isOpen d).mem_nhds q₀.property),
      hR.eventually_ge_atTop ‖countStateCenteredEmbedding h‖] with n hn hRn
    refine ⟨hn, ?_⟩
    rw [add_sub_cancel_left, countStateCenteredEmbedding_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hRn (Real.sqrt_nonneg (dpSigmaSq n (ε n) (δ n)))
  have he (n : ℕ) :
      approxDPMinimaxRisk (fun q => categoricalLaw (categoricalParameterAt q)) ψ n (ε n) (δ n) W (T n) =
        approxDPMinimaxRisk categoricalLaw (fun q => ψ q.val) n (ε n) (δ n) W
          (dpCategoricalContrastWindow q₀ (R n * σ n)) := by
    rw [← approxDPMinimaxRisk_subtype (fun q => categoricalLaw (categoricalParameterAt q)) ψ
      (hK := show T n ⊆ openCategoricalSimplex d from fun _ h => h.1)]
    simp only [categoricalParameterAt_apply]
    congr 1
    ext q
    exact ⟨fun h => h.2, fun h => ⟨q.property, h⟩⟩
  have hm : dpCategoricalContrastCountValue c q₀ κ l ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk (fun q => categoricalLaw (categoricalParameterAt q)) ψ
          n (ε n) (δ n) W (T n)) atTop := by
    apply (approxDPMinimax_liminf_iff_sequences (fun q => categoricalLaw (categoricalParameterAt q))
      ψ ε δ hε hδ W T (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹) _).mpr
    intro M
    have hs := countChannelModel_value_le_sequence_liminf categoricalParameterAt q₀.val
        (ContinuousLinearMap.id ℝ (E d)) (categoricalParameterAt_hasFDerivAt q₀)
        ψ (dpCategoricalContrastTarget c) (dpCategoricalContrastTarget_hasFDerivAt c q₀.val)
        W hW ε δ hε hδ hτ hlam hshare (fun n => (M n).val) (fun n => (M n).property)
        univ T (fun h _ => ht h)
    simp only [categoricalParameterAt_apply, ContinuousLinearMap.id_apply] at hs
    exact hs
  apply hm.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [] with n
  rw [he]

/-- Formula for the finite `λ` benchmark, with exactly the two manuscript
terms before dividing by the common variance factor. -/
theorem dpCategoricalContrastEfficiencyConstant_finite
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) (κ : ℝ) (l : ℝ≥0) :
    dpCategoricalContrastEfficiencyConstant c q₀ κ l =
      ((l : ℝ) * variance c (categoricalLaw q₀) +
        scalarOscillation c ^ 2 * scalarProfileMoment κ) / (1 + (l : ℝ)) := by
  unfold dpCategoricalContrastEfficiencyConstant dpLimitSamplingShare
  simp only [ENNReal.coe_ne_top, if_false, ENNReal.coe_toReal]
  field_simp
  ring

private theorem categoricalCount_contrast_dualNorm
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) :
    scalarSliceDualNorm countStateCenteredLinearEmbedding (categoricalContrastDerivative c) =
      scalarOscillation c := by
  rw [← dpCategoricalContrast_sensitivity c q₀]
  unfold scalarSliceDualNorm CentralL1DensityModel.scalarDPSensitivity
  congr 1
  ext r
  change (∃ h : E d, ‖countStateCenteredLinearEmbedding h‖ ≤ 1 ∧
      categoricalContrastDerivative c h = r) ↔
    (∃ h : E d, ‖(categoricalDPCentral q₀).scoreHalfTangentCoordinate h‖ ≤ 1 ∧
      categoricalContrastDerivative c h = r)
  simp_rw [countStateCenteredLinearEmbedding_apply, categoricalContrast_count_norm q₀]

private theorem categoricalCount_scaled_contrast_dualNorm
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) {a : ℝ} (ha : 0 ≤ a) :
    scalarSliceDualNorm countStateCenteredLinearEmbedding (a • categoricalContrastDerivative c) =
      a * scalarOscillation c := by
  let F := (countStateCenteredEquiv (d := d)).toContinuousLinearMap
  have hnorm (L : E d →L[ℝ] ℝ) :
      scalarSliceDualNorm F L = ‖L.comp (countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap‖ := by
    obtain ⟨_, _, A, hA, hnA⟩ := scalarSliceDualNorm_duality F L
      (countStateCenteredEquiv (d := d)).injective
    rw [← hnA]
    congr 1
    ext x
    obtain ⟨y, rfl⟩ := (countStateCenteredEquiv (d := d)).surjective x
    change A ((countStateCenteredEquiv (d := d)) y) =
      L ((countStateCenteredEquiv (d := d)).symm ((countStateCenteredEquiv (d := d)) y))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hA y
  change scalarSliceDualNorm F (a • categoricalContrastDerivative c) = _
  rw [hnorm, ← categoricalCount_contrast_dualNorm c q₀]
  change ‖(a • categoricalContrastDerivative c).comp
      (countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap‖ =
        a * scalarSliceDualNorm F (categoricalContrastDerivative c)
  rw [hnorm]
  rw [show (a • categoricalContrastDerivative c).comp
      (countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap =
    a • ((categoricalContrastDerivative c).comp
      (countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap) by ext; rfl]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

private theorem categoricalContrast_gram_trace
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) :
    Matrix.trace (operatorMatrix d (gram (dpCategoricalContrastTarget c)) * categoricalCovariance q₀.val) =
      variance c (categoricalLaw q₀) := by
  let J := dpCategoricalContrastTarget c
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 :=
    LinearMap.toMatrix_id _
  have hgram : operatorMatrix d (gram J) =
      (rectangularOperatorMatrix J).transpose * rectangularOperatorMatrix J := by
    simpa [gram, hid] using operatorMatrix_rectangular_congruence J (ContinuousLinearMap.id ℝ (E 1))
  rw [hgram, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact categoricalContrast_covariance_trace c q₀

private theorem categoricalCountContrast_noise_lower
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) {κ a : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (ha : 0 ≤ a)
    (A : CenteredLinearAdditiveProfile κ
      (a • ((dpCategoricalContrastTarget c).comp
        (countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap))) :
    ENNReal.ofReal ((a * scalarOscillation c) ^ 2 * scalarProfileMoment κ) ≤
      probabilityMeasureNormSecondMoment A.noise := by
  let F := (countStateCenteredEquiv (d := d)).toContinuousLinearMap
  let L := a • categoricalContrastDerivative c
  rw [← categoricalCount_scaled_contrast_dualNorm c q₀ ha]
  change ENNReal.ofReal (scalarSliceDualNorm F L ^ 2 * scalarProfileMoment κ) ≤ _
  rw [← ambientProfileConstant_scalar_eq hκ hκ1 F L (countStateCenteredEquiv (d := d)).injective]
  apply iInf_le_of_le A.kernel
  apply iSup_le
  intro h
  rw [A.additive, lintegral_map (measurable_quadraticLoss _ _) (by fun_prop)]
  apply le_of_eq
  unfold probabilityMeasureNormSecondMoment
  apply lintegral_congr
  intro z
  unfold quadraticLoss
  simp only [ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.comp_apply, F, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  have hh : scalarE1 (L h) = a • dpCategoricalContrastTarget c h := by
    rw [dpCategoricalContrastTarget_apply]
    simp [scalarE1, L, smul_smul]
  rw [hh, add_sub_cancel_left, real_inner_self_eq_norm_sq]

/-- The exact scalar additive noise value on the full categorical count space.
A zero-width contrast is included, and no privacy norm on a quotient replaces
the half-L¹ distance on the input. -/
theorem dpCategoricalContrast_additive_noise_value
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) {κ a : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (ha : 0 ≤ a) :
    centeredLinearAdditiveValue κ
      (a • ((dpCategoricalContrastTarget c).comp
        (countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap)) =
      ENNReal.ofReal ((a * scalarOscillation c) ^ 2 * scalarProfileMoment κ) := by
  let G := CountChannelCentered (Option (Fin d))
  let F := countStateCenteredEquiv (d := d)
  let L := a • categoricalContrastDerivative c
  let D : G →L[ℝ] E 1 := a • ((dpCategoricalContrastTarget c).comp F.symm.toContinuousLinearMap)
  let B := ENNReal.ofReal ((a * scalarOscillation c) ^ 2 * scalarProfileMoment κ)
  apply le_antisymm ?_ (le_iInf fun A => categoricalCountContrast_noise_lower c q₀ hκ hκ1 ha A)
  obtain ⟨K, hK, _⟩ := exists_ambientProfileConstant_scalar_attaining hκ hκ1
    F.toContinuousLinearMap L F.injective
  change ambientScoreSliceRisk K countStateCenteredLinearEmbedding (fun h => scalarE1 (L h))
    (ContinuousLinearMap.id ℝ (E 1)) =
      ENNReal.ofReal (scalarSliceDualNorm countStateCenteredLinearEmbedding
        (a • categoricalContrastDerivative c) ^ 2 * scalarProfileMoment κ) at hK
  rw [categoricalCount_scaled_contrast_dualNorm c q₀ ha] at hK
  let P : ProbabilityMeasure G := ⟨Measure.dirac 0, inferInstance⟩
  have hP (r : ℝ) (hr : 0 < r) : 0 < (P : Measure G) {x : G | ‖x‖ ≤ r} := by
    change 0 < Measure.dirac (0 : G) {x : G | ‖x‖ ≤ r}
    rw [Measure.dirac_apply' _ (measurableSet_le continuous_norm.measurable measurable_const)]
    simp [hr.le]
  have hP2 : probabilityMeasureNormSecondMoment P ≠ ∞ := by
    change (∫⁻ x : G, ENNReal.ofReal (‖x‖ ^ 2) ∂Measure.dirac 0) ≠ ∞
    rw [lintegral_dirac' _ (show Measurable (fun x : G => ENNReal.ofReal (‖x‖ ^ 2)) by fun_prop)]
    simp
  have hPm : (∫ x : G, x ∂(P : Measure G)) = 0 := by
    simp [P]
  have hD (h : E d) : D (F h) = scalarE1 (L h) := by
    change a • dpCategoricalContrastTarget c (F.symm (F h)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, dpCategoricalContrastTarget_apply]
    simp [L, scalarE1, smul_smul]
  have hrisk : (⨆ t : G, K.linearLocationRisk D (P : Measure G) t) ≤ B := by
    apply iSup_le
    intro t
    obtain ⟨h, rfl⟩ := F.surjective t
    have hr : K.linearLocationRisk D (P : Measure G) (F h) =
        ∫⁻ z, quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (L h)) z
          ∂K.kernel (countStateCenteredLinearEmbedding h) := by
      rw [ProfileKernel.linearLocationRisk, hD]
      change (∫⁻ x : G, ∫⁻ z, ENNReal.ofReal (‖z - scalarE1 (L h)‖ ^ 2)
        ∂K.kernel (F h + x) ∂Measure.dirac 0) = _
      have hm : Measurable (fun x : G => ∫⁻ z, ENNReal.ofReal (‖z - scalarE1 (L h)‖ ^ 2)
          ∂K.kernel (F h + x)) := by
        have hz : Measurable (fun z : E 1 => ENNReal.ofReal (‖z - scalarE1 (L h)‖ ^ 2)) := by fun_prop
        exact hz.lintegral_kernel.comp (by fun_prop)
      rw [lintegral_dirac' _ hm, add_zero]
      simp [F, quadraticLoss]
    rw [hr]
    change _ ≤ ENNReal.ofReal ((a * scalarOscillation c) ^ 2 * scalarProfileMoment κ)
    rw [← hK]
    exact le_iSup (fun h => ∫⁻ z,
      quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (L h)) z
        ∂K.kernel (countStateCenteredLinearEmbedding h)) h
  obtain ⟨A, hA⟩ := exists_centeredLinearAdditive_of_finite_locationRisk
    K D P hκ hκ1 hP hP2 hPm B ENNReal.ofReal_ne_top hrisk
  apply (iInf_le (fun A : CenteredLinearAdditiveProfile κ D => probabilityMeasureNormSecondMoment A.noise) A).trans
  exact le_add_self.trans hA

/-- The exact finite-regime count value for the original scalar contrast. -/
theorem dpCategoricalContrastCountValue_eq
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) {κ : ℝ} (l : ℝ≥0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    dpCategoricalContrastCountValue c q₀ κ l =
      ENNReal.ofReal (dpCategoricalContrastEfficiencyConstant c q₀ κ l) := by
  let G := CountChannelCentered (Option (Fin d))
  let F := (countStateCenteredEquiv (d := d))
  let J := dpCategoricalContrastTarget c
  let a := Real.sqrt (1 + (l : ℝ))
  let D : G →L[ℝ] E 1 := a⁻¹ • (J.comp F.symm.toContinuousLinearMap)
  let N := (standardGaussianProfileNoise d).mapLinearNoise
    (Real.sqrt (l : ℝ) • categoricalCountCovarianceFactor q₀)
  let P : ProbabilityMeasure G :=
    (centeredNoiseProbabilityMeasure N).map countStateCenteredEmbedding_measurable.aemeasurable
  have hP : (P : Measure G) = N.law.map countStateCenteredEmbedding := rfl
  letI : IsGaussian (P : Measure G) := by
    rw [hP]
    change IsGaussian (((stdGaussian (E d)).map
      (Real.sqrt (l : ℝ) • categoricalCountCovarianceFactor q₀)).map countStateCenteredLinearEmbedding)
    infer_instance
  have hmean : ∫ x, x ∂(P : Measure G) = 0 := by
    rw [hP, integral_map countStateCenteredEmbedding_measurable.aemeasurable (by fun_prop)]
    change (∫ x, countStateCenteredLinearEmbedding x ∂N.law) = 0
    rw [countStateCenteredLinearEmbedding.integral_comp_comm N.integrable_id,
      N.integral_id, map_zero]
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have htD (h : E d) : D (a • F h) = J h := by
    simp only [D, map_smul, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hpt (K : ProfileKernel κ G (E 1)) (h : E d) :
      dpExpandingWindowPointRisk κ K
        (dpCompactCountInput (fun _ : Unit => q₀) (fun _ => ContinuousLinearMap.id ℝ (E d)) l ())
        (fun h => quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (J h)) h =
      K.linearLocationRisk D (P : Measure G) (a • F h) := by
    unfold dpExpandingWindowPointRisk
    rw [← profileRisk_eq_bind K _ _ (measurable_quadraticLoss _ _)]
    unfold profileRisk dpCompactCountInput countStateLimitLaw translatedCategoricalGaussianLaw
      ProfileKernel.linearLocationRisk
    simp only [ContinuousLinearMap.id_apply, htD]
    change (∫⁻ x, ∫⁻ z, quadraticLoss _ (J h) z ∂K.kernel x
      ∂(N.law.map (fun y => a • h + y)).map countStateCenteredEmbedding) = _
    have hm : Measurable (fun x : G => ∫⁻ z,
        quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (J h) z ∂K.kernel x) :=
      (measurable_quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (J h)).lintegral_kernel
    rw [lintegral_map hm countStateCenteredEmbedding_measurable,
      lintegral_map (show Measurable (fun x : E d => ∫⁻ z,
        quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (J h) z
          ∂K.kernel (countStateCenteredEmbedding x)) from hm.comp countStateCenteredEmbedding_measurable)
        (show Measurable (fun y : E d => a • h + y) by fun_prop), hP]
    have hr : Measurable (fun x : G => ∫⁻ z, ENNReal.ofReal (‖z - J h‖ ^ 2)
        ∂K.kernel (a • F h + x)) := by
      have hz : Measurable (fun z : E 1 => ENNReal.ofReal (‖z - J h‖ ^ 2)) := by fun_prop
      exact hz.lintegral_kernel.comp (by fun_prop)
    rw [lintegral_map hr countStateCenteredEmbedding_measurable]
    simp only [countStateCenteredEmbedding_add, countStateCenteredEmbedding_smul,
      F, countStateCenteredEquiv_apply, quadraticLoss, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  have hsup (K : ProfileKernel κ G (E 1)) :
      (⨆ h : E d, K.linearLocationRisk D (P : Measure G) (a • F h)) =
        ⨆ t : G, K.linearLocationRisk D (P : Measure G) t := by
    apply le_antisymm (iSup_le fun h => le_iSup _ (a • F h))
    apply iSup_le
    intro t
    have hsurj : a • F (F.symm (a⁻¹ • t)) = t := by
      simp [smul_smul, mul_inv_cancel₀ ha.ne']
    rw [← hsurj]
    exact le_iSup (fun h : E d => K.linearLocationRisk D (P : Measure G) (a • F h))
      (F.symm (a⁻¹ • t))
  have hm :
      probabilityMeasureNormSecondMoment (linearImageProbabilityMeasure D P) =
        ENNReal.ofReal ((l : ℝ) * (a⁻¹)^2 * variance c (categoricalLaw q₀)) := by
    rw [linearImageProbabilityMeasure_normSecondMoment_eq_lintegral, hP,
      lintegral_map (by fun_prop) countStateCenteredEmbedding_measurable]
    have he (x : E d) : ‖D (countStateCenteredEmbedding x)‖ ^ 2 =
        (a⁻¹)^2 * ‖J x‖ ^ 2 := by
      change ‖a⁻¹ • J (F.symm (F x))‖ ^ 2 = _
      rw [ContinuousLinearEquiv.symm_apply_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [he, ENNReal.ofReal_mul (sq_nonneg (a⁻¹))]
    rw [lintegral_const_mul _ (by fun_prop)]
    have hp (x : E d) : ENNReal.ofReal (‖J x‖ ^ 2) = quadraticLoss (gram J) 0 x := by
      simp [quadraticLoss, gram_inner]
    simp_rw [hp]
    rw [show N.law = (stdGaussian (E d)).map
      (Real.sqrt (l : ℝ) • categoricalCountCovarianceFactor q₀) from rfl,
      categoricalGaussian_weightedMoment q₀ l l.coe_nonneg (gram J) (gram_positiveSemidefinite J),
      categoricalContrast_gram_trace, ← ENNReal.ofReal_mul (sq_nonneg (a⁻¹))]
    congr 1
    ring
  have hval : dpCategoricalContrastCountValue c q₀ κ l =
      ⨅ K : ProfileKernel κ G (E 1), ⨆ t : G, K.linearLocationRisk D (P : Measure G) t := by
    unfold dpCategoricalContrastCountValue dpExpandingWindowValue dpExpandingWindowRisk
    apply iInf_congr
    intro K
    simp only [Set.mem_univ, iSup_true]
    exact (iSup_congr (hpt K)).trans (hsup K)
  have hP2 : probabilityMeasureNormSecondMoment P ≠ ∞ :=
    gaussian_normSecondMoment_ne_top (μ := (P : Measure G))
  rw [hval, profileLinearLocationMinimaxRisk_eq D P hκ hκ1
    (fun _ hr => centeredGaussian_closedNormBall_pos (μ := (P : Measure G)) hmean hr)
    hP2 hmean, hm]
  rw [show D = a⁻¹ • ((dpCategoricalContrastTarget c).comp F.symm.toContinuousLinearMap) from rfl,
    dpCategoricalContrast_additive_noise_value c q₀ hκ hκ1 (inv_nonneg.mpr ha.le)]
  rw [← ENNReal.ofReal_add
    (mul_nonneg (mul_nonneg l.coe_nonneg (sq_nonneg _)) (variance_nonneg _ _))
    (mul_nonneg (sq_nonneg _) (scalarProfileMoment_pos hκ hκ1).le)]
  rw [dpCategoricalContrastEfficiencyConstant_finite]
  congr 1
  have hsq : a ^ 2 = 1 + (l : ℝ) := Real.sq_sqrt (by positivity)
  rw [← hsq, inv_pow, mul_pow]
  ring

/-- Theorem 5.3: the same center-independent noisy coefficient mean achieves
the full-record private minimax limit on every expanding, shrinking
half-L¹ categorical window. -/
theorem dpCategoricalContrast_efficiency
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (ε δ : ℕ → ℝ) {κ : ℝ} (lam : ℝ≥0∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam))
    (hphysical : Tendsto (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0)) :
    (∀ n, IsApproxDP (dpCategoricalContrastMechanism c n (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        approxDPMinimaxRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
          n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (dpCategoricalContrastWindow q₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))))
        atTop (𝓝 (ENNReal.ofReal (dpCategoricalContrastEfficiencyConstant c q₀ κ lam))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
          (dpCategoricalContrastMechanism c n (ε n) (δ n) (hε n) (hδ n))
          (ContinuousLinearMap.id ℝ (E 1))
          (dpCategoricalContrastWindow q₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))))
        atTop (𝓝 (ENNReal.ofReal (dpCategoricalContrastEfficiencyConstant c q₀ κ lam))) := by
  let T := fun n => dpCategoricalContrastWindow q₀ (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
  let f := fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    approxDPMinimaxRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
      n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1)) (T n)
  have hpriv (n : ℕ) := dpCategoricalContrastMechanism_isApproxDP c n (hε n) (hδ n)
  have hr0 : ∀ᶠ n in atTop, 0 ≤ R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)) :=
    (hR.eventually_ge_atTop 0).mono fun _ hn => mul_nonneg hn (Real.sqrt_nonneg _)
  have hrisk := dpCategoricalContrastMechanism_worstRisk_tendsto c q₀
    (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))) hr0 hphysical
    ε δ lam hκ hκ1 hε hδ hγ0 hτ hshare hlam
  refine ⟨hpriv, ?_, hrisk⟩
  change Tendsto f atTop _
  apply tendsto_of_le_liminf_of_limsup_le _ _ (by isBoundedDefault) (by isBoundedDefault)
  · by_cases hinf : lam = ∞
    · subst lam
      exact dpCategoricalContrast_sampling_minimax_liminf c q₀ R hR ε δ hε hδ hτ hshare hlam
    · lift lam to ℝ≥0 using hinf
      have hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)) := by
        simpa only [Function.comp_def, ENNReal.coe_toReal, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)]
          using (ENNReal.tendsto_toReal ENNReal.coe_ne_top).comp hlam
      exact (dpCategoricalContrastCountValue_eq c q₀ lam hκ hκ1).symm.le.trans
        (dpCategoricalContrast_count_minimax_liminf c q₀ R hR ε δ hε hδ hτ hshare hl)
  · rw [← hrisk.limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [] with n
    apply mul_le_mul_right
    exact approxDPMinimaxRisk_le categoricalLaw _ _ (hpriv n) _ (T n)

/-- A shrinking window about an interior law has exactly the same probabilities
when formed in the open simplex or the manuscript's closed simplex. -/
theorem dpCategoricalContrastWindow_closed_eventually
    (q₀ : CategoricalParameter d) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, CategoricalParameter.toClosed '' dpCategoricalContrastWindow q₀ (r n) =
      {q : ClosedCategoricalParameter d | ‖countStateCenteredEmbedding (q.val - q₀.val)‖ ≤ r n} := by
  let F := (countStateCenteredEquiv (d := d)).symm
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp
    ((openCategoricalSimplex_isOpen d).mem_nhds q₀.property)
  have hlim := hr.const_mul ‖F.toContinuousLinearMap‖
  filter_upwards [hlim.eventually (gt_mem_nhds (by simpa using hs))] with n hn
  ext q
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact hq'
  · intro hq
    have hq' : q.val ∈ openCategoricalSimplex d := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      exact ((F.toContinuousLinearMap.le_opNorm (countStateCenteredEmbedding (q.val - q₀.val))).trans
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _))).trans_lt hn
    exact ⟨⟨q.val, hq'⟩, hq, Subtype.ext rfl⟩

/-- The closed-simplex formulation has identical finite-sample risks on all
eventual shrinking windows, for every original-budget mechanism. -/
theorem dpCategoricalContrast_closed_risks_eventually
    (c : Option (Fin d) → ℝ) (q₀ : CategoricalParameter d) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ ε δ : ℝ, ∀ M : EstimatorKernel (Option (Fin d)) n 1,
      let T := {q : ClosedCategoricalParameter d | ‖countStateCenteredEmbedding (q.val - q₀.val)‖ ≤ r n}
      let W := ContinuousLinearMap.id ℝ (E 1)
      approxDPMinimaxRisk closedCategoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
          n ε δ W T =
        approxDPMinimaxRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
          n ε δ W (dpCategoricalContrastWindow q₀ (r n)) ∧
      worstCaseQuadraticRisk closedCategoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
          M W T =
        worstCaseQuadraticRisk categoricalLaw (fun q => scalarE1 (categoricalContrast c q.val))
          M W (dpCategoricalContrastWindow q₀ (r n)) := by
  filter_upwards [dpCategoricalContrastWindow_closed_eventually q₀ r hr] with n hn
  intro ε δ M T W
  let ψ := fun q : ClosedCategoricalParameter d => scalarE1 (categoricalContrast c q.val)
  change CategoricalParameter.toClosed '' dpCategoricalContrastWindow q₀ (r n) = T at hn
  rw [← hn]
  exact ⟨(approxDPMinimaxRisk_image_reparam closedCategoricalLaw ψ CategoricalParameter.toClosed
      n ε δ W (dpCategoricalContrastWindow q₀ (r n))).symm,
    (worstCaseQuadraticRisk_image_reparam closedCategoricalLaw ψ CategoricalParameter.toClosed
      M W (dpCategoricalContrastWindow q₀ (r n))).symm⟩

end FormalDP
