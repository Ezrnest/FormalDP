import FormalDP.PrivateStatistics.Risk.ProfileLocationMinimax
import FormalDP.PrivateStatistics.DPExpandingWindowCountRisk
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactCountState
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import FormalDP.Statistics.Decision.ProjectionRisk
import FormalDP.Statistics.Models.Categorical.Regularity
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountChannelRelease

/-!
# Approximate-DP categorical vector constants

Manuscript `eq:compact-categorical-constant` and the near-optimal additive
noise selection in the proof of `thm:compact-categorical-efficiency`.
The full zero-sum half-L¹ count space is retained for privacy. Quadratic
loss is represented in free category coordinates; baseline restoration
identifies these with the full simplex affine hull. The value is over all
profile kernels, not only additive competitors. The projected histogram has original-budget privacy, closed-simplex outputs,
and the exact unprojected finite-sample risk. The unprojected normalized risk converges uniformly over the closed simplex,
and the same projected sequence has a uniform upper bound in all regimes.
The noise value and every interior categorical constant are strictly positive
in positive dimension. Compact minimax matching for the same histogram is assembled in
`Applications/CategoricalDPEfficiency`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP

/-- The vector additive noise value on the original half-L¹ zero-sum count
space, with the loss in free coordinates. -/
def dpCategoricalAdditiveNoiseValue {d : ℕ} (κ : ℝ) (W : E d →L[ℝ] E d) : ℝ≥0∞ :=
  centeredAdditiveProfileValue κ
    (fun x : CountChannelCentered (Option (Fin d)) =>
      quadraticLoss W 0 (countStateCenteredEquiv.symm x))

/-- Quadratic moment of the full Gaussian count fluctuation in free coordinates. -/
theorem categoricalGaussian_weightedMoment {d : ℕ}
    (q : CategoricalParameter d) (lam : ℝ) (hlam : 0 ≤ lam)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    (∫⁻ z, quadraticLoss W 0 z
      ∂(stdGaussian (E d)).map (Real.sqrt lam • categoricalCountCovarianceFactor q)) =
      ENNReal.ofReal (lam * Matrix.trace (operatorMatrix d W * categoricalCovariance q.val)) := by
  let N := (standardGaussianProfileNoise d).mapLinearNoise
    (Real.sqrt lam • categoricalCountCovarianceFactor q)
  have hcov : secondMoment (fun z => z) N.memLp_two =
      lam • categoricalCountCovarianceOperator q := by
    have hs := (secondMoment_positiveSemidefinite (categoricalCenteredIndicator q)
      (categoricalLaw_memLp q _ 2)).1
    rw [countStateCenteredIndicator_secondMoment_operator] at hs
    apply selfAdjoint_eq_of_quadratic_eq (secondMoment_selfAdjoint _ _) ?_
    · intro t
      rw [secondMoment_quadratic]
      change N.directionalSecondMoment t = _
      rw [FiniteDimensionalCenteredNoise.mapLinearNoise_directionalSecondMoment,
        standardGaussianProfileNoise_directionalSecondMoment,
        countStateNorm_adjoint_smul_sq _ (Real.sqrt_nonneg _),
        Real.sq_sqrt hlam, categoricalCountCovarianceFactor_spec]
      simp [real_inner_smul_right]
    · simp only [map_smul, hs]
  change (∫⁻ z, quadraticLoss W 0 z ∂N.law) = _
  have hint := N.weightedSecondMoment_integrable W hW
  simp only [quadraticLoss, sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hW.2)]
  change ENNReal.ofReal (N.weightedSecondMoment W) = _
  rw [N.weightedSecondMoment_eq_trace W hW, hcov]
  simp [categoricalCountCovarianceOperator, Matrix.trace_smul]

/-- The full finite-configuration categorical value equals sampling trace plus
optimal centered additive noise, with the exact finite-regime normalization.
No optimal vector noise or finite risk for all competing kernels is assumed. -/
theorem dpCategorical_finiteConfiguration_value {d : ℕ} {κ lam : ℝ}
    (q : CategoricalParameter d) (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hlam : 0 ≤ lam) :
    dpExpandingWindowValue κ
      (dpCompactCountInput (fun _ : Unit => q) (fun _ => ContinuousLinearMap.id ℝ (E d)) lam ())
      (quadraticLoss W) univ =
      (ENNReal.ofReal (lam * Matrix.trace (operatorMatrix d W * categoricalCovariance q.val)) +
        dpCategoricalAdditiveNoiseValue κ W) / ENNReal.ofReal (1 + lam) := by
  let G := CountChannelCentered (Option (Fin d))
  let F : G ≃L[ℝ] E d := countStateCenteredEquiv.symm
  let A := Real.sqrt lam • categoricalCountCovarianceFactor q
  let N := (standardGaussianProfileNoise d).mapLinearNoise A
  let P : ProbabilityMeasure G :=
    (centeredNoiseProbabilityMeasure N).map countStateCenteredEmbedding
  have hP : (P : Measure G) = (N.law).map countStateCenteredEmbedding := rfl
  letI : IsGaussian (P : Measure G) := by
    rw [hP]
    change IsGaussian (((stdGaussian (E d)).map A).map countStateCenteredLinearEmbedding)
    infer_instance
  have hmean : ∫ x, x ∂(P : Measure G) = 0 := by
    rw [hP, integral_map countStateCenteredEmbedding_measurable.aemeasurable (by fun_prop)]
    change (∫ x, countStateCenteredLinearEmbedding x ∂N.law) = 0
    rw [countStateCenteredLinearEmbedding.integral_comp_comm N.integrable_id,
      N.integral_id, map_zero]
  have hpt (K : ProfileKernel κ G (E d)) (h : E d) :
      dpExpandingWindowPointRisk κ K
        (dpCompactCountInput (fun _ : Unit => q) (fun _ => ContinuousLinearMap.id ℝ (E d)) lam ())
        (quadraticLoss W) h =
      K.coordinateScaledLocationRisk (P : Measure G) F (Real.sqrt (1 + lam)) (quadraticLoss W 0) h := by
    unfold dpExpandingWindowPointRisk
    rw [← profileRisk_eq_bind K _ _ (measurable_quadraticLoss W h)]
    unfold profileRisk dpCompactCountInput countStateLimitLaw translatedCategoricalGaussianLaw
      ProfileKernel.coordinateScaledLocationRisk
    simp only [ContinuousLinearMap.id_apply]
    change (∫⁻ x, ∫⁻ z, quadraticLoss W h z ∂K.kernel x
      ∂((N.law).map (fun y => Real.sqrt (1 + lam) • h + y)).map countStateCenteredEmbedding) = _
    have hm : Measurable (fun x : G => ∫⁻ z, quadraticLoss W h z ∂K.kernel x) :=
      (measurable_quadraticLoss W h).lintegral_kernel
    rw [lintegral_map hm countStateCenteredEmbedding_measurable,
      lintegral_map (show Measurable (fun x : E d => ∫⁻ z, quadraticLoss W h z
        ∂K.kernel (countStateCenteredEmbedding x)) from hm.comp countStateCenteredEmbedding_measurable)
        (show Measurable (fun y : E d => Real.sqrt (1 + lam) • h + y) by fun_prop), hP]
    have hm' : Measurable (fun x : G => ∫⁻ z, quadraticLoss W 0 (z - h)
        ∂K.kernel (Real.sqrt (1 + lam) • F.symm h + x)) := by
      have hl : Measurable (fun z : E d => quadraticLoss W 0 (z - h)) := (measurable_quadraticLoss W 0).comp (by fun_prop)
      exact hl.lintegral_kernel.comp (by fun_prop)
    rw [lintegral_map hm' countStateCenteredEmbedding_measurable]
    simp only [countStateCenteredEmbedding_add, countStateCenteredEmbedding_smul]
    simp only [quadraticLoss, sub_zero]
    rfl
  have hWpsd : PositiveSemidefinite W := ⟨hW.1, fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hW.2 z hz).le⟩
  have hmoment : (∫⁻ x, quadraticLoss W 0 (F x) ∂(P : Measure G)) =
      ENNReal.ofReal (lam * Matrix.trace (operatorMatrix d W * categoricalCovariance q.val)) := by
    rw [hP, lintegral_map (show Measurable (fun x : G => quadraticLoss W 0 (F x)) from (measurable_quadraticLoss W 0).comp F.continuous.measurable) countStateCenteredEmbedding_measurable]
    have he (x : E d) : F (countStateCenteredEmbedding x) = x :=
      countStateCenteredEquiv.symm_apply_apply x
    simp_rw [he]
    exact categoricalGaussian_weightedMoment q lam hlam W hWpsd
  have hval := gaussianCoordinateScaledLocationMinimaxRisk_eq P F W hW
    (Real.sqrt (1 + lam)) (Real.sqrt_pos.mpr (by positivity)).ne' hκ hκ1 hmean
  unfold dpExpandingWindowValue dpExpandingWindowRisk
  simp only [Set.mem_univ, iSup_true]
  simp_rw [hpt]
  rw [hval, hmoment, Real.sq_sqrt (by positivity : 0 ≤ 1 + lam)]
  rw [ENNReal.div_eq_inv_mul]
  rfl

/-- The categorical additive value is finite, including singular PSD weights. -/
theorem dpCategoricalAdditiveNoiseValue_ne_top {d : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    dpCategoricalAdditiveNoiseValue κ W ≠ ∞ :=
  centeredAdditiveProfileValue_quadratic_ne_top countStateCenteredEquiv.symm hκ W hW

/-- The vector noise value is strictly positive in positive dimension,
including both privacy-share endpoints. The zero-dimensional value is not
asserted positive. Manuscript proof of `thm:compact-categorical-efficiency`. -/
theorem dpCategoricalAdditiveNoiseValue_pos {d : ℕ} {κ : ℝ}
    (hd : 0 < d) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) :
    0 < dpCategoricalAdditiveNoiseValue κ W := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (CountChannelCentered (Option (Fin d))) :=
    (countStateCenteredEquiv (d := d)).toEquiv.nontrivial_congr.mp inferInstance
  exact centeredAdditiveProfileValue_quadratic_pos countStateCenteredEquiv.symm W hW hκ hκ1

/-- The noises used in the projected histogram may be selected before the
unknown categorical parameter, with costs converging to the actual infimum. -/
theorem exists_dpCategorical_nearOptimalNoise {d : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    ∃ A : ℕ → CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))),
      (∀ n, (∫⁻ x, quadraticLoss W 0 (countStateCenteredEquiv.symm x)
        ∂((A n).noise : Measure (CountChannelCentered (Option (Fin d))))) ≠ ∞) ∧
      Tendsto (fun n => ∫⁻ x, quadraticLoss W 0 (countStateCenteredEquiv.symm x)
        ∂((A n).noise : Measure (CountChannelCentered (Option (Fin d)))))
        atTop (𝓝 (dpCategoricalAdditiveNoiseValue κ W)) := by
  let cost (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d)))) :=
    ∫⁻ x, quadraticLoss W 0 (countStateCenteredEquiv.symm x)
      ∂(A.noise : Measure (CountChannelCentered (Option (Fin d))))
  have hne : (Set.range cost).Nonempty :=
    ⟨_, Set.mem_range_self (linearEquivCenteredAdditiveProfile countStateCenteredEquiv.symm κ hκ)⟩
  obtain ⟨u, _huanti, htend, hu⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow _)
  choose A hA using hu
  refine ⟨A, fun n => (A n).quadraticMoment_ne_top countStateCenteredEquiv.symm.toContinuousLinearMap W hW, ?_⟩
  change Tendsto (fun n => cost (A n)) atTop (𝓝 (⨅ A, cost A))
  simpa only [hA, sInf_range] using htend

/-! ## The original projected noisy histogram

`eq:compact-categorical-release` uses raw counts, with no unknown center.
`eq:compact-categorical-risk-identity` is an equality before projection;
weighted projection only decreases risk. The finite-sample statements allow
zero cell probabilities; every degenerate nη index has a constant fallback.
-/

open scoped RealInnerProductSpace
variable {d : ℕ} {κ : ℝ}

def dpCategoricalHistogramRaw
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (n : ℕ) (η : ℝ) : EstimatorKernel (Option (Fin d)) n d :=
  if (n : ℝ) * η = 0 then Mechanism.deterministic (fun _ => 0) measurable_const
  else ((A.linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).mechanism
    (fun S => η • categoricalCountVector S) (measurable_of_countable _)).postprocess
      (fun z => ((n : ℝ) * η)⁻¹ • z) (by fun_prop)

theorem dpCategoricalHistogramRaw_apply
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    {n : ℕ} {η : ℝ} (hne : (n : ℝ) * η ≠ 0) (S : Dataset (Option (Fin d)) n) :
    (dpCategoricalHistogramRaw A n η).kernel S =
      (A.noise : Measure (CountChannelCentered (Option (Fin d)))).map
        (fun z => (n : ℝ)⁻¹ • categoricalCountVector S +
          ((n : ℝ) * η)⁻¹ • countStateCenteredEquiv.symm z) := by
  simp only [dpCategoricalHistogramRaw, ite_eq_right hne, Mechanism.postprocess_apply,
    FiniteDimensionalCenteredNoise.mechanism_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw, CenteredAdditiveProfile.linearNoise]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, smul_add, smul_smul, ContinuousLinearEquiv.coe_coe]
  congr 1
  congr 1
  field_simp [mul_ne_zero_iff.mp hne |>.1, mul_ne_zero_iff.mp hne |>.2]

theorem dpCategoricalHistogramRaw_isApproxDP
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    {ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (n : ℕ) :
    IsApproxDP (dpCategoricalHistogramRaw A n (dpCalibratedEta κ ε δ)) ε δ := by
  let η := dpCalibratedEta κ ε δ
  unfold dpCategoricalHistogramRaw
  split_ifs with hz
  · exact isApproxDP_constant 0 ε δ hε hδ
  apply IsApproxDP.postprocess
  let F := (countStateCenteredEquiv (d := d)).symm.toContinuousLinearMap
  let Q := fun S : Dataset (Option (Fin d)) n => countStateCenteredEquiv (η • categoricalCountVector S)
  have hd (S T : Dataset (Option (Fin d)) n) (hST : Adjacent S T) :
      dist (Q S) (Q T) = η := by
    have hh := countStateCenteredEmbedding_adjacent_dist (categoricalUniformParameter d) η hST
    have he : dist (Q S) (Q T) = dist
        (countStateCenteredEmbedding (countStateVector (categoricalUniformParameter d) η n S))
        (countStateCenteredEmbedding (countStateVector (categoricalUniformParameter d) η n T)) := by
      change dist (countStateCenteredEquiv (η • categoricalCountVector S))
        (countStateCenteredEquiv (η • categoricalCountVector T)) = dist
        (countStateCenteredEquiv (countStateVector (categoricalUniformParameter d) η n S))
        (countStateCenteredEquiv (countStateVector (categoricalUniformParameter d) η n T))
      simp only [dist_eq_norm, ← map_sub, countStateVector, ← smul_sub]
      congr 2
      abel_nf
    rw [he, hh, abs_of_nonneg (dpCalibratedEta_nonneg hκ hε hδ hκ1)]
  have hp := isApproxDP_countChannelRelease (A.kernel.postprocess F F.continuous.measurable)
    Q (measurable_of_countable _) hκ hκ1 hε hδ (fun S T hST => (hd S T hST).le)
  have he : countChannelRelease (A.kernel.postprocess F F.continuous.measurable)
      Q (measurable_of_countable _) =
      (A.linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).mechanism
        (fun S => η • categoricalCountVector S) (measurable_of_countable _) := by
    apply Mechanism.ext
    apply Kernel.ext
    intro S
    change (A.kernel.postprocess F F.continuous.measurable).kernel (Q S) = _
    rw [A.linearNoise_kernel F,
      FiniteDimensionalCenteredNoise.mechanism_apply,
      FiniteDimensionalCenteredNoise.noiseKernel_apply]
    congr 1
  rw [he] at hp
  exact hp

theorem dpCategoricalHistogramRaw_risk
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    {n : ℕ} {η : ℝ} (hne : (n : ℝ) * η ≠ 0)
    (q : ClosedCategoricalParameter d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    mechanismRisk (dpCategoricalHistogramRaw A n η) (iidLaw (closedCategoricalLaw q) n)
      (quadraticLoss W q.val) =
    ENNReal.ofReal (Matrix.trace (operatorMatrix d W * categoricalCovariance q.val) / n +
      (A.linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W /
        ((n : ℝ)^2 * η^2)) := by
  let N := A.linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap
  have hn : (n : ℝ) ≠ 0 := (mul_ne_zero_iff.mp hne).1
  have hη : η ≠ 0 := (mul_ne_zero_iff.mp hne).2
  rw [dpCategoricalHistogramRaw, ite_eq_right hne,
    mechanismRisk_postprocess _ _ _ _ _ (measurable_quadraticLoss W q.val)]
  have hr := N.mechanismRisk_affine_noise_quadratic_of_mean W hW
    (iidLaw (closedCategoricalLaw q) n) (fun S => categoricalCountVector S)
    (measurable_of_countable _) (closedCategoricalCountVector_uncentered_memLp q n)
    _ (closedCategoricalCountVector_mean q n) η ((n : ℝ) * η)⁻¹ 0 q.val
  simp only [zero_add] at hr
  change mechanismRisk (N.mechanism (fun S => η • categoricalCountVector S)
    (measurable_of_countable _)) (iidLaw (closedCategoricalLaw q) n)
    (fun z => quadraticLoss W q.val (((n : ℝ) * η)⁻¹ • z)) = _
  rw [hr, closedCategoricalCountVector_covariance, Matrix.mul_smul, Matrix.trace_smul]
  have he : ((n : ℝ) * η)⁻¹ * η * n = 1 := by field_simp
  simp only [sub_zero, smul_smul, he, one_smul, sub_self, map_zero, inner_zero_right,
    add_zero, smul_eq_mul]
  congr 1
  dsimp only [N]
  field_simp

def dpCategoricalHistogram
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (n : ℕ) (η : ℝ) :
    EstimatorKernel (Option (Fin d)) n d :=
  (dpCategoricalHistogramRaw A n η).postprocess
    (weightedCompactProjection W hW (closedCategoricalSimplex_isCompact d)
      (closedCategoricalSimplex_nonempty d) (closedCategoricalSimplex_convex d))
    (weightedCompactProjection_continuous W hW _ _ _).measurable

theorem dpCategoricalHistogram_isApproxDP
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    {ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (n : ℕ) :
    IsApproxDP (dpCategoricalHistogram A W hW n (dpCalibratedEta κ ε δ)) ε δ :=
  IsApproxDP.postprocess _ (dpCategoricalHistogramRaw_isApproxDP A hκ hκ1 hε hδ n) _ _

theorem dpCategoricalHistogram_risk_le
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    {n : ℕ} {η : ℝ} (hne : (n : ℝ) * η ≠ 0) (q : ClosedCategoricalParameter d) :
    mechanismRisk (dpCategoricalHistogram A W hW n η) (iidLaw (closedCategoricalLaw q) n)
      (quadraticLoss W q.val) ≤
    ENNReal.ofReal (Matrix.trace (operatorMatrix d W * categoricalCovariance q.val) / n +
      (A.linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W /
        ((n : ℝ)^2 * η^2)) := by
  have hpsd : PositiveSemidefinite W := ⟨hW.1, fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hW.2 z hz).le⟩
  rw [← dpCategoricalHistogramRaw_risk A hne q W hpsd]
  exact mechanismRisk_weightedCompactProjection_le _ _ W hW _ _ _ q.property

/-- The actual projected output lies in the closed simplex for every dataset,
including zero sample size and zero calibration. -/
theorem dpCategoricalHistogram_output_simplex
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (n : ℕ) (η : ℝ)
    (S : Dataset (Option (Fin d)) n) :
    (dpCategoricalHistogram A W hW n η).kernel S (closedCategoricalSimplex d) = 1 := by
  let proj := weightedCompactProjection W hW (closedCategoricalSimplex_isCompact d)
    (closedCategoricalSimplex_nonempty d) (closedCategoricalSimplex_convex d)
  have hm : Measurable proj := (weightedCompactProjection_continuous W hW _ _ _).measurable
  have hpre : proj ⁻¹' closedCategoricalSimplex d = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    exact weightedCompactProjection_mem W hW (closedCategoricalSimplex_isCompact d)
      (closedCategoricalSimplex_nonempty d) (closedCategoricalSimplex_convex d) x
  change ((dpCategoricalHistogramRaw A n η).postprocess proj hm).kernel S _ = _
  rw [Mechanism.postprocess_apply, Measure.map_apply hm
    (closedCategoricalSimplex_isCompact d).isClosed.measurableSet, hpre]
  exact measure_univ

/-- At every degenerate scale the mechanism is explicitly constant. -/
theorem dpCategoricalHistogramRaw_zero_scale
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    {n : ℕ} {η : ℝ} (hzero : (n : ℝ) * η = 0) :
    dpCategoricalHistogramRaw A n η = Mechanism.deterministic (fun _ => 0) measurable_const := by
  simp [dpCategoricalHistogramRaw, hzero]

/-! Finite actual risks justify the real-valued uniform convergence interface. -/

theorem dpCategoricalHistogramRaw_risk_ne_top
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (n : ℕ) (η : ℝ) (q : ClosedCategoricalParameter d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    mechanismRisk (dpCategoricalHistogramRaw A n η) (iidLaw (closedCategoricalLaw q) n)
      (quadraticLoss W q.val) ≠ ∞ := by
  by_cases hz : (n : ℝ) * η = 0
  · rw [dpCategoricalHistogramRaw_zero_scale A hz,
      mechanismRisk_deterministic _ _ _ _ (measurable_quadraticLoss W q.val)]
    simp [quadraticLoss]
  · rw [dpCategoricalHistogramRaw_risk A hz q W hW]
    exact ENNReal.ofReal_ne_top

theorem dpCategoricalHistogram_risk_ne_top
    (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (n : ℕ) (η : ℝ) (q : ClosedCategoricalParameter d)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) :
    mechanismRisk (dpCategoricalHistogram A W hW n η) (iidLaw (closedCategoricalLaw q) n)
      (quadraticLoss W q.val) ≠ ∞ := by
  have hpsd : PositiveSemidefinite W := ⟨hW.1, fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hW.2 z hz).le⟩
  exact ne_top_of_le_ne_top (dpCategoricalHistogramRaw_risk_ne_top A n η q W hpsd)
    (mechanismRisk_weightedCompactProjection_le _ _ W hW _ _ _ q.property)

/-! ## Uniform risk of the same projected histogram in all regimes -/

def dpCategoricalEfficiencyConstant (κ : ℝ) (lam : ℝ≥0∞) (W : E d →L[ℝ] E d) (q : E d) : ℝ :=
  dpLimitSamplingShare lam * categoricalWeightedCovarianceTrace W q +
    (1 - dpLimitSamplingShare lam) * (dpCategoricalAdditiveNoiseValue κ W).toReal

theorem dpCategoricalEfficiencyConstant_continuous (κ : ℝ) (lam : ℝ≥0∞) (W : E d →L[ℝ] E d) :
    Continuous (dpCategoricalEfficiencyConstant κ lam W) :=
  (continuous_const.mul (categoricalWeightedCovarianceTrace_continuous W)).add continuous_const

theorem dpCategoricalEfficiencyConstant_finite (κ : ℝ) (lam : ℝ≥0) (W : E d →L[ℝ] E d) (q : E d) :
    dpCategoricalEfficiencyConstant κ lam W q =
      ((lam : ℝ) * categoricalWeightedCovarianceTrace W q + (dpCategoricalAdditiveNoiseValue κ W).toReal) /
        (1 + (lam : ℝ)) := by
  simp only [dpCategoricalEfficiencyConstant, dpLimitSamplingShare, ENNReal.coe_ne_top, if_false,
    ENNReal.coe_toReal]
  field_simp
  ring

theorem dpCategoricalEfficiencyConstant_sampling (κ : ℝ) (W : E d →L[ℝ] E d) (q : E d) :
    dpCategoricalEfficiencyConstant κ ∞ W q = categoricalWeightedCovarianceTrace W q := by
  simp [dpCategoricalEfficiencyConstant, dpLimitSamplingShare]

/-- The categorical constant is positive at every interior parameter in
positive dimension, for every extended regime λ. -/
theorem dpCategoricalEfficiencyConstant_pos {d : ℕ} {κ : ℝ}
    (hd : 0 < d) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (lam : ℝ≥0∞)
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W) (q : CategoricalParameter d) :
    0 < dpCategoricalEfficiencyConstant κ lam W q.val := by
  have hpsd : PositiveSemidefinite W := ⟨hW.1, fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hW.2 z hz).le⟩
  by_cases hl : lam = ∞
  · rw [hl, dpCategoricalEfficiencyConstant_sampling]
    exact categoricalWeightedCovarianceTrace_pos W hW hd q
  · lift lam to ℝ≥0 using hl
    rw [dpCategoricalEfficiencyConstant_finite]
    have hv := ENNReal.toReal_pos
      (dpCategoricalAdditiveNoiseValue_pos hd hκ hκ1 W hW).ne'
      (dpCategoricalAdditiveNoiseValue_ne_top hκ W hpsd)
    have ht := categoricalWeightedCovarianceTrace_nonneg W hpsd (CategoricalParameter.toClosed q)
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg lam.coe_nonneg ht) hv) (by positivity)

/-- A one-category model has no noise direction and zero additive value. -/
theorem dpCategoricalAdditiveNoiseValue_zero_dim (κ : ℝ) (hκ : 0 ≤ κ)
    (W : E 0 →L[ℝ] E 0) : dpCategoricalAdditiveNoiseValue κ W = 0 := by
  apply le_antisymm ?_ bot_le
  let A := linearEquivCenteredAdditiveProfile (countStateCenteredEquiv (d := 0)).symm κ hκ
  have h := iInf_le (fun A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin 0))) =>
    ∫⁻ x, quadraticLoss W 0 (countStateCenteredEquiv.symm x) ∂(A.noise : Measure _)) A
  have hz : W = 0 := Subsingleton.elim _ _
  simpa [dpCategoricalAdditiveNoiseValue, centeredAdditiveProfileValue, quadraticLoss, hz] using h

/-- The categorical constant is identically zero in zero dimension, for
every extended privacy regime. -/
theorem dpCategoricalEfficiencyConstant_zero_dim (κ : ℝ) (hκ : 0 ≤ κ) (lam : ℝ≥0∞)
    (W : E 0 →L[ℝ] E 0) (q : E 0) : dpCategoricalEfficiencyConstant κ lam W q = 0 := by
  have hz : W = 0 := Subsingleton.elim _ _
  simp [dpCategoricalEfficiencyConstant, dpCategoricalAdditiveNoiseValue_zero_dim κ hκ,
    categoricalWeightedCovarianceTrace, hz]

theorem dpCategoricalHistogramRaw_normalizedRisk
    {κ : ℝ} (A : CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    {n : ℕ} {η : ℝ} (hne : (n : ℝ) * η ≠ 0) (ε δ : ℝ)
    (q : ClosedCategoricalParameter d) (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) *
      mechanismRisk (dpCategoricalHistogramRaw A n η) (iidLaw (closedCategoricalLaw q) n)
        (quadraticLoss W q.val) =
    ENNReal.ofReal (dpSamplingShare n ε δ * categoricalWeightedCovarianceTrace W q.val +
      (((n : ℝ) * η * Real.sqrt (dpSigmaSq n ε δ))⁻¹)^2 *
        (A.linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W) := by
  have hσ : 0 ≤ dpSigmaSq n ε δ := by unfold dpSigmaSq; positivity
  rw [dpCategoricalHistogramRaw_risk A hne q W hW, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ)]
  congr 1
  unfold dpSamplingShare categoricalWeightedCovarianceTrace
  simp only [mul_inv_rev, mul_pow, inv_pow, Real.sq_sqrt hσ, div_eq_mul_inv]
  ring

theorem exists_dpCategorical_nearOptimalNoise_real {κ : ℝ} (hκ : 0 ≤ κ)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W) :
    ∃ A : ℕ → CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))),
      Tendsto (fun n => ((A n).linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W)
        atTop (𝓝 (dpCategoricalAdditiveNoiseValue κ W).toReal) := by
  obtain ⟨A, _, ht⟩ := exists_dpCategorical_nearOptimalNoise hκ W hW
  refine ⟨A, ?_⟩
  have hi := (ENNReal.tendsto_toReal (dpCategoricalAdditiveNoiseValue_ne_top hκ W hW)).comp ht
  apply hi.congr
  intro n
  have he := congrArg ENNReal.toReal ((A n).linearNoise_weightedMoment
    countStateCenteredEquiv.symm.toContinuousLinearMap W hW)
  rw [ENNReal.toReal_ofReal (FiniteDimensionalCenteredNoise.weightedSecondMoment_nonneg _ W hW)] at he
  exact he.symm

/-- Uniform risk convergence holds over the entire closed simplex, with a
single noise sequence and the actual original-budget unprojected release. -/
theorem dpCategoricalHistogramRaw_uniformRisk
    {κ : ℝ} (A : ℕ → CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (hA : Tendsto (fun n => ((A n).linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W)
      atTop (𝓝 (dpCategoricalAdditiveNoiseValue κ W).toReal))
    (ε δ : ℕ → ℝ) (lam : ℝ≥0∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    TendstoUniformly (fun n (q : ClosedCategoricalParameter d) =>
      (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        mechanismRisk (dpCategoricalHistogramRaw (A n) n (dpCalibratedEta κ (ε n) (δ n)))
          (iidLaw (closedCategoricalLaw q) n) (quadraticLoss W q.val)).toReal)
      (fun q => dpCategoricalEfficiencyConstant κ lam W q.val) atTop := by
  obtain ⟨hu, hv⟩ := dpCalibratedRiskWeights_tendsto ε δ lam hκ hκ1 hε hδ hγ0 hτ hshare hlam
  let u := fun n => dpSamplingShare n (ε n) (δ n)
  let v := fun n : ℕ => (((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
    Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹)^2
  let e := fun n => ((A n).linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W
  let β := dpLimitSamplingShare lam
  let V := (dpCategoricalAdditiveNoiseValue κ W).toReal
  obtain ⟨B, hB⟩ := ((closedCategoricalSimplex_isCompact d).image
    (categoricalWeightedCovarianceTrace_continuous W)).isBounded.exists_norm_le
  have hz : Tendsto (fun n => |u n - β| * B + |v n * e n - (1 - β) * V|) atTop (𝓝 0) := by
    have h := ((hu.sub (tendsto_const_nhds (x := β))).abs.mul_const B).add
      (((hv.mul hA).sub (tendsto_const_nhds (x := (1 - β) * V))).abs)
    simpa only [u, v, e, β, V, sub_self, abs_zero, zero_mul, add_zero] using h
  rw [Metric.tendstoUniformly_iff]
  intro r hr
  filter_upwards [hz.eventually (gt_mem_nhds hr),
    dpCalibratedScale_eventually_pos ε δ hκ hκ1 hε hδ hγ0 hτ hshare] with n hn hscale
  intro q
  have hne : (n : ℝ) * dpCalibratedEta κ (ε n) (δ n) ≠ 0 :=
    (mul_ne_zero_iff.mp hscale.ne').1
  have hnonneg : 0 ≤ u n * categoricalWeightedCovarianceTrace W q.val + v n * e n := by
    apply add_nonneg
    · exact mul_nonneg (by unfold u dpSamplingShare dpSigmaSq; positivity)
        (categoricalWeightedCovarianceTrace_nonneg W hW q)
    · exact mul_nonneg (sq_nonneg _) (FiniteDimensionalCenteredNoise.weightedSecondMoment_nonneg _ W hW)
  rw [dpCategoricalHistogramRaw_normalizedRisk (A n) hne (ε n) (δ n) q W hW,
    ENNReal.toReal_ofReal hnonneg]
  have hb : |categoricalWeightedCovarianceTrace W q.val| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB _ (mem_image_of_mem _ q.property)
  have heq : u n * categoricalWeightedCovarianceTrace W q.val + v n * e n -
      dpCategoricalEfficiencyConstant κ lam W q.val =
      (u n - β) * categoricalWeightedCovarianceTrace W q.val + (v n * e n - (1 - β) * V) := by
    unfold dpCategoricalEfficiencyConstant
    dsimp only [β, V]
    ring
  have herr : |u n * categoricalWeightedCovarianceTrace W q.val + v n * e n -
      dpCategoricalEfficiencyConstant κ lam W q.val| < r := by
    rw [heq]
    calc
      _ ≤ |(u n - β) * categoricalWeightedCovarianceTrace W q.val| + |v n * e n - (1 - β) * V| := abs_add_le _ _
      _ ≤ |u n - β| * B + |v n * e n - (1 - β) * V| := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) le_rfl
      _ < r := hn
  simpa only [Real.dist_eq, abs_sub_comm] using herr

/-- The actual projected histogram inherits a uniform upper bound from the
unprojected risk, in the extended nonnegative reals. -/
theorem dpCategoricalHistogram_uniform_upper
    {κ : ℝ} (A : ℕ → CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))))
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hA : Tendsto (fun n => ((A n).linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W)
      atTop (𝓝 (dpCategoricalAdditiveNoiseValue κ W).toReal))
    (ε δ : ℕ → ℝ) (lam : ℝ≥0∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ∀ r > 0, ∀ᶠ n in atTop, ∀ q : ClosedCategoricalParameter d,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        mechanismRisk (dpCategoricalHistogram (A n) W hW n (dpCalibratedEta κ (ε n) (δ n)))
          (iidLaw (closedCategoricalLaw q) n) (quadraticLoss W q.val) ≤
      ENNReal.ofReal (dpCategoricalEfficiencyConstant κ lam W q.val + r) := by
  have hpsd : PositiveSemidefinite W := ⟨hW.1, fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hW.2 z hz).le⟩
  have hu := dpCategoricalHistogramRaw_uniformRisk A W hpsd hA ε δ lam hκ hκ1 hε hδ hγ0 hτ hshare hlam
  rw [Metric.tendstoUniformly_iff] at hu
  intro r hr
  filter_upwards [hu r hr, dpCalibratedScale_eventually_pos ε δ hκ hκ1 hε hδ hγ0 hτ hshare]
    with n hn hs
  intro q
  let R := ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    mechanismRisk (dpCategoricalHistogramRaw (A n) n (dpCalibratedEta κ (ε n) (δ n)))
      (iidLaw (closedCategoricalLaw q) n) (quadraticLoss W q.val)
  have hne := (mul_ne_zero_iff.mp hs.ne').1
  have hRf : R ≠ ∞ := by
    dsimp only [R]
    rw [dpCategoricalHistogramRaw_normalizedRisk (A n) hne (ε n) (δ n) q W hpsd]
    exact ENNReal.ofReal_ne_top
  calc
    _ ≤ R := mul_le_mul_right (mechanismRisk_weightedCompactProjection_le
      (dpCategoricalHistogramRaw (A n) n (dpCalibratedEta κ (ε n) (δ n))) _ W hW _ _ _ q.property) _
    _ = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hRf).symm
    _ ≤ ENNReal.ofReal (dpCategoricalEfficiencyConstant κ lam W q.val + r) := by
      apply ENNReal.ofReal_le_ofReal
      have hh := hn q
      change dist (dpCategoricalEfficiencyConstant κ lam W q.val) R.toReal < r at hh
      rw [dist_comm, Real.dist_eq] at hh
      have hh' := (abs_lt.mp hh).2
      linarith

/-- The real-valued benchmark is the full-kernel finite-configuration value,
not merely the risk of the selected additive mechanism. -/
theorem dpCategorical_finiteConfiguration_constant {κ : ℝ} (lam : ℝ≥0)
    (q : CategoricalParameter d) (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    dpExpandingWindowValue κ
      (dpCompactCountInput (fun _ : Unit => q) (fun _ => ContinuousLinearMap.id ℝ (E d)) lam ())
      (quadraticLoss W) univ = ENNReal.ofReal (dpCategoricalEfficiencyConstant κ lam W q.val) := by
  have hpsd : PositiveSemidefinite W := ⟨hW.1, fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hW.2 z hz).le⟩
  have hT : 0 ≤ categoricalWeightedCovarianceTrace W q.val :=
    categoricalWeightedCovarianceTrace_nonneg W hpsd (CategoricalParameter.toClosed q)
  rw [dpCategorical_finiteConfiguration_value q W hW hκ hκ1 lam.coe_nonneg,
    dpCategoricalEfficiencyConstant_finite,
    ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_add (mul_nonneg lam.coe_nonneg hT)
      ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (dpCategoricalAdditiveNoiseValue_ne_top hκ W hpsd)]
  rfl

/-- One actual noise sequence supplies original-budget projected histograms
and the uniform upper bound simultaneously, for every privacy regime. -/
theorem exists_dpCategoricalHistogram_uniform_upper {κ : ℝ}
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (lam : ℝ≥0∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    ∃ A : ℕ → CenteredAdditiveProfile κ (CountChannelCentered (Option (Fin d))),
      Tendsto (fun n => ((A n).linearNoise countStateCenteredEquiv.symm.toContinuousLinearMap).weightedSecondMoment W)
        atTop (𝓝 (dpCategoricalAdditiveNoiseValue κ W).toReal) ∧
      (∀ n, IsApproxDP (dpCategoricalHistogram (A n) W hW n (dpCalibratedEta κ (ε n) (δ n))) (ε n) (δ n)) ∧
      ∀ r > 0, ∀ᶠ n in atTop, ∀ q : ClosedCategoricalParameter d,
        ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
          mechanismRisk (dpCategoricalHistogram (A n) W hW n (dpCalibratedEta κ (ε n) (δ n)))
            (iidLaw (closedCategoricalLaw q) n) (quadraticLoss W q.val) ≤
        ENNReal.ofReal (dpCategoricalEfficiencyConstant κ lam W q.val + r) := by
  have hpsd : PositiveSemidefinite W := ⟨hW.1, fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hW.2 z hz).le⟩
  obtain ⟨A, hA⟩ := exists_dpCategorical_nearOptimalNoise_real hκ W hpsd
  exact ⟨A, hA, fun n => dpCategoricalHistogram_isApproxDP (A n) W hW hκ hκ1 (hε n) (hδ n) n,
    dpCategoricalHistogram_uniform_upper A W hW hA ε δ lam hκ hκ1 hε hδ hγ0 hτ hshare hlam⟩

end FormalDP
