import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.PartitionTransport
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CountChannelAttainment
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FiniteWindowCountTransfer
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FixedPartitionModel
import FormalDP.PrivateStatistics.DPExpandingWindowConcrete

/-!
# Actual count risks in finite-partition profile coordinates

`eq:partition-score-geometry` and `eq:partition-risk-constant` use the zero-sum
cell space with its half-L¹ metric. The actual count estimators use the same
metric on `CountChannelCentered`. This file identifies the coordinates, state
laws, and risks before comparing their variational values. It does not exchange
the window supremum and partition infimum.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace

namespace FormalDP

variable {d p m : ℕ}

/-- Exact finite-window categorical transfer (`lem:finite-window-count-transfer`).
The probability map and target need only be differentiable at the center;
the probability derivative may have deficient rank. The minimax class consists
of all globally private estimators under the original budgets. -/
theorem countChannelModel_minimax_tendsto
    {a : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ψ : E p → E a) (J : E p →L[ℝ] E a) (hψ : HasFDerivAt ψ J θ₀)
    (W : E a →L[ℝ] E a) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {H : Set (E p)} (hH : IsCompact H) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk (fun θ => categoricalLaw (q θ)) ψ n (ε n) (δ n) W
        ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H)) atTop
      (𝓝 (dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
          lam (Real.sqrt (1 + lam)) (B h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) H)) := by
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hk (hγne.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hk (hγne.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hW' : PositiveSemidefinite W := ⟨hW.1, fun h => by
    by_cases hh : h = 0
    · simp [hh]
    · exact (hW.2 h hh).le⟩
  have hupper := countChannelModel_minimax_limsup_le hκ0 hκ1
    (fun θ => (⟨categoricalLaw (q θ), inferInstance⟩ : ProbabilityMeasure (Option (Fin d))))
    id measurable_id q θ₀ B (Eventually.of_forall fun θ => by simp) hq
    (categoricalCountCovarianceFactor (q θ₀)) (categoricalCountCovarianceFactor_spec _)
    hH ε δ hε hδ hτ hlam hk W hW' ψ J hψ
  apply tendsto_of_le_liminf_of_limsup_le
    (countChannelModel_minimax_liminf_ge q θ₀ B hq ψ J hψ W hW
      ε δ hε hδ hτ hlam hk H) _ (by isBoundedDefault) (by isBoundedDefault)
  simpa using hupper

/-- Finite-window efficiency depends only on the categorical model near its
center. In particular, a constant fallback used to totalize the local chart
places no restriction on the actual model outside that neighborhood. -/
theorem countChannelModel_minimax_tendsto_of_localLaw
    {a : ℕ} (P : E p → Measure (Option (Fin d)))
    (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hP : ∀ᶠ θ in 𝓝 θ₀, P θ = categoricalLaw (q θ))
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ψ : E p → E a) (J : E p →L[ℝ] E a) (hψ : HasFDerivAt ψ J θ₀)
    (W : E a →L[ℝ] E a) (hW : PositiveDefinite W)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {H : Set (E p)} (hH : IsCompact H) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk P ψ n (ε n) (δ n) W
        ((fun h => θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' H)) atTop
      (𝓝 (dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
          lam (Real.sqrt (1 + lam)) (B h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) H)) := by
  have hσ : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  obtain ⟨R, hR⟩ := hH.isBounded.exists_norm_le
  have hwin := affineWindow_eventually_subset θ₀ (fun _ => R)
    (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) (fun _ => Real.sqrt_nonneg _)
    (by simpa using hσ.const_mul R) hP
  apply (countChannelModel_minimax_tendsto q θ₀ B hq ψ J hψ W hW
    ε δ hε hδ hτ hlam hk hH).congr'
  filter_upwards [hwin] with n hn
  congr 1
  symm
  apply approxDPMinimaxRisk_congr_law
  rintro θ ⟨h, hh, rfl⟩
  exact hn ⟨h, hR h hh, rfl⟩

/-- The actual centered count coordinates in the finite-partition profile
space. The half is inside the L¹ coordinate, so the metric is unchanged. -/
def dpCountPartitionCoordinate (d : ℕ) :
    CountChannelCentered (Option (Fin d)) → dpPartitionProfileSpace d :=
  fun x => halfTangentCoordinate x.val (dpPartitionIntegrableCount x.val)
    (by rw [integral_count]; exact x.property)

theorem dpCountPartitionCoordinate_dist (x y : CountChannelCentered (Option (Fin d))) :
    dist (dpCountPartitionCoordinate d x) (dpCountPartitionCoordinate d y) = dist x y := by
  rw [dpCountPartitionCoordinate, dpCountPartitionCoordinate,
    dpPartitionHalfTangentCoordinate_dist_count, CountChannelCentered.dist_eq_halfL1]
  simp only [dpPartitionCellHalfNorm, halfL1, Pi.sub_apply]
  ring

theorem dpCountPartitionCoordinate_isometry : Isometry (dpCountPartitionCoordinate d) :=
  Isometry.of_dist_eq dpCountPartitionCoordinate_dist

theorem dpCountPartitionCoordinate_measurable : Measurable (dpCountPartitionCoordinate d) :=
  dpCountPartitionCoordinate_isometry.continuous.measurable

/-- Recover the full centered count from a partition profile coordinate. -/
def dpPartitionCountCoordinate (d : ℕ) :
    dpPartitionProfileSpace d → CountChannelCentered (Option (Fin d)) :=
  fun v => ⟨dpPartitionRawCellFunction v, dpPartitionRawCellFunction_sum_zero v⟩

theorem dpPartitionCountCoordinate_countPartition (x : CountChannelCentered (Option (Fin d))) :
    dpPartitionCountCoordinate d (dpCountPartitionCoordinate d x) = x := by
  apply Subtype.ext
  exact dpPartitionRawCellFunction_halfTangentCoordinate _ _ _

theorem dpCountPartitionCoordinate_partitionCount (v : dpPartitionProfileSpace d) :
    dpCountPartitionCoordinate d (dpPartitionCountCoordinate d v) = v :=
  dpZeroSumCellsToTangent_rawCellCoordinate v

theorem dpPartitionCountCoordinate_dist (v w : dpPartitionProfileSpace d) :
    dist (dpPartitionCountCoordinate d v) (dpPartitionCountCoordinate d w) = dist v w := by
  rw [← dpCountPartitionCoordinate_dist, dpCountPartitionCoordinate_partitionCount,
    dpCountPartitionCoordinate_partitionCount]

theorem dpPartitionCountCoordinate_measurable : Measurable (dpPartitionCountCoordinate d) :=
  (Isometry.of_dist_eq dpPartitionCountCoordinate_dist).continuous.measurable

/-- Restoring the baseline count and then changing coordinates is precisely
the canonical Gaussian embedding, with no extra factor in the covariance. -/
theorem dpCountPartitionCoordinate_countState (v : E d) :
    dpCountPartitionCoordinate d (countStateCenteredEmbedding v) =
      dpPartitionGaussianEmbedding d v := by
  rw [dpPartitionGaussianEmbedding_apply, dpPartitionFullMassEmbedding_apply]
  apply dpHalfTangentCoordinate_congr
  funext a
  cases a <;> rfl

/-- The count-state Gaussian and the partition Gaussian have exactly the same
law after the canonical coordinate change, including zero sampling share. -/
theorem countStateLimitLaw_map_partition (q : CategoricalParameter d)
    (lam L : ℝ) (b : E d) :
    (countStateLimitLaw (categoricalCountCovarianceFactor q) lam L b : Measure (E d)).map
        (dpPartitionGaussianEmbedding d) =
      (dpPartitionStateLaw (dpPartitionGaussianEmbedding d) q).map
        (fun g => L • dpPartitionGaussianEmbedding d b + Real.sqrt lam • g) := by
  simp only [countStateLimitLaw, dpPartitionStateLaw, translatedCategoricalGaussianLaw_coe,
    zero_add, Measure.map_id']
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, smul_apply, map_add, map_smul]

/-- Every partition profile kernel yields a count profile kernel with the
same privacy parameter. -/
def dpCountPartitionKernel {κ : ℝ} (K : ProfileKernel κ (dpPartitionProfileSpace d) (E m))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m) :=
  K.comapOfContraction (dpCountPartitionCoordinate d) dpCountPartitionCoordinate_measurable
    hκ hκ1 (fun x y => (dpCountPartitionCoordinate_dist x y).le)

/-- The inverse coordinate transport of an arbitrary count profile kernel. -/
def dpPartitionCountKernel {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) : ProfileKernel κ (dpPartitionProfileSpace d) (E m) :=
  K.comapOfContraction (dpPartitionCountCoordinate d) dpPartitionCountCoordinate_measurable
    hκ hκ1 (fun x y => (dpPartitionCountCoordinate_dist x y).le)

theorem dpCountPartitionKernel_inverse {κ : ℝ}
    (K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (dpCountPartitionKernel (dpPartitionCountKernel K hκ hκ1) hκ hκ1).kernel = K.kernel := by
  apply Kernel.ext
  intro x
  change K.kernel (dpPartitionCountCoordinate d (dpCountPartitionCoordinate d x)) = K.kernel x
  rw [dpPartitionCountCoordinate_countPartition]

/-- Changing count coordinates preserves the entire conditional quadratic
risk, without boundedness, finite risk, or nonsingular loss assumptions. -/
theorem dpCountPartitionKernel_risk {κ : ℝ}
    (K : ProfileKernel κ (dpPartitionProfileSpace d) (E m)) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (q : CategoricalParameter d) (B : E p →L[ℝ] E d) (J : E p →L[ℝ] E m)
    (W : E m →L[ℝ] E m) (lam : ℝ≥0) (h : E p) :
    profileRisk (dpCountPartitionKernel K hκ hκ1)
        ((countStateLimitLaw (categoricalCountCovarianceFactor q) lam
          (Real.sqrt (1 + (lam : ℝ))) (B h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (quadraticLoss W (J h)) =
      dpProjectiveConditionalRisk κ K ((dpPartitionGaussianEmbedding d).comp B)
        (dpPartitionStateLaw (dpPartitionGaussianEmbedding d) q) J W lam h := by
  let F : dpPartitionProfileSpace d → ℝ≥0∞ :=
    fun x => ∫⁻ z, quadraticLoss W (J h) z ∂K.kernel x
  have hF : Measurable F :=
    Measurable.lintegral_kernel (κ := K.kernel) (measurable_quadraticLoss W (J h))
  have hc : Measurable (fun x => F (dpCountPartitionCoordinate d x)) :=
    hF.comp dpCountPartitionCoordinate_measurable
  unfold profileRisk
  rw [ProbabilityMeasure.toMeasure_map]
  change (∫⁻ x, F (dpCountPartitionCoordinate d x) ∂Measure.map
    countStateCenteredEmbedding (countStateLimitLaw (categoricalCountCovarianceFactor q)
      lam (Real.sqrt (1 + (lam : ℝ))) (B h))) = _
  rw [lintegral_map hc countStateCenteredEmbedding_measurable]
  simp_rw [dpCountPartitionCoordinate_countState]
  rw [← lintegral_map hF (dpPartitionGaussianEmbedding d).measurable,
    countStateLimitLaw_map_partition]
  rw [lintegral_map hF (by fun_prop)]
  rfl

/-- The actual count experiment's full profile value is bounded by the
partition constant on exactly the same score window. This pulls back every
partition kernel, so it does not assume that an optimizing kernel exists. -/
theorem countWindowValue_le_partitionProfileConstant {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E p →L[ℝ] V) (q : CategoricalParameter d) (B : E p →L[ℝ] E d)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (lam R : ℝ≥0) :
    dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor q) lam
          (Real.sqrt (1 + (lam : ℝ))) (B h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) {h | ‖A h‖ ≤ (R : ℝ)} ≤
      dpPartitionProfileConstant κ lam A ((dpPartitionGaussianEmbedding d).comp B)
        (dpPartitionStateLaw (dpPartitionGaussianEmbedding d) q) J W R := by
  unfold dpPartitionProfileConstant
  refine le_iInf fun K => iInf_le_of_le (dpCountPartitionKernel K hκ hκ1) ?_
  unfold dpExpandingWindowRisk
  refine iSup_le fun h => iSup_le fun hh => ?_
  unfold dpExpandingWindowPointRisk
  rw [← profileRisk_eq_bind _ _ _ (measurable_quadraticLoss W (J h)),
    dpCountPartitionKernel_risk]
  exact le_iSup (fun h' : {h : E p // ‖A h‖ ≤ (R : ℝ)} =>
    dpProjectiveConditionalRisk κ K ((dpPartitionGaussianEmbedding d).comp B)
      (dpPartitionStateLaw (dpPartitionGaussianEmbedding d) q) J W lam h'.val) ⟨h, hh⟩

/-- The two finite-window variational values are equal over their entire
profile kernel classes. Both directions preserve the same Gaussian law and
the same half-L¹ metric, including degenerate score maps and infinite risk. -/
theorem countWindowValue_eq_partitionProfileConstant {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E p →L[ℝ] V) (q : CategoricalParameter d) (B : E p →L[ℝ] E d)
    (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m) (lam R : ℝ≥0) :
    dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor q) lam
          (Real.sqrt (1 + (lam : ℝ))) (B h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) {h | ‖A h‖ ≤ (R : ℝ)} =
      dpPartitionProfileConstant κ lam A ((dpPartitionGaussianEmbedding d).comp B)
        (dpPartitionStateLaw (dpPartitionGaussianEmbedding d) q) J W R := by
  refine le_antisymm (countWindowValue_le_partitionProfileConstant hκ hκ1 A q B J W lam R) ?_
  refine le_iInf fun K => iInf_le_of_le (dpPartitionCountKernel K hκ hκ1) ?_
  unfold dpPartitionWindowRisk
  refine iSup_le fun h => ?_
  have hr := dpCountPartitionKernel_risk (dpPartitionCountKernel K hκ hκ1)
    hκ hκ1 q B J W lam h.val
  have hk : profileRisk (dpCountPartitionKernel (dpPartitionCountKernel K hκ hκ1) hκ hκ1)
      ((countStateLimitLaw (categoricalCountCovarianceFactor q) lam
        (Real.sqrt (1 + (lam : ℝ))) (B h.val)).map
          countStateCenteredEmbedding_measurable.aemeasurable) (quadraticLoss W (J h.val)) =
    profileRisk K ((countStateLimitLaw (categoricalCountCovarianceFactor q) lam
        (Real.sqrt (1 + (lam : ℝ))) (B h.val)).map
          countStateCenteredEmbedding_measurable.aemeasurable) (quadraticLoss W (J h.val)) := by
    unfold profileRisk
    rw [dpCountPartitionKernel_inverse]
  rw [hk] at hr
  rw [← hr, profileRisk_eq_bind _ _ _ (measurable_quadraticLoss W (J h.val))]
  exact le_iSup_of_le h.val (le_iSup_of_le h.property le_rfl)

namespace CentralL1DensityModel

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {U : Set (E p)}
  (M : CentralL1DensityModel μ U)

/-- The derivative of the actual categorical parameter map is the manuscript's
cell score map, including the baseline cell. No rank assumption is required. -/
theorem countPartitionDerivative_eq_scoreMap
    (f : Y → Option (Fin d)) (hf : Measurable f) :
    (dpPartitionGaussianEmbedding d).comp (M.partitionDerivative f hf) =
      dpPartitionScoreMap M.centerLaw M.score
        (M.score_integrable.integrable (by norm_num)) M.score_centered f hf := by
  apply ContinuousLinearMap.ext
  intro h
  rw [ContinuousLinearMap.comp_apply, ← dpCountPartitionCoordinate_countState,
    dpPartitionScoreMap_apply]
  unfold dpCountPartitionCoordinate
  apply dpHalfTangentCoordinate_congr
  funext b
  exact M.countCenteredDerivative_apply f hf h b

/-- A recoverable finite observation identifies the canonical all-partition
constant with the unrestricted Gaussian count experiment. The full count
space, all profile kernels, and all parameter directions are retained. -/
theorem canonicalProjectiveConstant_eq_countValue_of_recoverable
    (f : Y → Option (Fin d)) (hf : Measurable f)
    (decode : Option (Fin d) → Y)
    (hdecode : ∀ᵐ x ∂M.centerLaw, decode (f x) = x)
    (q : CategoricalParameter d) (hlaw : M.centerLaw.map f = categoricalLaw q)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E p →L[ℝ] V) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (lam : ℝ≥0) (J : E p →L[ℝ] E m) (W : E m →L[ℝ] E m)
    (hW : PositiveDefinite W) :
    dpCanonicalProjectiveConstant M.centerLaw M.score
        (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W =
      dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor q) lam
          (Real.sqrt (1 + (lam : ℝ))) (M.partitionDerivative f hf h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) Set.univ := by
  rw [dpCanonicalProjectiveConstant_eq_iSup_of_recoverable _ _ _ _ _ _ _ _ _
    hκ hκ1 f hf decode hdecode]
  have hG := dpPartitionGaussianLaw_of_law M.centerLaw f hf q hlaw
  have he (R : ℝ≥0) :
      dpCanonicalPartitionConstant M.centerLaw M.score
          (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W f hf R =
        dpExpandingWindowValue κ
          (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor q) lam
            (Real.sqrt (1 + (lam : ℝ))) (M.partitionDerivative f hf h)).map
              countStateCenteredEmbedding_measurable.aemeasurable)
          (fun h z => quadraticLoss W (J h) z) {h | ‖A h‖ ≤ (R : ℝ)} := by
    rw [countWindowValue_eq_partitionProfileConstant hκ hκ1 A q
      (M.partitionDerivative f hf) J W lam R, M.countPartitionDerivative_eq_scoreMap f hf]
    unfold dpCanonicalPartitionConstant dpPartitionProfileConstant dpPartitionWindowRisk
      dpProjectiveConditionalRisk
    rw [hG]
  simp_rw [he]
  exact dpExpandingWindow_iSup_radius_eq_univ_quadratic κ hκ hκ1 J W hW _ (fun h => ‖A h‖)

/-- Fixed positive partitions now give the original-model minimax upper bound
directly in the manuscript's partition constant. The window, score map,
Gaussian law, and estimator normalization are identified, rather than supplied
as risk or output-law assumptions. -/
theorem partitionProfile_minimax_limsup_le
    (f : Y → Option (Fin d)) (hf : Measurable f)
    (hp : ∀ b, M.centerLaw (f ⁻¹' {b}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E p →L[ℝ] V) (R : ℝ≥0) (hHc : IsCompact {h | ‖A h‖ ≤ (R : ℝ)})
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (Ψ : E p → E m) (J : E p →L[ℝ] E m) (hΨ : HasFDerivAt Ψ J M.center) :
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk M.modelLaw (fun θ : U => Ψ θ.val) n (ε n) (δ n) W
        {θ : U | θ.val ∈ (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
          {h | ‖A h‖ ≤ (R : ℝ)}}) atTop ≤
      dpPartitionProfileConstant κ lam A
        (dpPartitionScoreMap M.centerLaw M.score
          (M.score_integrable.integrable (by norm_num)) M.score_centered f hf)
        (dpPartitionStateLaw (dpPartitionGaussianEmbedding d)
          (M.partitionParameter f hf hp M.center)) J W R := by
  have hu := M.countChannel_minimax_limsup_le f hf hp hκ hκ1 hHc
    ε δ hε hδ hτ hlam hshare W hW Ψ J hΨ
  have hc := countWindowValue_le_partitionProfileConstant hκ hκ1 A
    (M.partitionParameter f hf hp M.center) (M.partitionDerivative f hf) J W lam R
  rw [M.countPartitionDerivative_eq_scoreMap f hf] at hc
  exact hu.trans hc

/-- Construct kernels, projections, and one slow schedule for a prescribed
positive-cell partition sequence whose finite-window values approach `V`.
The actual estimator uses exactly those partitions; no second partition
selection is made when the risk and privacy certificates are assembled. -/
theorem exists_partitionProfile_expanding_attainment_of_partitions
    {ι : Type*} [Nonempty ι] (dim : ι → ℕ)
    (f : ∀ i, Y → Option (Fin (dim i))) (hf : ∀ i, Measurable (f i))
    (hp : ∀ i b, M.centerLaw ((f i) ⁻¹' {b}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V₀ : Type*} [SeminormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (A : E p →L[ℝ] V₀)
    (hAc : ∀ R : ℝ≥0, IsCompact {h | ‖A h‖ ≤ (R : ℝ)})
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (Ψ : E p → E m) (J : E p →L[ℝ] E m) (hΨ : HasFDerivAt Ψ J M.center) :
    let q₀ := fun i => M.partitionParameter (f i) (hf i) (hp i) M.center
    let B := fun i => dpPartitionScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered (f i) (hf i)
    let G := fun i => dpPartitionStateLaw (dpPartitionGaussianEmbedding (dim i)) (q₀ i)
    let window := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
    ∀ (i : ℕ → ι) (V : ℝ≥0∞),
      (∀ j, dpPartitionProfileConstant κ lam A (B (i j)) (G (i j)) J W
        ((j : ℝ≥0) + 1) ≤ V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1)))) →
      ∃ K : ∀ j, ProfileKernel κ (CountChannelCentered (Option (Fin (dim (i j))))) (E m),
        ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ ∃ k : ℕ → ℕ,
          Monotone k ∧ Tendsto k atTop atTop ∧
          Tendsto (fun n => ((k n : ℝ) + 1) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
            atTop (𝓝 0) ∧
          (∀ᶠ n in atTop,
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n) ⊆ U) ∧
          (∀ n, IsApproxDP (countChannelModelEstimator (n := n) (K (k n)) (q₀ (i (k n)))
            (f (i (k n))) (hf (i (k n))) (dpCalibratedEta κ (ε n) (δ n))
            W 0 (ρ (k n)) (Ψ M.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) (ε n) (δ n)) ∧
          limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
            worstCaseQuadraticRisk M.modelLaw (fun θ : U => Ψ θ.val)
              (countChannelModelEstimator (n := n) (K (k n)) (q₀ (i (k n)))
                (f (i (k n))) (hf (i (k n))) (dpCalibratedEta κ (ε n) (δ n))
                W 0 (ρ (k n)) (Ψ M.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W
              {θ : U | θ.val ∈
                (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n)})
              atTop ≤ V := by
  classical
  intro q₀ B G window i V hnear
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let input := fun i h => (countStateLimitLaw (categoricalCountCovarianceFactor (q₀ i))
    lam (Real.sqrt (1 + (lam : ℝ))) (M.partitionDerivative (f i) (hf i) h)).map
      countStateCenteredEmbedding_measurable.aemeasurable
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hcompact (j : ℕ) : IsCompact (window j) := by
    simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hAc ((j : ℝ≥0) + 1)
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
  have hkernels : ∀ j : ℕ,
      ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin (dim (i j))))) (E m),
        dpExpandingWindowRisk κ K (input (i j)) (fun h z => quadraticLoss W (J h) z)
          (window j) ≤ V + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    by_cases hV : V = ⊤
    · exact ⟨ProfileKernel.constant κ (Measure.dirac (0 : E m)) hκ, by simp [hV]⟩
    have hs : dpPartitionProfileConstant κ lam A (B (i j)) (G (i j)) J W
        ((j : ℝ≥0) + 1) < V + ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
      refine (hnear j).trans_lt (ENNReal.add_lt_add_left hV ?_)
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith [show (0 : ℝ) < (j : ℝ) + 1 by positivity]
    obtain ⟨K, hK⟩ := iInf_lt_iff.mp hs
    refine ⟨dpCountPartitionKernel K hκ hκ1, le_trans ?_ hK.le⟩
    unfold dpExpandingWindowRisk
    refine iSup_le fun h => iSup_le fun hh => ?_
    unfold dpExpandingWindowPointRisk
    rw [← profileRisk_eq_bind _ _ _ (measurable_quadraticLoss W (J h))]
    have hr := dpCountPartitionKernel_risk K hκ hκ1 (q₀ (i j))
      (M.partitionDerivative (f (i j)) (hf (i j))) J W lam h
    rw [M.countPartitionDerivative_eq_scoreMap (f (i j)) (hf (i j))] at hr
    change profileRisk (dpCountPartitionKernel K hκ hκ1) (input (i j) h)
      (quadraticLoss W (J h)) = dpProjectiveConditionalRisk κ K (B (i j)) (G (i j)) J W lam h at hr
    rw [hr]
    exact le_iSup (fun h' : {h : E p // ‖A h‖ ≤ (((j : ℝ≥0) + 1) : ℝ)} =>
      dpProjectiveConditionalRisk κ K (B (i j)) (G (i j)) J W lam h'.val) ⟨h, hh⟩
  choose K hK using hkernels
  let est := fun j n => countChannelModelEstimator (n := n) (K j) (q₀ (i j)) (f (i j)) (hf (i j))
    (dpCalibratedEta κ (ε n) (δ n)) W 0 (ρ j) (Ψ M.center) (σ n)
  let risk := fun j n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
    worstCaseQuadraticRisk M.modelLaw (fun θ : U => Ψ θ.val) (est j n) W
      {θ : U | θ.val ∈ (fun h => M.center + σ n • h) '' window j}
  have hrisk (j : ℕ) : limsup (risk j) atTop ≤ V + ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
    (M.countChannelEstimator_worstCase_limsup_le (f (i j)) (hf (i j)) (hp (i j))
      (K j) hκ hκ1 (hcompact j) ε δ hε hδ hτ hlam hshare W hW (hρ j) Ψ J hΨ
      (hmargin j)).trans (hK j)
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
  obtain ⟨k, hmono, hk, hd⟩ := exists_monotone_eventual_diagonal _ hQ
  refine ⟨K, ρ, hρ, k, hmono, hk, ?_, hd.mono (fun _ h => h.2.2), ?_, ?_⟩
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
    exact squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (hd.mono fun _ h => h.2.1) ht
  · intro n
    exact countChannelModelEstimator_isApproxDP (K (k n)) (q₀ (i (k n)))
      (f (i (k n))) (hf (i (k n))) hκ hκ1 (hε n) (hδ n)
      W 0 (ρ (k n)) (Ψ M.center) (σ n)
  · have he : Tendsto (fun n => ENNReal.ofReal (2 / ((k n : ℝ) + 1))) atTop (𝓝 0) := by
      have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).comp hk
      simpa only [Function.comp_def, mul_one_div, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    have hv : Tendsto (fun n => V + ENNReal.ofReal (2 / ((k n : ℝ) + 1))) atTop (𝓝 V) := by
      simpa only [add_zero] using tendsto_const_nhds.add he
    exact (limsup_le_limsup (hd.mono fun _ h => h.1)
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq hv.limsup_eq

/-- Actual projective attainment by independently selected positive partitions.
The fixed-sequence entrance above also permits a prescribed refining sequence. -/
theorem exists_partitionProfile_expanding_attainment
    {ι : Type*} [Nonempty ι] (dim : ι → ℕ)
    (f : ∀ i, Y → Option (Fin (dim i))) (hf : ∀ i, Measurable (f i))
    (hp : ∀ i b, M.centerLaw ((f i) ⁻¹' {b}) ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {V₀ : Type*} [SeminormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (A : E p →L[ℝ] V₀)
    (hAc : ∀ R : ℝ≥0, IsCompact {h | ‖A h‖ ≤ (R : ℝ)})
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (Ψ : E p → E m) (J : E p →L[ℝ] E m) (hΨ : HasFDerivAt Ψ J M.center) :
    let q₀ := fun i => M.partitionParameter (f i) (hf i) (hp i) M.center
    let B := fun i => dpPartitionScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered (f i) (hf i)
    let G := fun i => dpPartitionStateLaw (dpPartitionGaussianEmbedding (dim i)) (q₀ i)
    let window := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
    ∃ i : ℕ → ι,
      ∃ K : ∀ j, ProfileKernel κ (CountChannelCentered (Option (Fin (dim (i j))))) (E m),
        ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ ∃ k : ℕ → ℕ,
          Tendsto k atTop atTop ∧
          Tendsto (fun n => ((k n : ℝ) + 1) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
            atTop (𝓝 0) ∧
          (∀ᶠ n in atTop,
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n) ⊆ U) ∧
          (∀ n, IsApproxDP (countChannelModelEstimator (n := n) (K (k n)) (q₀ (i (k n)))
            (f (i (k n))) (hf (i (k n))) (dpCalibratedEta κ (ε n) (δ n))
            W 0 (ρ (k n)) (Ψ M.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) (ε n) (δ n)) ∧
          limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
            worstCaseQuadraticRisk M.modelLaw (fun θ : U => Ψ θ.val)
              (countChannelModelEstimator (n := n) (K (k n)) (q₀ (i (k n)))
                (f (i (k n))) (hf (i (k n))) (dpCalibratedEta κ (ε n) (δ n))
                W 0 (ρ (k n)) (Ψ M.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W
              {θ : U | θ.val ∈
                (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n)})
              atTop ≤ dpProjectiveProfileConstant κ lam A B G J W := by
  classical
  intro q₀ B G window
  let V := dpProjectiveProfileConstant κ lam A B G J W
  have hnear : ∀ j : ℕ, ∃ i : ι,
      dpPartitionProfileConstant κ lam A (B i) (G i) J W ((j : ℝ≥0) + 1) ≤
        V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) := by
    intro j
    by_cases hV : V = ⊤
    · exact ⟨Classical.arbitrary ι, by simp [hV]⟩
    have hlt : V < V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) :=
      ENNReal.lt_add_right hV (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hs : (⨅ i : ι, dpPartitionProfileConstant κ lam A (B i) (G i) J W
        ((j : ℝ≥0) + 1)) < V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) :=
      (le_iSup (fun R : ℝ≥0 => ⨅ i : ι,
        dpPartitionProfileConstant κ lam A (B i) (G i) J W R) ((j : ℝ≥0) + 1)).trans_lt hlt
    obtain ⟨i, hi⟩ := iInf_lt_iff.mp hs
    exact ⟨i, hi.le⟩
  choose i hi using hnear
  obtain ⟨K, ρ, hρ, k, _hmono, hk, hσ, hU, hDP, hRisk⟩ :=
    M.exists_partitionProfile_expanding_attainment_of_partitions dim f hf hp
      hκ hκ1 A hAc ε δ hε hδ hτ lam hlam hshare W hW Ψ J hΨ i V hi
  exact ⟨i, K, ρ, hρ, k, hk, hσ, hU, hDP, hRisk⟩

/-- `lem:projective-risk-attainment` and `eq:projective-risk-upper-bound`:
actual attainable upper bound for the full measurable-partition constant
on the manuscript's score windows. Positive cells and compactness are derived
internally from local identifiability. Successive common refinements preserve
the near-optimal finite-window values, and one nondecreasing schedule controls
these same partitions, kernels, projections, privacy, domain inclusion, and risk. -/
theorem exists_canonicalProjective_expanding_attainment
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (Ψ : E p → E m) (J : E p →L[ℝ] E m) (hΨ : HasFDerivAt Ψ J M.center) :
    let A := dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered
    ∃ (par : ℕ → DPFinitePartition Y)
      (hp : ∀ j b, M.centerLaw ((par j).f ⁻¹' {b}) ≠ 0),
      let q₀ := fun j => M.partitionParameter (par j).f (par j).measurable_f (hp j) M.center
      let window := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
      (∀ j k, j ≤ k → DPFinitePartition.RefinesAE M.centerLaw (par k) (par j)) ∧
      ∃ K : ∀ j, ProfileKernel κ (CountChannelCentered (Option (Fin (par j).d))) (E m),
        ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ ∃ k : ℕ → ℕ,
          Monotone k ∧ Tendsto k atTop atTop ∧
          Tendsto (fun n => ((k n : ℝ) + 1) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
            atTop (𝓝 0) ∧
          (∀ᶠ n in atTop,
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n) ⊆ U) ∧
          (∀ n, IsApproxDP (countChannelModelEstimator (n := n) (K (k n)) (q₀ (k n))
            (par (k n)).f (par (k n)).measurable_f (dpCalibratedEta κ (ε n) (δ n))
            W 0 (ρ (k n)) (Ψ M.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) (ε n) (δ n)) ∧
          limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
            worstCaseQuadraticRisk M.modelLaw (fun θ : U => Ψ θ.val)
              (countChannelModelEstimator (n := n) (K (k n)) (q₀ (k n))
                (par (k n)).f (par (k n)).measurable_f (dpCalibratedEta κ (ε n) (δ n))
                W 0 (ρ (k n)) (Ψ M.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W
              {θ : U | θ.val ∈
                (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n)})
              atTop ≤ dpCanonicalProjectiveConstant M.centerLaw M.score
                (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W := by
  classical
  intro A
  have hAc (R : ℝ≥0) : IsCompact {h | ‖A h‖ ≤ (R : ℝ)} :=
    dpAmbientScoreMap_isCompact_ball M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered hident R
  let ι := {par : DPFinitePartition Y // ∀ b, M.centerLaw (par.f ⁻¹' {b}) ≠ 0}
  haveI : Nonempty ι := by
    refine ⟨⟨⟨0, fun _ => none, measurable_const⟩, ?_⟩⟩
    intro b
    cases b with
    | none => simp
    | some i => exact Fin.elim0 i
  let q₀ := fun par : ι =>
    M.partitionParameter par.val.f par.val.measurable_f par.property M.center
  have hG : (fun par : ι => dpPartitionGaussianLaw M.centerLaw par.val.f par.val.measurable_f) =
      (fun par : ι => dpPartitionStateLaw (dpPartitionGaussianEmbedding par.val.d) (q₀ par)) := by
    funext par
    have hq := (M.partitionParameter_eventually_law par.val.f par.val.measurable_f
      par.property).self_of_nhds
    rw [M.modelProbability_coe_center] at hq
    exact dpPartitionGaussianLaw_of_law M.centerLaw par.val.f par.val.measurable_f (q₀ par) hq
  let V := dpCanonicalProjectiveConstant M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W
  have hnear : ∀ j : ℕ, ∃ par : ι,
      dpCanonicalPartitionConstant M.centerLaw M.score
        (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W
        par.val.f par.val.measurable_f ((j : ℝ≥0) + 1) ≤
          V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) := by
    intro j
    by_cases hV : V = ⊤
    · exact ⟨Classical.arbitrary ι, by simp [hV]⟩
    have hlt : V < V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) :=
      ENNReal.lt_add_right hV (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hs : (⨅ par : ι, dpCanonicalPartitionConstant M.centerLaw M.score
        (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W
        par.val.f par.val.measurable_f ((j : ℝ≥0) + 1)) <
          V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) := by
      rw [← dpCanonicalPartitionConstant_iInf_eq_positive M.centerLaw M.score
        (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W
        hκ hκ1]
      exact (le_iSup (fun R : ℝ≥0 => ⨅ par : DPFinitePartition Y,
        dpCanonicalPartitionConstant M.centerLaw M.score
          (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W
          par.f par.measurable_f R) ((j : ℝ≥0) + 1)).trans_lt hlt
    obtain ⟨par, hpar⟩ := iInf_lt_iff.mp hs
    exact ⟨par, hpar.le⟩
  choose near hnear using hnear
  obtain ⟨par, hp, hrefNear, href⟩ := DPFinitePartition.exists_positive_refining_sequence
    M.centerLaw (fun j => (near j).val) (fun j => (near j).property)
  let i : ℕ → ι := fun j => ⟨par j, hp j⟩
  have hi (j : ℕ) : dpPartitionProfileConstant κ lam A
      (dpPartitionScoreMap M.centerLaw M.score
        (M.score_integrable.integrable (by norm_num)) M.score_centered
        (i j).val.f (i j).val.measurable_f)
      (dpPartitionStateLaw (dpPartitionGaussianEmbedding (i j).val.d) (q₀ (i j))) J W
      ((j : ℝ≥0) + 1) ≤ V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) := by
    obtain ⟨r, hr⟩ := hrefNear j
    have hh := (dpCanonicalPartitionConstant_le_of_coarsening M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered κ lam A J W
      hκ hκ1 (par j).f (par j).measurable_f (near j).val.f (near j).val.measurable_f
      r hr ((j : ℝ≥0) + 1)).trans (hnear j)
    change dpPartitionProfileConstant κ lam A
      (dpPartitionScoreMap M.centerLaw M.score
        (M.score_integrable.integrable (by norm_num)) M.score_centered
        (i j).val.f (i j).val.measurable_f)
      (dpPartitionGaussianLaw M.centerLaw (i j).val.f (i j).val.measurable_f) J W
      ((j : ℝ≥0) + 1) ≤ V + ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) at hh
    simpa only [congrFun hG (i j)] using hh
  obtain ⟨K, ρ, hρ, k, hmono, hk, hσ, hU, hDP, hRisk⟩ :=
    M.exists_partitionProfile_expanding_attainment_of_partitions (fun par : ι => par.val.d)
      (fun par : ι => par.val.f) (fun par : ι => par.val.measurable_f)
      (fun par : ι => par.property) hκ hκ1 A hAc ε δ hε hδ hτ lam hlam hshare W hW Ψ J hΨ
      i V hi
  exact ⟨par, hp, href, K, ρ, hρ, k, hmono, hk, hσ, hU, hDP, hRisk⟩

end CentralL1DensityModel

namespace CentralDQMDensityModel

/-- The full-partition actual upper bound under the manuscript DQM and
positive Fisher assumptions. The original score-window compactness,
positive refining partitions, and nondecreasing schedule are constructed
inside the same theorem as the actual count estimator. -/
theorem exists_canonicalProjective_expanding_attainment
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {U : Set (E p)}
    (M : CentralDQMDensityModel μ U)
    (hI : PositiveDefinite (fisherInformation M.score))
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (Ψ : E p → E m) (J : E p →L[ℝ] E m) (hΨ : HasFDerivAt Ψ J M.center) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ∃ (par : ℕ → DPFinitePartition Y)
      (hp : ∀ j b, M₀.centerLaw ((par j).f ⁻¹' {b}) ≠ 0),
      let q₀ := fun j => M₀.partitionParameter (par j).f (par j).measurable_f (hp j) M₀.center
      let window := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
      (∀ j k, j ≤ k → DPFinitePartition.RefinesAE M₀.centerLaw (par k) (par j)) ∧
      ∃ K : ∀ j, ProfileKernel κ (CountChannelCentered (Option (Fin (par j).d))) (E m),
        ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ ∃ k : ℕ → ℕ,
          Monotone k ∧ Tendsto k atTop atTop ∧
          Tendsto (fun n => ((k n : ℝ) + 1) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
            atTop (𝓝 0) ∧
          (∀ᶠ n in atTop,
            (fun h => M₀.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n) ⊆ U) ∧
          (∀ n, IsApproxDP (countChannelModelEstimator (n := n) (K (k n)) (q₀ (k n))
            (par (k n)).f (par (k n)).measurable_f (dpCalibratedEta κ (ε n) (δ n))
            W 0 (ρ (k n)) (Ψ M₀.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) (ε n) (δ n)) ∧
          limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
            worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => Ψ θ.val)
              (countChannelModelEstimator (n := n) (K (k n)) (q₀ (k n))
                (par (k n)).f (par (k n)).measurable_f (dpCalibratedEta κ (ε n) (δ n))
                W 0 (ρ (k n)) (Ψ M₀.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W
              {θ : U | θ.val ∈
                (fun h => M₀.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n)})
              atTop ≤ dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
                (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W := by
  exact (M.toCentralL1).exists_canonicalProjective_expanding_attainment
    (dpAmbientScoreMap_injective_of_fisher_pos _ M.score hI)
    hκ hκ1 ε δ hε hδ hτ lam hlam hshare W hW Ψ J hΨ

/-- `eq:fixed-partition-risk-transfer` on the original expanding q₀ windows.
The finite constant is selected before the partition and applies to every
positive-cell partition. The risk is over valid original parameters, remains
extended-valued, and comes from the same globally private estimator sequence. -/
theorem fixedPartition_q0Risk_lower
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
    (R : ℝ≥0) (Rn : ℕ → ℝ) (hRn : Tendsto Rn atTop atTop) :
    let M₀ := M.toCentralL1
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (f : X → Option (Fin k)) (hf : Measurable f)
      (_hp : ∀ a, M₀.centerLaw (f ⁻¹' {a}) ≠ 0),
      dpCanonicalPartitionConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W f hf R ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => M.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ Rn n}}) atTop +
        ENNReal.ofReal (C * Real.sqrt (∫ x, ‖M.score.toFun x
          - M.scoreCellMean f (f x)‖ ^ 2 ∂M₀.centerLaw)) := by
  classical
  intro M₀ A
  have hAc : IsCompact {h : E p | ‖A h‖ ≤ (R : ℝ)} :=
    dpAmbientScoreMap_isCompact_ball_of_fisher_pos M₀.centerLaw M.score hI R
  obtain ⟨S₀, hS₀⟩ := hAc.isBounded.exists_norm_le
  let S := max S₀ 0
  have hS : 0 ≤ S := le_max_right _ _
  have hSH : ∀ h : E p, ‖A h‖ ≤ (R : ℝ) → ‖h‖ ≤ S := fun h hh =>
    (hS₀ h hh).trans (le_max_left _ _)
  let r := Real.sqrt ‖W‖ * (‖J‖ * S) + 1
  let C := 4 * r ^ 2 * (1 / 2) * (S * Real.sqrt ((1 + (lam : ℝ)) / lam))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let T := fun n => {θ : U | θ.val ∈
    (fun h => M.center + σ n • h) '' {h | ‖A h‖ ≤ Rn n}}
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hU := affineWindow_eventually_subset M.center (fun _ => S) σ
    (fun _ => Real.sqrt_nonneg _) (by simpa using hσ.const_mul S)
    (M.open_domain.mem_nhds M.center_mem)
  have hlarge := hRn.eventually_ge_atTop (‖A‖ * S)
  have hdom : ∀ᶠ n in atTop,
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        (⨆ h : {h : E p // ‖h‖ ≤ S}, quadraticRisk (N n)
          (iidLaw (M₀.modelProbability (M.center + σ n • h.val) : Measure X) n)
          W (ψ (M.center + σ n • h.val))) ≤
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W (T n) := by
    filter_upwards [hU, hlarge] with n hUn hRn'
    apply mul_le_mul_right
    refine iSup_le fun h => ?_
    have hmem : M.center + σ n • h.val ∈ U := hUn ⟨h.val, h.property, rfl⟩
    let θ : U := ⟨M.center + σ n • h.val, hmem⟩
    have hθ : θ ∈ T n := by
      refine ⟨h.val, ?_, rfl⟩
      exact ((A.le_opNorm h.val).trans
        (mul_le_mul_of_nonneg_left h.property (norm_nonneg A))).trans hRn'
    rw [M₀.modelProbability_coe_of_mem hmem]
    exact le_worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W (T n) θ hθ
  have hκ0 : 0 ≤ κ := ge_of_tendsto hk
    ((dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ).mono fun n hn =>
      dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hk
    ((dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ).mono fun n hn =>
      dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  refine ⟨C, hC, ?_⟩
  intro k f hf hp
  let q := M₀.partitionParameter f hf hp
  have hq := (M₀.partitionParameter_eventually_law f hf hp).self_of_nhds
  rw [M₀.modelProbability_coe_center] at hq
  have hG := dpPartitionGaussianLaw_of_law M₀.centerLaw f hf (q M₀.center) hq
  change dpPartitionGaussianLaw M₀.centerLaw f hf =
    dpPartitionStateLaw (dpPartitionGaussianEmbedding k) (q M.center) at hG
  have heq := countWindowValue_eq_partitionProfileConstant hκ0 hκ1 A (q M.center)
    (M₀.partitionDerivative f hf) J W lam R
  rw [M₀.countPartitionDerivative_eq_scoreMap f hf] at heq
  simp only [← hG] at heq
  have hlow := M.fixedPartition_modelRisk_lower f hf hp N ψ J hψ W hW S hS
    ε δ hε hδ hN hτ (show 0 < (lam : ℝ) from hlam_pos) hlam hk
  have hsmall : dpCanonicalPartitionConstant M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W f hf R ≤
      dpExpandingWindowValue κ
        (fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q M.center))
          lam (Real.sqrt (1 + (lam : ℝ))) (M₀.partitionDerivative f hf h)).map
            countStateCenteredEmbedding_measurable.aemeasurable)
        (fun h z => quadraticLoss W (J h) z) {h : E p | ‖h‖ ≤ S} := by
    unfold dpCanonicalPartitionConstant
    rw [← heq]
    exact dpExpandingWindowValue_mono (fun h hh => hSH h hh)
  have hlim := liminf_le_liminf (f := atTop) hdom
    (by isBoundedDefault) (by isBoundedDefault)
  have hcost : ENNReal.ofReal (4 * r ^ 2) *
      ENNReal.ofReal ((1 / 2) * Real.sqrt (∫ x, ‖M.score.toFun x
        - M.scoreCellMean f (f x)‖ ^ 2 ∂M₀.centerLaw)
        * (S * Real.sqrt ((1 + (lam : ℝ)) / lam))) =
      ENNReal.ofReal (C * Real.sqrt (∫ x, ‖M.score.toFun x
        - M.scoreCellMean f (f x)‖ ^ 2 ∂M₀.centerLaw)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [C]
    ring
  rw [← hcost]
  exact (hsmall.trans hlow).trans (add_le_add hlim le_rfl)

end CentralDQMDensityModel

namespace DQMDensityModel

/-- The full-partition actual upper bound under the manuscript DQM and
positive Fisher assumptions. The original score-window compactness and
positive-cell representatives are all constructed inside the theorem. -/
theorem exists_canonicalProjective_expanding_attainment
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {U : Set (E p)}
    (M : DQMDensityModel μ U) (θ₀ : U)
    (hI : PositiveDefinite (fisherInformation (M.score θ₀)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (lam : ℝ≥0)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (lam : ℝ)))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (Ψ : E p → E m) (J : E p →L[ℝ] E m) (hΨ : HasFDerivAt Ψ J θ₀.val) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ∃ (par : ℕ → DPFinitePartition Y)
      (hp : ∀ j b, M₀.centerLaw ((par j).f ⁻¹' {b}) ≠ 0),
      let q₀ := fun j => M₀.partitionParameter (par j).f (par j).measurable_f (hp j) M₀.center
      let window := fun j : ℕ => {h : E p | ‖A h‖ ≤ (j : ℝ) + 1}
      (∀ j k, j ≤ k → DPFinitePartition.RefinesAE M₀.centerLaw (par k) (par j)) ∧
      ∃ K : ∀ j, ProfileKernel κ (CountChannelCentered (Option (Fin (par j).d))) (E m),
        ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ ∃ k : ℕ → ℕ,
          Monotone k ∧ Tendsto k atTop atTop ∧
          Tendsto (fun n => ((k n : ℝ) + 1) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
            atTop (𝓝 0) ∧
          (∀ᶠ n in atTop,
            (fun h => M₀.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n) ⊆ U) ∧
          (∀ n, IsApproxDP (countChannelModelEstimator (n := n) (K (k n)) (q₀ (k n))
            (par (k n)).f (par (k n)).measurable_f (dpCalibratedEta κ (ε n) (δ n))
            W 0 (ρ (k n)) (Ψ M₀.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) (ε n) (δ n)) ∧
          limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
            worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => Ψ θ.val)
              (countChannelModelEstimator (n := n) (K (k n)) (q₀ (k n))
                (par (k n)).f (par (k n)).measurable_f (dpCalibratedEta κ (ε n) (δ n))
                W 0 (ρ (k n)) (Ψ M₀.center) (Real.sqrt (dpSigmaSq n (ε n) (δ n)))) W
              {θ : U | θ.val ∈
                (fun h => M₀.center + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) '' window (k n)})
              atTop ≤ dpCanonicalProjectiveConstant M₀.centerLaw M₀.score
                (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W := by
  exact CentralDQMDensityModel.exists_canonicalProjective_expanding_attainment
    (M := M.toCentralDQM θ₀) (Y := Y) (μ := μ) (U := U) (hI := hI) (κ := κ) (hκ := hκ) (hκ1 := hκ1) (ε := ε)
    (δ := δ) (hε := hε) (hδ := hδ) (hτ := hτ) (lam := lam) (hlam := hlam) (hshare := hshare) (W := W) (hW := hW)
    (Ψ := Ψ) (J := J) (hΨ := hΨ)

/-- `eq:fixed-partition-risk-transfer` on the original expanding q₀ windows.
The finite constant is selected before the partition and applies to every
positive-cell partition. The risk is over valid original parameters, remains
extended-valued, and comes from the same globally private estimator sequence. -/
theorem fixedPartition_q0Risk_lower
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
    (R : ℝ≥0) (Rn : ℕ → ℝ) (hRn : Tendsto Rn atTop atTop) :
    let M₀ := M.toCentralL1 θ₀
    let A := dpAmbientScoreMap M₀.centerLaw M₀.score
      (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (f : X → Option (Fin k)) (hf : Measurable f)
      (_hp : ∀ a, M₀.centerLaw (f ⁻¹' {a}) ≠ 0),
      dpCanonicalPartitionConstant M₀.centerLaw M₀.score
        (M₀.score_integrable.integrable (by norm_num)) M₀.score_centered κ lam A J W f hf R ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        worstCaseQuadraticRisk M₀.modelLaw (fun θ : U => ψ θ.val) (N n) W
          {θ : U | θ.val ∈
            (fun h => θ₀.val + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h) ''
              {h | ‖A h‖ ≤ Rn n}}) atTop +
        ENNReal.ofReal (C * Real.sqrt (∫ x, ‖(M.score θ₀).toFun x
          - M.scoreCellMean f θ₀ (f x)‖ ^ 2 ∂M₀.centerLaw)) := by
  exact CentralDQMDensityModel.fixedPartition_q0Risk_lower
    (M := M.toCentralDQM θ₀) (X := X) (μ := μ) (p := p) (m := m) (U := U) (hI := hI) (N := N) (ψ := ψ) (J := J)
    (hψ := hψ) (W := W) (hW := hW) (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hN := hN) (hτ := hτ) (lam := lam)
    (hlam_pos := hlam_pos) (hlam := hlam) (κ := κ) (hk := hk) (R := R) (Rn := Rn) (hRn := hRn)

end DQMDensityModel
end FormalDP
