import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactRelease
import FormalDP.Privacy.LinearProfileNoise
import FormalDP.PrivateStatistics.Risk.ProfileNoise
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# Actual pilot-dependent count influence releases

The conditional release in `eq:compact-finite-sampling-estimator` uses a
continuous family of linear readouts of the original zero-sum half-L¹ space.
The pilot selects the center, readout, and actual Laplace noise together.
Privacy and the finite-sample risk identities concern that same kernel.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace FormalDP

section MeasurableReadouts
variable {d m : ℕ} {S : Type*} [MeasurableSpace S]

/-- Conditional count influence release for measurable local readout extensions. -/
def dpCompactMeasurableInfluenceRelease (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    (κ η : ℝ) (n : ℕ) : Kernel (Dataset (Option (Fin d)) n × S) (E m) :=
  (linearProfileMeasurableFamilyKernel T hT κ).comap
    (fun st => (st.2, countStateCenteredEmbedding (countStateVector (q st.2) η n st.1)))
    (measurable_snd.prodMk (dpCompactCountQuery_measurable q hq η n))

instance dpCompactMeasurableInfluenceRelease_isMarkov
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    (κ η : ℝ) (n : ℕ) : IsMarkovKernel (dpCompactMeasurableInfluenceRelease q hq T hT κ η n) := by
  unfold dpCompactMeasurableInfluenceRelease
  infer_instance

@[simp] theorem dpCompactMeasurableInfluenceRelease_apply
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    (κ η : ℝ) (n : ℕ) (x : Dataset (Option (Fin d)) n) (t : S) :
    dpCompactMeasurableInfluenceRelease q hq T hT κ η n (x, t) =
      (linearProfileNoise (T t) κ).translatedLaw
        (η • categoricalCountReadout ((T t).comp countStateCenteredLinearEmbedding) (q t) n x) := by
  simp [dpCompactMeasurableInfluenceRelease, countStateVector, categoricalCountReadout]

/-- Every fixed history satisfies the original privacy budget, including
zero calibration, empty blocks, and both profile-share endpoints. -/
theorem dpCompactMeasurableInfluenceRelease_isApproxDP
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (n : ℕ) (t : S) :
    IsApproxDP (mechanismAtHistory
      (dpCompactMeasurableInfluenceRelease q hq T hT κ (dpCalibratedEta κ ε δ) n) t) ε δ := by
  let Q := fun x : Dataset (Option (Fin d)) n =>
    countStateCenteredEmbedding (countStateVector (q t) (dpCalibratedEta κ ε δ) n x)
  have hp := isApproxDP_countChannelRelease (linearProfileKernel (T t) κ hκ)
    Q (measurable_of_countable _) hκ hκ1 hε hδ (fun x y hxy => by
      rw [countStateCenteredEmbedding_adjacent_dist _ _ hxy,
        abs_of_nonneg (dpCalibratedEta_nonneg hκ hε hδ hκ1)])
  intro x y hxy A hA
  have hk (z : Dataset (Option (Fin d)) n) :
      dpCompactMeasurableInfluenceRelease q hq T hT κ (dpCalibratedEta κ ε δ) n (z, t) =
        (countChannelRelease (linearProfileKernel (T t) κ hκ) Q (measurable_of_countable _)).kernel z := by
    rw [dpCompactMeasurableInfluenceRelease_apply]
    change (linearProfileNoise (T t) κ).translatedLaw _ =
      (linearProfileNoise (T t) κ).noiseKernel (T t (Q z))
    rw [FiniteDimensionalCenteredNoise.noiseKernel_apply]
    congr 1
    simp [Q, countStateVector, categoricalCountReadout]
  change dpCompactMeasurableInfluenceRelease q hq T hT κ (dpCalibratedEta κ ε δ) n (x, t) A ≤
    approxDPFactor ε * dpCompactMeasurableInfluenceRelease q hq T hT κ (dpCalibratedEta κ ε δ) n (y, t) A + _
  rw [hk x, hk y]
  exact hp x y hxy A hA

theorem dpCompactMeasurableInfluenceRelease_risk_closed
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Measurable T)
    (κ η c : ℝ) (n : ℕ) (r : ClosedCategoricalParameter d) (t : S)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (center a : E m) :
    let L := (T t).comp countStateCenteredLinearEmbedding
    mechanismRisk (mechanismAtHistory (dpCompactMeasurableInfluenceRelease q hq T hT κ η n) t)
        (iidLaw (closedCategoricalLaw r) n) (fun z => quadraticLoss W a (center + c • z)) =
      ENNReal.ofReal ((c * η) ^ 2 * (n : ℝ) *
          Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix L *
            categoricalCovariance r.val * (rectangularOperatorMatrix L).transpose)) +
        c ^ 2 * (linearProfileNoise (T t) κ).weightedSecondMoment W +
        ⟪a - center - (c * η * n) • L (r.val - (q t).val),
          W (a - center - (c * η * n) • L (r.val - (q t).val))⟫) := by
  dsimp only
  let L := (T t).comp countStateCenteredLinearEmbedding
  let Q := categoricalCountReadout L (q t) n
  have hQ : Measurable Q := measurable_of_countable _
  have he : mechanismRisk (mechanismAtHistory (dpCompactMeasurableInfluenceRelease q hq T hT κ η n) t)
      (iidLaw (closedCategoricalLaw r) n) (fun z => quadraticLoss W a (center + c • z)) =
      mechanismRisk ((linearProfileNoise (T t) κ).mechanism
        (fun x => η • Q x) (hQ.const_smul η)) (iidLaw (closedCategoricalLaw r) n)
        (fun z => quadraticLoss W a (center + c • z)) := by
    unfold mechanismRisk
    apply lintegral_congr
    intro x
    change (∫⁻ z, quadraticLoss W a (center + c • z)
      ∂dpCompactMeasurableInfluenceRelease q hq T hT κ η n (x, t)) = _
    rw [dpCompactMeasurableInfluenceRelease_apply, FiniteDimensionalCenteredNoise.mechanism_apply,
      FiniteDimensionalCenteredNoise.noiseKernel_apply]
  rw [he, (linearProfileNoise (T t) κ).mechanismRisk_affine_noise_quadratic_of_mean
    W hW (iidLaw (closedCategoricalLaw r) n) Q hQ (closedCategoricalCountReadout_memLp L r (q t) n)
    _ (closedCategoricalCountReadout_mean L r (q t) n)]
  dsimp only [Q]
  rw [closedCategoricalCountReadout_covariance, Matrix.mul_smul, Matrix.trace_smul]
  simp only [smul_smul, smul_eq_mul]
  congr 1
  ring



end MeasurableReadouts

variable {d m : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [BorelSpace S] [SecondCountableTopology S]

/-- The genuine jointly measurable conditional channel, before restoring
the target coordinates. No pointwise kernel selection is assumed. -/
def dpCompactInfluenceRelease (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (κ η : ℝ) (n : ℕ) : Kernel (Dataset (Option (Fin d)) n × S) (E m) :=
  dpCompactMeasurableInfluenceRelease q hq T hT.measurable κ η n

instance dpCompactInfluenceRelease_isMarkov
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (κ η : ℝ) (n : ℕ) : IsMarkovKernel (dpCompactInfluenceRelease q hq T hT κ η n) := by
  unfold dpCompactInfluenceRelease
  infer_instance

@[simp] theorem dpCompactInfluenceRelease_apply
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (κ η : ℝ) (n : ℕ) (x : Dataset (Option (Fin d)) n) (t : S) :
    dpCompactInfluenceRelease q hq T hT κ η n (x, t) =
      (linearProfileNoise (T t) κ).translatedLaw
        (η • categoricalCountReadout ((T t).comp countStateCenteredLinearEmbedding) (q t) n x) := by
  exact dpCompactMeasurableInfluenceRelease_apply q hq T hT.measurable κ η n x t

/-- Every fixed history satisfies the original privacy budget, including
zero calibration, empty blocks, and both profile-share endpoints. -/
theorem dpCompactInfluenceRelease_isApproxDP
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (n : ℕ) (t : S) :
    IsApproxDP (mechanismAtHistory
      (dpCompactInfluenceRelease q hq T hT κ (dpCalibratedEta κ ε δ) n) t) ε δ := by
  exact dpCompactMeasurableInfluenceRelease_isApproxDP q hq T hT.measurable hκ hκ1 hε hδ n t

/-- Exact conditional risk under the true categorical law r. The covariance
uses r, while the center and readout use the pilot t. No efficient-readout
identity or asymptotic approximation is assumed. -/
theorem dpCompactInfluenceRelease_risk
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (κ η c : ℝ) (n : ℕ) (r : CategoricalParameter d) (t : S)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (center a : E m) :
    let L := (T t).comp countStateCenteredLinearEmbedding
    mechanismRisk (mechanismAtHistory (dpCompactInfluenceRelease q hq T hT κ η n) t)
        (iidLaw (categoricalLaw r) n) (fun z => quadraticLoss W a (center + c • z)) =
      ENNReal.ofReal ((c * η) ^ 2 * (n : ℝ) *
          Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix L *
            categoricalCovariance r.val * (rectangularOperatorMatrix L).transpose)) +
        c ^ 2 * (linearProfileNoise (T t) κ).weightedSecondMoment W +
        ⟪a - center - (c * η * n) • L (r.val - (q t).val),
          W (a - center - (c * η * n) • L (r.val - (q t).val))⟫) := by
  exact dpCompactMeasurableInfluenceRelease_risk_closed q hq T hT.measurable κ η c n
    (CategoricalParameter.toClosed r) t W hW center a

/-- Restore the physical target coordinates after the actual adaptive
two-block release. The sampling estimator uses c=(n₂η)⁻¹. -/
def dpCompactSamplingEstimator {n₁ n₂ : ℕ}
    (M : Mechanism (Option (Fin d)) S n₁)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (κ η c : ℝ) (ψ : S → E m) (hψ : Measurable ψ) :
    EstimatorKernel (Option (Fin d)) (n₁ + n₂) m :=
  (adaptiveBlockMechanism M (dpCompactInfluenceRelease q hq T hT κ η n₂)).postprocess
    (fun tz => ψ tz.1 + c • tz.2) ((hψ.comp measurable_fst).fun_add ((measurable_const (a := c)).fun_smul measurable_snd))

theorem dpCompactSamplingEstimator_isApproxDP {n₁ n₂ : ℕ}
    (M : Mechanism (Option (Fin d)) S n₁)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (c : ℝ) (ψ : S → E m) (hψ : Measurable ψ)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP (dpCompactSamplingEstimator (n₂ := n₂) M q hq T hT κ
      (dpCalibratedEta κ ε δ) c ψ hψ) ε δ := by
  unfold dpCompactSamplingEstimator
  apply IsApproxDP.postprocess
  apply isApproxDP_adaptiveBlockMechanism_sameBudget _ _ hM
  intro t
  exact dpCompactInfluenceRelease_isApproxDP q hq T hT hκ hκ1 hε hδ n₂ t

/-- The full iid risk is the integral of the exact three-term conditional
risk over the actual private pilot law, for the same estimator as the privacy
theorem. The identity includes empty blocks and zero calibration. -/
theorem dpCompactSamplingEstimator_risk {n₁ n₂ : ℕ}
    (M : Mechanism (Option (Fin d)) S n₁)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (κ η c : ℝ) (ψ : S → E m) (hψ : Measurable ψ) (r : CategoricalParameter d)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let L := fun t => (T t).comp countStateCenteredLinearEmbedding
    mechanismRisk (dpCompactSamplingEstimator (n₂ := n₂) M q hq T hT κ η c ψ hψ)
        (iidLaw (categoricalLaw r) (n₁ + n₂)) (quadraticLoss W a) =
      ∫⁻ t, ENNReal.ofReal ((c * η) ^ 2 * (n₂ : ℝ) *
          Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix (L t) *
            categoricalCovariance r.val * (rectangularOperatorMatrix (L t)).transpose)) +
        c ^ 2 * (linearProfileNoise (T t) κ).weightedSecondMoment W +
        ⟪a - ψ t - (c * η * n₂) • L t (r.val - (q t).val),
          W (a - ψ t - (c * η * n₂) • L t (r.val - (q t).val))⟫)
        ∂iidOutputLaw M (categoricalLaw r) := by
  dsimp only
  have hread : Measurable (fun tz : S × E m => ψ tz.1 + c • tz.2) :=
    (hψ.comp measurable_fst).fun_add ((measurable_const (a := c)).fun_smul measurable_snd)
  have hloss := measurable_quadraticLoss W a
  have he (N : EstimatorKernel (Option (Fin d)) (n₁ + n₂) m) :
      mechanismRisk N (iidLaw (categoricalLaw r) (n₁ + n₂)) (quadraticLoss W a) =
        ∫⁻ y, quadraticLoss W a y ∂iidOutputLaw N (categoricalLaw r) := by
    rw [iidOutputLaw, Measure.lintegral_bind N.kernel.aemeasurable hloss.aemeasurable]
    rfl
  rw [he, dpCompactSamplingEstimator,
    iidOutputLaw_postprocess_lintegral _ _ _ hread _ hloss,
    adaptiveBlockMechanism_iid_lintegral M _ (categoricalLaw r)
      (fun tz => quadraticLoss W a (ψ tz.1 + c • tz.2)) (hloss.comp hread)]
  apply lintegral_congr
  intro t
  have ht : Measurable (fun z => quadraticLoss W a (ψ t + c • z)) := by fun_prop
  rw [iidOutputLaw, Measure.lintegral_bind (mechanismAtHistory _ t).kernel.aemeasurable ht.aemeasurable]
  exact dpCompactInfluenceRelease_risk q hq T hT κ η c n₂ r t W hW (ψ t) a

/-- Physical-coordinate version of `eq:compact-finite-sampling-estimator`.
The sample term is exactly n₂⁻¹ times the covariance trace, and the bias is
the linear readout of the probability difference minus the target difference. -/
theorem dpCompactSamplingEstimator_physical_risk {n₁ n₂ : ℕ}
    (M : Mechanism (Option (Fin d)) S n₁)
    (q : S → CategoricalParameter d) (hq : Measurable q)
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (κ η : ℝ) (hscale : (n₂ : ℝ) * η ≠ 0)
    (ψ : S → E m) (hψ : Measurable ψ) (r : CategoricalParameter d)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (a : E m) :
    let L := fun t => (T t).comp countStateCenteredLinearEmbedding
    mechanismRisk (dpCompactSamplingEstimator (n₂ := n₂) M q hq T hT κ η
        ((n₂ : ℝ) * η)⁻¹ ψ hψ)
        (iidLaw (categoricalLaw r) (n₁ + n₂)) (quadraticLoss W a) =
      ∫⁻ t, ENNReal.ofReal ((n₂ : ℝ)⁻¹ *
          Matrix.trace (operatorMatrix m W * (rectangularOperatorMatrix (L t) *
            categoricalCovariance r.val * (rectangularOperatorMatrix (L t)).transpose)) +
        (((n₂ : ℝ) * η)⁻¹) ^ 2 * (linearProfileNoise (T t) κ).weightedSecondMoment W +
        ⟪a - ψ t - L t (r.val - (q t).val),
          W (a - ψ t - L t (r.val - (q t).val))⟫)
        ∂iidOutputLaw M (categoricalLaw r) := by
  dsimp only
  rw [dpCompactSamplingEstimator_risk M q hq T hT κ η _ ψ hψ r W hW a]
  have hn : (n₂ : ℝ) ≠ 0 := (mul_ne_zero_iff.mp hscale).1
  have hη : η ≠ 0 := (mul_ne_zero_iff.mp hscale).2
  have hc : ((n₂ : ℝ) * η)⁻¹ * η * n₂ = 1 := by field_simp
  have hv : (((n₂ : ℝ) * η)⁻¹ * η) ^ 2 * n₂ = (n₂ : ℝ)⁻¹ := by field_simp
  simp only [hc, hv, one_smul]

/-- The actual noise energy vanishes uniformly over a compact family of
pilot-selected readouts whenever its squared scalar coefficient vanishes. -/
theorem dpCompactInfluenceNoise_uniform
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (K : Set S) (hK : IsCompact K) (κ : ℝ)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (c : ℕ → ℝ) (hc : Tendsto (fun n => (c n) ^ 2) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun n t => (c n) ^ 2 * (linearProfileNoise (T t) κ).weightedSecondMoment W)
      (fun _ => 0) atTop K := by
  obtain ⟨C, hC, hb⟩ := linearProfileNoise_weightedSecondMoment_bounded_on_compact T hT K hK κ W
  have hz : Tendsto (fun n => (c n) ^ 2 * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hc.mul_const C
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  filter_upwards [hz.eventually (gt_mem_nhds he)] with n hn t ht
  have hnon := (linearProfileNoise (T t) κ).weightedSecondMoment_nonneg W hW
  simpa only [Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) hnon)] using
    (mul_le_mul_of_nonneg_left (hb t ht) (sq_nonneg (c n))).trans_lt hn

/-- Uniform disappearance of the same conditional noise under the actual
sampling-regime budgets and a positive-fraction main block. No uniform moment
or noise-limit certificate is supplied by the model. -/
theorem dpCompactInfluenceNoise_sampling_uniform
    (T : S → CountChannelCentered (Option (Fin d)) →L[ℝ] E m) (hT : Continuous T)
    (K : Set S) (hK : IsCompact K) (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (b : ℕ → ℕ) {a κ : ℝ} (ha : 0 < a)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    TendstoUniformlyOn (fun n t =>
      (((b n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
        Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))⁻¹) ^ 2 *
        (linearProfileNoise (T t) κ).weightedSecondMoment W)
      (fun _ => 0) atTop K :=
  dpCompactInfluenceNoise_uniform T hT K hK κ W hW _
    (dpCalibratedNoiseWeight_block_tendsto_zero b ha hb ε δ hκ hκ1 hε hδ hγ0 hτ hshare hlam)

end FormalDP
