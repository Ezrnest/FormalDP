import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactSamplingReadout
import FormalDP.Analysis.LocalInverse
import FormalDP.Statistics.Decision.Risk

/-!
# Uniform risk components of the compact sampling estimator

The C² bias and the pilot-averaged sampling covariance in the proof of
`thm:compact-finite-alphabet-efficiency`, using the same actual estimator
as `eq:compact-finite-sampling-estimator`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix RealInnerProductSpace Topology ENNReal
namespace FormalDP
variable {d p m : ℕ}

/-- The exact bias in physical target coordinates. -/
def dpCompactModelSamplingBias (q : E p → CategoricalParameter d) (ψ : E p → E m)
    (t θ : E p) : E m :=
  ψ θ - ψ t - (dpCompactModelReadout q ψ t)
    (countStateCenteredEmbedding ((q θ).val - (q t).val))

/-- The calibrated model readout cancels the entire first-order bias.
The bound is uniform for all pairs in K, without convexity of K. -/
theorem dpCompactModelSamplingBias_quadratic (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖) :
    ∃ D ≥ 0, ∀ t ∈ K, ∀ θ ∈ K, ‖dpCompactModelSamplingBias q ψ t θ‖ ≤ D * dist θ t ^ 2 := by
  obtain ⟨A, hA, hqrem⟩ := compact_contDiff_quadratic_remainder hU hq hK hKU
  obtain ⟨B, hB, hψrem⟩ := compact_contDiff_quadratic_remainder hU hψ hK hKU
  let L := fun t : E p => (dpCompactModelReadout q ψ t).comp countStateCenteredLinearEmbedding
  have hLc : Continuous (fun t : K => L t) :=
    (dpCompactModelReadout_continuous q ψ hU hKU (hq.of_le (by norm_num))
      (hψ.of_le (by norm_num)) hfull).clm_comp continuous_const
  have hLcK : ContinuousOn L K := continuousOn_iff_continuous_restrict.mpr hLc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hLcK
  refine ⟨B + max C 0 * A, by positivity, ?_⟩
  intro t ht θ hθ
  have hder : L t (fderiv ℝ (fun t => (q t).val) t (θ - t)) = fderiv ℝ ψ t (θ - t) :=
    dpCompactModelReadout_derivative q ψ (hfull t ht) (θ - t)
  have he : dpCompactModelSamplingBias q ψ t θ =
      (ψ θ - ψ t - fderiv ℝ ψ t (θ - t)) -
        L t ((q θ).val - (q t).val - fderiv ℝ (fun t => (q t).val) t (θ - t)) := by
    rw [map_sub (L t), hder]
    change ψ θ - ψ t - L t ((q θ).val - (q t).val) = _
    abel
  rw [he]
  calc
    _ ≤ ‖ψ θ - ψ t - fderiv ℝ ψ t (θ - t)‖ +
        ‖L t ((q θ).val - (q t).val - fderiv ℝ (fun t => (q t).val) t (θ - t))‖ := norm_sub_le _ _
    _ ≤ B * dist θ t ^ 2 + max C 0 * (A * dist θ t ^ 2) := add_le_add (hψrem t ht θ hθ)
      (((L t).le_opNorm _).trans (mul_le_mul
        ((hC t ht).trans (le_max_left _ _)) (hqrem t ht θ hθ) (norm_nonneg _) (le_max_right _ _)))
    _ = _ := by ring

/-- The squared bias is controlled by fourth localization error. The constant
is selected before the pilot, sample size, and privacy budget. -/
theorem dpCompactModelSamplingBias_loss_le (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (W : E m →L[ℝ] E m) :
    ∃ D ≥ 0, ∀ t ∈ K, ∀ θ ∈ K,
      ENNReal.ofReal ⟪dpCompactModelSamplingBias q ψ t θ, W (dpCompactModelSamplingBias q ψ t θ)⟫ ≤
        ENNReal.ofReal D * ENNReal.ofReal (dist t θ ^ 4) := by
  obtain ⟨C, hC, hb⟩ := dpCompactModelSamplingBias_quadratic q ψ hU hK hKU hq hψ hfull
  refine ⟨‖W‖ * C ^ 2, by positivity, ?_⟩
  intro t ht θ hθ
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hnorm : ‖dpCompactModelSamplingBias q ψ t θ‖ ^ 2 ≤ C ^ 2 * dist t θ ^ 4 := by
    have hh := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (sq_nonneg _)) |>.mpr (hb t ht θ hθ)
    simpa only [dist_comm θ t, mul_pow, ← pow_mul] using hh
  have hi := (real_inner_le_norm (dpCompactModelSamplingBias q ψ t θ)
    (W (dpCompactModelSamplingBias q ψ t θ))).trans
      (mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hnorm (norm_nonneg W)]

/-- Integrating the model bias uses the genuine iid output law of the private
pilot, not a separately supplied center distribution. -/
theorem dpCompactModelSamplingBias_pilot_risk (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (W : E m →L[ℝ] E m) :
    ∃ D ≥ 0, ∀ n₁, ∀ pilot : Mechanism (Option (Fin d)) K n₁, ∀ θ ∈ K,
      (∫⁻ t : K, ENNReal.ofReal
        ⟪dpCompactModelSamplingBias q ψ t θ, W (dpCompactModelSamplingBias q ψ t θ)⟫
        ∂iidOutputLaw pilot (categoricalLaw (q θ))) ≤
      ENNReal.ofReal D * mechanismRisk pilot (iidLaw (categoricalLaw (q θ)) n₁)
        (fun t : K => ENNReal.ofReal (dist t.val θ ^ 4)) := by
  obtain ⟨D, hD, hb⟩ := dpCompactModelSamplingBias_loss_le q ψ hU hK hKU hq hψ hfull W
  refine ⟨D, hD, ?_⟩
  intro n₁ pilot θ hθ
  rw [mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)]
  calc
    _ ≤ ∫⁻ t : K, ENNReal.ofReal D * ENNReal.ofReal (dist t.val θ ^ 4)
        ∂iidOutputLaw pilot (categoricalLaw (q θ)) := lintegral_mono (fun t => hb t t.property θ hθ)
    _ = _ := lintegral_const_mul _ (by fun_prop)

/-- Every actual sampling covariance trace is nonnegative for PSD loss. -/
theorem dpCompactModelSamplingCovariance_trace_nonneg
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (t θ : E p) :
    0 ≤ Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t θ) := by
  apply trace_mul_nonneg ((operatorMatrix_posSemidef_iff W).mpr hW)
  have hV := (categoricalCovariance_posDef (q θ).val (q θ).property.1 (q θ).property.2).posSemidef
  simpa only [dpCompactModelSamplingCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hV.mul_mul_conjTranspose_same
      (rectangularOperatorMatrix ((dpCompactModelReadout q ψ t).comp countStateCenteredLinearEmbedding))

/-- The sampling covariance converges in mean to its efficient diagonal
value for the actual pilot, uniformly over K. Only fourth-moment consistency
is needed for this term; the bias later needs a rate relative to σ². -/
theorem dpCompactModelSamplingCovariance_pilot_uniform
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 1 ψ U)
    {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (W : E m →L[ℝ] E m) (b : ℕ → ℕ)
    (pilot : ∀ n, Mechanism (Option (Fin d)) K (b n))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, ∀ θ ∈ K,
      mechanismRisk (pilot n) (iidLaw (categoricalLaw (q θ)) (b n))
        (fun t : K => ENNReal.ofReal (dist t.val θ ^ 4)) ≤ ENNReal.ofReal (a n)) :
    ∀ e > 0, ∀ᶠ n in atTop, ∀ θ ∈ K,
      (∫⁻ t : K, ENNReal.ofReal |Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ t θ) -
          Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ θ θ)|
        ∂iidOutputLaw (pilot n) (categoricalLaw (q θ))) ≤ ENNReal.ofReal e := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μ : ℕ → K → ProbabilityMeasure K := fun n θ => ⟨iidOutputLaw (pilot n) (categoricalLaw (q θ)), inferInstance⟩
  let C : K × K → ℝ := fun x => Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ x.1 x.2)
  have hc : Continuous C := (continuous_const.matrix_mul
    (dpCompactModelSamplingCovariance_continuous q ψ hU hKU hq hψ hfull)).matrix_trace
  have hm' : ∀ᶠ n in atTop, ∀ θ : K,
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure K)) ≤ ENNReal.ofReal (a n) := by
    filter_upwards [hm] with n hn
    intro θ
    have hi := hn θ θ.property
    rw [mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)] at hi
    exact hi
  intro e he
  filter_upwards [lintegral_continuous_diagonal_difference_uniform_of_fourthMoment μ a ha hm' C hc e he]
    with n hn
  intro θ hθ
  exact hn ⟨θ, hθ⟩

/-- A full finite-sample bound for the model-derived estimator. D controls
the quadratic bias, V the actual noise, and A the covariance variation.
All are chosen before the pilot and the sample sizes. No asymptotic risk
certificate is required; the only remaining stochastic term is its genuine
fourth localization risk. -/
theorem dpCompactModelSamplingEstimator_risk_le
    (q : E p → CategoricalParameter d) (ψ : E p → E m)
    {U K : Set (E p)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hq : ContDiffOn ℝ 2 (fun t => (q t).val) U) (hψ : ContDiffOn ℝ 2 ψ U)
    {M : ℝ} (hfull : ∀ t ∈ K, ∀ h, ‖h‖ ≤ M *
      ‖countStateCenteredEmbedding (fderiv ℝ (fun t => (q t).val) t h)‖)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W) (κ : ℝ) :
    ∃ D ≥ 0, ∃ V ≥ 0, ∀ e > 0, ∃ A ≥ 0, ∀ n₁ n₂ : ℕ,
      ∀ pilot : Mechanism (Option (Fin d)) K n₁, ∀ η : ℝ, (n₂ : ℝ) * η ≠ 0 →
      ∀ θ ∈ K,
      mechanismRisk (dpCompactModelSamplingEstimator (n₂ := n₂) q ψ hU hKU
          (hq.of_le (by norm_num)) (hψ.of_le (by norm_num)) hfull pilot κ η)
          (iidLaw (categoricalLaw (q θ)) (n₁ + n₂)) (quadraticLoss W (ψ θ)) ≤
        ENNReal.ofReal ((n₂ : ℝ)⁻¹ *
          (Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ θ θ) + e)) +
        ENNReal.ofReal ((((n₂ : ℝ) * η)⁻¹) ^ 2 * V) +
        ENNReal.ofReal ((n₂ : ℝ)⁻¹ * A + D) *
          mechanismRisk pilot (iidLaw (categoricalLaw (q θ)) n₁)
            (fun t : K => ENNReal.ofReal (dist t.val θ ^ 4)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hq1 : ContDiffOn ℝ 1 (fun t => (q t).val) U := hq.of_le (by norm_num)
  have hψ1 : ContDiffOn ℝ 1 ψ U := hψ.of_le (by norm_num)
  obtain ⟨D, hD, hbias⟩ := dpCompactModelSamplingBias_loss_le q ψ hU hK hKU hq hψ hfull W
  have hT := dpCompactModelReadout_continuous q ψ hU hKU hq1 hψ1 hfull
  obtain ⟨V, hV, hnoise⟩ := linearProfileNoise_weightedSecondMoment_bounded_on_compact
    (fun t : K => dpCompactModelReadout q ψ t) hT univ isCompact_univ κ W
  let C : K × K → ℝ := fun x => Matrix.trace (operatorMatrix m W * dpCompactModelSamplingCovariance q ψ x.1 x.2)
  have hc : Continuous C := (continuous_const.matrix_mul
    (dpCompactModelSamplingCovariance_continuous q ψ hU hKU hq1 hψ1 hfull)).matrix_trace
  have hc0 (θ : K) : 0 ≤ C (θ, θ) := dpCompactModelSamplingCovariance_trace_nonneg q ψ W hW θ θ
  refine ⟨D, hD, V, hV, ?_⟩
  intro e he
  obtain ⟨A, hA, hmean⟩ := lintegral_continuous_diagonal_le_fourthMoment C hc hc0 e he
  refine ⟨A, hA, ?_⟩
  intro n₁ n₂ pilot η hscale θ hθ
  let θK : K := ⟨θ, hθ⟩
  let μ : ProbabilityMeasure K := ⟨iidOutputLaw pilot (categoricalLaw (q θ)), inferInstance⟩
  let u : ℝ := (n₂ : ℝ)⁻¹
  let v : ℝ := (((n₂ : ℝ) * η)⁻¹) ^ 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := sq_nonneg _
  have hcm : Measurable (fun t : K => ENNReal.ofReal (C (t, θK))) :=
    (hc.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
  have hdm : Measurable (fun t : K => ENNReal.ofReal (dist t θK ^ 4)) := by fun_prop
  rw [dpCompactModelSamplingEstimator_risk q ψ hU hKU hq1 hψ1 hfull pilot κ η hscale θ W hW,
    mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)]
  change (∫⁻ t : K, ENNReal.ofReal (u * C (t, θK) + v *
      (linearProfileNoise (dpCompactModelReadout q ψ t) κ).weightedSecondMoment W +
      ⟪dpCompactModelSamplingBias q ψ t θ, W (dpCompactModelSamplingBias q ψ t θ)⟫)
      ∂(μ : Measure K)) ≤
    ENNReal.ofReal (u * (C (θK, θK) + e)) + ENNReal.ofReal (v * V) +
      ENNReal.ofReal (u * A + D) * ∫⁻ t, ENNReal.ofReal (dist t θK ^ 4) ∂(μ : Measure K)
  calc
    _ ≤ ∫⁻ t : K, ENNReal.ofReal u * ENNReal.ofReal (C (t, θK)) + ENNReal.ofReal (v * V) +
        ENNReal.ofReal D * ENNReal.ofReal (dist t θK ^ 4) ∂(μ : Measure K) := by
      apply lintegral_mono
      intro t
      dsimp only
      apply ENNReal.ofReal_add_le.trans
      apply add_le_add
      · apply ENNReal.ofReal_add_le.trans
        rw [ENNReal.ofReal_mul hu]
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hnoise t (mem_univ t)) hv))
      · exact hbias t t.property θ hθ
    _ = ENNReal.ofReal u * (∫⁻ t, ENNReal.ofReal (C (t, θK)) ∂(μ : Measure K)) +
        ENNReal.ofReal (v * V) +
        ENNReal.ofReal D * ∫⁻ t, ENNReal.ofReal (dist t θK ^ 4) ∂(μ : Measure K) := by
      rw [lintegral_add_left ((measurable_const.fun_mul hcm).fun_add measurable_const),
        lintegral_add_left (measurable_const.fun_mul hcm), lintegral_const_mul _ hcm,
        lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hdm]
    _ ≤ ENNReal.ofReal u * (ENNReal.ofReal (C (θK, θK) + e) + ENNReal.ofReal A *
        ∫⁻ t, ENNReal.ofReal (dist t θK ^ 4) ∂(μ : Measure K)) +
        ENNReal.ofReal (v * V) +
        ENNReal.ofReal D * ∫⁻ t, ENNReal.ofReal (dist t θK ^ 4) ∂(μ : Measure K) :=
      add_le_add (add_le_add (mul_le_mul' le_rfl (hmean μ θK)) le_rfl) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul hu, ENNReal.ofReal_add (mul_nonneg hu hA) hD,
        ENNReal.ofReal_mul hu]
      ring

end FormalDP
