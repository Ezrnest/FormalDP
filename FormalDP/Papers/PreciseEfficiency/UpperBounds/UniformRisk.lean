import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.Charts
import FormalDP.Analysis.LocalInverse
import FormalDP.Analysis.MeanSquare
import FormalDP.Papers.PreciseEfficiency.UpperBounds.MomentInverse
import FormalDP.PrivateStatistics.Mechanisms.Convergence
import FormalDP.PrivateStatistics.Risk.Comparison
import FormalDP.PrivateStatistics.Mechanisms.GaussianRelease
import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.UniformContinuity
import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.TwoStage

/-!
# Papers / PreciseEfficiency / UpperBounds / UniformRisk

Uniform linearization within each chart controls the risk of a two-stage estimator.
-/

section

/-! Uniform fixed-chart expansion under the actual iid plus Gaussian release law.
The derivative is evaluated at each center, and the whole source closure is covered. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace FormalDP.DQMDensityModel.NearOptimalChart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}
    (c : M.NearOptimalChart K W hβ η)

/-- The actual inverse score operator in the varying-center linear term. -/
def linearization (θ : U) : E p →L[ℝ] E p :=
  (operatorMatrix p).symm (statisticScoreMatrix (M.score θ) c.statistic)⁻¹

/-- The moving inverse derivatives are bounded uniformly on the source closure. -/
theorem exists_linearization_norm_bound : ∃ C ≥ 0,
    ∀ θ : U, θ.val ∈ closure c.geometry.source → ‖c.linearization θ‖ ≤ C := by
  let S := M.statisticMeanMap c.statistic '' closure c.geometry.source
  have hS : IsCompact S := c.geometry.compact_closure.image_of_continuousOn
    (c.mean_contDiffOn.continuousOn.mono c.geometry.closure_subset)
  have hSN : S ⊆ c.geometry.inverseDomain := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact c.geometry.ball_subset_domain (Metric.ball_subset_closedBall (c.geometry.image_inside_ball hθ))
  have hD := c.geometry.inverse_contDiffOn.continuousOn_fderiv_of_isOpen
    c.geometry.open_inverseDomain (by norm_num)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hS.image_of_continuousOn (hD.mono hSN)).isBounded
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro θ hθ
  have hb := hC _ ⟨M.statisticMeanMap c.statistic θ.val, ⟨θ.val, hθ, rfl⟩, rfl⟩
  rw [(c.inverse_hasFDerivAt θ hθ).fderiv] at hb
  exact hb.trans (le_max_left _ _)

/-- One radius controls Taylor error for every center in the source closure. -/
theorem uniform_remainder {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ θ : U, θ.val ∈ closure c.geometry.source → ∀ z : E p, ‖z‖ < r →
      ‖c.geometry.readout (M.statisticMeanMap c.statistic θ.val + z) - θ.val - c.linearization θ z‖ ≤
        ε * ‖z‖ := by
  let S := M.statisticMeanMap c.statistic '' closure c.geometry.source
  have hS : IsCompact S := c.geometry.compact_closure.image_of_continuousOn
    (c.mean_contDiffOn.continuousOn.mono c.geometry.closure_subset)
  have hSN : S ⊆ c.geometry.inverseDomain := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact c.geometry.ball_subset_domain (Metric.ball_subset_closedBall (c.geometry.image_inside_ball hθ))
  obtain ⟨r, hr, hTaylor⟩ := compact_contDiff_uniform_remainder c.geometry.open_inverseDomain
    c.geometry.inverse_contDiffOn hS hSN hε
  obtain ⟨q, hq, hproj⟩ := c.exists_uniform_projection_radius
  refine ⟨min r q, lt_min hr hq, ?_⟩
  intro θ hθ z hz
  rw [(hproj θ.val hθ z (hz.trans_le (min_le_right _ _))).2]
  have hh := hTaylor _ ⟨θ.val, hθ, rfl⟩ z (hz.trans_le (min_le_left _ _))
  simpa only [linearization, c.geometry.left_inverse θ.val hθ, (c.inverse_hasFDerivAt θ hθ).fderiv] using hh

/-- Uniform expansion of the actual centered release, at arbitrary diverging
sample sizes and vanishing dominating variance scales. No localization to a
single parameter or limiting sampling share is assumed. -/
theorem releaseNoise_meanSquare_uniform (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ z, ‖c.geometry.readout (M.statisticMeanMap c.statistic θ.val + z) - θ.val -
        c.linearization θ z‖ ^ 2
        ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) /
          s n < ε := by
  obtain ⟨C, hC, hB⟩ := c.exists_linearization_norm_bound
  obtain ⟨C₂, C₄, hC₂, hC₄, hb⟩ := centeredReleaseLaw_second_fourth_moments (X := X) (p := p)
  have hp : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hm, hscale] with n hn hns
    have hn' : 0 < (m n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    exact (add_pos_of_pos_of_nonneg hn' (NNReal.coe_nonneg _)).trans_le hns
  apply uniform_meanSquare_of_moment_bounds {θ : U | θ.val ∈ closure c.geometry.source}
    c.readout_properties.1 (fun θ => M.statisticMeanMap c.statistic θ.val) Subtype.val c.linearization
    (fun θ hθ => c.geometry.readout_properties.2.2.2 θ.val hθ) hC hB
    (fun _ he => c.uniform_remainder he)
    (fun n θ => centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n))
    s hs hp
    (fun n θ => (centeredReleaseLaw_memLp c.statistic (m n) (v n) 2 (by norm_num)).integrable_norm_pow')
    (fun n θ => (centeredReleaseLaw_memLp c.statistic (m n) (v n) 4 (by norm_num)).integrable_norm_pow') hC₂
  · filter_upwards [hm, hscale] with n hn hns
    intro θ _
    exact (hb _ (M.probability θ) c.statistic (m n) hn (v n)).1.trans
      (mul_le_mul_of_nonneg_left hns hC₂)
  · filter_upwards [hm, hscale, hp] with n hn hns hnp
    intro θ _
    exact (hb _ (M.probability θ) c.statistic (m n) hn (v n)).2.trans
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) hnp.le).mpr hns) hC₄)


/-- The same uniform limit under the actual released output law, in the exact
residual form used by `lem:unified-fixed-chart-expansion`. -/
theorem output_meanSquare_uniform (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ y, ‖c.geometry.readout y - θ.val -
        c.linearization θ (y - M.statisticMeanMap c.statistic θ.val)‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
          (empiricalMean_measurable c.statistic (m n)) (v n))
          (μ.withDensity (fun x => M.density θ.val x))) / s n < ε := by
  intro ε hε
  have hc := c.geometry.readout_properties.1.continuous
  filter_upwards [c.releaseNoise_meanSquare_uniform m v s hm hs hscale ε hε] with n hn
  intro θ hθ
  have he := hn θ hθ
  rw [centeredReleaseLaw_eq_centered_output, integral_map (by fun_prop) (by fun_prop)] at he
  simpa only [statisticMeanMap, add_sub_cancel] using he

end FormalDP.DQMDensityModel.NearOptimalChart
end

end

section

/-! Uniform weighted risk approximation on the full source closure of a chart.
All moment and integrability hypotheses are proved for the actual release law. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace FormalDP.DQMDensityModel.NearOptimalChart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}
    (c : M.NearOptimalChart K W hβ η)

/-- Actual readout error has a finite second moment for every center and release. -/
theorem releaseNoise_readout_memLp (θ : U) (m : ℕ) (v : ℝ≥0) :
    MemLp (fun z => c.geometry.readout (M.statisticMeanMap c.statistic θ.val + z) - θ.val) 2
      (centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v) := by
  let ν := centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v
  have hz : MemLp (fun z : E p => z) 2 ν := centeredReleaseLaw_memLp c.statistic m v 2 (by norm_num)
  have hmean : MemLp (fun _ : E p => M.statisticMeanMap c.statistic θ.val) 2 ν := memLp_const _
  have hshift : MemLp (fun z => M.statisticMeanMap c.statistic θ.val + z) 2 ν := hmean.add hz
  have hread := lipschitz_memLp_two c.readout_properties.1 _ hshift
  have hθ : MemLp (fun _ : E p => θ.val) 2 ν := memLp_const _
  exact hread.sub hθ

/-- A single finite constant bounds normalized moving linearization risk. -/
theorem releaseNoise_linear_risk_bound (R : E p →L[ℝ] E p) :
    ∃ D ≥ 0, ∀ (m : ℕ), 0 < m → ∀ (v : ℝ≥0) (s : ℝ), 0 < s →
      (m : ℝ)⁻¹ + v ≤ s → ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ z, ‖R (c.linearization θ z)‖ ^ 2
        ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v) / s ≤ D := by
  obtain ⟨C, hC, hc⟩ := c.exists_linearization_norm_bound
  obtain ⟨C₂, C₄, hC₂, _, hmoment⟩ := centeredReleaseLaw_second_fourth_moments (X := X) (p := p)
  refine ⟨‖R‖ ^ 2 * C ^ 2 * C₂, by positivity, ?_⟩
  intro m hm v s hs hscale θ hθ
  let ν := centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v
  have hz : MemLp (fun z : E p => z) 2 ν := centeredReleaseLaw_memLp c.statistic m v 2 (by norm_num)
  have hg := hz.continuousLinearMap_comp (c.linearization θ)
  have h₁ := integral_norm_linearMap_sq_le (fun z => c.linearization θ z) hg R
  have h₂ := integral_norm_linearMap_sq_le (fun z : E p => z) hz (c.linearization θ)
  have h₃ := (hmoment _ (M.probability θ) c.statistic m hm v).1.trans
    (mul_le_mul_of_nonneg_left hscale hC₂)
  have hb := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hc θ hθ))
    (integral_nonneg (fun z : E p => sq_nonneg ‖z‖) (μ := ν))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg C)
  have h₅ := mul_le_mul_of_nonneg_left (h₂.trans (hb.trans h₄)) (sq_nonneg ‖R‖)
  apply (div_le_iff₀ hs).mpr
  nlinarith [h₁.trans h₅]

/-- Actual fixed-chart weighted risk is uniformly approximated by its moving
linearization risk, at every vanishing dominating scale. -/
theorem releaseNoise_risk_approximation_uniform (R : E p →L[ℝ] E p)
    (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ z, ‖R (c.geometry.readout (M.statisticMeanMap c.statistic θ.val + z) - θ.val)‖ ^ 2
          ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) / s n -
        (∫ z, ‖R (c.linearization θ z)‖ ^ 2
          ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) / s n| < ε := by
  let ν := fun n (θ : U) => centeredReleaseLaw c.statistic
    (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)
  let f := fun (θ : U) z => c.geometry.readout (M.statisticMeanMap c.statistic θ.val + z) - θ.val
  let g := fun (θ : U) z => c.linearization θ z
  have hz (n) (θ : U) : MemLp (fun z : E p => z) 2 (ν n θ) :=
    centeredReleaseLaw_memLp c.statistic (m n) (v n) 2 (by norm_num)
  have hf (n) (θ : U) : MemLp (f θ) 2 (ν n θ) :=
    c.releaseNoise_readout_memLp θ (m n) (v n)
  have hg (n) (θ : U) : MemLp (g θ) 2 (ν n θ) := (hz n θ).continuousLinearMap_comp _
  have hp : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hm, hscale] with n hn hsn
    have hn' : 0 < (m n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    exact (add_pos_of_pos_of_nonneg hn' (NNReal.coe_nonneg _)).trans_le hsn
  obtain ⟨D, hD, hb⟩ := c.releaseNoise_linear_risk_bound R
  have hlin : ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ z, ‖R (g θ z)‖ ^ 2 ∂ν n θ) / s n ≤ D := by
    filter_upwards [hm, hscale, hp] with n hn hsn hpos
    exact hb (m n) hn (v n) (s n) hpos hsn
  apply uniform_risk_of_meanSquare {θ : U | θ.val ∈ closure c.geometry.source} ν
    (fun _ θ z => R (f θ z)) (fun _ θ z => R (g θ z))
    (fun n θ => (hf n θ).continuousLinearMap_comp R)
    (fun n θ => (hg n θ).continuousLinearMap_comp R) s hp hD hlin
  have hh := uniform_meanSquare_linearMap {θ : U | θ.val ∈ closure c.geometry.source} ν
    (fun _ θ z => f θ z - g θ z) (fun n θ => (hf n θ).sub (hg n θ)) R s hp
    (c.releaseNoise_meanSquare_uniform m v s hm hs hscale)
  simpa only [map_sub] using hh



/-- Uniform approximation by the exact covariance trace at the current sampling
share. This is a risk theorem for the actual released output, not a noise proxy. -/
theorem output_risk_trace_uniform (R : E p →L[ℝ] E p)
    (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ y, ‖R (c.geometry.readout y - θ.val)‖ ^ 2
          ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
            (empiricalMean_measurable c.statistic (m n)) (Real.toNNReal ((2 * T n)⁻¹)))
            (μ.withDensity (fun x => M.density θ.val x))) / commonVarianceScale (m n : ℝ) (T n) -
        Matrix.trace (operatorMatrix p (R.comp (c.linearization θ)) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) (samplingShare (m n : ℝ) (T n)) *
          (operatorMatrix p (R.comp (c.linearization θ))).conjTranspose)| < ε := by
  have hscale : ∀ᶠ n in atTop,
      (m n : ℝ)⁻¹ + (Real.toNNReal ((2 * T n)⁻¹) : ℝ) ≤ commonVarianceScale (m n : ℝ) (T n) := by
    filter_upwards [hT] with n hn
    dsimp [commonVarianceScale]
    rw [max_eq_left (by positivity : 0 ≤ (2 * T n)⁻¹)]
    exact add_le_add le_rfl ((inv_le_inv₀ (by positivity : 0 < 2 * T n) hn).mpr (by linarith))
  intro ε hε
  filter_upwards [hm, hT, c.releaseNoise_risk_approximation_uniform R m
    (fun n => Real.toNNReal ((2 * T n)⁻¹))
    (fun n => commonVarianceScale (m n : ℝ) (T n)) hm hs hscale ε hε] with n hmn hTn hn
  intro θ hθ
  have he := hn θ hθ
  have hlin := centeredReleaseLaw_linearRisk_normalization (P := μ.withDensity (fun x => M.density θ.val x))
    c.statistic hmn hTn (R.comp (c.linearization θ))
  simp only [ContinuousLinearMap.comp_apply] at hlin
  rw [hlin] at he
  have hc := c.readout_properties.1.continuous
  rw [centeredReleaseLaw_eq_centered_output, integral_map (by fun_prop) (by fun_prop)] at he
  simpa only [statisticMeanMap, add_sub_cancel] using he


end FormalDP.DQMDensityModel.NearOptimalChart
end

end

section

/-! Manuscript `lem:unified-fixed-chart-expansion`: actual calibrated releases,
arbitrary sample-size sequences, and the supremum over a finite chart family. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}
namespace NearOptimalChart

/-- Normalized squared linearization error under the actual private output law. -/
def normalizedExpansionError (c : M.NearOptimalChart K W hβ η)
    (m : ℕ) (ρ : ℝ) (θ : U) : ℝ :=
  (∫ y, ‖c.geometry.readout y - θ.val -
    c.linearization θ (y - M.statisticMeanMap c.statistic θ.val)‖ ^ 2
    ∂iidOutputLaw (gaussianEmpiricalMean c.statistic m ρ)
      (μ.withDensity (fun x => M.density θ.val x))) /
    commonVarianceScale (m : ℝ) ((m : ℝ) ^ 2 * ρ)

theorem normalizedExpansionError_nonneg (c : M.NearOptimalChart K W hβ η)
    (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : U) :
    0 ≤ c.normalizedExpansionError m ρ θ := by
  unfold normalizedExpansionError commonVarianceScale
  apply div_nonneg (integral_nonneg fun _ => sq_nonneg _)
  positivity

/-- Calibrated fixed-chart expansion, uniform over the whole source closure.
The only resource assumptions are those in the manuscript; no limiting share
or rate of motion of the parameter centers is imposed. -/
theorem gaussian_meanSquare_uniform (c : M.NearOptimalChart K W hβ η)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ) (hm : Tendsto m atTop atTop)
    (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n => (m n : ℝ) ^ 2 * ρ n) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U,
      θ.val ∈ closure c.geometry.source → c.normalizedExpansionError (m n) (ρ n) θ < ε := by
  let T := fun n => (m n : ℝ) ^ 2 * ρ n
  have hT : ∀ᶠ n in atTop, 0 < T n := hb.eventually (eventually_gt_atTop 0)
  have hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0) := by
    simpa only [commonVarianceScale, Function.comp_def, T, add_zero] using
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm).add
        (tendsto_inv_atTop_zero.comp hb)
  have hscale : ∀ᶠ n in atTop,
      (m n : ℝ)⁻¹ + (Real.toNNReal ((2 * T n)⁻¹) : ℝ) ≤
        commonVarianceScale (m n : ℝ) (T n) := by
    filter_upwards [hT] with n hn
    dsimp [commonVarianceScale]
    rw [max_eq_left (by positivity : 0 ≤ (2 * T n)⁻¹)]
    apply add_le_add le_rfl
    exact (inv_le_inv₀ (by positivity : 0 < 2 * T n) hn).mpr (by linarith)
  have heq (n : ℕ) : ((m n : ℝ) * Real.sqrt (ρ n)) ^ 2 = T n := by
    rw [mul_pow, Real.sq_sqrt (hρ n).le]
  simpa only [normalizedExpansionError, gaussianEmpiricalMean, heq, one_div] using
    c.output_meanSquare_uniform m (fun n => Real.toNNReal ((2 * T n)⁻¹))
      (fun n => commonVarianceScale (m n : ℝ) (T n))
      (hm.eventually (eventually_gt_atTop 0)) hs hscale
end NearOptimalChart

/-- One eventual bound works for every selected chart and every center in its
closed source intersected with K. -/
theorem finite_charts_meanSquare_uniform {ι : Type*} (s : Finset ι)
    (c : ι → M.NearOptimalChart K W hβ η)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ) (hm : Tendsto m atTop atTop)
    (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n => (m n : ℝ) ^ 2 * ρ n) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : s, ∀ θ : U,
      θ.val ∈ closure (c j.val).geometry.source ∩ K →
        (c j.val).normalizedExpansionError (m n) (ρ n) θ < ε := by
  intro ε hε
  have he : ∀ j : s, ∀ᶠ n in atTop, ∀ θ : U,
      θ.val ∈ closure (c j.val).geometry.source →
        (c j.val).normalizedExpansionError (m n) (ρ n) θ < ε :=
    fun j => (c j.val).gaussian_meanSquare_uniform m ρ hm hρ hb ε hε
  filter_upwards [Filter.eventually_all.mpr he] with n hn
  exact fun j θ hθ => hn j θ hθ.1

/-- `lem:unified-fixed-chart-expansion`, with the finite maximum and parameter
supremum combined as a supremum over chart-center pairs. Empty sets are allowed. -/
theorem finite_charts_expansion_sup_tendsto {ι : Type*} (s : Finset ι)
    (c : ι → M.NearOptimalChart K W hβ η)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ) (hm : Tendsto m atTop atTop)
    (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n => (m n : ℝ) ^ 2 * ρ n) atTop atTop) :
    Tendsto (fun n => ⨆ q : {q : s × U |
        q.2.val ∈ closure (c q.1.val).geometry.source ∩ K},
      (c q.val.1.val).normalizedExpansionError (m n) (ρ n) q.val.2) atTop (𝓝 0) := by
  let A : Set (s × U) := {q | q.2.val ∈ closure (c q.1.val).geometry.source ∩ K}
  let f := fun n (q : s × U) => (c q.1.val).normalizedExpansionError (m n) (ρ n) q.2
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q ∈ A, |f n q| < ε := by
    intro ε hε
    filter_upwards [finite_charts_meanSquare_uniform s c m ρ hm hρ hb ε hε] with n hn
    intro q hq
    rw [abs_of_nonneg ((c q.1.val).normalizedExpansionError_nonneg (m n) (hρ n).le q.2)]
    exact hn q.1 q.2 hq
  have hh := ciSup_abs_tendsto_zero_of_extended f (fun _ => A)
    (iSup_abs_ofReal_tendsto_zero_of_uniform f (fun _ => A) hu)
  simpa only [f, abs_of_nonneg (NearOptimalChart.normalizedExpansionError_nonneg _ _
    (hρ _).le _)] using hh
end FormalDP.DQMDensityModel
end

end

section

/-! Uniform passage from the current sampling share to its limit in the actual
chart covariance trace. No continuity of Fisher or invertibility of loss is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix.Norms.Elementwise
namespace FormalDP

/-- On any compact set of matrix pairs, the covariance trace is uniformly
Lipschitz in the scalar sampling share, including both endpoints. -/
theorem mixedTrace_share_bound {p : ℕ}
    {S : Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ q ∈ S, ∀ b a : ℝ,
      |Matrix.trace (q.1 * mixedCovariance q.2 b * q.1.conjTranspose) -
        Matrix.trace (q.1 * mixedCovariance q.2 a * q.1.conjTranspose)| ≤ D * |b - a| := by
  let F := fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
    Matrix.trace (q.1 * q.2 * q.1.conjTranspose) -
      Matrix.trace (q.1 * (1 : Matrix (Fin p) (Fin p) ℝ) * q.1.conjTranspose) / 2
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp (hS.image hF).isBounded
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro q hq b a
  have heq : Matrix.trace (q.1 * mixedCovariance q.2 b * q.1.conjTranspose) -
      Matrix.trace (q.1 * mixedCovariance q.2 a * q.1.conjTranspose) = F q * (b - a) := by
    simp only [mixedCovariance, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, F]
    ring
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hD _ ⟨q, hq, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)

/-- A compact family of loss/covariance pairs has uniform linear control in the share. -/
theorem mixedLoss_share_bound {p : ℕ}
    {S : Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ q ∈ S, ∀ b a : ℝ,
      |Matrix.trace (q.1 * mixedCovariance q.2 b) -
        Matrix.trace (q.1 * mixedCovariance q.2 a)| ≤ D*|b-a| := by
  let F := fun q : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ =>
    Matrix.trace (q.1*q.2)-Matrix.trace q.1/2
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨D,hD⟩ := isBounded_iff_forall_norm_le.mp (hS.image hF).isBounded
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro q hq b a
  have he : Matrix.trace (q.1*mixedCovariance q.2 b)-Matrix.trace (q.1*mixedCovariance q.2 a) = F q*(b-a) := by
    simp only [mixedCovariance, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, F]
    ring
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hD _ ⟨q,hq,rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)

namespace DQMDensityModel.NearOptimalChart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}
    (c : M.NearOptimalChart K W hβ η)

/-- All moving inverse/loss matrices and actual covariance matrices lie in one
compact set, giving a single share-error coefficient on the source closure. -/
theorem covarianceTrace_share_bound (R : E p →L[ℝ] E p) :
    ∃ D ≥ 0, ∀ θ : U, θ.val ∈ closure c.geometry.source → ∀ b a : ℝ,
      |Matrix.trace (operatorMatrix p (R.comp (c.linearization θ)) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) b *
          (operatorMatrix p (R.comp (c.linearization θ))).conjTranspose) -
        Matrix.trace (operatorMatrix p (R.comp (c.linearization θ)) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) a *
          (operatorMatrix p (R.comp (c.linearization θ))).conjTranspose)| ≤ D * |b - a| := by
  obtain ⟨C, hC, hc⟩ := c.exists_linearization_norm_bound
  let F := fun B : E p →L[ℝ] E p => operatorMatrix p (R.comp B)
  have hF : Continuous F := by unfold F; fun_prop
  let V := ‖(1 / 4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)‖
  have hS := ((isCompact_closedBall (0 : E p →L[ℝ] E p) C).image hF).prod
    (isCompact_closedBall (0 : Matrix (Fin p) (Fin p) ℝ) V)
  obtain ⟨D, hD, hd⟩ := mixedTrace_share_bound hS
  refine ⟨D, hD, ?_⟩
  intro θ hθ b a
  apply hd (F (c.linearization θ), statisticCovarianceMatrix c.statistic
    (μ.withDensity (fun x => M.density θ.val x)))
  constructor
  · exact ⟨c.linearization θ, by simpa using hc θ hθ, rfl⟩
  · simpa [V] using M.statisticCovarianceMatrix_norm_le θ c.statistic
/-- Weighted risk converges uniformly to the covariance trace at the limiting
share, on the whole chart source closure and for arbitrary resource sequences. -/
theorem output_risk_limit_uniform (R : E p →L[ℝ] E p)
    (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ) (T n)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ y, ‖R (c.geometry.readout y - θ.val)‖ ^ 2
          ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
            (empiricalMean_measurable c.statistic (m n)) (Real.toNNReal ((2 * T n)⁻¹)))
            (μ.withDensity (fun x => M.density θ.val x))) / commonVarianceScale (m n : ℝ) (T n) -
        Matrix.trace (operatorMatrix p (R.comp (c.linearization θ)) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) β *
          (operatorMatrix p (R.comp (c.linearization θ))).conjTranspose)| < ε := by
  obtain ⟨D, hD, hbound⟩ := c.covarianceTrace_share_bound R
  have ht : Tendsto (fun n => D * |samplingShare (m n : ℝ) (T n) - β|) atTop (𝓝 0) := by
    simpa using ((hb.sub_const β).abs).const_mul D
  intro ε hε
  filter_upwards [c.output_risk_trace_uniform R m T hm hT hs (ε / 2) (half_pos hε),
    ht.eventually (eventually_lt_nhds (half_pos hε))] with n hn htn
  intro θ hθ
  have h₁ := hn θ hθ
  have h₂ := (hbound θ hθ (samplingShare (m n : ℝ) (T n)) β).trans_lt htn
  exact (abs_sub_le _ _ _).trans_lt (by simpa only [add_halves] using add_lt_add h₁ h₂)
end DQMDensityModel.NearOptimalChart
end FormalDP
end

end

section

/-! Actual fixed-chart PSD risk on the whole compact chart, uniformly in the
parameter and in every sampling-dominance regime. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace FormalDP.DQMDensityModel.NearOptimalChart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}
    (c : M.NearOptimalChart K W hβ η)

/-- The actual calibrated estimator's PSD quadratic risk converges uniformly to
its moving-center inverse covariance risk, including singular loss matrices. -/
theorem quadraticRisk_uniform (L : E p →L[ℝ] E p) (hL : PositiveSemidefinite L)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(quadraticRisk (c.estimator (m n) (ρ n))
          (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (m n)) L θ.val).toReal /
        commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2) -
        M.statisticInverseRisk c.statistic (operatorMatrix p L) β θ| < ε := by
  obtain ⟨R, rfl⟩ := positiveSemidefinite_exists_gram hL
  have hT : ∀ᶠ n in atTop, 0 < ((m n : ℝ) * Real.sqrt (ρ n)) ^ 2 := by
    filter_upwards [hm, hρ] with n hn hρn
    positivity
  have ht := c.output_risk_limit_uniform R m
    (fun n => ((m n : ℝ) * Real.sqrt (ρ n)) ^ 2) hm hT hs hb
  intro ε hε
  filter_upwards [ht ε hε] with n hn
  intro θ hθ
  have he : (quadraticRisk (c.estimator (m n) (ρ n))
      (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (m n)) (gram R) θ.val).toReal =
      ∫ y, ‖R (c.geometry.readout y - θ.val)‖ ^ 2 ∂iidOutputLaw
        (gaussianEmpiricalMean c.statistic (m n) (ρ n))
        (μ.withDensity (fun x => M.density θ.val x)) := by
    rw [estimator, gaussianEstimator_quadraticRisk_eq _ _ _ c.readout_properties.1
      c.readout_properties.1.continuous.measurable R θ.val,
      ENNReal.toReal_ofReal (integral_nonneg (fun y => sq_nonneg _))]
  rw [he]
  simpa only [gaussianEmpiricalMean, one_div, trace_lossFactor_covariance,
    linearization, ContinuousLinearEquiv.apply_symm_apply, statisticInverseRisk] using hn θ hθ
/-- Near-optimal charts yield the actual good-chart risk bound, uniformly in
all source-closure centers in K. The compact efficiency lower bound converts
absolute risk error into relative error. -/
theorem nearOptimal_risk_uniform (L : E p →L[ℝ] E p) (hL : PositiveSemidefinite L)
    (hLW : operatorMatrix p L = W) (hη : 0 ≤ η)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : ∀ θ : U, θ.val ∈ K → C₀ ≤ (unifiedEfficiencyConstant (M.score θ) W hβ).toReal)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U,
      θ.val ∈ closure c.geometry.source ∩ K →
      (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw (c.estimator (m n) (ρ n))
        (μ.withDensity (fun x => M.density θ.val x))) ≤
        ENNReal.ofReal (commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2) *
          (unifiedEfficiencyConstant (M.score θ) W hβ).toReal * (1 + η + ε)) := by
  intro ε hε
  filter_upwards [hm, hρ, c.quadraticRisk_uniform L hL m ρ hm hρ hs hb (ε * C₀)
    (mul_pos hε hC₀)] with n hmn hρn hn
  intro θ hθ
  let C := (unifiedEfficiencyConstant (M.score θ) W hβ).toReal
  let s := commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)
  have hCp : 0 < C := hC₀.trans_le (hC θ hθ.2)
  have hsp : 0 < s := by dsimp [s, commonVarianceScale]; positivity
  let risk := quadraticRisk (c.estimator (m n) (ρ n))
    (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (m n)) L θ.val
  have hfin : risk ≠ ⊤ := gaussianEstimator_quadraticRisk_ne_top c.statistic (m n) (ρ n)
    c.readout_properties.1 c.readout_properties.1.continuous.measurable L hL θ.val
  have he := hn θ hθ.1
  rw [hLW] at he
  have hc := (div_le_iff₀ hCp).mp (c.relative_risk_le θ hθ)
  have hupper : risk.toReal / s ≤ C * (1 + η + ε) := by
    have he' := (abs_lt.mp he).2
    have hCε := mul_le_mul_of_nonneg_left (hC θ hθ.2) hε.le
    dsimp [risk, s, C] at *
    nlinarith
  rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_quadraticLoss L θ.val)]
  change risk ≤ ENNReal.ofReal (s * C * (1 + η + ε))
  apply (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hh := (div_le_iff₀ hsp).mp hupper
  nlinarith
end FormalDP.DQMDensityModel.NearOptimalChart

namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p J : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- One eventual threshold gives the good-chart risk bound for the entire
finite family. No parameter-dependent or chart-dependent threshold remains. -/
theorem finite_nearOptimal_chart_risk_uniform
    (c : Fin J → M.NearOptimalChart K W hβ η)
    (L : E p →L[ℝ] E p) (hL : PositiveSemidefinite L) (hLW : operatorMatrix p L = W)
    (hη : 0 ≤ η) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : ∀ θ : U, θ.val ∈ K → C₀ ≤ (unifiedEfficiencyConstant (M.score θ) W hβ).toReal)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ∀ θ : U,
      θ.val ∈ closure (c i).geometry.source ∩ K →
      (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw ((c i).estimator (m n) (ρ n))
        (μ.withDensity (fun x => M.density θ.val x))) ≤
        ENNReal.ofReal (commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2) *
          (unifiedEfficiencyConstant (M.score θ) W hβ).toReal * (1 + η + ε)) := by
  intro ε hε
  exact Filter.eventually_all.mpr (fun i =>
    (c i).nearOptimal_risk_uniform L hL hLW hη hC₀ hC m ρ hm hρ hs hb ε hε)
end FormalDP.DQMDensityModel
end

end

section

/-! Transfer fixed-chart risks from the second-stage scale to the total scale,
then use the actual two-stage risk theorem. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP

/-- Asymptotically equal variance scales preserve uniform relative risk bounds.
The varying efficiency denominator does not require an upper bound. -/
theorem uniform_risk_scale_transfer {Θ : Type*} (A : Set Θ)
    (risk : ℕ → Θ → ℝ≥0∞) (C : Θ → ℝ) (s₂ s : ℕ → ℝ)
    (hC : ∀ θ ∈ A, 0 ≤ C θ) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hratio : Tendsto (fun n => s₂ n / s n) atTop (𝓝 1)) {a : ℝ}
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ A,
      risk n θ ≤ ENNReal.ofReal (s₂ n * C θ * (a + ε))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ A,
      risk n θ ≤ ENNReal.ofReal (s n * C θ * (a + ε)) := by
  intro ε hε
  have ht : Tendsto (fun n => (s₂ n / s n) * (a + ε / 2)) atTop (𝓝 (a + ε / 2)) := by
    simpa using hratio.mul_const (a + ε / 2)
  filter_upwards [hs, hbound (ε / 2) (half_pos hε),
    ht.eventually (eventually_lt_nhds (by linarith : a + ε / 2 < a + ε))] with n hn hb ht
  intro θ hθ
  apply (hb θ hθ).trans (ENNReal.ofReal_le_ofReal _)
  have hh : s₂ n * (a + ε / 2) < s n * (a + ε) := by
    rw [div_mul_eq_mul_div] at ht
    have he := (div_lt_iff₀ hn).mp ht
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hh.le (hC θ hθ)
  nlinarith

namespace DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p J : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- Actual good-chart risk on the total-resource scale, uniformly across the
finite family and all relevant parameter centers. -/
theorem finite_chart_risk_total_scale
    (c : Fin J → M.NearOptimalChart K W hβ η)
    (L : E p →L[ℝ] E p) (hL : PositiveSemidefinite L) (hLW : operatorMatrix p L = W)
    (hη : 0 ≤ η) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : ∀ θ : U, θ.val ∈ K → C₀ ≤ (unifiedEfficiencyConstant (M.score θ) W hβ).toReal)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : ∀ᶠ n in atTop, 0 < s n)
    (hs₂ : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β))
    (hratio : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2) / s n) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ∀ θ : U,
      θ.val ∈ closure (c i).geometry.source ∩ K →
      (∫⁻ y, quadraticLoss L θ.val y ∂iidOutputLaw ((c i).estimator (m n) (ρ n))
        (μ.withDensity (fun x => M.density θ.val x))) ≤
        ENNReal.ofReal (s n * (unifiedEfficiencyConstant (M.score θ) W hβ).toReal * (1 + η + ε)) := by
  let A : Set (Fin J × U) := {q | q.2.val ∈ closure (c q.1).geometry.source ∩ K}
  have hh := uniform_risk_scale_transfer A
    (fun n q => ∫⁻ y, quadraticLoss L q.2.val y ∂iidOutputLaw ((c q.1).estimator (m n) (ρ n))
      (μ.withDensity (fun x => M.density q.2.val x)))
    (fun q => (unifiedEfficiencyConstant (M.score q.2) W hβ).toReal)
    (fun n => commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) s
    (fun _ _ => ENNReal.toReal_nonneg) hs hratio (by
      intro ε hε
      filter_upwards [finite_nearOptimal_chart_risk_uniform c L hL hLW hη hC₀ hC m ρ hm hρ hs₂ hb ε hε]
        with n hn
      exact fun q hq => hn q.1 q.2 hq)
  intro ε hε
  filter_upwards [hh ε hε] with n hn
  exact fun i θ hθ => hn (i, θ) hθ

/-- The good-chart assumption has been discharged: only the actual preliminary
localization rate and resource limits remain for the two-stage upper bound. -/
theorem nearOptimal_twoStage_relativeRisk_limsup
    (hK : IsCompact K) (c : Fin J → M.NearOptimalChart K W hβ η)
    (n₁ n₂ : ℕ → ℕ) (M₀ : ∀ n, Mechanism X K (n₁ n)) (ρ₂ : ℕ → ℝ)
    (j : K → Fin J) (hj : Measurable j) (r : ℝ)
    (hloc : ∀ θ ∈ K, ∀ t : K, dist θ t.val ≤ r → θ ∈ (c (j t)).geometry.source)
    (L : E p →L[ℝ] E p) (hL : PositiveSemidefinite L) (hLW : operatorMatrix p L = W)
    (hη : 0 ≤ η) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : ∀ θ : U, θ.val ∈ K → C₀ ≤ (unifiedEfficiencyConstant (M.score θ) W hβ).toReal)
    (s : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hm : ∀ᶠ n in atTop, 0 < n₂ n) (hρ : ∀ᶠ n in atTop, 0 < ρ₂ n)
    (hs₂ : Tendsto (fun n => commonVarianceScale (n₂ n : ℝ)
      (((n₂ n : ℝ) * Real.sqrt (ρ₂ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (n₂ n : ℝ)
      (((n₂ n : ℝ) * Real.sqrt (ρ₂ n)) ^ 2)) atTop (𝓝 β))
    (hratio : Tendsto (fun n => commonVarianceScale (n₂ n : ℝ)
      (((n₂ n : ℝ) * Real.sqrt (ρ₂ n)) ^ 2) / s n) atTop (𝓝 1))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ K →
      (iidOutputLaw (M₀ n) (μ.withDensity (fun x => M.density θ.val x))
        {t : K | r < dist θ.val t.val}).toReal / s n < ε) :
    limsup (fun n => ⨆ θ : {θ : U | θ.val ∈ K},
      ENNReal.ofReal ((s n * (unifiedEfficiencyConstant (M.score θ.val) W hβ).toReal)⁻¹) *
        (∫⁻ y, quadraticLoss L θ.val.val y ∂iidOutputLaw
          (twoStageChartEstimator (n₂ := n₂ n) (M₀ n) c (ρ₂ n) j hj)
          (μ.withDensity (fun x => M.density θ.val.val x)))) atTop ≤ ENNReal.ofReal (1 + η) := by
  apply twoStageChartEstimator_relativeRisk_limsup hK c n₁ n₂ M₀ ρ₂ j hj r hloc L s
    (fun θ => (unifiedEfficiencyConstant (M.score θ) W hβ).toReal) hC₀ hC (by linarith) hs
  · intro ε hε
    filter_upwards [finite_chart_risk_total_scale c L hL hLW hη hC₀ hC n₂ ρ₂ s hm hρ hs hs₂ hb hratio ε hε]
      with n hn
    intro θ hθ i hi
    exact hn i θ ⟨subset_closure hi, hθ⟩
  · exact htail
end DQMDensityModel
end FormalDP
end

end
