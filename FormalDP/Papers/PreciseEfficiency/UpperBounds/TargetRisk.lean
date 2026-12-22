import FormalDP.Papers.PreciseEfficiency.UpperBounds.UniformRisk
import FormalDP.Papers.PreciseEfficiency.UpperBounds.Localization.TargetCharts

/-! # Uniform risk for differentiable target readouts
Fixed-chart actual Gaussian output risks and their derivative pullback formula.
Variable-weight chart selection and the final compact minimax assembly are separate. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal Matrix.Norms.Elementwise
namespace FormalDP.DQMDensityModel.NearOptimalChart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K : Set (E p)}
    {W : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}
    (c : M.NearOptimalChart K W hβ η)

/-- The same actual iid/Gaussian release admits a uniform mean-square target expansion
for arbitrary target dimension and C¹ regularity on the chart domain. -/
theorem target_releaseNoise_meanSquare_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ U) (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ z, ‖c.geometry.targetReadout ψ (M.statisticMeanMap c.statistic θ.val + z) - ψ θ.val -
        fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val) z‖ ^ 2
        ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) /
          s n < ε := by
  have hg := c.mean_contDiffOn.continuousOn.mono c.geometry.closure_subset
  obtain ⟨L,hL,_,_,hleft⟩ := c.geometry.targetReadout_properties hψ
  obtain ⟨C,hC,hB⟩ := c.geometry.targetReadout_derivative_bound hg hψ
  obtain ⟨C₂, C₄, hC₂, hC₄, hb⟩ := centeredReleaseLaw_second_fourth_moments (X := X) (p := p)
  have hp : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hm, hscale] with n hn hns
    have hn' : 0 < (m n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    exact (add_pos_of_pos_of_nonneg hn' (NNReal.coe_nonneg _)).trans_le hns
  apply uniform_meanSquare_of_moment_bounds {θ : U | θ.val ∈ closure c.geometry.source}
    hL (fun θ => M.statisticMeanMap c.statistic θ.val) (fun θ => ψ θ.val)
    (fun θ => fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val))
    (fun θ hθ => hleft θ.val hθ) hC (fun θ hθ => hB θ.val hθ)
    (fun _ he => by
      obtain ⟨r,hr,hrem⟩ := c.geometry.targetReadout_uniform_remainder hg hψ he
      exact ⟨r,hr,fun θ hθ => hrem θ.val hθ⟩)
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

/-- The target expansion under the actual Gaussian released output law. -/
theorem target_output_meanSquare_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ U) (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ y, ‖c.geometry.targetReadout ψ y - ψ θ.val -
        fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)
          (y - M.statisticMeanMap c.statistic θ.val)‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
          (empiricalMean_measurable c.statistic (m n)) (v n))
          (μ.withDensity (fun x => M.density θ.val x))) / s n < ε := by
  intro ε hε
  have hc := (c.geometry.targetReadout_properties hψ).choose_spec.1.continuous
  filter_upwards [c.target_releaseNoise_meanSquare_uniform ψ hψ m v s hm hs hscale ε hε] with n hn
  intro θ hθ
  have he := hn θ hθ
  rw [centeredReleaseLaw_eq_centered_output, integral_map (by fun_prop) (by fun_prop)] at he
  simpa only [statisticMeanMap, add_sub_cancel] using he

theorem target_releaseNoise_readout_memLp {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ U) (θ : U) (m : ℕ) (v : ℝ≥0) :
    MemLp (fun z => c.geometry.targetReadout ψ (M.statisticMeanMap c.statistic θ.val + z) - ψ θ.val) 2
      (centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v) := by
  let ν := centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v
  have hz : MemLp (fun z : E p => z) 2 ν := centeredReleaseLaw_memLp c.statistic m v 2 (by norm_num)
  have hmean : MemLp (fun _ : E p => M.statisticMeanMap c.statistic θ.val) 2 ν := memLp_const _
  have hshift : MemLp (fun z => M.statisticMeanMap c.statistic θ.val + z) 2 ν := hmean.add hz
  have hread := lipschitz_memLp_two (c.geometry.targetReadout_properties hψ).choose_spec.1 _ hshift
  have hθ : MemLp (fun _ : E p => ψ θ.val) 2 ν := memLp_const _
  exact hread.sub hθ

/-- A single finite constant bounds normalized moving linearization risk. -/
theorem target_releaseNoise_linear_risk_bound {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ U) (R : E d →L[ℝ] E d) :
    ∃ D ≥ 0, ∀ (m : ℕ), 0 < m → ∀ (v : ℝ≥0) (s : ℝ), 0 < s →
      (m : ℝ)⁻¹ + v ≤ s → ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ z, ‖R ((fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)) z)‖ ^ 2
        ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v) / s ≤ D := by
  obtain ⟨C, hC, hc⟩ := c.geometry.targetReadout_derivative_bound
    (c.mean_contDiffOn.continuousOn.mono c.geometry.closure_subset) hψ
  obtain ⟨C₂, C₄, hC₂, _, hmoment⟩ := centeredReleaseLaw_second_fourth_moments (X := X) (p := p)
  refine ⟨‖R‖ ^ 2 * C ^ 2 * C₂, by positivity, ?_⟩
  intro m hm v s hs hscale θ hθ
  let ν := centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v
  have hz : MemLp (fun z : E p => z) 2 ν := centeredReleaseLaw_memLp c.statistic m v 2 (by norm_num)
  have hg := hz.continuousLinearMap_comp ((fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))
  have h₁ := integral_norm_linearMap_sq_le (fun z => (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)) z) hg R
  have h₂ := integral_norm_linearMap_sq_le (fun z : E p => z) hz ((fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))
  have h₃ := (hmoment _ (M.probability θ) c.statistic m hm v).1.trans
    (mul_le_mul_of_nonneg_left hscale hC₂)
  have hb := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hc θ.val hθ))
    (integral_nonneg (fun z : E p => sq_nonneg ‖z‖) (μ := ν))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg C)
  have h₅ := mul_le_mul_of_nonneg_left (h₂.trans (hb.trans h₄)) (sq_nonneg ‖R‖)
  apply (div_le_iff₀ hs).mpr
  nlinarith [h₁.trans h₅]

/-- Actual fixed-chart weighted risk is uniformly approximated by its moving
linearization risk, at every vanishing dominating scale. -/
theorem target_releaseNoise_risk_approximation_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ U) (R : E d →L[ℝ] E d)
    (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ z, ‖R (c.geometry.targetReadout ψ (M.statisticMeanMap c.statistic θ.val + z) - ψ θ.val)‖ ^ 2
          ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) / s n -
        (∫ z, ‖R ((fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)) z)‖ ^ 2
          ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) / s n| < ε := by
  let ν := fun n (θ : U) => centeredReleaseLaw c.statistic
    (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)
  let f := fun (θ : U) z => c.geometry.targetReadout ψ (M.statisticMeanMap c.statistic θ.val + z) - ψ θ.val
  let g := fun (θ : U) z => (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)) z
  have hz (n) (θ : U) : MemLp (fun z : E p => z) 2 (ν n θ) :=
    centeredReleaseLaw_memLp c.statistic (m n) (v n) 2 (by norm_num)
  have hf (n) (θ : U) : MemLp (f θ) 2 (ν n θ) :=
    c.target_releaseNoise_readout_memLp ψ hψ θ (m n) (v n)
  have hg (n) (θ : U) : MemLp (g θ) 2 (ν n θ) := (hz n θ).continuousLinearMap_comp _
  have hp : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hm, hscale] with n hn hsn
    have hn' : 0 < (m n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    exact (add_pos_of_pos_of_nonneg hn' (NNReal.coe_nonneg _)).trans_le hsn
  obtain ⟨D, hD, hb⟩ := c.target_releaseNoise_linear_risk_bound ψ hψ R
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
    (c.target_releaseNoise_meanSquare_uniform ψ hψ m v s hm hs hscale)
  simpa only [map_sub] using hh

/-- Exact target covariance trace uniformly approximates actual released-output risk. -/
theorem target_output_risk_trace_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ U) (R : E d →L[ℝ] E d)
    (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ y, ‖R (c.geometry.targetReadout ψ y - ψ θ.val)‖ ^ 2
          ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
            (empiricalMean_measurable c.statistic (m n)) (Real.toNNReal ((2 * T n)⁻¹)))
            (μ.withDensity (fun x => M.density θ.val x))) / commonVarianceScale (m n : ℝ) (T n) -
        Matrix.trace (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val))) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) (samplingShare (m n : ℝ) (T n)) *
          (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))).transpose)| < ε := by
  have hscale : ∀ᶠ n in atTop,
      (m n : ℝ)⁻¹ + (Real.toNNReal ((2 * T n)⁻¹) : ℝ) ≤ commonVarianceScale (m n : ℝ) (T n) := by
    filter_upwards [hT] with n hn
    dsimp [commonVarianceScale]
    rw [max_eq_left (by positivity : 0 ≤ (2 * T n)⁻¹)]
    exact add_le_add le_rfl ((inv_le_inv₀ (by positivity : 0 < 2 * T n) hn).mpr (by linarith))
  intro ε hε
  filter_upwards [hm, hT, c.target_releaseNoise_risk_approximation_uniform ψ hψ R m
    (fun n => Real.toNNReal ((2 * T n)⁻¹))
    (fun n => commonVarianceScale (m n : ℝ) (T n)) hm hs hscale ε hε] with n hmn hTn hn
  intro θ hθ
  have he := hn θ hθ
  have hlin := centeredReleaseLaw_rectangular_linearRisk_normalization (P := μ.withDensity (fun x => M.density θ.val x))
    c.statistic hmn hTn (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))
  simp only [ContinuousLinearMap.comp_apply] at hlin
  rw [hlin] at he
  have hc := (c.geometry.targetReadout_properties hψ).choose_spec.1.continuous
  rw [centeredReleaseLaw_eq_centered_output, integral_map (by fun_prop) (by fun_prop)] at he
  simpa only [statisticMeanMap, add_sub_cancel] using he

/-- Actual target risk is approximated by the original statistic inverse risk
under the derivative pullback weight, with the current sampling share. -/
theorem target_output_inverseRisk_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ U) (R : E d →L[ℝ] E d)
    (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ y, ‖R (c.geometry.targetReadout ψ y - ψ θ.val)‖ ^ 2
          ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
            (empiricalMean_measurable c.statistic (m n)) (Real.toNNReal ((2 * T n)⁻¹)))
            (μ.withDensity (fun x => M.density θ.val x))) / commonVarianceScale (m n : ℝ) (T n) -
        M.statisticInverseRisk c.statistic
          (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) (gram R)))
          (samplingShare (m n : ℝ) (T n)) θ| < ε := by
  intro ε hε
  filter_upwards [c.target_output_risk_trace_uniform ψ hψ R m T hm hT hs ε hε] with n hn
  intro θ hθ
  have hdψ : HasFDerivAt ψ (fderiv ℝ ψ θ.val) (c.geometry.inverse (M.statisticMeanMap c.statistic θ.val)) := by
    rw [c.geometry.left_inverse θ.val hθ]
    exact (hψ.contDiffAt (M.open_domain.mem_nhds θ.property)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hd := hdψ.comp (M.statisticMeanMap c.statistic θ.val) (c.inverse_hasFDerivAt θ hθ)
  have hh := hn θ hθ
  rw [hd.fderiv, target_trace_eq_pullback] at hh
  simpa only [ContinuousLinearEquiv.apply_symm_apply, statisticInverseRisk,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hh

end FormalDP.DQMDensityModel.NearOptimalChart
end

/-! The same risk chain for the actual varying-weight charts inside N. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal Matrix.Norms.Elementwise
namespace FormalDP.DQMDensityModel.VaryingWeightChart
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K N : Set (E p)}
    {W : U → Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}
    (c : M.VaryingWeightChart K W N hβ η)

/-- The same actual iid/Gaussian release admits a uniform mean-square target expansion
for arbitrary target dimension and C¹ regularity on the chart domain. -/
theorem target_releaseNoise_meanSquare_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ N) (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ z, ‖c.geometry.targetReadout ψ (M.statisticMeanMap c.statistic θ.val + z) - ψ θ.val -
        fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val) z‖ ^ 2
        ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) /
          s n < ε := by
  have hg := c.mean_contDiffOn.continuousOn.mono (c.geometry.closure_subset.trans inter_subset_left)
  obtain ⟨L,hL,_,_,hleft⟩ := c.geometry.targetReadout_properties (hψ.mono inter_subset_right)
  obtain ⟨C,hC,hB⟩ := c.geometry.targetReadout_derivative_bound hg (hψ.mono inter_subset_right)
  obtain ⟨C₂, C₄, hC₂, hC₄, hb⟩ := centeredReleaseLaw_second_fourth_moments (X := X) (p := p)
  have hp : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hm, hscale] with n hn hns
    have hn' : 0 < (m n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    exact (add_pos_of_pos_of_nonneg hn' (NNReal.coe_nonneg _)).trans_le hns
  apply uniform_meanSquare_of_moment_bounds {θ : U | θ.val ∈ closure c.geometry.source}
    hL (fun θ => M.statisticMeanMap c.statistic θ.val) (fun θ => ψ θ.val)
    (fun θ => fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val))
    (fun θ hθ => hleft θ.val hθ) hC (fun θ hθ => hB θ.val hθ)
    (fun _ he => by
      obtain ⟨r,hr,hrem⟩ := c.geometry.targetReadout_uniform_remainder hg (hψ.mono inter_subset_right) he
      exact ⟨r,hr,fun θ hθ => hrem θ.val hθ⟩)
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

/-- The target expansion under the actual Gaussian released output law. -/
theorem target_output_meanSquare_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ N) (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ y, ‖c.geometry.targetReadout ψ y - ψ θ.val -
        fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)
          (y - M.statisticMeanMap c.statistic θ.val)‖ ^ 2
        ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
          (empiricalMean_measurable c.statistic (m n)) (v n))
          (μ.withDensity (fun x => M.density θ.val x))) / s n < ε := by
  intro ε hε
  have hc := (c.geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.1.continuous
  filter_upwards [c.target_releaseNoise_meanSquare_uniform ψ hψ m v s hm hs hscale ε hε] with n hn
  intro θ hθ
  have he := hn θ hθ
  rw [centeredReleaseLaw_eq_centered_output, integral_map (by fun_prop) (by fun_prop)] at he
  simpa only [statisticMeanMap, add_sub_cancel] using he

theorem target_releaseNoise_readout_memLp {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ N) (θ : U) (m : ℕ) (v : ℝ≥0) :
    MemLp (fun z => c.geometry.targetReadout ψ (M.statisticMeanMap c.statistic θ.val + z) - ψ θ.val) 2
      (centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v) := by
  let ν := centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v
  have hz : MemLp (fun z : E p => z) 2 ν := centeredReleaseLaw_memLp c.statistic m v 2 (by norm_num)
  have hmean : MemLp (fun _ : E p => M.statisticMeanMap c.statistic θ.val) 2 ν := memLp_const _
  have hshift : MemLp (fun z => M.statisticMeanMap c.statistic θ.val + z) 2 ν := hmean.add hz
  have hread := lipschitz_memLp_two (c.geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.1 _ hshift
  have hθ : MemLp (fun _ : E p => ψ θ.val) 2 ν := memLp_const _
  exact hread.sub hθ

/-- A single finite constant bounds normalized moving linearization risk. -/
theorem target_releaseNoise_linear_risk_bound {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ N) (R : E d →L[ℝ] E d) :
    ∃ D ≥ 0, ∀ (m : ℕ), 0 < m → ∀ (v : ℝ≥0) (s : ℝ), 0 < s →
      (m : ℝ)⁻¹ + v ≤ s → ∀ θ : U, θ.val ∈ closure c.geometry.source →
      (∫ z, ‖R ((fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)) z)‖ ^ 2
        ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v) / s ≤ D := by
  obtain ⟨C, hC, hc⟩ := c.geometry.targetReadout_derivative_bound
    (c.mean_contDiffOn.continuousOn.mono (c.geometry.closure_subset.trans inter_subset_left)) (hψ.mono inter_subset_right)
  obtain ⟨C₂, C₄, hC₂, _, hmoment⟩ := centeredReleaseLaw_second_fourth_moments (X := X) (p := p)
  refine ⟨‖R‖ ^ 2 * C ^ 2 * C₂, by positivity, ?_⟩
  intro m hm v s hs hscale θ hθ
  let ν := centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) m v
  have hz : MemLp (fun z : E p => z) 2 ν := centeredReleaseLaw_memLp c.statistic m v 2 (by norm_num)
  have hg := hz.continuousLinearMap_comp ((fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))
  have h₁ := integral_norm_linearMap_sq_le (fun z => (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)) z) hg R
  have h₂ := integral_norm_linearMap_sq_le (fun z : E p => z) hz ((fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))
  have h₃ := (hmoment _ (M.probability θ) c.statistic m hm v).1.trans
    (mul_le_mul_of_nonneg_left hscale hC₂)
  have hb := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hc θ.val hθ))
    (integral_nonneg (fun z : E p => sq_nonneg ‖z‖) (μ := ν))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg C)
  have h₅ := mul_le_mul_of_nonneg_left (h₂.trans (hb.trans h₄)) (sq_nonneg ‖R‖)
  apply (div_le_iff₀ hs).mpr
  nlinarith [h₁.trans h₅]

/-- Actual fixed-chart weighted risk is uniformly approximated by its moving
linearization risk, at every vanishing dominating scale. -/
theorem target_releaseNoise_risk_approximation_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ N) (R : E d →L[ℝ] E d)
    (m : ℕ → ℕ) (v : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hs : Tendsto s atTop (𝓝 0))
    (hscale : ∀ᶠ n in atTop, (m n : ℝ)⁻¹ + v n ≤ s n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ z, ‖R (c.geometry.targetReadout ψ (M.statisticMeanMap c.statistic θ.val + z) - ψ θ.val)‖ ^ 2
          ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) / s n -
        (∫ z, ‖R ((fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)) z)‖ ^ 2
          ∂centeredReleaseLaw c.statistic (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)) / s n| < ε := by
  let ν := fun n (θ : U) => centeredReleaseLaw c.statistic
    (μ.withDensity (fun x => M.density θ.val x)) (m n) (v n)
  let f := fun (θ : U) z => c.geometry.targetReadout ψ (M.statisticMeanMap c.statistic θ.val + z) - ψ θ.val
  let g := fun (θ : U) z => (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)) z
  have hz (n) (θ : U) : MemLp (fun z : E p => z) 2 (ν n θ) :=
    centeredReleaseLaw_memLp c.statistic (m n) (v n) 2 (by norm_num)
  have hf (n) (θ : U) : MemLp (f θ) 2 (ν n θ) :=
    c.target_releaseNoise_readout_memLp ψ hψ θ (m n) (v n)
  have hg (n) (θ : U) : MemLp (g θ) 2 (ν n θ) := (hz n θ).continuousLinearMap_comp _
  have hp : ∀ᶠ n in atTop, 0 < s n := by
    filter_upwards [hm, hscale] with n hn hsn
    have hn' : 0 < (m n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
    exact (add_pos_of_pos_of_nonneg hn' (NNReal.coe_nonneg _)).trans_le hsn
  obtain ⟨D, hD, hb⟩ := c.target_releaseNoise_linear_risk_bound ψ hψ R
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
    (c.target_releaseNoise_meanSquare_uniform ψ hψ m v s hm hs hscale)
  simpa only [map_sub] using hh

/-- Exact target covariance trace uniformly approximates actual released-output risk. -/
theorem target_output_risk_trace_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ N) (R : E d →L[ℝ] E d)
    (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ y, ‖R (c.geometry.targetReadout ψ y - ψ θ.val)‖ ^ 2
          ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
            (empiricalMean_measurable c.statistic (m n)) (Real.toNNReal ((2 * T n)⁻¹)))
            (μ.withDensity (fun x => M.density θ.val x))) / commonVarianceScale (m n : ℝ) (T n) -
        Matrix.trace (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val))) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) (samplingShare (m n : ℝ) (T n)) *
          (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))).transpose)| < ε := by
  have hscale : ∀ᶠ n in atTop,
      (m n : ℝ)⁻¹ + (Real.toNNReal ((2 * T n)⁻¹) : ℝ) ≤ commonVarianceScale (m n : ℝ) (T n) := by
    filter_upwards [hT] with n hn
    dsimp [commonVarianceScale]
    rw [max_eq_left (by positivity : 0 ≤ (2 * T n)⁻¹)]
    exact add_le_add le_rfl ((inv_le_inv₀ (by positivity : 0 < 2 * T n) hn).mpr (by linarith))
  intro ε hε
  filter_upwards [hm, hT, c.target_releaseNoise_risk_approximation_uniform ψ hψ R m
    (fun n => Real.toNNReal ((2 * T n)⁻¹))
    (fun n => commonVarianceScale (m n : ℝ) (T n)) hm hs hscale ε hε] with n hmn hTn hn
  intro θ hθ
  have he := hn θ hθ
  have hlin := centeredReleaseLaw_rectangular_linearRisk_normalization (P := μ.withDensity (fun x => M.density θ.val x))
    c.statistic hmn hTn (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))
  simp only [ContinuousLinearMap.comp_apply] at hlin
  rw [hlin] at he
  have hc := (c.geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.1.continuous
  rw [centeredReleaseLaw_eq_centered_output, integral_map (by fun_prop) (by fun_prop)] at he
  simpa only [statisticMeanMap, add_sub_cancel] using he

/-- Actual target risk is approximated by the original statistic inverse risk
under the derivative pullback weight, with the current sampling share. -/
theorem target_output_inverseRisk_uniform {d : ℕ} (ψ : E p → E d) (hN : IsOpen N)
    (hψ : ContDiffOn ℝ 1 ψ N) (R : E d →L[ℝ] E d)
    (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ y, ‖R (c.geometry.targetReadout ψ y - ψ θ.val)‖ ^ 2
          ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
            (empiricalMean_measurable c.statistic (m n)) (Real.toNNReal ((2 * T n)⁻¹)))
            (μ.withDensity (fun x => M.density θ.val x))) / commonVarianceScale (m n : ℝ) (T n) -
        M.statisticInverseRisk c.statistic
          (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) (gram R)))
          (samplingShare (m n : ℝ) (T n)) θ| < ε := by
  intro ε hε
  filter_upwards [c.target_output_risk_trace_uniform ψ hψ R m T hm hT hs ε hε] with n hn
  intro θ hθ
  have hdψ : HasFDerivAt ψ (fderiv ℝ ψ θ.val) (c.geometry.inverse (M.statisticMeanMap c.statistic θ.val)) := by
    rw [c.geometry.left_inverse θ.val hθ]
    exact (hψ.contDiffAt (hN.mem_nhds (c.geometry.closure_subset hθ).2)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hd := hdψ.comp (M.statisticMeanMap c.statistic θ.val) (c.inverse_hasFDerivAt θ hθ)
  have hh := hn θ hθ
  rw [hd.fderiv, target_trace_eq_pullback] at hh
  simpa only [ContinuousLinearEquiv.apply_symm_apply, statisticInverseRisk,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hh

theorem target_covarianceTrace_share_bound {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ N) (R : E d →L[ℝ] E d) :
    ∃ D ≥ 0, ∀ θ : U, θ.val ∈ closure c.geometry.source → ∀ b a : ℝ,
      |Matrix.trace (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val))) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) b *
          (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))).transpose) -
        Matrix.trace (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val))) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) a *
          (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))).transpose)| ≤ D * |b - a| := by
  obtain ⟨C,hC,hc⟩ := c.geometry.targetReadout_derivative_bound
    (c.mean_contDiffOn.continuousOn.mono (c.geometry.closure_subset.trans inter_subset_left))
    (hψ.mono inter_subset_right)
  let F := fun B : E p →L[ℝ] E d => operatorMatrix p (gram (R.comp B))
  have hF : Continuous F := by
    unfold F
    exact (operatorMatrix p).continuous.comp (gram_continuous.comp (continuous_const.clm_comp continuous_id))
  let V := ‖(1 / 4 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)‖
  have hS := ((isCompact_closedBall (0 : E p →L[ℝ] E d) C).image hF).prod
    (isCompact_closedBall (0 : Matrix (Fin p) (Fin p) ℝ) V)
  obtain ⟨D, hD, hd⟩ := mixedLoss_share_bound hS
  refine ⟨D, hD, ?_⟩
  intro θ hθ b a
  rw [rectangular_trace_covariance_eq_gram, rectangular_trace_covariance_eq_gram]
  apply hd (F (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)), statisticCovarianceMatrix c.statistic
    (μ.withDensity (fun x => M.density θ.val x)))
  constructor
  · exact ⟨fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val), by simpa using hc θ.val hθ, rfl⟩
  · simpa [V] using M.statisticCovarianceMatrix_norm_le θ c.statistic
/-- Weighted risk converges uniformly to the covariance trace at the limiting
share, on the whole chart source closure and for arbitrary resource sequences. -/
theorem target_output_risk_limit_uniform {d : ℕ} (ψ : E p → E d)
    (hψ : ContDiffOn ℝ 1 ψ N) (R : E d →L[ℝ] E d)
    (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ) (T n)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ y, ‖R (c.geometry.targetReadout ψ y - ψ θ.val)‖ ^ 2
          ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
            (empiricalMean_measurable c.statistic (m n)) (Real.toNNReal ((2 * T n)⁻¹)))
            (μ.withDensity (fun x => M.density θ.val x))) / commonVarianceScale (m n : ℝ) (T n) -
        Matrix.trace (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val))) *
          mixedCovariance (statisticCovarianceMatrix c.statistic
            (μ.withDensity (fun x => M.density θ.val x))) β *
          (rectangularOperatorMatrix (R.comp (fderiv ℝ (ψ ∘ c.geometry.inverse) (M.statisticMeanMap c.statistic θ.val)))).transpose)| < ε := by
  obtain ⟨D, hD, hbound⟩ := c.target_covarianceTrace_share_bound ψ hψ R
  have ht : Tendsto (fun n => D * |samplingShare (m n : ℝ) (T n) - β|) atTop (𝓝 0) := by
    simpa using ((hb.sub_const β).abs).const_mul D
  intro ε hε
  filter_upwards [c.target_output_risk_trace_uniform ψ hψ R m T hm hT hs (ε / 2) (half_pos hε),
    ht.eventually (eventually_lt_nhds (half_pos hε))] with n hn htn
  intro θ hθ
  have h₁ := hn θ hθ
  have h₂ := (hbound θ hθ (samplingShare (m n : ℝ) (T n)) β).trans_lt htn
  exact (abs_sub_le _ _ _).trans_lt (by simpa only [add_halves] using add_lt_add h₁ h₂)
/-- The same varying-weight chart risk at the limiting share, including both endpoints. -/
theorem target_output_inverseRisk_limit_uniform {d : ℕ} (ψ : E p → E d) (hN : IsOpen N)
    (hψ : ContDiffOn ℝ 1 ψ N) (R : E d →L[ℝ] E d)
    (m : ℕ → ℕ) (T : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ) (T n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ) (T n)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(∫ y, ‖R (c.geometry.targetReadout ψ y - ψ θ.val)‖ ^ 2
          ∂iidOutputLaw (gaussianMechanism (empiricalMean c.statistic (m n))
            (empiricalMean_measurable c.statistic (m n)) (Real.toNNReal ((2 * T n)⁻¹)))
            (μ.withDensity (fun x => M.density θ.val x))) / commonVarianceScale (m n : ℝ) (T n) -
        M.statisticInverseRisk c.statistic
          (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) (gram R)))
          β θ| < ε := by
  intro ε hε
  filter_upwards [c.target_output_risk_limit_uniform ψ hψ R m T hm hT hs hb ε hε] with n hn
  intro θ hθ
  have hdψ : HasFDerivAt ψ (fderiv ℝ ψ θ.val) (c.geometry.inverse (M.statisticMeanMap c.statistic θ.val)) := by
    rw [c.geometry.left_inverse θ.val hθ]
    exact (hψ.contDiffAt (hN.mem_nhds (c.geometry.closure_subset hθ).2)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hd := hdψ.comp (M.statisticMeanMap c.statistic θ.val) (c.inverse_hasFDerivAt θ hθ)
  have hh := hn θ hθ
  rw [hd.fderiv, target_trace_eq_pullback] at hh
  simpa only [ContinuousLinearEquiv.apply_symm_apply, statisticInverseRisk,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hh

/-- The actual calibrated target estimator has the derivative-pullback risk
uniformly at the limiting share. The PSD loss may be singular. -/
theorem target_quadraticRisk_uniform {d : ℕ} (ψ : E p → E d) (hN : IsOpen N)
    (hψ : ContDiffOn ℝ 1 ψ N) (L : E d →L[ℝ] E d) (hL : PositiveSemidefinite L)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ)
      (((m n : ℝ)*Real.sqrt (ρ n))^2)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U, θ.val ∈ closure c.geometry.source →
      |(quadraticRisk (c.targetEstimator ψ hψ (m n) (ρ n))
          (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (m n)) L (ψ θ.val)).toReal /
        commonVarianceScale (m n : ℝ) (((m n : ℝ)*Real.sqrt (ρ n))^2) -
        M.statisticInverseRisk c.statistic
          (operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L)) β θ| < ε := by
  obtain ⟨R,rfl⟩ := positiveSemidefinite_exists_gram hL
  have hT : ∀ᶠ n in atTop, 0 < ((m n : ℝ)*Real.sqrt (ρ n))^2 := by
    filter_upwards [hm,hρ] with n hn hp
    positivity
  have ht := c.target_output_inverseRisk_limit_uniform ψ hN hψ R m
    (fun n => ((m n : ℝ)*Real.sqrt (ρ n))^2) hm hT hs hb
  have hLip := (c.geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.1
  intro ε hε
  filter_upwards [ht ε hε] with n hn
  intro θ hθ
  rw [targetEstimator, gaussianEstimator_quadraticRisk_eq _ _ _ hLip hLip.continuous.measurable R (ψ θ.val),
    ENNReal.toReal_ofReal (integral_nonneg (fun y => sq_nonneg _))]
  simpa only [gaussianEmpiricalMean,one_div] using hn θ hθ

/-- Actual relative target risk on every eligible chart center. -/
theorem target_nearOptimal_risk_uniform {d : ℕ} (ψ : E p → E d) (hN : IsOpen N)
    (hψ : ContDiffOn ℝ 1 ψ N) (L : E d →L[ℝ] E d) (hL : PositiveSemidefinite L)
    (hLW : ∀ θ : U, θ.val ∈ K → operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L) = W θ) (hη : 0 ≤ η)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : ∀ θ : U, θ.val ∈ K → C₀ ≤ (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ : U,
      θ.val ∈ closure c.geometry.source ∩ K →
      (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw (c.targetEstimator ψ hψ (m n) (ρ n))
        (μ.withDensity (fun x => M.density θ.val x))) ≤
        ENNReal.ofReal (commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2) *
          (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal * (1 + η + ε)) := by
  have hLip := (c.geometry.targetReadout_properties (hψ.mono inter_subset_right)).choose_spec.1
  intro ε hε
  filter_upwards [hm, hρ, c.target_quadraticRisk_uniform ψ hN hψ L hL m ρ hm hρ hs hb (ε * C₀)
    (mul_pos hε hC₀)] with n hmn hρn hn
  intro θ hθ
  let C := (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal
  let s := commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)
  have hCp : 0 < C := hC₀.trans_le (hC θ hθ.2)
  have hsp : 0 < s := by dsimp [s, commonVarianceScale]; positivity
  let risk := quadraticRisk (c.targetEstimator ψ hψ (m n) (ρ n))
    (iidLaw (μ.withDensity (fun x => M.density θ.val x)) (m n)) L (ψ θ.val)
  have hfin : risk ≠ ⊤ := gaussianEstimator_quadraticRisk_ne_top c.statistic (m n) (ρ n)
    hLip hLip.continuous.measurable L hL (ψ θ.val)
  have he := hn θ hθ.1
  rw [hLW θ hθ.2] at he
  have hc := (div_le_iff₀ hCp).mp (c.relative_risk_le θ hθ)
  have hupper : risk.toReal / s ≤ C * (1 + η + ε) := by
    have he' := (abs_lt.mp he).2
    have hCε := mul_le_mul_of_nonneg_left (hC θ hθ.2) hε.le
    dsimp [risk, s, C] at *
    nlinarith
  rw [← mechanismRisk_iidOutputLaw _ _ _ (measurable_quadraticLoss L (ψ θ.val))]
  change risk ≤ ENNReal.ofReal (s * C * (1 + η + ε))
  apply (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hh := (div_le_iff₀ hsp).mp hupper
  nlinarith
end FormalDP.DQMDensityModel.VaryingWeightChart
end

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP.DQMDensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p J : ℕ}
    {U : Set (E p)} {M : DQMDensityModel μ U} {K N : Set (E p)}
    {W : U → Matrix (Fin p) (Fin p) ℝ} {β : ℝ} {hβ : β ∈ Icc (0 : ℝ) 1} {η : ℝ}

/-- One eventual threshold controls the actual target risk of every chart in the finite family. -/
theorem finite_target_chart_risk_uniform {d : ℕ}
    (ψ : E p → E d) (hN : IsOpen N) (hψ : ContDiffOn ℝ 1 ψ N)
    (c : Fin J → M.VaryingWeightChart K W N hβ η)
    (L : E d →L[ℝ] E d) (hL : PositiveSemidefinite L) (hLW : ∀ θ : U, θ.val ∈ K → operatorMatrix p (pullbackWeight (fderiv ℝ ψ θ.val) L) = W θ)
    (hη : 0 ≤ η) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hC : ∀ θ : U, θ.val ∈ K → C₀ ≤ (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal)
    (m : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, 0 < m n) (hρ : ∀ᶠ n in atTop, 0 < ρ n)
    (hs : Tendsto (fun n => commonVarianceScale (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0))
    (hb : Tendsto (fun n => samplingShare (m n : ℝ)
      (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 β)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ∀ θ : U,
      θ.val ∈ closure (c i).geometry.source ∩ K →
      (∫⁻ y, quadraticLoss L (ψ θ.val) y ∂iidOutputLaw ((c i).targetEstimator ψ hψ (m n) (ρ n))
        (μ.withDensity (fun x => M.density θ.val x))) ≤
        ENNReal.ofReal (commonVarianceScale (m n : ℝ) (((m n : ℝ) * Real.sqrt (ρ n)) ^ 2) *
          (unifiedEfficiencyConstant (M.score θ) (W θ) hβ).toReal * (1 + η + ε)) := by
  intro ε hε
  exact Filter.eventually_all.mpr (fun i =>
    (c i).target_nearOptimal_risk_uniform ψ hN hψ L hL hLW hη hC₀ hC m ρ hm hρ hs hb ε hε)

end FormalDP.DQMDensityModel
end
