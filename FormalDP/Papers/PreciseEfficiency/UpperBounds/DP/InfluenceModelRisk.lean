import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.InfluenceRelease
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits

/-!
# Actual finite-partition risk on model windows

The fixed-partition step of `lem:influence-estimator-attainment`:
actual covariance, target bias, and calibrated noise are combined on the
same bounded parameter window and for the same original-budget estimator.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace Matrix
namespace FormalDP
namespace CentralL1DensityModel
variable {X C : Type*} [MeasurableSpace X] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure X} {p m : ℕ} {U : Set (E p)}
attribute [local instance] Classical.propDecidable

private theorem influence_uniformRisk_of_weights
    (M : CentralL1DensityModel μ U) (s : Score M.centerLaw p) (hs : M.score = s.toFun)
    (f : X → C) (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef)
    (ψ : E p → E m) (hψ : HasFDerivAt ψ J.toEuclideanLin.toContinuousLinearMap M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {β c : ℝ}
    (hw : Tendsto (fun n => dpSamplingShare n (ε n) (δ n)) atTop (𝓝 β))
    (hn : Tendsto (fun n : ℕ =>
      (((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
          Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹)^2 *
        (dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W) atTop (𝓝 c))
    {H : Set (E p)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
    let V := Matrix.trace (operatorMatrix m W *
      (J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose))
    ∀ e > 0, ∀ᶠ n in atTop, ∀ h ∈ H,
      M.center + σ n • h ∈ U ∧
      ENNReal.ofReal ((σ n)⁻¹ ^ 2) *
        mechanismRisk (dpPartitionInfluenceEstimator s f hf J n κ (ε n) (δ n)
          (σ n) (ψ M.center))
          (iidLaw (M.modelProbability (M.center + σ n • h)) n)
          (quadraticLoss W (ψ (M.center + σ n • h))) ≤ ENNReal.ofReal (β * V + c + e) := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let T := finitePartitionReadout s f J
  let V := Matrix.trace (operatorMatrix m W *
    (J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose))
  let cov := fun n h => Matrix.trace (operatorMatrix m W * (T *
    (Matrix.diagonal (M.fullPartitionMass f (M.center + σ n • h)) -
      Matrix.vecMulVec (M.fullPartitionMass f (M.center + σ n • h))
        (M.fullPartitionMass f (M.center + σ n • h))) * T.transpose))
  let bias := fun n h => (σ n)⁻¹ •
    ((∫ x, finitePartitionInfluence s f J x
      ∂(M.modelProbability (M.center + σ n • h) : Measure X)) -
      (ψ (M.center + σ n • h) - ψ M.center))
  let noise := fun n : ℕ => (((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) * σ n)⁻¹)^2 *
    (dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn.ne')
  have hc : TendstoUniformlyOn cov (fun _ => V) atTop H :=
    M.finitePartitionInfluence_covariance_tendstoUniformlyOn f hf s J hp hI
      (operatorMatrix m W) σ hσ hH
  have hb : TendstoUniformlyOn bias (fun _ => (0 : E m)) atTop H :=
    M.finitePartitionInfluence_targetBias_tendstoUniformlyOn f hf s hs J hp hI ψ hψ
      σ (fun _ => Real.sqrt_nonneg _) hσpos hσ hH
  have hbq : TendstoUniformlyOn (fun n h => ⟪bias n h, W (bias n h)⟫)
      (fun _ => (0 : ℝ)) atTop H := by
    have hcont : ContinuousAt (fun z : E m => ⟪z, W z⟫) 0 := by fun_prop
    simpa only [inner_zero_left] using tendstoUniformlyOn_comp_of_continuousAt hb hcont
  have hwc : TendstoUniformlyOn (fun n h => dpSamplingShare n (ε n) (δ n) * cov n h)
      (fun _ => β * V) atTop H := by
    have ht := tendstoUniformlyOn_pair (hw.tendstoUniformlyOn_const (s := H)) hc
    have hcont : ContinuousAt (fun z : ℝ × ℝ => z.1 * z.2) (β, V) := by fun_prop
    exact tendstoUniformlyOn_comp_of_continuousAt ht hcont
  let risk := fun n h => dpSamplingShare n (ε n) (δ n) * cov n h + noise n +
    ⟪bias n h, W (bias n h)⟫
  have hr : TendstoUniformlyOn risk (fun _ => β * V + c) atTop H := by
    have hr0 : TendstoUniformlyOn risk (fun _ => β * V + c + 0) atTop H :=
      (hwc.add (hn.tendstoUniformlyOn_const (s := H))).add hbq
    simpa only [add_zero] using hr0
  have hwin : ∀ᶠ n in atTop, ∀ h ∈ H, M.center + σ n • h ∈ U := by
    obtain ⟨R, hR⟩ := hH
    have ht : Tendsto (fun n => R * σ n) atTop (𝓝 0) := by
      simpa using hσ.const_mul R
    filter_upwards [affineWindow_eventually_subset M.center (fun _ => R) σ
      (fun _ => Real.sqrt_nonneg _) ht (M.open_domain.mem_nhds M.center_mem)]
      with n hn h hh
    exact hn ⟨h, hR h hh, rfl⟩
  dsimp only
  intro e he
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hr) e he, hσpos,
    dpCalibratedScale_eventually_pos ε δ hκ hκ1 hε hδ hγ0 hτ hshare, hwin]
    with n hnr hspos hscale hwn h hh
  refine ⟨hwn h hh, ?_⟩
  have hbound : risk n h ≤ β * V + c + e := by
    have hx := hnr h hh
    rw [Real.dist_eq] at hx
    have hx' := (abs_lt.mp hx).1
    linarith
  rw [dpPartitionInfluenceEstimator_normalizedRisk s f hf J n κ (ε n) (δ n) (σ n)
    hspos.ne' (ψ M.center) _ _ W]
  rw [dpPartitionInfluenceNormalized_risk s f hf J hp
    (M.modelProbability (M.center + σ n • h)) n κ (ε n) (δ n) (σ n) hscale.ne' W hW]
  apply ENNReal.ofReal_le_ofReal
  have hcoeff : (σ n)⁻¹ ^ 2 * (n : ℝ)⁻¹ = dpSamplingShare n (ε n) (δ n) := by
    have hnneg : 0 ≤ dpSigmaSq n (ε n) (δ n) := by unfold dpSigmaSq; positivity
    simp only [σ, inv_pow, Real.sq_sqrt hnneg, dpSamplingShare, div_eq_mul_inv]
  have hmean : WithLp.toLp 2 (T *ᵥ
      ((fun c => (M.modelProbability (M.center + σ n • h) : Measure X).real (f ⁻¹' {c})) -
        (fun c => M.centerLaw.real (f ⁻¹' {c})))) =
      ∫ x, finitePartitionInfluence s f J x
        ∂(M.modelProbability (M.center + σ n • h) : Measure X) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, Matrix.mulVec_sub, finitePartitionReadout_centered s f hf J hp,
      sub_zero, finitePartitionInfluence_integral s f hf J]
  have hneg : (σ n)⁻¹ • (ψ (M.center + σ n • h) - ψ M.center) -
      (σ n)⁻¹ • (∫ x, finitePartitionInfluence s f J x
        ∂(M.modelProbability (M.center + σ n • h) : Measure X)) = -(bias n h) := by
    dsimp [bias]
    simp only [smul_sub]
    abel
  dsimp only [T] at hmean
  simp only [show Real.sqrt (dpSigmaSq n (ε n) (δ n)) = σ n from rfl, hcoeff]
  rw [hmean, hneg, map_neg, inner_neg_neg]
  exact hbound

/-- Fixed-partition, fixed-window attainment for the actual calibrated
influence estimator. Every model moment and remainder is derived from the
central density derivative. Zero-budget prefixes remain the same explicit
constant-output mechanism; no covariance or risk certificate is supplied. -/
theorem dpPartitionInfluenceEstimator_uniform_normalizedRisk
    (M : CentralL1DensityModel μ U) (s : Score M.centerLaw p) (hs : M.score = s.toFun)
    (f : X → C) (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef)
    (ψ : E p → E m) (hψ : HasFDerivAt ψ J.toEuclideanLin.toContinuousLinearMap M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop)
    {H : Set (E p)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
    let V := Matrix.trace (operatorMatrix m W *
      (J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose))
    ∀ e > 0, ∀ᶠ n in atTop, ∀ h ∈ H,
      M.center + σ n • h ∈ U ∧
      ENNReal.ofReal ((σ n)⁻¹ ^ 2) *
        mechanismRisk (dpPartitionInfluenceEstimator s f hf J n κ (ε n) (δ n)
          (σ n) (ψ M.center))
          (iidLaw (M.modelProbability (M.center + σ n • h)) n)
          (quadraticLoss W (ψ (M.center + σ n • h))) ≤ ENNReal.ofReal (V + e) := by
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hw := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hγ hlam
  have hn := dpPartitionInfluenceNoise_weightedTerm_tendsto_zero s f J W ε δ
    hκ hκ1 hε hδ hγ0 hτ hshare hlam
  simpa only [one_mul, add_zero] using
    M.influence_uniformRisk_of_weights s hs f hf J hp hI ψ hψ W hW ε δ
      hκ hκ1 hε hδ hγ0 hτ hshare hw hn hH

/-- On every fixed bounded model window, the actual calibrated estimator
has the finite-transition upper bound given by the partition Fisher risk
and its own constructed noise moment. All covariance and bias limits are
derived from the model, including nonlinear targets and both κ endpoints. -/
theorem dpPartitionInfluenceEstimator_uniform_normalizedRisk_finiteLambda
    (M : CentralL1DensityModel μ U) (s : Score M.centerLaw p) (hs : M.score = s.toFun)
    (f : X → C) (hf : Measurable f) (J : Matrix (Fin m) (Fin p) ℝ)
    (hp : ∀ c, M.centerLaw (f ⁻¹' {c}) ≠ 0)
    (hI : (finitePartitionInformationMatrix s f).PosDef)
    (ψ : E p → E m) (hψ : HasFDerivAt ψ J.toEuclideanLin.toContinuousLinearMap M.center)
    (W : E m →L[ℝ] E m) (hW : PositiveSemidefinite W)
    (ε δ : ℕ → ℝ) {κ lam : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    {H : Set (E p)} (hH : ∃ R : ℝ, ∀ h ∈ H, ‖h‖ ≤ R) :
    let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
    let V := Matrix.trace (operatorMatrix m W *
      (J * (finitePartitionInformationMatrix s f)⁻¹ * J.transpose))
    ∀ e > 0, ∀ᶠ n in atTop, ∀ h ∈ H,
      M.center + σ n • h ∈ U ∧
      ENNReal.ofReal ((σ n)⁻¹ ^ 2) *
        mechanismRisk (dpPartitionInfluenceEstimator s f hf J n κ (ε n) (δ n)
          (σ n) (ψ M.center))
          (iidLaw (M.modelProbability (M.center + σ n • h)) n)
          (quadraticLoss W (ψ (M.center + σ n • h))) ≤ ENNReal.ofReal
            (lam / (1 + lam) * V + (1 / (1 + lam)) *
              (dpPartitionInfluenceNoise s f J κ).weightedSecondMoment W + e) := by
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hw := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hlam
  have hn := dpPartitionInfluenceNoise_weightedTerm_tendsto_of_lambda s f J W ε δ
    hκ hκ1 hε hδ hγ0 hτ hshare hlam
  exact M.influence_uniformRisk_of_weights s hs f hf J hp hI ψ hψ W hW ε δ
    hκ hκ1 hε hδ hγ0 hτ hshare hw hn hH

end CentralL1DensityModel
end FormalDP
