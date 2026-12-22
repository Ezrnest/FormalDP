import FormalDP.Papers.PreciseEfficiency.Applications.BinomialDP
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMeanProjection

/-!
# Expanding-window risk of the prescribed Binomial DP release

The estimator in `eq:binomial-private-estimator` has its exact query bound
on every diverging window with `σₙ² Rₙ³ → 0`. This concerns that same
projected estimator, not the optimum over unrestricted conditional kernels.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace FormalDP

/-- The actual closed Binomial parameter class on a centered physical window. -/
def binomialDPWindow (r : ℝ) : Set (Icc (0 : ℝ) 1) :=
  {p | |p.val - 1/2| ≤ r}

/-- Worst-case risk of the same prescribed projected release. -/
def binomialDPWindowRisk (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (r : ℝ) (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : ℝ≥0∞ :=
  ⨆ p : binomialDPWindow r,
    mechanismRisk (binomialDPMechanism a ha n ε δ hε hδ)
      (iidLaw (binomial 3 p.val) n)
      (fun z => ENNReal.ofReal (‖z - scalarE1 p.val.val‖^2))

/-- At the center the affine query mean is zero. -/
theorem binomialDPStatistic_mean_center (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) :
    (∫ x, (binomialDPStatistic a ha).toFun x ∂binomialThreeCenterLaw) = 0 := by
  have h := binomialDPStatistic_scaled_mean a ha binomialThreeCenterLaw
  rw [binomialThreeQuery_centered] at h
  have hz : scalarE1 0 = 0 := by simp [scalarE1]
  rw [hz, smul_eq_zero] at h
  exact h.resolve_left (by linarith [ha.1])

/-- Since the affine slope is at most one, its centered fourth risk is
bounded by the corresponding unit-diameter mean fourth risk. -/
theorem binomialDPRawMechanism_fourthRisk_center_le
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    mechanismRisk (binomialDPRawMechanism a ha n ε δ hε hδ)
      (iidLaw binomialThreeCenterLaw n)
      (fun z => ENNReal.ofReal (‖z - scalarE1 (1/2)‖^4)) ≤
    mechanismRisk (dpFiniteBudgetMeanMechanism (binomialDPStatistic a ha) n ε δ hε hδ)
      (iidLaw binomialThreeCenterLaw n)
      (fun z => ENNReal.ofReal
        (‖z - ∫ x, (binomialDPStatistic a ha).toFun x ∂binomialThreeCenterLaw‖^4)) := by
  rw [binomialDPStatistic_mean_center]
  unfold binomialDPRawMechanism dpFiniteBudgetAffineMeanMechanism
  rw [mechanismRisk_postprocess _ _ _ _ _ (by fun_prop)]
  apply lintegral_mono
  intro S
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  simp only [add_sub_cancel_left, sub_zero, norm_smul, Real.norm_eq_abs]
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_of_nonneg (by linarith [ha.1] : 0 ≤ 2*a)]
  nlinarith [norm_nonneg z, ha.2]

/-- The center projection error is controlled by the actual raw fourth moment. -/
theorem binomialDPMechanism_projectionRisk_center_sub_le
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2))
    (n : ℕ) {ε δ C : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h4 : mechanismRisk (binomialDPRawMechanism a ha n ε δ hε hδ)
      (iidLaw binomialThreeCenterLaw n)
      (fun z => ENNReal.ofReal (‖z - scalarE1 (1/2)‖^4)) ≤ ENNReal.ofReal C) :
    |(mechanismRisk (binomialDPRawMechanism a ha n ε δ hε hδ)
        (iidLaw binomialThreeCenterLaw n)
        (fun z => ENNReal.ofReal (‖z - scalarE1 (1/2)‖^2))).toReal -
      (mechanismRisk (binomialDPMechanism a ha n ε δ hε hδ)
        (iidLaw binomialThreeCenterLaw n)
        (fun z => ENNReal.ofReal (‖z - scalarE1 (1/2)‖^2))).toReal| ≤ 4*C := by
  have hh := scalarIntervalProjection_quadraticRisk_toReal_sub_le
    (iidOutputLaw (binomialDPRawMechanism a ha n ε δ hε hδ) binomialThreeCenterLaw)
    0 1 (by norm_num) (θ := 1/2) (d := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (by rw [← mechanismRisk_iidOutputLaw _ _ _ (by fun_prop)]; exact h4)
  rw [ENNReal.toReal_ofReal hC] at hh
  unfold binomialDPMechanism
  rw [mechanismRisk_postprocess _ _ _ _ _ (by fun_prop)]
  rw [mechanismRisk_iidOutputLaw _ _ _ (by fun_prop),
    mechanismRisk_iidOutputLaw _ _ _ ((show Measurable (fun z : E 1 =>
      ENNReal.ofReal (‖z - scalarE1 (1/2)‖^2)) by fun_prop).comp
      (scalarIntervalProjection_measurable 0 1 (by norm_num)))]
  simpa only [Function.comp_apply, show C / (1/2 : ℝ)^2 = 4*C by ring] using hh

/-- A uniform shrinking-window upper bound obtained from the actual variance
polynomial and the exact cubic bias. -/
theorem binomialDPWindowRisk_le
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) (r : ℝ)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    binomialDPWindowRisk a ha r n ε δ hε hδ ≤
      ENNReal.ofReal ((a^2-a+1/3+(4*a-4/3)*r^2)/n +
        4*a^2*(dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment/(dpTau n ε δ)^2 +
        (8*a-4)^2*r^6) := by
  apply iSup_le
  intro p
  apply (binomialDPMechanism_squaredRisk_le a ha p.val hn hε hδ hγ).trans
  apply ENNReal.ofReal_le_ofReal
  have hp : |p.val.val - 1/2| ≤ r := p.property
  have h2 : (p.val.val - 1/2)^2 ≤ r^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
  have h6 : (p.val.val - 1/2)^6 ≤ r^6 := by
    simpa only [pow_abs, abs_of_nonneg (by positivity : 0 ≤ (p.val.val - 1/2)^6)] using
      pow_le_pow_left₀ (abs_nonneg _) hp 6
  have hv : variance (binomialThreeQuery a) (binomial 3 p.val) ≤
      a^2-a+1/3+(4*a-4/3)*r^2 := by
    rw [binomialThreeQuery_variance]
    have hb := mul_le_mul_of_nonneg_left h2 (by linarith [ha.1] : 0 ≤ 4*a-4/3)
    nlinarith [sq_nonneg ((p.val.val-1/2)+(8*a-4)*(p.val.val-1/2)^3)]
  have hvn := div_le_div_of_nonneg_right hv (show 0 ≤ (n : ℝ) by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (8*a-4))]

/-- The raw center risk has the exact sampling-plus-noise limit. -/
theorem binomialDPRawMechanism_normalized_center_tendsto
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) (ε δ : ℕ → ℝ) {κ l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ *
      (mechanismRisk (binomialDPRawMechanism a ha n (ε n) (δ n) (hε n) (hδ n))
        (iidLaw binomialThreeCenterLaw n)
        (fun z => ENNReal.ofReal (‖z - scalarE1 (1/2)‖^2))).toReal)
      atTop (𝓝 ((l*(a^2-a+1/3)+4*a^2*scalarProfileMoment κ)/(1+l))) := by
  have hg := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hs := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hg hl
  have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ hg hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto ε δ hε hδ hg hε0 hk hk0 hk1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  have hh := (hs.mul_const (a^2-a+1/3)).add ((hw.mul hN).const_mul (4*a^2))
  have he : l/(1+l)*(a^2-a+1/3)+4*a^2*(1/(1+l)*scalarProfileMoment κ) =
      (l*(a^2-a+1/3)+4*a^2*scalarProfileMoment κ)/(1+l) := by ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [hg, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  have hr := binomialDPRawMechanism_squaredRisk a ha ⟨1/2, by norm_num, by norm_num⟩
    hn (hε n) (hδ n) hgn
  change mechanismRisk _ (iidLaw binomialThreeCenterLaw n) _ = _ at hr
  rw [hr, ENNReal.toReal_ofReal]
  · unfold dpSamplingShare
    simp only [binomialThreeQuery_variance]
    ring
  · have hv := variance_nonneg (binomialThreeQuery a) binomialThreeCenterLaw
    have hN0 := (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)).secondMoment_nonneg
    positivity

/-- Projection at the fixed interior center has a vanishing normalized effect. -/
theorem binomialDPMechanism_normalized_projection_center_tendsto_zero
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ *
      |(mechanismRisk (binomialDPRawMechanism a ha n (ε n) (δ n) (hε n) (hδ n))
        (iidLaw binomialThreeCenterLaw n)
        (fun z => ENNReal.ofReal (‖z - scalarE1 (1/2)‖^2))).toReal -
       (mechanismRisk (binomialDPMechanism a ha n (ε n) (δ n) (hε n) (hδ n))
        (iidLaw binomialThreeCenterLaw n)
        (fun z => ENNReal.ofReal (‖z - scalarE1 (1/2)‖^2))).toReal|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, h4⟩ := dpFiniteBudgetMeanMechanism_fourthRisk_uniformly_bounded
    (X := ℕ) ε δ hε hδ hε0 hk hk0 hk1
  have hg := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hz : Tendsto (fun n => 4*C*dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) := by
    simpa using (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ).const_mul (4*C)
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg
    (inv_nonneg.mpr (by unfold dpSigmaSq; positivity)) (abs_nonneg _))) _ hz
  filter_upwards [hg, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  have hs := dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn
  have hraw4 := (binomialDPRawMechanism_fourthRisk_center_le a ha n (hε n) (hδ n)).trans
    (h4 n hn hgn (binomialDPStatistic a ha) binomialThreeCenterLaw inferInstance)
  have hb := binomialDPMechanism_projectionRisk_center_sub_le a ha n (hε n) (hδ n)
    (show 0 ≤ C*dpSigmaSq n (ε n) (δ n)^2 by positivity) hraw4
  calc
    _ ≤ (dpSigmaSq n (ε n) (δ n))⁻¹ * (4*(C*dpSigmaSq n (ε n) (δ n)^2)) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hs.le)
    _ = 4*C*dpSigmaSq n (ε n) (δ n) := by field_simp

/-- The same projected estimator retains the exact center risk limit. -/
theorem binomialDPMechanism_normalized_center_tendsto
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) (ε δ : ℕ → ℝ) {κ l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ *
      (mechanismRisk (binomialDPMechanism a ha n (ε n) (δ n) (hε n) (hδ n))
        (iidLaw binomialThreeCenterLaw n)
        (fun z => ENNReal.ofReal (‖z - scalarE1 (1/2)‖^2))).toReal)
      atTop (𝓝 ((l*(a^2-a+1/3)+4*a^2*scalarProfileMoment κ)/(1+l))) := by
  apply (binomialDPRawMechanism_normalized_center_tendsto a ha ε δ hε hδ hε0 hk hk0 hk1 hl hτ).congr_dist
  have hd := binomialDPMechanism_normalized_projection_center_tendsto_zero a ha ε δ
    hε hδ hε0 hk hk0 hk1 hτ
  convert hd using 1
  funext n
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg]
  exact inv_nonneg.mpr (by unfold dpSigmaSq; positivity)

/-- The window bound in the exact common-scale coordinates. -/
theorem binomialDPWindowRisk_normalized_le
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) (R : ℝ)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) *
      binomialDPWindowRisk a ha (R*Real.sqrt (dpSigmaSq n ε δ)) n ε δ hε hδ ≤
    ENNReal.ofReal (dpSamplingShare n ε δ *
      (a^2-a+1/3+(4*a-4/3)*dpSigmaSq n ε δ*R^2) +
      4*a^2*((dpSigmaSq n ε δ)⁻¹/(dpTau n ε δ)^2)*
        (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment +
      (8*a-4)^2*(dpSigmaSq n ε δ*R^3)^2) := by
  have hs := dpSigmaSq_pos_of_pos hn hε hδ hγ
  apply (mul_le_mul' le_rfl (binomialDPWindowRisk_le a ha _ hn hε hδ hγ)).trans_eq
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
  congr 1
  have h2 : (R*Real.sqrt (dpSigmaSq n ε δ))^2 = dpSigmaSq n ε δ*R^2 := by
    rw [mul_pow, Real.sq_sqrt hs.le]; ring
  have h6 : (R*Real.sqrt (dpSigmaSq n ε δ))^6 = (dpSigmaSq n ε δ)^3*R^6 := by
    calc
      _ = ((R*Real.sqrt (dpSigmaSq n ε δ))^2)^3 := by ring
      _ = _ := by rw [h2]; ring
  rw [h2, h6]
  unfold dpSamplingShare
  field_simp

/-- Every diverging radius satisfying the source's cubic bias condition
also makes its squared physical radius tend to zero. -/
theorem binomialDPWindow_squaredRadius_tendsto_zero
    (ε δ R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop)
    (hbias : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^3) atTop (𝓝 0)) :
    Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^2) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg
    (by unfold dpSigmaSq; positivity) (sq_nonneg _))) _ hbias
  filter_upwards [hR.eventually_ge_atTop 1] with n hn
  apply mul_le_mul_of_nonneg_left _ (by unfold dpSigmaSq; positivity)
  nlinarith [sq_nonneg (R n), mul_nonneg (sq_nonneg (R n)) (sub_nonneg.mpr hn)]

/-- Uniform upper risk on every source-admissible expanding window. -/
theorem binomialDPWindowRisk_normalized_limsup_le
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) (ε δ R : ℕ → ℝ) {κ l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hbias : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^3) atTop (𝓝 0)) :
    limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      binomialDPWindowRisk a ha (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n))) n
        (ε n) (δ n) (hε n) (hδ n)) atTop ≤
      ENNReal.ofReal ((l*(a^2-a+1/3)+4*a^2*scalarProfileMoment κ)/(1+l)) := by
  have hg := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hs := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hg hl
  have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ hg hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto ε δ hε hδ hg hε0 hk hk0 hk1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  have hrad := binomialDPWindow_squaredRadius_tendsto_zero ε δ R hR hbias
  have hv : Tendsto (fun n => a^2-a+1/3+(4*a-4/3)*dpSigmaSq n (ε n) (δ n)*R n^2)
      atTop (𝓝 (a^2-a+1/3)) := by
    simpa only [mul_zero, add_zero, mul_assoc] using
      tendsto_const_nhds.add (hrad.const_mul (4*a-4/3))
  have hb : Tendsto (fun n => (8*a-4)^2*(dpSigmaSq n (ε n) (δ n)*R n^3)^2)
      atTop (𝓝 0) := by simpa using (hbias.pow 2).const_mul ((8*a-4)^2)
  have hm := ((hs.mul hv).add (((hw.mul hN).const_mul (4*a^2)))).add hb
  have he : (l/(1+l)*(a^2-a+1/3)+4*a^2*(1/(1+l)*scalarProfileMoment κ))+0 =
      (l*(a^2-a+1/3)+4*a^2*scalarProfileMoment κ)/(1+l) := by ring
  rw [he] at hm
  have hmE := ENNReal.tendsto_ofReal hm
  rw [← hmE.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hg, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  simpa only [mul_assoc] using binomialDPWindowRisk_normalized_le a ha (R n) hn (hε n) (hδ n) hgn

/-- The exact maximal risk of the original projected query on every window
specified by the manuscript. No nonnegative-radius restriction is imposed on
its finite initial segment. -/
theorem binomialDPWindowRisk_normalized_tendsto
    (a : ℝ) (ha : a ∈ Icc (1/3 : ℝ) (1/2)) (ε δ R : ℕ → ℝ) {κ l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hbias : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^3) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      binomialDPWindowRisk a ha (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n))) n
        (ε n) (δ n) (hε n) (hδ n)) atTop
      (𝓝 (ENNReal.ofReal ((l*(a^2-a+1/3)+4*a^2*scalarProfileMoment κ)/(1+l)))) := by
  have hcE := ENNReal.tendsto_ofReal (binomialDPMechanism_normalized_center_tendsto
    a ha ε δ hε hδ hε0 hk hk0 hk1 hl hτ)
  apply tendsto_of_le_liminf_of_limsup_le _
    (binomialDPWindowRisk_normalized_limsup_le a ha ε δ R hε hδ hε0 hk hk0 hk1 hl hτ hR hbias)
    (by isBoundedDefault) (by isBoundedDefault)
  rw [← hcE.liminf_eq]
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hR.eventually_ge_atTop 0] with n hn
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by unfold dpSigmaSq; positivity))]
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_toReal_le.trans
  exact le_iSup_of_le (⟨⟨1/2, by norm_num, by norm_num⟩, by
    change |(1/2 : ℝ)-1/2| ≤ _
    simp only [sub_self, abs_zero]
    exact mul_nonneg hn (Real.sqrt_nonneg _)⟩ : binomialDPWindow
      (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n)))) le_rfl

/-- `eq:binomial-private-estimator`: the fixed optimal query attains
`Uκλ` on every diverging window with `σₙ²Rₙ³ → 0`, including λ=0
and both privacy-share endpoints. -/
theorem binomialDPOptimalMechanism_windowRisk_tendsto
    (ε δ R : ℕ → ℝ) {κ l : ℝ} (hl0 : 0 ≤ l) (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hR : Tendsto R atTop atTop)
    (hbias : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)*R n^3) atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      ⨆ p : binomialDPWindow (R n*Real.sqrt (dpSigmaSq n (ε n) (δ n))),
        mechanismRisk (binomialDPOptimalMechanism l κ hl0 hk0 hk1 n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (binomial 3 p.val) n)
          (fun z => ENNReal.ofReal (‖z - scalarE1 p.val.val‖^2))) atTop
      (𝓝 (ENNReal.ofReal (binomialDPQueryBound l (scalarProfileMoment κ)))) := by
  have hv := scalarProfileMoment_pos hk0 hk1
  have hh := binomialDPWindowRisk_normalized_tendsto
    (binomialDPOptimalQueryScale l (scalarProfileMoment κ))
    (binomialDPOptimalQueryScale_mem hl0 hv) ε δ R hε hδ hε0 hk hk0 hk1 hl hτ hR hbias
  have he := binomialDPQueryBound_eq_optimal hl0 hv
  dsimp only at he
  have he' : (l*((binomialDPOptimalQueryScale l (scalarProfileMoment κ))^2 -
      binomialDPOptimalQueryScale l (scalarProfileMoment κ)+1/3)+
      4*(binomialDPOptimalQueryScale l (scalarProfileMoment κ))^2*scalarProfileMoment κ)/(1+l) =
      binomialDPQueryBound l (scalarProfileMoment κ) := by
    convert he using 1
    ring
  rw [he'] at hh
  exact hh

end FormalDP
