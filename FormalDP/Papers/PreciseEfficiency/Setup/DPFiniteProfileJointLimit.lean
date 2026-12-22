import FormalDP.Papers.PreciseEfficiency.Setup.DPBudgetLimit
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfileLimit

/-!
# Papers / PreciseEfficiency / Setup / DPFiniteProfileJointLimit

This file combines the numerical DP scale limits with the finite-profile
factor and defect limits.  The coefficient is kept as an explicit
nonnegative real sequence, so the same bridge can be used for a sampling
normalization, a variance normalization, or another risk normalization whose
limit has been proved separately.

No mechanism, partition, or efficiency claim is inferred here.  The theorem
only transports already established scalar limits through `ENNReal.ofReal`
and multiplication.
-/

noncomputable section

open Filter
open scoped ENNReal Topology

namespace FormalDP

/-! ### Generic coefficient/profile product limit -/

/-- A real risk coefficient with a finite limit can be multiplied into the
finite profile factor and defect limits.  The coefficient is assumed
nonnegative at every index, matching its use as a normalized risk scale. -/
theorem dpFiniteProfile_weighted_factor_defect_tendsto
    {ε δ d c : ℕ → ℝ} {κ₀ d₀ c₀ : ℝ}
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hd : Tendsto d atTop (𝓝 d₀))
    (hc : Tendsto c atTop (𝓝 c₀))
    (_hc_nonneg : ∀ n, 0 ≤ c n) :
    Tendsto
      (fun n =>
        (ENNReal.ofReal (c n) *
            ENNReal.ofReal (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
          ENNReal.ofReal (c n) *
            ENNReal.ofReal (dpFiniteProfileDefect n (ε n) (δ n) (d n))))
      atTop
      (𝓝 (ENNReal.ofReal c₀ * profileFactor κ₀ d₀,
        ENNReal.ofReal c₀ * profileDefect κ₀ d₀)) := by
  have hprofile := dpFiniteProfile_factor_defect_tendsto_of_positive_share
    hκ₀ hκ hκne hd
  have hfactor : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileFactor n (ε n) (δ n) (d n))) atTop
      (𝓝 (profileFactor κ₀ d₀)) := by
    simpa [Function.comp_def] using (continuous_fst.tendsto
      (profileFactor κ₀ d₀, profileDefect κ₀ d₀)).comp hprofile
  have hdefect : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileDefect n (ε n) (δ n) (d n))) atTop
      (𝓝 (profileDefect κ₀ d₀)) := by
    simpa [Function.comp_def] using (continuous_snd.tendsto
      (profileFactor κ₀ d₀, profileDefect κ₀ d₀)).comp hprofile
  have hc' : Tendsto (fun n => ENNReal.ofReal (c n)) atTop
      (𝓝 (ENNReal.ofReal c₀)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hc
  have hfactor' := ENNReal.Tendsto.mul hc'
    (Or.inr ENNReal.ofReal_ne_top) hfactor (Or.inr ENNReal.ofReal_ne_top)
  have hdefect' := ENNReal.Tendsto.mul hc'
    (Or.inr ENNReal.ofReal_ne_top) hdefect (Or.inr ENNReal.ofReal_ne_top)
  simpa [profileFactor, profileDefect] using hfactor'.prodMk_nhds hdefect'

/-! ### Zero-share weighted limit -/

/-- The same weighted profile bridge at the zero-share endpoint.  The
finite defect is totalized there, so the only endpoint-specific input is the
nonnegative limit of the distance sequence. -/
theorem dpFiniteProfile_weighted_factor_defect_tendsto_of_zero_share
    {ε δ d c : ℕ → ℝ} {d₀ c₀ : ℝ}
    (hd₀ : 0 ≤ d₀)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hd : Tendsto d atTop (𝓝 d₀))
    (hc : Tendsto c atTop (𝓝 c₀))
    (_hc_nonneg : ∀ n, 0 ≤ c n) :
    Tendsto
      (fun n =>
        (ENNReal.ofReal (c n) *
            ENNReal.ofReal (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
          ENNReal.ofReal (c n) *
            ENNReal.ofReal (dpFiniteProfileDefect n (ε n) (δ n) (d n))))
      atTop
      (𝓝 (ENNReal.ofReal c₀ * profileFactor 0 d₀,
        ENNReal.ofReal c₀ * profileDefect 0 d₀)) := by
  have hprofile := dpFiniteProfile_factor_defect_tendsto_of_zero_share
    hd₀ hκ hd
  have hfactor : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileFactor n (ε n) (δ n) (d n))) atTop
      (𝓝 (profileFactor 0 d₀)) := by
    simpa [Function.comp_def] using (continuous_fst.tendsto
      (profileFactor 0 d₀, profileDefect 0 d₀)).comp hprofile
  have hdefect : Tendsto
      (fun n => ENNReal.ofReal
        (dpFiniteProfileDefect n (ε n) (δ n) (d n))) atTop
      (𝓝 (profileDefect 0 d₀)) := by
    simpa [Function.comp_def] using (continuous_snd.tendsto
      (profileFactor 0 d₀, profileDefect 0 d₀)).comp hprofile
  have hc' : Tendsto (fun n => ENNReal.ofReal (c n)) atTop
      (𝓝 (ENNReal.ofReal c₀)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hc
  have hfactor' := ENNReal.Tendsto.mul hc'
    (Or.inr ENNReal.ofReal_ne_top) hfactor (Or.inr ENNReal.ofReal_ne_top)
  have hdefect' := ENNReal.Tendsto.mul hc'
    (Or.inr ENNReal.ofReal_ne_top) hdefect (Or.inr ENNReal.ofReal_ne_top)
  simpa [profileFactor, profileDefect, profileDefect_zero hd₀] using
    hfactor'.prodMk_nhds hdefect'

/-! ### Finite-transition DP normalizations -/

/-- In the finite transition regime, the sampling share multiplies the
finite profile factor and defect with the corresponding explicit limit. -/
theorem dpBudget_finiteLambda_sampling_profile_factor_defect_tendsto
    {ε δ d : ℕ → ℝ} {lambda₀ κ₀ d₀ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda₀))
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto
      (fun n =>
        (ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)) *
            ENNReal.ofReal
              (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
          ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)) *
            ENNReal.ofReal
              (dpFiniteProfileDefect n (ε n) (δ n) (d n))))
      atTop
      (𝓝 (ENNReal.ofReal (lambda₀ / (1 + lambda₀)) *
          profileFactor κ₀ d₀,
        ENNReal.ofReal (lambda₀ / (1 + lambda₀)) *
          profileDefect κ₀ d₀)) := by
  exact dpFiniteProfile_weighted_factor_defect_tendsto
    hκ₀ hκ hκne hd
    (dpBudget_finiteLambda_limit ε δ hε hδ hγ hlambda)
    (by
      intro n
      unfold dpSamplingShare
      apply div_nonneg
      · exact inv_nonneg.mpr (by
          unfold dpSigmaSq
          positivity)
      · positivity)

/-- The same finite-transition bridge with the variance normalization
`n * dpSigmaSq`.  Its coefficient limit is the reciprocal of the sampling
share, so this form is useful when a risk calculation is written in the
paper's common variance scale. -/
theorem dpBudget_finiteLambda_variance_profile_factor_defect_tendsto
    {ε δ d : ℕ → ℝ} {lambda₀ κ₀ d₀ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda₀))
    (hlambda0 : 0 < lambda₀)
    (hκ₀ : 0 < κ₀)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto
      (fun n : ℕ =>
        (ENNReal.ofReal ((n : ℝ) * dpSigmaSq n (ε n) (δ n)) *
            ENNReal.ofReal
              (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
          ENNReal.ofReal ((n : ℝ) * dpSigmaSq n (ε n) (δ n)) *
            ENNReal.ofReal
              (dpFiniteProfileDefect n (ε n) (δ n) (d n))))
      atTop
      (𝓝 (ENNReal.ofReal ((1 + lambda₀) / lambda₀) *
          profileFactor κ₀ d₀,
        ENNReal.ofReal ((1 + lambda₀) / lambda₀) *
          profileDefect κ₀ d₀)) := by
  exact dpFiniteProfile_weighted_factor_defect_tendsto
    hκ₀ hκ hκne hd
    (dpBudget_finiteLambda_variance_limit ε δ hε hδ hγ hlambda hlambda0)
    (by
      intro n
      have hn : 0 ≤ (n : ℝ) := by positivity
      exact mul_nonneg hn (by
        unfold dpSigmaSq
        positivity))

/-! ### The three scalar finite-transition limits used together -/

/-- The sampling share, common variance normalization, and privacy
information normalization have one explicit finite-transition joint limit.
This is the scalar package consumed by the weighted profile theorem above. -/
theorem dpBudget_finiteLambda_joint_scale_limit
    (ε δ : ℕ → ℝ) {lambda₀ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda₀))
    (hlambda0 : 0 < lambda₀) :
    Tendsto
      (fun n : ℕ =>
        (dpSamplingShare n (ε n) (δ n),
          ((n : ℝ) * dpSigmaSq n (ε n) (δ n),
            dpSigmaSq n (ε n) (δ n) *
              (dpTau n (ε n) (δ n)) ^ 2)))
      atTop
      (𝓝 (lambda₀ / (1 + lambda₀),
        ((1 + lambda₀) / lambda₀, 1 + lambda₀))) := by
  have hshare := dpBudget_finiteLambda_limit ε δ hε hδ hγ hlambda
  have hvariance := dpBudget_finiteLambda_variance_limit ε δ hε hδ hγ
    hlambda hlambda0
  have hinfo : Tendsto
      (fun n => dpSigmaSq n (ε n) (δ n) *
        (dpTau n (ε n) (δ n)) ^ 2) atTop (𝓝 (1 + lambda₀)) := by
    have hsum : Tendsto
        (fun n => 1 + dpLambda n (ε n) (δ n)) atTop
        (𝓝 (1 + lambda₀)) :=
      (tendsto_const_nhds.add hlambda)
    apply hsum.congr'
    filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hγn hn
    rw [dpSigmaSq_mul_dpTau_sq_eq_one_add_dpLambda
      (n := n) (ε := ε n) (δ := δ n) (by exact_mod_cast hn) hγn]
  exact hshare.prodMk_nhds (hvariance.prodMk_nhds hinfo)


/-- The zero-transition endpoint has a joint finite-coordinate scale limit:
`dpSamplingShare` tends to zero while the information normalization
`dpSigmaSq * dpTau^2` tends to one.  The common variance normalization
`n * dpSigmaSq` diverges separately; its endpoint is recorded by
`dpSigmaSq_mul_nat_tendsto_atTop_of_lambda_zero`.  Eventual positivity of the
one-record scale keeps all identities on the genuine positive-budget tail. -/
theorem dpBudget_zeroLambda_joint_scale_limit
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ =>
        (dpSamplingShare n (ε n) (δ n),
          dpSigmaSq n (ε n) (δ n) *
            (dpTau n (ε n) (δ n)) ^ 2))
      atTop (𝓝 (0, 1)) := by
  have hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 :=
    hγ.mono fun n hn => ne_of_gt hn
  have hshare : Tendsto
      (fun n => dpSamplingShare n (ε n) (δ n)) atTop (𝓝 0) :=
    dpSamplingShare_tendsto_zero_of_lambda ε δ hε hδ hγne hlambda
  have hinfo : Tendsto
      (fun n => dpSigmaSq n (ε n) (δ n) *
        (dpTau n (ε n) (δ n)) ^ 2) atTop (𝓝 1) := by
    have hsum : Tendsto
        (fun n => 1 + dpLambda n (ε n) (δ n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hlambda
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hγn
    rw [dpSigmaSq_mul_dpTau_sq_eq_one_add_dpLambda
      (n := n) (ε := ε n) (δ := δ n) (by exact_mod_cast hn) hγn.ne']
  exact hshare.prodMk_nhds hinfo

/-- At the zero-transition endpoint, the sampling-share normalization kills
the finite profile factor and defect after multiplication by the explicit
zero-share profile limit. -/
theorem dpBudget_zeroLambda_sampling_profile_factor_defect_tendsto
    (ε δ d : ℕ → ℝ) {d₀ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    (hd₀ : 0 ≤ d₀)
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto
      (fun n =>
        (ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)) *
            ENNReal.ofReal
              (dpFiniteProfileFactor n (ε n) (δ n) (d n)),
          ENNReal.ofReal (dpSamplingShare n (ε n) (δ n)) *
            ENNReal.ofReal
              (dpFiniteProfileDefect n (ε n) (δ n) (d n))))
      atTop (𝓝 (0, 0)) := by
  have hγne : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 :=
    hγ.mono fun n hn => ne_of_gt hn
  have hshare : Tendsto
      (fun n => dpSamplingShare n (ε n) (δ n)) atTop (𝓝 0) :=
    dpSamplingShare_tendsto_zero_of_lambda ε δ hε hδ hγne hlambda
  have hweighted := dpFiniteProfile_weighted_factor_defect_tendsto_of_zero_share
    hd₀ hκ hd hshare (by
      intro n
      unfold dpSamplingShare
      apply div_nonneg
      · exact inv_nonneg.mpr (by
          unfold dpSigmaSq
          positivity)
      · positivity)
  simpa using hweighted

end FormalDP
