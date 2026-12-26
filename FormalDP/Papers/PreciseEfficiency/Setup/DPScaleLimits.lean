import FormalDP.Analysis.Asymptotics
import FormalDP.Papers.PreciseEfficiency.Setup.DPScales
import FormalDP.Papers.PreciseEfficiency.Setup.Scales

/-!
# DP scale identities and the common-scale endpoint

These are the elementary identities used when the DP paper passes between
the privacy scale `τ`, the transition scale `λ`, and the common variance
scale `σ²`.  They are kept separate from mechanism and profile modules.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace FormalDP

/-- 非负序列的 `n cₙ² → λ`（有限）蕴含 `cₙ → 0`。
用于从有限 transition 坐标推出查询尺度趋零；共享上下界保留同一入口。 -/
theorem countState_tendsto_zero_of_nat_mul_sq_tendsto
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => (n : ℝ) * c n ^ 2) atTop (𝓝 lambda_lim)) :
    Tendsto c atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hsq : Tendsto (fun n : ℕ => c n ^ 2) atTop (𝓝 0) := by
    have hprod := hlambda.mul hinv
    have hprod' : Tendsto (fun n : ℕ => ((n : ℝ) * c n ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hprod
    apply hprod'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    field_simp
  have habs : Tendsto (fun n : ℕ => |c n|) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  apply habs.congr'
  filter_upwards [] with n
  exact abs_of_nonneg (hc n)

/-- The DP transition coordinate is the squared privacy scale divided by the
sample size.  This is the exact identity `λₙ = τₙ² / n` before division. -/
theorem dpTau_sq_eq_nat_mul_dpLambda (n : ℕ) (ε δ : ℝ) :
    dpTau n ε δ ^ 2 = (n : ℝ) * dpLambda n ε δ := by
  unfold dpTau dpLambda dpGamma
  ring

/-- At a positive, nonzero budget, the common variance scale has the
manuscript form `σ² = (1 + λ) / τ²`. -/
theorem dpSigmaSq_eq_one_add_lambda_div_dpTau_sq {n : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hγ : dpGamma ε δ ≠ 0) :
    dpSigmaSq n ε δ =
      (1 + dpLambda n ε δ) / (dpTau n ε δ) ^ 2 := by
  have hτ : dpTau n ε δ ^ 2 = (n : ℝ) * dpLambda n ε δ :=
    dpTau_sq_eq_nat_mul_dpLambda n ε δ
  rw [dpSigmaSq_eq_one_add_lambda_div hn hγ, hτ]

/-- The product of common variance and privacy information is exactly
`1 + λ` at every positive, nonzero-budget index. -/
theorem dpSigmaSq_mul_dpTau_sq_eq_one_add_dpLambda {n : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hγ : dpGamma ε δ ≠ 0) :
    dpSigmaSq n ε δ * (dpTau n ε δ) ^ 2 = 1 + dpLambda n ε δ := by
  rw [dpSigmaSq_eq_one_add_lambda_div_dpTau_sq hn hγ]
  have hτne : dpTau n ε δ ≠ 0 := by
    rw [dpTau_eq]
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)) hγ
  field_simp [hτne]

/-! The DP scales discharge the local mean coefficient.  Eventual strict
positivity of the one-record scale is necessary at the zero transition limit:
if `γₙ` is exactly zero on a subsequence, the coefficient is zero there rather
than the sampling value one. -/

theorem dpGamma_mul_nat_mul_sqrt_dpSigmaSq_tendsto
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda_lim)) :
    Tendsto
      (fun n : ℕ => dpGamma (ε n) (δ n) * (n : ℝ) *
        Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop
      (𝓝 (Real.sqrt (1 + lambda_lim))) := by
  have heq :
      (fun n : ℕ => dpGamma (ε n) (δ n) * (n : ℝ) *
        Real.sqrt (dpSigmaSq n (ε n) (δ n))) =ᶠ[atTop]
      (fun n : ℕ => Real.sqrt (1 + dpLambda n (ε n) (δ n))) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hγn
    let x := dpGamma (ε n) (δ n) * (n : ℝ) *
      Real.sqrt (dpSigmaSq n (ε n) (δ n))
    have hσ : 0 ≤ dpSigmaSq n (ε n) (δ n) := by
      rw [dpSigmaSq_eq]
      positivity
    have hσpos : 0 < dpSigmaSq n (ε n) (δ n) :=
      dpSigmaSq_pos_of_pos hn (hε n) (hδ n) (ne_of_gt hγn)
    have hsquare : x ^ 2 = 1 + dpLambda n (ε n) (δ n) := by
      dsimp [x]
      rw [mul_pow, Real.sq_sqrt hσ]
      have hscale := dpSigmaSq_mul_dpTau_sq_eq_one_add_dpLambda
        (n := n) (ε := ε n) (δ := δ n) hn (ne_of_gt hγn)
      rw [dpTau_eq] at hscale
      nlinarith
    have hx : 0 ≤ x := by
      dsimp [x]
      positivity
    calc
      dpGamma (ε n) (δ n) * (n : ℝ) *
          Real.sqrt (dpSigmaSq n (ε n) (δ n)) = |x| := (abs_of_nonneg hx).symm
      _ = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
      _ = Real.sqrt (1 + dpLambda n (ε n) (δ n)) := by rw [hsquare]
  have hlim : Tendsto
      (fun n : ℕ => Real.sqrt (1 + dpLambda n (ε n) (δ n))) atTop
      (𝓝 (Real.sqrt (1 + lambda_lim))) := by
    have harg : Tendsto (fun n : ℕ => 1 + dpLambda n (ε n) (δ n)) atTop
        (𝓝 (1 + lambda_lim)) := by
      simpa using
        (tendsto_const_nhds (x := (1 : ℝ))).add hlambda
    exact Real.continuous_sqrt.continuousAt.tendsto.comp harg
  exact hlim.congr' heq.symm

/-- Under the original nonnegative budgets, τₙ → ∞ discharges the
nonzero-scale requirement. The transition mean coefficient is √(1+λ), also
at λ = 0 and with finitely many exactly zero-budget indices. -/
theorem dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda_lim)) :
    Tendsto (fun n : ℕ => dpTau n (ε n) (δ n) *
      Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop
      (𝓝 (Real.sqrt (1 + lambda_lim))) := by
  simpa only [dpTau_eq, mul_comm (dpGamma _ _) (_ : ℝ)] using
    dpGamma_mul_nat_mul_sqrt_dpSigmaSq_tendsto ε δ hε hδ
      (dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ) hlambda

/- The all-regime assumption `τₙ → ∞` alone already makes the common
   variance vanish.  No relationship between the privacy coordinates is
   needed for this endpoint. -/
theorem dpSigmaSq_tendsto_zero_of_tau_atTop
    (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hτinv : Tendsto
      (fun n => (dpTau n (ε n) (δ n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hτ
  have hτsq : Tendsto
      (fun n => (dpTau n (ε n) (δ n))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa [pow_two] using hτinv.mul hτinv
  simpa [dpSigmaSq] using hn.add hτsq

/-! The common-scale local window used in the transition and sampling
    statements can always be chosen after the budget sequence is fixed. -/

/-- A slowly expanding common-scale window for a DP budget sequence.

The only scale input is `τₙ → ∞`, which implies `σₙ² → 0`.  The selected
radius is allowed to depend on the full sequence, and the two conclusions
are exactly the asymptotic requirements used by the manuscript: the local
radius diverges while its physical radius `Rₙ σₙ` vanishes. -/
theorem exists_dp_commonScale_slowWindow
    (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    ∃ R : ℕ → ℝ≥0,
      Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto
        (fun n => (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
        atTop (𝓝 0) := by
  have hσsq : Tendsto (fun n => dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) :=
    dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ
  have hσ : Tendsto
      (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hσsq
  exact exists_expanding_shrinking_radii
    (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)))
    (fun _ => Real.sqrt_nonneg _) hσ

/-- The slowly expanding common-scale window eventually lies in an open
model domain.  This is the window-selection wrapper used when the local
parameter set is written directly in affine common-scale coordinates. -/
theorem exists_dp_commonScale_slowWindow_in_domain
    {p : ℕ} {U : Set (E p)} (hU : IsOpen U)
    (θ₀ : E p) (hθ₀ : θ₀ ∈ U)
    (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    ∃ R : ℕ → ℝ≥0,
      Tendsto (fun n => (R n : ℝ)) atTop atTop ∧
      Tendsto
        (fun n => (R n : ℝ) * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
        atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u : E p, ‖u‖ ≤ (R n : ℝ) →
        θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • u ∈ U := by
  obtain ⟨R, hR, hphysical⟩ := exists_dp_commonScale_slowWindow ε δ hτ
  have hdomain := affineParameterWindows_eventually_subset hU θ₀ hθ₀
    (fun n => (R n : ℝ))
    (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)))
    (fun _ => Real.sqrt_nonneg _) hphysical
  exact ⟨R, hR, hphysical, hdomain⟩

/-- The exact finite-budget calibration has the same state covariance and
local mean limits as the theoretical scale γ. This includes λ = 0, κ = 0/1,
and arbitrary finite prefixes with zero budgets. -/
theorem dpCalibratedEta_scale_limits (ε δ : ℕ → ℝ) {κ lam : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    Tendsto (fun n => dpCalibratedEta κ (ε n) (δ n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * dpCalibratedEta κ (ε n) (δ n) ^ 2)
      atTop (𝓝 lam) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
      Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 (Real.sqrt (1 + lam))) := by
  have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
    (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
  have hr := dpCalibrationRatio_tendsto_one_of_gamma ε δ hκ hκ1 hε hδ hγ0 hshare
    (dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ)
  have heq : ∀ n, dpCalibratedEta κ (ε n) (δ n) =
      dpCalibrationRatio κ (ε n) (δ n) * dpGamma (ε n) (δ n) :=
    fun n => dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg hκ hκ1 (hε n) (hδ n)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [heq, mul_zero] using hr.mul hγ0
  · have hi := (hr.pow 2).mul hlambda
    simp only [one_pow, one_mul] at hi
    refine hi.congr' (Filter.Eventually.of_forall fun n => ?_)
    dsimp only
    rw [heq, dpLambda]
    ring
  · have hi := hr.mul (dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlambda)
    simp only [one_mul] at hi
    refine hi.congr' (Filter.Eventually.of_forall fun n => ?_)
    dsimp only
    rw [heq, dpTau_eq]
    ring

/-- The block scale of the compact localization construction. A fixed
positive asymptotic fraction of the observations preserves a diverging
privacy scale and changes the finite transition parameter from λ to aλ. -/
theorem dpBlock_scale_limits (m : ℕ → ℕ) {a lam : ℝ}
    (ha : 0 < a)
    (hm : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    Tendsto m atTop atTop ∧
    Tendsto (fun n => dpTau (m n) (ε n) (δ n)) atTop atTop ∧
    Tendsto (fun n => dpLambda (m n) (ε n) (δ n)) atTop (𝓝 (a * lam)) ∧
    Tendsto (fun n => Real.sqrt (dpSigmaSq (m n) (ε n) (δ n))) atTop (𝓝 0) ∧
    Tendsto (fun n => dpTau (m n) (ε n) (δ n) *
      Real.sqrt (dpSigmaSq (m n) (ε n) (δ n))) atTop (𝓝 (Real.sqrt (1 + a * lam))) := by
  have hmn : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    refine (hm.pos_mul_atTop ha tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  have hmnat : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.mp hmn
  have hmt : Tendsto (fun n => dpTau (m n) (ε n) (δ n)) atTop atTop := by
    refine (hm.pos_mul_atTop ha hτ).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    simp only [dpTau]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have hml : Tendsto (fun n => dpLambda (m n) (ε n) (δ n)) atTop (𝓝 (a * lam)) := by
    refine (hm.mul hlambda).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    simp only [dpLambda]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have hs : Tendsto (fun n => dpSigmaSq (m n) (ε n) (δ n)) atTop (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero.comp hmn).add
      ((tendsto_inv_atTop_zero.comp hmt).pow 2)
    simpa [dpSigmaSq] using hi
  have hroot : Tendsto (fun n => Real.sqrt (dpSigmaSq (m n) (ε n) (δ n)))
      atTop (𝓝 0) := by simpa using hs.sqrt
  refine ⟨hmnat, hmt, hml, hroot, ?_⟩
  have heq : (fun n => Real.sqrt (1 + dpLambda (m n) (ε n) (δ n))) =ᶠ[atTop]
      (fun n => dpTau (m n) (ε n) (δ n) * Real.sqrt (dpSigmaSq (m n) (ε n) (δ n))) := by
    filter_upwards [hmnat.eventually (eventually_gt_atTop 0),
      hmt.eventually (eventually_gt_atTop 0)] with n hn ht
    have hg : dpGamma (ε n) (δ n) ≠ 0 := by
      intro h
      simp [dpTau, h] at ht
    have hs0 : 0 ≤ dpSigmaSq (m n) (ε n) (δ n) := by unfold dpSigmaSq; positivity
    have hsq : (dpTau (m n) (ε n) (δ n) *
        Real.sqrt (dpSigmaSq (m n) (ε n) (δ n))) ^ 2 =
        1 + dpLambda (m n) (ε n) (δ n) := by
      rw [mul_pow, Real.sq_sqrt hs0, mul_comm]
      exact dpSigmaSq_mul_dpTau_sq_eq_one_add_dpLambda hn hg
    rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _))]
  exact ((tendsto_const_nhds.add hml).sqrt).congr' heq

/-- Original-budget calibration for a varying sample block. These are all
four scale hypotheses of the compact uniform multinomial limit. -/
theorem dpCalibratedEta_block_scale_limits (m : ℕ → ℕ) {a κ lam : ℝ}
    (ha : 0 < a)
    (hm : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    Tendsto m atTop atTop ∧
    Tendsto (fun n => dpCalibratedEta κ (ε n) (δ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (dpSigmaSq (m n) (ε n) (δ n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (m n : ℝ) * dpCalibratedEta κ (ε n) (δ n) ^ 2)
      atTop (𝓝 (a * lam)) ∧
    Tendsto (fun n => (dpCalibratedEta κ (ε n) (δ n) * (m n : ℝ)) *
      Real.sqrt (dpSigmaSq (m n) (ε n) (δ n))) atTop (𝓝 (Real.sqrt (1 + a * lam))) := by
  obtain ⟨hmnat, hmt, hml, hs, hmean⟩ := dpBlock_scale_limits m ha hm ε δ hε hδ hτ hlambda
  obtain ⟨hη, hηvar, _⟩ := dpCalibratedEta_scale_limits ε δ hκ hκ1 hε hδ hτ hshare hlambda
  refine ⟨hmnat, hη, hs, ?_, ?_⟩
  · refine (hm.mul hηvar).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  · have hγ0 := countState_tendsto_zero_of_nat_mul_sq_tendsto
      (fun n => dpGamma (ε n) (δ n)) (fun n => dpGamma_nonneg (hε n) (hδ n)) hlambda
    have hr := dpCalibrationRatio_tendsto_one_of_gamma ε δ hκ hκ1 hε hδ hγ0 hshare
      (dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ)
    have hprod := hr.mul hmean
    simp only [one_mul] at hprod
    refine hprod.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg hκ hκ1 (hε n) (hδ n), dpTau]
    ring

/-- In the sampling regime a positive-fraction block has a vanishing actual
calibrated noise weight. Budgets retain their original full-sample index. -/
theorem dpCalibratedNoiseWeight_block_tendsto_zero (b : ℕ → ℕ) {a κ : ℝ}
    (ha : 0 < a)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (((b n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
      Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)))⁻¹) ^ 2) atTop (𝓝 0) := by
  have hbn : Tendsto (fun n => (b n : ℝ)) atTop atTop := by
    refine (hb.pos_mul_atTop ha tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  have hbl : Tendsto (fun n => dpLambda (b n) (ε n) (δ n)) atTop atTop := by
    refine (hb.pos_mul_atTop ha hlam).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [dpLambda]
    field_simp
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hr := dpCalibrationRatio_tendsto_one_of_gamma ε δ hκ hκ1 hε hδ hγ0 hshare hγ
  have hw : Tendsto (fun n => (dpSigmaSq (b n) (ε n) (δ n))⁻¹ /
      (dpTau (b n) (ε n) (δ n)) ^ 2) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => 1 + dpLambda (b n) (ε n) (δ n)) atTop atTop :=
      tendsto_const_nhds.add_atTop hbl
    refine (tendsto_inv_atTop_zero.comp hsum).congr' ?_
    filter_upwards [hbn.eventually (eventually_gt_atTop (0 : ℝ)), hγ] with n hbn hγn
    have hbpos : 0 < b n := by exact_mod_cast hbn
    have ht : dpTau (b n) (ε n) (δ n) ≠ 0 := by
      rw [dpTau]
      exact mul_ne_zero hbn.ne' hγn.ne'
    dsimp only [Function.comp_apply]
    rw [dpSigmaSq_eq_one_add_lambda_div_dpTau_sq hbpos hγn.ne']
    have hl : 1 + dpLambda (b n) (ε n) (δ n) ≠ 0 :=
      ne_of_gt (by linarith [dpLambda_nonneg (b n) (ε n) (δ n)])
    field_simp
  have hh := ((hr.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).pow 2).mul hw
  simp only [inv_one, one_pow, mul_zero] at hh
  exact hh.congr (fun n => (dpCalibratedNoiseWeight_eq (b n) hκ hκ1 (hε n) (hδ n)).symm)

/-- Output correction after Gaussian covariance completion of a sample block.
This is `b_a` in `eq:compact-gaussian-completion`. -/
def dpBlockOutputScale (a lam : ℝ) : ℝ := Real.sqrt ((1 + lam) / (1 + a * lam))

theorem dpBlockOutputScale_pos {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) :
    0 < dpBlockOutputScale a lam := by
  unfold dpBlockOutputScale
  exact Real.sqrt_pos.2 (div_pos (by positivity) (by positivity))

theorem dpBlockOutputScale_sq {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) :
    dpBlockOutputScale a lam ^ 2 = (1 + lam) / (1 + a * lam) := by
  exact Real.sq_sqrt (div_nonneg (by positivity) (by positivity))

/-- Covariance completion enlarges the readout scale when a block uses at
most the full sample. Thus its inverse contracts each chart window. -/
theorem one_le_dpBlockOutputScale {a lam : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hlam : 0 ≤ lam) :
    1 ≤ dpBlockOutputScale a lam := by
  rw [dpBlockOutputScale, Real.one_le_sqrt]
  apply (le_div_iff₀ (by positivity : 0 < 1 + a * lam)).mpr
  nlinarith [mul_le_mul_of_nonneg_right ha1 hlam]

/-- Retaining at least half the sample bounds the squared risk correction
by two, uniformly in the finite privacy/sampling ratio. -/
theorem dpBlockOutputScale_sq_le_two {a lam : ℝ}
    (ha : (1 : ℝ) / 2 ≤ a) (hlam : 0 ≤ lam) :
    dpBlockOutputScale a lam ^ 2 ≤ 2 := by
  have ha0 : 0 ≤ a := by linarith
  rw [dpBlockOutputScale_sq ha0 hlam]
  apply (div_le_iff₀ (by positivity : 0 < 1 + a * lam)).mpr
  nlinarith [mul_le_mul_of_nonneg_right ha hlam]

theorem dpBlockOutputScale_mul_sqrt {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) :
    dpBlockOutputScale a lam * Real.sqrt (1 + a * lam) = Real.sqrt (1 + lam) := by
  have hd : 0 < 1 + a * lam := by positivity
  rw [dpBlockOutputScale, Real.sqrt_div (by positivity), div_mul_cancel₀ _
    (ne_of_gt (Real.sqrt_pos.2 hd))]

/-- The completed block's mean is the original chart mean at `h / b_a`. -/
theorem dpBlockOutputScale_mean {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) :
    Real.sqrt (1 + lam) * (dpBlockOutputScale a lam)⁻¹ =
      Real.sqrt (1 + a * lam) := by
  rw [← dpBlockOutputScale_mul_sqrt ha hlam]
  field_simp [(dpBlockOutputScale_pos ha hlam).ne']

@[simp] theorem dpBlockOutputScale_zero (a : ℝ) : dpBlockOutputScale a 0 = 1 := by
  simp [dpBlockOutputScale]

@[simp] theorem dpBlockOutputScale_one {lam : ℝ} (hlam : 0 ≤ lam) :
    dpBlockOutputScale 1 lam = 1 := by
  have h : 1 + lam ≠ 0 := ne_of_gt (by positivity)
  simp [dpBlockOutputScale, h]

/-- The squared output/risk correction tends to one as the retained sample
fraction tends to one. The limit includes the zero-noise regime. -/
theorem dpBlockOutputScale_sq_tendsto {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun a : ℝ => dpBlockOutputScale a lam ^ 2) (𝓝 1) (𝓝 1) := by
  have hd : 1 + (1 : ℝ) * lam ≠ 0 := ne_of_gt (by positivity)
  have hratio := (tendsto_const_nhds (x := 1 + lam)).div
    (tendsto_const_nhds.add (tendsto_id.mul_const lam)) hd
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  have hpow := hsqrt.pow 2
  have hd' : 1 + lam ≠ 0 := by simpa only [one_mul] using hd
  simpa [dpBlockOutputScale, hd'] using hpow

/-- Deterministic first block for main-sample fraction `a`. For
`a = 1 - 1/ℓ` this is the manuscript's `⌊n/ℓ⌋`. -/
def dpPilotBlock (a : ℝ) (n : ℕ) : ℕ := ⌊(1 - a) * (n : ℝ)⌋₊

/-- The unused observations form the second block. -/
def dpMainBlock (a : ℝ) (n : ℕ) : ℕ := n - dpPilotBlock a n

theorem dpPilotBlock_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : dpPilotBlock a n ≤ n := by
  apply Nat.floor_le_of_le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The split uses exactly the original sample, including empty initial blocks. -/
theorem dpPilotBlock_add_mainBlock {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    dpPilotBlock a n + dpMainBlock a n = n := by
  exact Nat.add_sub_of_le (dpPilotBlock_le ha n)

theorem dpPilotBlock_fraction_tendsto {a : ℝ} (ha : a ≤ 1) :
    Tendsto (fun n => (dpPilotBlock a n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - a)) := by
  exact (tendsto_nat_floor_mul_div_atTop (sub_nonneg.mpr ha)).comp tendsto_natCast_atTop_atTop

theorem dpMainBlock_fraction_tendsto {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (fun n => (dpMainBlock a n : ℝ) / (n : ℝ)) atTop (𝓝 a) := by
  have hi := (tendsto_const_nhds (x := (1 : ℝ))).sub (dpPilotBlock_fraction_tendsto ha1)
  simp only [sub_sub_cancel] at hi
  apply hi.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [dpMainBlock, Nat.cast_sub (dpPilotBlock_le ha n), sub_div, div_self hnR]

/-- The pilot fourth-moment envelope is controlled by the square of the main
block variance. The fraction loss is explicit and independent of the budget;
the identity remains valid at exactly zero budgets. -/
theorem dpPilot_fourthMoment_scale_bound {u b : ℕ} {f : ℝ}
    (hb : 0 < b) (hf : 0 < f) (hu : f * (b : ℝ) ≤ (u : ℝ)) (ε δ : ℝ) :
    (u : ℝ)⁻¹ ^ 2 + ((u : ℝ) * dpGamma ε δ)⁻¹ ^ 4 ≤
      (f⁻¹ ^ 2 + f⁻¹ ^ 4) * dpSigmaSq b ε δ ^ 2 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hfb : 0 < f * (b : ℝ) := mul_pos hf hbR
  have huR : (0 : ℝ) < u := hfb.trans_le hu
  have hi : (u : ℝ)⁻¹ ≤ f⁻¹ * (b : ℝ)⁻¹ := by
    simpa only [mul_inv_rev, mul_comm] using (inv_le_inv₀ huR hfb).mpr hu
  have h2 := pow_le_pow_left₀ (inv_nonneg.mpr huR.le) hi 2
  have h4 := pow_le_pow_left₀ (inv_nonneg.mpr huR.le) hi 4
  have hσ0 : 0 ≤ dpSigmaSq b ε δ := by unfold dpSigmaSq; positivity
  have hs : (b : ℝ)⁻¹ ^ 2 ≤ dpSigmaSq b ε δ ^ 2 := by
    apply pow_le_pow_left₀ (inv_nonneg.mpr hbR.le)
    unfold dpSigmaSq
    exact le_add_of_nonneg_right (sq_nonneg _)
  have ht : (dpTau b ε δ)⁻¹ ^ 4 ≤ dpSigmaSq b ε δ ^ 2 := by
    have h : (dpTau b ε δ)⁻¹ ^ 2 ≤ dpSigmaSq b ε δ := by
      unfold dpSigmaSq
      exact le_add_of_nonneg_left (inv_nonneg.mpr hbR.le)
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h 2
  have hp : ((u : ℝ) * dpGamma ε δ)⁻¹ ^ 4 ≤ f⁻¹ ^ 4 * dpSigmaSq b ε δ ^ 2 := by
    calc
      _ = (u : ℝ)⁻¹ ^ 4 * (dpGamma ε δ)⁻¹ ^ 4 := by simp [mul_inv_rev, mul_pow, mul_comm]
      _ ≤ (f⁻¹ * (b : ℝ)⁻¹) ^ 4 * (dpGamma ε δ)⁻¹ ^ 4 :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = f⁻¹ ^ 4 * (dpTau b ε δ)⁻¹ ^ 4 := by simp [dpTau, mul_inv_rev, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  have hs' : (u : ℝ)⁻¹ ^ 2 ≤ f⁻¹ ^ 2 * dpSigmaSq b ε δ ^ 2 := by
    exact h2.trans (by simpa only [mul_pow] using mul_le_mul_of_nonneg_left hs (sq_nonneg (f⁻¹)))
  calc
    _ ≤ f⁻¹ ^ 2 * dpSigmaSq b ε δ ^ 2 + f⁻¹ ^ 4 * dpSigmaSq b ε δ ^ 2 := add_le_add hs' hp
    _ = _ := by ring

/-- The exact main-block/full-sample variance ratio for a positive limiting
sample fraction. The finite transition limit may be zero; no division by
that limit is used. -/
theorem dpBlock_varianceRatio_tendsto (b : ℕ → ℕ) {a lam : ℝ}
    (ha : 0 < a)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    Tendsto (fun n => dpSigmaSq (b n) (ε n) (δ n) / dpSigmaSq n (ε n) (δ n))
      atTop (𝓝 ((1 + a * lam) / (a ^ 2 * (1 + lam)))) := by
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  obtain ⟨hbtop, _, hblambda, _, _⟩ := dpBlock_scale_limits b ha hb ε δ hε hδ hτ hlambda
  have hi := ((tendsto_const_nhds (x := (1 : ℝ))).add hblambda).div
    ((hb.pow 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hlambda))
    (by positivity : a ^ 2 * (1 + lam) ≠ 0)
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hbtop.eventually (eventually_gt_atTop 0),
    dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hbn hγ
  change (1 + dpLambda (b n) (ε n) (δ n)) /
      (((b n : ℝ) / (n : ℝ)) ^ 2 * (1 + dpLambda n (ε n) (δ n))) =
        dpSigmaSq (b n) (ε n) (δ n) / dpSigmaSq n (ε n) (δ n)
  rw [dpSigmaSq_eq_one_add_lambda_div_dpTau_sq hbn hγ.ne',
    dpSigmaSq_eq_one_add_lambda_div_dpTau_sq hn hγ.ne']
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hbR : (b n : ℝ) ≠ 0 := by exact_mod_cast hbn.ne'
  have hp : 1 + (n : ℝ) * dpGamma (ε n) (δ n) ^ 2 ≠ 0 := by positivity
  unfold dpTau dpLambda
  field_simp
  <;> ring

/-- Gaussian completion and the main-block/full-sample variance ratio
together cost exactly `a⁻²`. This tends to one as the pilot fraction vanishes. -/
theorem dpBlock_varianceRatio_mul_outputScale {a lam : ℝ}
    (ha : 0 < a) (hlam : 0 ≤ lam) :
    ((1 + a * lam) / (a ^ 2 * (1 + lam))) * dpBlockOutputScale a lam ^ 2 = a⁻¹ ^ 2 := by
  rw [dpBlockOutputScale_sq ha.le hlam]
  have h1 : 1 + lam ≠ 0 := by positivity
  have h2 : 1 + a * lam ≠ 0 := by positivity
  field_simp


/-- Positive sample fractions preserve both sample and effective privacy growth,
without requiring a finite transition limit. Budgets keep their original index. -/
theorem dpBlock_resources_tendsto (b : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto b atTop atTop ∧
      Tendsto (fun n => dpTau (b n) (ε n) (δ n)) atTop atTop := by
  have hbn : Tendsto (fun n => (b n : ℝ)) atTop atTop := by
    refine (hb.pos_mul_atTop ha tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  refine ⟨tendsto_natCast_atTop_iff.mp hbn, ?_⟩
  refine (hb.pos_mul_atTop ha hτ).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [dpTau]
  field_simp

/-- Fixed positive pilot fractions have negligible fourth-moment envelope
relative to the full-sample common variance, in every privacy regime. -/
theorem dpPilot_fourthMoment_normalized_tendsto (b : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => ((b n : ℝ)⁻¹ ^ 2 + ((b n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) /
      dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) := by
  let f := a / 2
  have hf : 0 < f := half_pos ha
  have hsmall : ∀ᶠ (n : ℕ) in atTop, f * (n : ℝ) ≤ (b n : ℝ) := by
    filter_upwards [hb.eventually (eventually_gt_nhds (show f < a by dsimp [f]; linarith)),
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    exact (le_div_iff₀ hnR).mp hn.le
  have hlim : Tendsto (fun n => (f⁻¹ ^ 2 + f⁻¹ ^ 4) * dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ).const_mul (f⁻¹ ^ 2 + f⁻¹ ^ 4)
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold dpSigmaSq; positivity) ?_ hlim
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : 0 < dpSigmaSq n (ε n) (δ n) := by unfold dpSigmaSq; positivity
  apply (div_le_iff₀ hs).mpr
  simpa only [pow_two, mul_assoc] using dpPilot_fourthMoment_scale_bound hn0 hf hn (ε n) (δ n)

/-- A negligible pilot block can still have diverging sample and privacy
resources and fourth localization envelope o(σ²). This supplies the sample
allocation in the sampling branch of compact finite-alphabet efficiency. -/
theorem exists_dpPilot_negligible_fourthMoment (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    ∃ b : ℕ → ℕ, (∀ n, b n ≤ n) ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n => dpTau (b n) (ε n) (δ n)) atTop atTop ∧
      Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ((b n : ℝ)⁻¹ ^ 2 + ((b n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) /
        dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) := by
  let v := fun j : ℕ => 1 / ((j : ℝ) + 2)
  let a := fun j => 1 - v j
  let b := fun j => dpPilotBlock (a j)
  have hv (j : ℕ) : 0 < v j := by dsimp [v]; positivity
  have ha0 (j : ℕ) : 0 ≤ a j := by
    have hi : v j ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    dsimp [a]; linarith
  have ha1 (j : ℕ) : a j ≤ 1 := by dsimp [a]; linarith [hv j]
  have hfrac (j : ℕ) : Tendsto (fun n => (b j n : ℝ) / (n : ℝ)) atTop (𝓝 (v j)) := by
    simpa only [b, a, sub_sub_cancel] using dpPilotBlock_fraction_tendsto (ha1 j)
  have hvt : Tendsto v atTop (𝓝 0) := by
    have hj : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [v, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hj
  let Q := fun j n => j ≤ b j n ∧ (j : ℝ) ≤ dpTau (b j n) (ε n) (δ n) ∧
    (b j n : ℝ) / (n : ℝ) ≤ 2 * v j ∧
    ((b j n : ℝ)⁻¹ ^ 2 + ((b j n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) /
      dpSigmaSq n (ε n) (δ n) ≤ v j
  have hQ (j : ℕ) : ∀ᶠ n in atTop, Q j n := by
    obtain ⟨hbn, hbt⟩ := dpBlock_resources_tendsto (b j) (hv j) (hfrac j) ε δ hτ
    have hm := dpPilot_fourthMoment_normalized_tendsto (b j) (hv j) (hfrac j) ε δ hτ
    filter_upwards [hbn.eventually_ge_atTop j, hbt.eventually_ge_atTop (j : ℝ),
      (hfrac j).eventually (eventually_lt_nhds (show v j < 2 * v j by linarith [hv j])),
      hm.eventually (eventually_lt_nhds (hv j))] with n hn ht hf he
    exact ⟨hn, ht, hf.le, he.le⟩
  obtain ⟨k, hk, hdiag⟩ := exists_eventual_diagonal Q hQ
  refine ⟨fun n => b (k n) n, fun n => dpPilotBlock_le (ha0 (k n)) n, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono' atTop (hdiag.mono fun n hn => hn.1) hk
  · exact tendsto_atTop_mono' atTop (hdiag.mono fun n hn => hn.2.1)
      (tendsto_natCast_atTop_atTop.comp hk)
  · apply squeeze_zero' (Eventually.of_forall fun n => by positivity)
      (hdiag.mono fun n hn => hn.2.2.1)
    simpa using (hvt.comp hk).const_mul 2
  · exact squeeze_zero' (Eventually.of_forall fun n => by unfold dpSigmaSq; positivity)
      (hdiag.mono fun n hn => hn.2.2.2) (hvt.comp hk)

set_option maxHeartbeats 1000000 in
/-- Windows for `eq:compact-pilot-block-choice` can grow monotonically while
absorbing any nonnegative stage-dependent error coefficient. In particular,
`G` may include both the fixed-split risk constant and the pilot fourth-moment
constant; no uniform bound on those constants is assumed. -/
theorem exists_dpCompact_window_growth (G : ℕ → ℝ) (hG : ∀ j, 0 ≤ G j) :
    ∃ R : ℕ → ℝ, (∀ j, 1 ≤ R j) ∧ Monotone R ∧ Tendsto R atTop atTop ∧
      Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / R j) atTop (𝓝 0) ∧
      Tendsto (fun j => G j / R j ^ 2) atTop (𝓝 0) := by
  classical
  let L := fun j : ℕ => (j : ℝ) + 2
  let S := fun j : ℕ => 1 + ∑ i ∈ Finset.range (j + 1), G i
  let R := fun j => L j ^ 3 * S j
  have hL (j : ℕ) : 1 ≤ L j := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hL0 (j : ℕ) : 0 < L j := lt_of_lt_of_le zero_lt_one (hL j)
  have hS (j : ℕ) : 1 ≤ S j := by
    dsimp [S]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => hG i)
  have hSj (j : ℕ) : G j ≤ S j := by
    have hi := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (j + 1)) => hG i)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))
    dsimp [S]
    linarith
  have hSm : Monotone S := by
    intro i j hij
    dsimp only [S]
    apply add_le_add le_rfl
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hij))
      (fun a ha hb => hG a)
  have hLm : Monotone L := by intro i j hij; dsimp [L]; exact_mod_cast Nat.add_le_add_right hij 2
  have hR (j : ℕ) : 1 ≤ R j := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hL j)) (hS j)
  have hRt : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (fun j => ?_)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds : Tendsto L atTop atTop)
    calc
      L j ≤ L j ^ 3 := le_self_pow₀ (hL j) (by norm_num)
      _ ≤ R j := le_mul_of_one_le_right (by positivity) (hS j)
  have hLi : Tendsto (fun j => (L j)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds : Tendsto L atTop atTop)
  refine ⟨R, hR, ?_, hRt, ?_, ?_⟩
  · intro i j hij
    exact mul_le_mul (pow_le_pow_left₀ (hL0 i).le (hLm hij) 3) (hSm hij)
      ((hS i).trans' zero_le_one) (by positivity [hL0 j])
  · apply squeeze_zero (fun j => by positivity [hR j]) (fun j => ?_) hLi
    have hden : 0 < R j := lt_of_lt_of_le zero_lt_one (hR j)
    apply (div_le_iff₀ hden).mpr
    dsimp [R]
    have he : (L j)⁻¹ * (L j ^ 3 * S j) = L j ^ 2 * S j := by
      field_simp [(hL0 j).ne']
    rw [he]
    exact le_mul_of_one_le_right (sq_nonneg _) (hS j)
  · have ht : Tendsto (fun j => (L j)⁻¹ ^ 6) atTop (𝓝 0) := by simpa using hLi.pow 6
    apply squeeze_zero (fun j => div_nonneg (hG j) (sq_nonneg _)) (fun j => ?_) ht
    have hden : 0 < R j ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hR j))
    apply (div_le_iff₀ hden).mpr
    have he : (L j)⁻¹ ^ 6 * R j ^ 2 = S j ^ 2 := by
      dsimp [R]
      field_simp [(hL0 j).ne']
    rw [he]
    exact (hSj j).trans (le_self_pow₀ (hS j) (by norm_num))

set_option maxHeartbeats 1000000 in
/-- One monotone sample-stage schedule gives the numerical conditions in
`eq:compact-pilot-diagonal` together with diverging pilot resources and a
vanishing pilot fraction. The coefficient `A j` may vary with the stage.
An arbitrary eventually valid predicate `P j n` is preserved, so actual
pilot moment bounds and fixed-window risk bounds can use the same index.
The last limit is for the fourth-moment envelope; actual pilot risks must
be connected through the retained predicate, not identified by definition. -/
theorem exists_dpCompact_pilot_window_diagonal
    (ε δ : ℕ → ℝ)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (R A : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hA : ∀ j, 0 ≤ A j)
    (hcoef : Tendsto (fun j => A j * ((2 * ((j : ℝ) + 2)) ^ 2 +
      (2 * ((j : ℝ) + 2)) ^ 4) / R j ^ 2) atTop (𝓝 0))
    (P : ℕ → ℕ → Prop) (hP : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ (∀ᶠ n in atTop, P (k n) n) ∧
      Tendsto (fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) atTop atTop ∧
      Tendsto (fun n => dpTau (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n)
        (ε n) (δ n)) atTop atTop ∧
      Tendsto (fun n => (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) / (n : ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R (k n) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun n => A (k n) *
        (((dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ)⁻¹ ^ 2) +
          ((dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) /
        (dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)) atTop (𝓝 0) := by
  let v := fun j : ℕ => 1 / ((j : ℝ) + 2)
  let a := fun j => 1 - v j
  let b := fun j => dpPilotBlock (a j)
  let f := fun j => v j / 2
  have hv (j : ℕ) : 0 < v j := by dsimp [v]; positivity
  have hf (j : ℕ) : 0 < f j := half_pos (hv j)
  have ha1 (j : ℕ) : a j ≤ 1 := by dsimp [a]; linarith [hv j]
  have hfrac (j : ℕ) : Tendsto (fun n => (b j n : ℝ) / (n : ℝ)) atTop (𝓝 (v j)) := by
    simpa only [b, a, sub_sub_cancel] using dpPilotBlock_fraction_tendsto (ha1 j)
  have hvt : Tendsto v atTop (𝓝 0) := by
    have hj : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [v, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hj
  have hσt : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  let Q := fun j n => P j n ∧ j ≤ b j n ∧ (j : ℝ) ≤ dpTau (b j n) (ε n) (δ n) ∧
    (b j n : ℝ) / (n : ℝ) ≤ 2 * v j ∧
    Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R j ^ 2 ≤ v j ∧
    0 < n ∧ f j * (n : ℝ) ≤ (b j n : ℝ)
  have hQ (j : ℕ) : ∀ᶠ n in atTop, Q j n := by
    obtain ⟨hbn, hbt⟩ := dpBlock_resources_tendsto (b j) (hv j) (hfrac j) ε δ hτ
    have hs : Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R j ^ 2)
        atTop (𝓝 0) := by simpa using hσt.mul_const (R j ^ 2)
    filter_upwards [hP j, hbn.eventually_ge_atTop j, hbt.eventually_ge_atTop (j : ℝ),
      (hfrac j).eventually (eventually_lt_nhds (show v j < 2 * v j by linarith [hv j])),
      hs.eventually (eventually_lt_nhds (hv j)), eventually_gt_atTop (0 : ℕ),
      (hfrac j).eventually (eventually_gt_nhds (show f j < v j by dsimp [f]; linarith [hv j]))]
      with n hn hb ht hfr hs hn0 hlo
    refine ⟨hn, hb, ht, hfr.le, hs.le, hn0, ?_⟩
    exact (le_div_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < n)).mp hlo.le
  obtain ⟨k, hkm, hk, hdiag⟩ := exists_monotone_eventual_diagonal Q hQ
  refine ⟨k, hkm, hk, hdiag.mono (fun n hn => hn.1), ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono' atTop (hdiag.mono fun n hn => hn.2.1) hk
  · exact tendsto_atTop_mono' atTop (hdiag.mono fun n hn => hn.2.2.1)
      (tendsto_natCast_atTop_atTop.comp hk)
  · apply squeeze_zero' (Eventually.of_forall fun n => by positivity)
      (hdiag.mono fun n hn => hn.2.2.2.1)
    simpa using (hvt.comp hk).const_mul 2
  · exact squeeze_zero' (Eventually.of_forall fun n => by positivity)
      (hdiag.mono fun n hn => hn.2.2.2.2.1) (hvt.comp hk)
  · apply squeeze_zero' (Eventually.of_forall fun n => by positivity [hA (k n)]) ?_ (hcoef.comp hk)
    filter_upwards [hdiag] with n hn
    have hn0 := hn.2.2.2.2.2.1
    have hlo := hn.2.2.2.2.2.2
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hσ : 0 < dpSigmaSq n (ε n) (δ n) := by unfold dpSigmaSq; positivity
    have hden : 0 < dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2 := by positivity [hR (k n)]
    have hi := mul_le_mul_of_nonneg_left
      (dpPilot_fourthMoment_scale_bound hn0 (hf (k n)) hlo (ε n) (δ n)) (hA (k n))
    have hfval : (f (k n))⁻¹ = 2 * ((k n : ℝ) + 2) := by simp [f, v, div_eq_mul_inv, mul_inv_rev, mul_comm]
    rw [hfval] at hi
    dsimp only [Function.comp_def]
    apply (div_le_iff₀ hden).mpr
    convert hi using 1
    field_simp [(hR (k n)).ne']


/-- Removing a negligible integer pilot block leaves asymptotically all the
original observations, with exact natural subtraction at every index. -/
theorem dpRemainingBlock_fraction_tendsto (b : ℕ → ℕ) (hle : ∀ n, b n ≤ n)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((n - b n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hi := (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  simp only [sub_zero] at hi
  apply hi.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Nat.cast_sub (hle n), sub_div, div_self hnR]


/-- Main-block sampling and calibrated noise weights in the original
full-sample normalization. The budget index is n, not the block size. -/
theorem dpBlock_samplingRiskWeights (b : ℕ → ℕ) {a κ : ℝ} (ha : 0 < a)
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (b n : ℝ)⁻¹ / dpSigmaSq n (ε n) (δ n)) atTop (𝓝 a⁻¹) ∧
    Tendsto (fun n => (((b n : ℝ) * dpCalibratedEta κ (ε n) (δ n))⁻¹) ^ 2 /
      dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) := by
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hs := dpSigmaSq_mul_nat_tendsto_one_of_lambda_atTop ε δ hγ hlam
  have hr := dpCalibrationRatio_tendsto_one_of_gamma ε δ hκ hκ1 hε hδ hγ0 hshare hγ
  have hbn := (dpBlock_resources_tendsto b ha hb ε δ hτ).1
  constructor
  · have hi := (hb.mul hs).inv₀ (by simpa using ha.ne')
    simp only [mul_one] at hi
    apply hi.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    change ((b n : ℝ) / (n : ℝ) * ((n : ℝ) * dpSigmaSq n (ε n) (δ n)))⁻¹ = _
    rw [← mul_assoc, div_mul_cancel₀ _ hnR]
    simp only [mul_inv_rev, div_eq_mul_inv, mul_comm]
  · have hw := dpNoiseWeight_tendsto_zero_of_lambda_atTop ε δ hε hδ hγ hlam
    have hi := (((hb.inv₀ ha.ne').pow 2).mul ((hr.inv₀ one_ne_zero).pow 2)).mul hw
    simp only [inv_one, one_pow, mul_one, mul_zero] at hi
    apply hi.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ), hbn.eventually_gt_atTop 0, hγ,
      hr.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hbn hγn hrn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hbR : (b n : ℝ) ≠ 0 := by exact_mod_cast hbn.ne'
    have hs0 : 0 < dpSigmaSq n (ε n) (δ n) := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      unfold dpSigmaSq; positivity
    rw [dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg hκ hκ1 (hε n) (hδ n)]
    unfold dpTau
    field_simp [hnR, hbR, hγn.ne', hrn.ne', hs0.ne']


/-! All-regime weights for the same original calibrated release. -/
open scoped ENNReal

/-- The limiting sampling share, with its genuine infinite endpoint. -/
def dpLimitSamplingShare (lam : ℝ≥0∞) : ℝ :=
  if lam = ∞ then 1 else lam.toReal / (1 + lam.toReal)

theorem dpLimitSamplingShare_nonneg (lam : ℝ≥0∞) : 0 ≤ dpLimitSamplingShare lam := by
  unfold dpLimitSamplingShare
  split_ifs <;> positivity

theorem dpLimitSamplingShare_le_one (lam : ℝ≥0∞) : dpLimitSamplingShare lam ≤ 1 := by
  unfold dpLimitSamplingShare
  split_ifs
  · exact le_rfl
  · apply (div_le_one (by positivity : 0 < 1 + lam.toReal)).mpr
    linarith

theorem dpCalibratedRiskWeights_tendsto (ε δ : ℕ → ℝ) {κ : ℝ} (lam : ℝ≥0∞)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    Tendsto (fun n => dpSamplingShare n (ε n) (δ n)) atTop (𝓝 (dpLimitSamplingShare lam)) ∧
    Tendsto (fun n : ℕ => (((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
      Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹)^2) atTop (𝓝 (1 - dpLimitSamplingShare lam)) := by
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  by_cases ht : lam = ∞
  · subst lam
    have hl := ENNReal.tendsto_ofReal_nhds_top.mp hlam
    simp only [dpLimitSamplingShare, ite_true, sub_self]
    exact ⟨dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hγ hl,
      dpCalibratedNoiseWeight_tendsto_zero ε δ hκ hκ1 hε hδ hγ0 hτ hshare hl⟩
  · have hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam.toReal) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)] using
        (ENNReal.tendsto_toReal ht).comp hlam
    have he : 1 - lam.toReal / (1 + lam.toReal) = 1 / (1 + lam.toReal) := by field_simp; ring
    simp only [dpLimitSamplingShare, ite_eq_right ht, he]
    exact ⟨dpSamplingShare_tendsto_of_lambda ε δ hε hδ (hγ.mono fun _ h => h.ne') hl,
      dpCalibratedNoiseWeight_tendsto_of_lambda ε δ hκ hκ1 hε hδ hγ0 hτ hshare hl⟩


end FormalDP
end
