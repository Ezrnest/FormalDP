import FormalDP.Papers.PreciseEfficiency.Setup.DPBudgetScales
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Budget-scale limit package

This file collects the numerical consequences of the DP budget coordinates
which are repeatedly needed by the finite-profile and efficiency modules.
It contains no model or mechanism assumptions: the privacy and statistical
interfaces consume these limits separately.
-/

noncomputable section

open Filter
open scoped Topology

namespace FormalDP

/-- In a finite transition regime, the sampling share and variance
normalization have the corresponding explicit limits.  The hypotheses keep
zero-budget indices out of the finite identity, while allowing arbitrary
such indices before the eventual regime. -/
theorem dpBudget_finiteLambda_limit
    (ε δ : ℕ → ℝ) {lambda₀ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda₀)) :
    Tendsto (fun n => dpSamplingShare n (ε n) (δ n)) atTop
      (𝓝 (lambda₀ / (1 + lambda₀))) := by
  exact dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hlambda

/-- The finite transition normalization can be read directly from the
sampling share: `n * σ² = 1 / β` at every positive, nonzero-budget index.
This identity is useful when a risk theorem is normalized by either of the
paper's two equivalent scales. -/
theorem dpSigmaSq_mul_nat_eq_one_div_samplingShare
    {n : ℕ} {ε δ : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    (n : ℝ) * dpSigmaSq n ε δ =
      1 / dpSamplingShare n ε δ := by
  have hβ := dpSamplingShare_eq_lambda_div_one_add hn hε hδ hγ
  have hlambda : 0 < dpLambda n ε δ := by
    unfold dpLambda
    exact mul_pos (by exact_mod_cast hn) (sq_pos_of_ne_zero hγ)
  rw [hβ]
  have h := dpSigmaSq_mul_nat_mul_lambda hn hγ
  rw [one_div_div]
  field_simp [ne_of_gt hlambda]
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- If the DP transition scale converges to a finite nonnegative value, the
variance normalization has the corresponding finite limit. -/
theorem dpBudget_finiteLambda_variance_limit
    (ε δ : ℕ → ℝ) {lambda₀ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lambda₀))
    (hlambda0 : 0 < lambda₀) :
    Tendsto (fun n : ℕ => (n : ℝ) * dpSigmaSq n (ε n) (δ n)) atTop
      (𝓝 ((1 + lambda₀) / lambda₀)) := by
  have hβ := dpBudget_finiteLambda_limit ε δ hε hδ hγ hlambda
  have hcont : ContinuousAt (fun x : ℝ => (1 + x) / x) lambda₀ := by
    exact (continuousAt_const.add continuousAt_id).div₀ continuousAt_id hlambda0.ne'
  have hratio : Tendsto
      (fun n => (1 + dpLambda n (ε n) (δ n)) /
        dpLambda n (ε n) (δ n)) atTop
      (𝓝 ((1 + lambda₀) / lambda₀)) := by
    exact hcont.tendsto.comp hlambda
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
  have h := dpSigmaSq_eq_one_add_lambda_div
    (n := n) (ε := ε n) (δ := δ n) (by exact_mod_cast hn) hgn
  have hlambdan : dpLambda n (ε n) (δ n) ≠ 0 := by
    unfold dpLambda
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)) (pow_ne_zero 2 hgn)
  rw [h]
  field_simp [hlambdan]

/- The sampling-scale endpoint also forces the unmultiplied variance scale to
   vanish.  The proof keeps the exact identity on the eventual positive,
   nonzero-budget indices and combines it with `n → ∞`. -/
theorem dpBudget_sigmaSq_tendsto_zero_of_lambda_atTop
    (ε δ : ℕ → ℝ)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto
      (fun n => dpSigmaSq n (ε n) (δ n)) atTop (𝓝 0) := by
  have hscale := dpSigmaSq_mul_nat_tendsto_one_of_lambda_atTop ε δ hγ hlim
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hprod : Tendsto
      (fun n : ℕ => ((n : ℝ) * dpSigmaSq n (ε n) (δ n)) * (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using hscale.mul hinv
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
  field_simp

/- The total scale diverges whenever the squared transition scale does.  The
   proof uses `n` as a lower bound when `γ ≥ 1`, and `λ = n γ²` as a lower
   bound when `0 < γ < 1`; the eventual positivity hypothesis keeps the
   comparison faithful to the DP budget regime. -/
theorem dpTau_tendsto_atTop_of_lambda_atTop
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hγnonneg (n : ℕ) : 0 ≤ dpGamma (ε n) (δ n) :=
    dpGamma_nonneg (hε n) (hδ n)
  have hmin : Tendsto
      (fun n : ℕ => min (n : ℝ) (dpLambda n (ε n) (δ n))) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    have hnb := tendsto_atTop.1 hn b
    have hLb := tendsto_atTop.1 hlim b
    filter_upwards [hnb, hLb] with n hnb hLb
    exact le_min hnb hLb
  have hbound : ∀ᶠ n : ℕ in atTop,
      min (n : ℝ) (dpLambda n (ε n) (δ n)) ≤ dpTau n (ε n) (δ n) := by
    filter_upwards [hγ] with n hγn
    by_cases hlarge : 1 ≤ dpGamma (ε n) (δ n)
    · have hle : (n : ℝ) ≤ dpTau n (ε n) (δ n) := by
        simpa [dpTau] using
          (mul_le_mul_of_nonneg_left hlarge
            (show (0 : ℝ) ≤ (n : ℝ) by positivity))
      exact (min_le_left _ _).trans hle
    · have hγle : dpGamma (ε n) (δ n) ≤ 1 := le_of_not_ge hlarge
      have hsq : (dpGamma (ε n) (δ n)) ^ 2 ≤ dpGamma (ε n) (δ n) := by
        nlinarith [mul_nonneg (hγnonneg n) (sub_nonneg.mpr hγle)]
      have hle : dpLambda n (ε n) (δ n) ≤ dpTau n (ε n) (δ n) := by
        rw [dpLambda, dpTau]
        exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
      exact (min_le_right _ _).trans hle
  refine tendsto_atTop.2 ?_
  intro b
  have hmb := tendsto_atTop.1 hmin b
  filter_upwards [hmb, hbound] with n hmb hbn
  exact hmb.trans hbn

/- The typed budget sequence exposes the same sampling endpoint while
   retaining the pointwise nonnegative-budget and `δ < 1` hypotheses in its
   interface. -/
theorem DPBudget.Sequence.sigmaSq_tendsto_zero_of_lambda_atTop
    (B : DPBudget.Sequence)
    (hγ : ∀ᶠ n in atTop, 0 < (B.budget n).gamma)
    (hlim : Tendsto (fun n => (B.budget n).lambda n) atTop atTop) :
    Tendsto
      (fun n : ℕ => dpSigmaSq n (B.epsilon n) (B.delta n)) atTop (𝓝 0) := by
  apply dpBudget_sigmaSq_tendsto_zero_of_lambda_atTop B.epsilon B.delta
  · simpa [DPBudget.Sequence.budget, DPBudget.gamma] using hγ
  · simpa [DPBudget.Sequence.budget, DPBudget.lambda] using hlim
/-- Every finite positive transition parameter and endpoint share are realized
by actual nonnegative budgets with δ < 1. Any invalid early raw budget is
replaced by zero, and all required asymptotic coordinates are preserved. -/
theorem exists_finite_transition_budget_sequence {κ lam : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hlam : 0 < lam) :
    ∃ ε δ : ℕ → ℝ,
      (∀ n, 0 ≤ ε n) ∧ (∀ n, 0 ≤ δ n) ∧ (∀ n, δ n < 1) ∧
      Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) ∧
      Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop ∧
      Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ) ∧
      Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam) := by
  classical
  let g := fun n : ℕ => Real.sqrt lam / Real.sqrt (n : ℝ)
  have hgn (n : ℕ) : 0 ≤ g n := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hg : Tendsto g atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  let ε := fun n => if g n < 1 then Real.log (1 + κ * g n) else 0
  let δ := fun n => if g n < 1 then (1-κ) * g n else 0
  have he (n : ℕ) : 0 ≤ ε n := by
    dsimp only [ε]
    split
    · exact Real.log_nonneg (by nlinarith [mul_nonneg hκ (hgn n)])
    · exact le_rfl
  have hd (n : ℕ) : 0 ≤ δ n := by
    dsimp only [δ]
    split
    · exact mul_nonneg (sub_nonneg.mpr hκ1) (hgn n)
    · exact le_rfl
  have hd1 (n : ℕ) : δ n < 1 := by
    dsimp only [δ]
    split_ifs with hn
    · have hb : (1-κ)*g n ≤ g n := by nlinarith [mul_nonneg hκ (hgn n)]
      exact hb.trans_lt hn
    · exact zero_lt_one
  have htail : ∀ᶠ n in atTop, g n < 1 ∧ 0 < n :=
    (hg.eventually (gt_mem_nhds zero_lt_one)).and (eventually_gt_atTop (0 : ℕ))
  have hγ : (fun n => dpGamma (ε n) (δ n)) =ᶠ[atTop] g := by
    filter_upwards [htail] with n hn
    dsimp only [ε, δ, dpGamma]
    rw [ite_eq_left hn.1, ite_eq_left hn.1, Real.exp_log (by positivity)]
    ring
  have htau : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop := by
    have ht := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (Real.sqrt_pos.mpr hlam)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    dsimp only [g, Function.comp_def]
    field_simp
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  refine ⟨ε, δ, he, hd, hd1, hg.congr' hγ.symm, ?_, ?_, ?_⟩
  · apply htau.congr'
    filter_upwards [hγ] with n hn
    simp only [dpTau, hn]
  · apply tendsto_const_nhds.congr'
    filter_upwards [htail, hγ] with n hn hγn
    have hgpos : 0 < g n := div_pos (Real.sqrt_pos.mpr hlam)
      (Real.sqrt_pos.mpr (by exact_mod_cast hn.2))
    rw [dpKappa, hγn, ite_eq_right hgpos.ne']
    simp only [ε, ite_eq_left hn.1]
    rw [Real.exp_log (by positivity), add_sub_cancel_left, mul_div_cancel_right₀ _ hgpos.ne']
  · apply tendsto_const_nhds.congr'
    filter_upwards [htail, hγ] with n hn hγn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.2.ne'
    simp only [dpLambda, hγn, g, div_pow,
      Real.sq_sqrt hlam.le, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp

/-! Budget balance and power examples in DP main Sections 1--2. -/

/-- Exact budget balance, including zero budgets and empty samples. -/
theorem dpNatDelta_eq_share_mul_tau (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (n : ℝ) * δ = (1 - dpKappa ε δ) * dpTau n ε δ := by
  by_cases hγ : dpGamma ε δ = 0
  · obtain ⟨rfl,rfl⟩ := (dpGamma_zero_iff hε hδ).mp hγ
    simp [dpTau, dpGamma]
  · have h := dpKappa_mul_gamma_of_ne_zero hγ
    unfold dpTau dpGamma at *
    nlinarith

/-- A non-pure limiting share with diverging total privacy scale forces n delta to diverge. -/
theorem dpNatDelta_tendsto_atTop_of_share_lt_one (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n : ℕ => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) (hκ1 : κ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * δ n) atTop atTop := by
  have hs := (tendsto_const_nhds.sub hκ).pos_mul_atTop (sub_pos.mpr hκ1) hτ
  exact hs.congr (fun n : ℕ => (dpNatDelta_eq_share_mul_tau n (hε n) (hδ n)).symm)

/-- A finite limit of n delta forces the pure profile share when the total scale diverges. -/
theorem dpKappa_tendsto_one_of_natDelta_tendsto (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n : ℕ => dpTau n (ε n) (δ n)) atTop atTop)
    {d : ℝ} (hd : Tendsto (fun n : ℕ => (n : ℝ) * δ n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => dpKappa (ε n) (δ n)) atTop (𝓝 1) := by
  have hratio := hd.div_atTop hτ
  have hs : Tendsto (fun n : ℕ => 1 - (n : ℝ) * δ n / dpTau n (ε n) (δ n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hratio
  apply hs.congr'
  filter_upwards [hτ.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  rw [dpNatDelta_eq_share_mul_tau n (hε n) (hδ n), mul_div_cancel_right₀ _ hn.ne']
  ring

/-- The small additive-budget assumption implies delta is negligible relative to epsilon. -/
theorem dpDelta_div_epsilon_tendsto_zero (ε δ : ℕ → ℝ)
    (hε : Tendsto (fun n : ℕ => (n : ℝ) * ε n) atTop atTop)
    (hδ : Tendsto (fun n : ℕ => (n : ℝ) * δ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => δ n / ε n) atTop (𝓝 0) := by
  apply (hδ.div_atTop hε).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact mul_div_mul_left _ _ (by exact_mod_cast hn.ne')

private theorem exp_sub_one_div_tendsto (ε : ℕ → ℝ)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεne : ∀ᶠ n in atTop, ε n ≠ 0) :
    Tendsto (fun n : ℕ => (Real.exp (ε n) - 1) / ε n) atTop (𝓝 1) := by
  have ht : Tendsto ε atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hε0, hεne⟩
  simpa [Function.comp_def, slope_def_field, Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope.comp ht

/-- At a vanishing nonzero epsilon, negligible additive budget gives gamma/epsilon tending to one. -/
theorem dpGamma_div_epsilon_tendsto_one (ε δ : ℕ → ℝ)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεne : ∀ᶠ n in atTop, ε n ≠ 0)
    (hδ : Tendsto (fun n : ℕ => δ n / ε n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / ε n) atTop (𝓝 1) := by
  simpa [dpGamma, add_div] using (exp_sub_one_div_tendsto ε hε0 hεne).add hδ

private theorem nat_rpow_neg_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

private theorem nat_rpow_tau_eq (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (n : ℝ) ^ (1-a) = (n : ℝ) * (n : ℝ)^(-a) := by
  rw [sub_eq_add_neg, Real.rpow_add (by exact_mod_cast hn), Real.rpow_one]

private theorem nat_rpow_lambda_eq (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (n : ℝ) ^ (1-2*a) = (n : ℝ) * ((n : ℝ)^(-a))^2 := by
  rw [show 1-2*a = (1 + -a) + -a by ring, Real.rpow_add (by exact_mod_cast hn),
    Real.rpow_add (by exact_mod_cast hn), Real.rpow_one]
  ring

/-- An actual power asymptotic for gamma gives the exact tau and lambda coefficients. -/
theorem dpPowerScale_ratios (ε δ : ℕ → ℝ) {a C : ℝ}
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-a)) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => dpTau n (ε n) (δ n) / (n : ℝ)^(1-a)) atTop (𝓝 C) ∧
    Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n) / (n : ℝ)^(1-2*a)) atTop (𝓝 (C^2)) := by
  constructor
  · apply hγ.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [dpTau, nat_rpow_tau_eq n hn a, mul_div_mul_left _ _ (by exact_mod_cast hn.ne')]
  · apply (hγ.pow 2).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [dpLambda, nat_rpow_lambda_eq n hn a, mul_div_mul_left _ _ (by exact_mod_cast hn.ne'), div_pow]

/-- The source matched-power budgets have their actual exponential, share, tau and lambda limits;
zero coefficients retain both privacy-share endpoints. -/
theorem dpPowerBudget_limits {a c d : ℝ} (ha : 0 < a)
    (_hc : 0 ≤ c) (_hd : 0 ≤ d) (hcd : 0 < c+d) :
    let ε := fun n : ℕ => c * (n : ℝ)^(-a)
    let δ := fun n : ℕ => d * (n : ℝ)^(-a)
    Tendsto (fun n : ℕ => dpGamma (ε n) (δ n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-a)) atTop (𝓝 (c+d)) ∧
    Tendsto (fun n : ℕ => dpKappa (ε n) (δ n)) atTop (𝓝 (c/(c+d))) ∧
    Tendsto (fun n : ℕ => dpTau n (ε n) (δ n) / (n : ℝ)^(1-a)) atTop (𝓝 (c+d)) ∧
    Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n) / (n : ℝ)^(1-2*a)) atTop (𝓝 ((c+d)^2)) := by
  intro ε δ
  have hbase := nat_rpow_neg_tendsto ha
  have he0 : Tendsto ε atTop (𝓝 0) := by simpa [ε] using hbase.const_mul c
  have hd0 : Tendsto δ atTop (𝓝 0) := by simpa [δ] using hbase.const_mul d
  have hg0 : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    simpa [dpGamma] using ((Real.continuous_exp.tendsto 0).comp he0).sub_const 1 |>.add hd0
  have he : Tendsto (fun n : ℕ => (Real.exp (ε n)-1) / (n : ℝ)^(-a)) atTop (𝓝 c) := by
    by_cases hc0 : c = 0
    · simp [ε, hc0]
    have heN : ∀ᶠ n in atTop, ε n ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact mul_ne_zero hc0 (ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
    have heC : Tendsto (fun n => (Real.exp (ε n)-1) / ε n * c) atTop (𝓝 c) := by
      simpa using (exp_sub_one_div_tendsto ε he0 heN).mul_const c
    apply heC.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hb : (n : ℝ)^(-a) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    dsimp only [ε]
    field_simp
  have hdR : Tendsto (fun n : ℕ => δ n / (n : ℝ)^(-a)) atTop (𝓝 d) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (mul_div_cancel_right₀ d (ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))).symm
  have hg : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-a)) atTop (𝓝 (c+d)) := by
    simpa only [dpGamma, add_div] using he.add hdR
  refine ⟨hg0, hg, ?_, dpPowerScale_ratios ε δ hg⟩
  apply (he.div hg hcd.ne').congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [dpKappa]
  split_ifs with h
  · simp [h]
  · have hb : (n : ℝ)^(-a) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    dsimp only [Pi.div_apply]
    field_simp

/-- Positive decay exponent gives vanishing one-record privacy scale. -/
theorem dpPowerScale_gamma_zero (ε δ : ℕ → ℝ) {a C : ℝ} (ha : 0 < a)
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-a)) atTop (𝓝 C)) :
    Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
  have h := hγ.mul (nat_rpow_neg_tendsto ha)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))

/-- An exponent below one and a positive leading coefficient give a diverging total scale. -/
theorem dpPowerScale_tau_atTop (ε δ : ℕ → ℝ) {a C : ℝ} (ha : a < 1) (hC : 0 < C)
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-a)) atTop (𝓝 C)) :
    Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop := by
  have ht := (dpPowerScale_ratios ε δ hγ).1
  have hb := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (ht.pos_mul_atTop hC hb).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))

/-- Exponents above one half give the privacy regime. -/
theorem dpPowerScale_lambda_zero (ε δ : ℕ → ℝ) {a C : ℝ} (ha : 1/2 < a)
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-a)) atTop (𝓝 C)) :
    Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0) := by
  have ht := (dpPowerScale_ratios ε δ hγ).2
  have hb : Tendsto (fun n : ℕ => (n : ℝ)^(1-2*a)) atTop (𝓝 0) := by
    simpa only [neg_sub] using nat_rpow_neg_tendsto (a := 2*a-1) (by linarith)
  have h := ht.mul hb
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))

/-- At exponent one half the transition constant is the squared leading budget coefficient. -/
theorem dpPowerScale_lambda_transition (ε δ : ℕ → ℝ) {C : ℝ}
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-(1/2 : ℝ))) atTop (𝓝 C)) :
    Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 (C^2)) := by
  simpa using (dpPowerScale_ratios ε δ hγ).2

/-- Exponents below one half give the sampling regime. -/
theorem dpPowerScale_lambda_atTop (ε δ : ℕ → ℝ) {a C : ℝ} (ha : a < 1/2) (hC : C ≠ 0)
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-a)) atTop (𝓝 C)) :
    Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop := by
  have ht := (dpPowerScale_ratios ε δ hγ).2
  have hb := (tendsto_rpow_atTop (show 0 < 1-2*a by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (ht.pos_mul_atTop (sq_pos_of_ne_zero hC) hb).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))

/-- The exact common variance normalization in the privacy power regime. -/
theorem dpPowerScale_sigmaSq_privacy (ε δ : ℕ → ℝ) {a C : ℝ}
    (ha : 1/2 < a) (hC : 0 < C)
    (hγ : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n) / (n : ℝ)^(-a)) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ)^(2-2*a) * dpSigmaSq n (ε n) (δ n)) atTop (𝓝 (1/C^2)) := by
  have ht := (dpPowerScale_ratios ε δ hγ).1
  have hl := dpPowerScale_lambda_zero ε δ ha hγ
  have hh := ((tendsto_const_nhds (x := (1 : ℝ))).add hl).div (ht.pow 2) (pow_ne_zero 2 hC.ne')
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ.eventually (lt_mem_nhds hC)] with n hn hgn
  have hgN : dpGamma (ε n) (δ n) ≠ 0 := (div_ne_zero_iff.mp hgn.ne').1
  have htN : dpTau n (ε n) (δ n) ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') hgN
  have hbN : (n : ℝ)^(1-a) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hp : (n : ℝ)^(2-2*a) = ((n : ℝ)^(1-a))^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    congr 1
    ring
  dsimp only [Pi.div_apply]
  rw [dpSigmaSq_eq_one_add_lambda_div_dpTau_sq hn hgN, hp]
  field_simp

/-- Power epsilon and n delta tending to zero have the pure-DP share and exact gamma coefficient. -/
theorem dpSmallDelta_powerBudget_limits (δ : ℕ → ℝ) {a c : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c) (hδ : ∀ n, 0 ≤ δ n)
    (hd0 : Tendsto (fun n : ℕ => (n : ℝ)*δ n) atTop (𝓝 0)) :
    let ε := fun n : ℕ => c*(n : ℝ)^(-a)
    Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => dpGamma (ε n) (δ n)/(n : ℝ)^(-a)) atTop (𝓝 c) ∧
    Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop ∧
    Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 1) := by
  intro ε
  have he0 : Tendsto ε atTop (𝓝 0) := by simpa [ε] using (nat_rpow_neg_tendsto ha).const_mul c
  have hnE : Tendsto (fun n : ℕ => (n : ℝ)*ε n) atTop atTop := by
    have h := ((tendsto_rpow_atTop (sub_pos.mpr ha1)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Function.comp_apply]
    rw [nat_rpow_tau_eq n hn a]
    dsimp only [ε]
    ring
  have heN : ∀ᶠ n in atTop, ε n ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact mul_ne_zero hc.ne' (ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
  have hgE := dpGamma_div_epsilon_tendsto_one ε δ he0 heN (dpDelta_div_epsilon_tendsto_zero ε δ hnE hd0)
  have hg : Tendsto (fun n : ℕ => dpGamma (ε n) (δ n)/(n : ℝ)^(-a)) atTop (𝓝 c) := by
    have hh : Tendsto (fun n => dpGamma (ε n) (δ n)/ε n*c) atTop (𝓝 c) := by simpa using hgE.mul_const c
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hb : (n : ℝ)^(-a) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    dsimp only [ε]
    field_simp
  have ht := dpPowerScale_tau_atTop ε δ ha1 hc hg
  exact ⟨dpPowerScale_gamma_zero ε δ ha hg, hg, ht,
    dpKappa_tendsto_one_of_natDelta_tendsto ε δ (fun n => by dsimp [ε]; positivity) hδ ht hd0⟩

/-- The source little-o assumption delta=o(1/n) is exactly n delta tending to zero. -/
theorem dpSmallDelta_iff_natDelta_zero (δ : ℕ → ℝ) :
    (δ =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) ↔
      Tendsto (fun n : ℕ => (n : ℝ)*δ n) atTop (𝓝 0) := by
  have hN : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ = 0 → δ n = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => False.elim ((inv_ne_zero (by exact_mod_cast hn.ne')) h)
  simpa only [div_inv_eq_mul, mul_comm] using Asymptotics.isLittleO_iff_tendsto' hN

/-- Every additive power budget with exponent above one satisfies the source little-o condition. -/
theorem dpPowerDelta_small {b d : ℝ} (hb : 1 < b) :
    (fun n : ℕ => d*(n : ℝ)^(-b)) =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  apply (dpSmallDelta_iff_natDelta_zero _).mpr
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(1-b)) atTop (𝓝 0) := by
    simpa only [neg_sub] using nat_rpow_neg_tendsto (sub_pos.mpr hb)
  have hh : Tendsto (fun n : ℕ => d*(n : ℝ)^(1-b)) atTop (𝓝 0) := by simpa using hp.const_mul d
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [nat_rpow_tau_eq n hn b]
  ring

/-- The source general small-delta regime, without assuming a power-law epsilon. -/
theorem dpBudget_pureProfile_of_smallDelta (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (he0 : Tendsto ε atTop (𝓝 0))
    (hne : Tendsto (fun n : ℕ => (n : ℝ)*ε n) atTop atTop)
    (hd : δ =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) :
    Tendsto (fun n => δ n / ε n) atTop (𝓝 0) ∧
    Tendsto (fun n => dpGamma (ε n) (δ n) / ε n) atTop (𝓝 1) ∧
    Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop ∧
    Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 1) := by
  have hd0 := (dpSmallDelta_iff_natDelta_zero δ).mp hd
  have hdr := dpDelta_div_epsilon_tendsto_zero ε δ hne hd0
  have hen : ∀ᶠ n in atTop, ε n ≠ 0 := by
    filter_upwards [hne.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    exact (mul_ne_zero_iff.mp hn.ne').2
  have hgr := dpGamma_div_epsilon_tendsto_one ε δ he0 hen hdr
  have hg0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    have hh := hgr.mul he0
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hen] with n hn
    exact div_mul_cancel₀ _ hn
  have ht : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop := by
    apply (hgr.pos_mul_atTop zero_lt_one hne).congr'
    filter_upwards [hen] with n hn
    unfold dpTau
    field_simp
  exact ⟨hdr, hgr, hg0, ht, dpKappa_tendsto_one_of_natDelta_tendsto ε δ hε hδ ht hd0⟩

/-- The source small-delta condition also implies a vanishing additive budget. -/
theorem dpSmallDelta_tendsto_zero (δ : ℕ → ℝ)
    (hd : δ =o[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) : Tendsto δ atTop (𝓝 0) := by
  have h := ((dpSmallDelta_iff_natDelta_zero δ).mp hd).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')

/-- The literal power examples have nonnegative budgets and delta below one eventually. -/
theorem dpPowerBudget_eventually_admissible {a c d : ℝ} (ha : 0 < a)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ c*(n : ℝ)^(-a) ∧ 0 ≤ d*(n : ℝ)^(-a) ∧ d*(n : ℝ)^(-a) < 1 := by
  have ht : Tendsto (fun n : ℕ => d*(n : ℝ)^(-a)) atTop (𝓝 0) := by
    simpa using (nat_rpow_neg_tendsto ha).const_mul d
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact ⟨mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    mul_nonneg hd (Real.rpow_nonneg (Nat.cast_nonneg n) _), hn⟩

end FormalDP
