import FormalDP.Analysis.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Papers / PreciseEfficiency / Setup / DPScales

The privacy coordinates used by the central `(ε, δ)`-DP paper.  This file is
deliberately independent of the zCDP scales and of the later approximate-DP
mechanism files.  In particular, `dpKappa` is total at a zero budget; the
ratio formula is used only after its denominator has been shown nonzero.
-/

noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-! ### Finite-sample DP coordinates -/

/-- The one-record DP change scale `exp ε - 1 + δ`. -/
def dpGamma (ε δ : ℝ) : ℝ := Real.exp ε - 1 + δ

/-- The accumulated DP scale `n * γ`. -/
def dpTau (n : ℕ) (ε δ : ℝ) : ℝ := (n : ℝ) * dpGamma ε δ

/-- The multiplicative share of the one-record DP scale.

At `γ = 0` the ratio is defined to be zero, so this definition is safe for
the zero-budget endpoint. -/
def dpKappa (ε δ : ℝ) : ℝ :=
  if dpGamma ε δ = 0 then 0 else (Real.exp ε - 1) / dpGamma ε δ

/-- The squared transition scale `n * γ²`. -/
def dpLambda (n : ℕ) (ε δ : ℝ) : ℝ := (n : ℝ) * (dpGamma ε δ) ^ 2

/-- The common sampling/privacy variance scale `1/n + 1/τ²`.

Lean's inverse is total, so the definition has a value at `n = 0` and at
`γ = 0`; all positive-scale identities below state the required hypotheses.
-/
def dpSigmaSq (n : ℕ) (ε δ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ + (dpTau n ε δ)⁻¹ ^ 2

/-- The sampling share associated with `dpSigmaSq`. -/
def dpSamplingShare (n : ℕ) (ε δ : ℝ) : ℝ :=
  (dpSigmaSq n ε δ)⁻¹ / (n : ℝ)

theorem dpGamma_eq (ε δ : ℝ) : dpGamma ε δ = Real.exp ε - 1 + δ := rfl

theorem dpTau_eq (n : ℕ) (ε δ : ℝ) : dpTau n ε δ = (n : ℝ) * dpGamma ε δ := rfl

theorem dpLambda_eq (n : ℕ) (ε δ : ℝ) :
    dpLambda n ε δ = (n : ℝ) * dpGamma ε δ ^ 2 := rfl

theorem dpSigmaSq_eq (n : ℕ) (ε δ : ℝ) :
    dpSigmaSq n ε δ = (n : ℝ)⁻¹ + (dpTau n ε δ)⁻¹ ^ 2 := rfl

@[simp] theorem dpTau_zero (ε δ : ℝ) : dpTau 0 ε δ = 0 := by
  simp [dpTau]

@[simp] theorem dpLambda_zero (ε δ : ℝ) : dpLambda 0 ε δ = 0 := by
  simp [dpLambda]

@[simp] theorem dpSigmaSq_zero (ε δ : ℝ) : dpSigmaSq 0 ε δ = 0 := by
  simp [dpSigmaSq]

@[simp] theorem dpSamplingShare_zero (ε δ : ℝ) : dpSamplingShare 0 ε δ = 0 := by
  simp [dpSamplingShare]

theorem dpGamma_nonneg {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    0 ≤ dpGamma ε δ := by
  unfold dpGamma
  have h : 1 ≤ Real.exp ε := by
    simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hε)
  linarith

theorem dpGamma_pos_of_ne_zero {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) : 0 < dpGamma ε δ :=
  (lt_of_le_of_ne (dpGamma_nonneg hε hδ) (Ne.symm hγ))

/-- A positive epsilon budget makes the combined scale positive. -/
theorem dpGamma_pos_of_epsilon_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 < dpGamma ε δ := by
  unfold dpGamma
  have he : 1 < Real.exp ε := by simpa using Real.exp_lt_exp.mpr hε
  linarith

theorem dpGamma_zero_iff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    dpGamma ε δ = 0 ↔ ε = 0 ∧ δ = 0 := by
  constructor
  · intro h
    unfold dpGamma at h
    have hexp : 1 ≤ Real.exp ε := by
      simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hε)
    have hε' : Real.exp ε - 1 = 0 := by nlinarith
    have hδ' : δ = 0 := by nlinarith
    have heq : Real.exp ε = 1 := by linarith
    exact ⟨(Real.exp_eq_one_iff ε).mp heq, hδ'⟩
  · rintro ⟨rfl, rfl⟩
    simp [dpGamma]

theorem dpGamma_ne_zero_of_not_both_zero {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hnot : ¬ (ε = 0 ∧ δ = 0)) : dpGamma ε δ ≠ 0 := by
  intro hγ
  exact hnot ((dpGamma_zero_iff hε hδ).mp hγ)

theorem dpKappa_eq_zero_of_gamma_zero {ε δ : ℝ} (hγ : dpGamma ε δ = 0) :
    dpKappa ε δ = 0 := by
  simp [dpKappa, hγ]

theorem dpKappa_mul_gamma_of_ne_zero {ε δ : ℝ}
    (hγ : dpGamma ε δ ≠ 0) : dpKappa ε δ * dpGamma ε δ = Real.exp ε - 1 := by
  simp only [dpKappa, hγ, ↓reduceIte]
  exact div_mul_cancel₀ _ hγ

theorem dpKappa_nonneg_of_ne_zero {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) : 0 ≤ dpKappa ε δ := by
  rw [dpKappa]
  simp only [hγ, ↓reduceIte]
  exact div_nonneg (by
    have h : 1 ≤ Real.exp ε := by
      simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hε)
    linarith) (dpGamma_pos_of_ne_zero hε hδ hγ).le

theorem dpKappa_le_one_of_ne_zero {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) : dpKappa ε δ ≤ 1 := by
  rw [dpKappa]
  simp only [hγ, ↓reduceIte]
  apply (div_le_iff₀ (dpGamma_pos_of_ne_zero hε hδ hγ)).mpr
  unfold dpGamma
  linarith

theorem dpKappa_add_delta_ratio_of_ne_zero {ε δ : ℝ}
    (hγ : dpGamma ε δ ≠ 0) :
    dpKappa ε δ + δ / dpGamma ε δ = 1 := by
  rw [dpKappa]
  simp only [hγ, ↓reduceIte]
  rw [← add_div]
  change (dpGamma ε δ / dpGamma ε δ = 1)
  exact div_self hγ

/-! The finite share endpoints identify the corresponding budget coordinate
once the total one-record scale is positive. -/
theorem dpKappa_eq_one_iff_delta_eq_zero {ε δ : ℝ}
    (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    dpKappa ε δ = 1 ↔ δ = 0 := by
  constructor
  · intro hk
    have hrel := dpKappa_add_delta_ratio_of_ne_zero hγ
    rw [hk] at hrel
    have hzero : δ / dpGamma ε δ = 0 := by linarith
    rcases (div_eq_zero_iff.mp hzero) with hδ0 | hγ0
    · exact hδ0
    · exact (hγ hγ0).elim
  · intro hδ0
    subst δ
    simpa using (dpKappa_add_delta_ratio_of_ne_zero hγ)

theorem dpKappa_eq_zero_iff_epsilon_eq_zero {ε δ : ℝ}
    (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    dpKappa ε δ = 0 ↔ ε = 0 := by
  constructor
  · intro hk
    have hmul := dpKappa_mul_gamma_of_ne_zero hγ
    rw [hk, zero_mul] at hmul
    apply (Real.exp_eq_one_iff ε).mp
    linarith
  · intro hε0
    subst ε
    rw [dpKappa]
    simp only [hγ, ↓reduceIte]
    norm_num

theorem dpLambda_eq_gamma_mul_tau (n : ℕ) (ε δ : ℝ) :
    dpLambda n ε δ = dpGamma ε δ * dpTau n ε δ := by
  unfold dpLambda dpTau
  ring

theorem dpTau_nonneg (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    0 ≤ dpTau n ε δ := by
  rw [dpTau_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (dpGamma_nonneg hε hδ)

theorem dpTau_pos_of_pos {n : ℕ} {ε δ : ℝ} (hn : 0 < n) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) : 0 < dpTau n ε δ := by
  rw [dpTau_eq]
  exact mul_pos (by exact_mod_cast hn) (dpGamma_pos_of_ne_zero hε hδ hγ)

theorem dpGamma_eventually_pos_of_dpTau_tendsto_atTop (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) := by
  filter_upwards [hτ.eventually (eventually_gt_atTop (1 : ℝ))] with n hτn
  apply dpGamma_pos_of_ne_zero (hε n) (hδ n)
  intro hγ
  have hτzero : dpTau n (ε n) (δ n) = 0 := by
    simp [dpTau, hγ]
  linarith

theorem dpGamma_eventually_pos_of_dpLambda_tendsto_atTop (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) := by
  filter_upwards [hlambda.eventually (eventually_gt_atTop (1 : ℝ))] with n hlambdan
  apply dpGamma_pos_of_ne_zero (hε n) (hδ n)
  intro hγ
  have hlambdazero : dpLambda n (ε n) (δ n) = 0 := by
    simp [dpLambda, hγ]
  linarith

theorem dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 := by
  filter_upwards [dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn
  exact ne_of_gt hn

theorem dpBudgets_eventually_not_both_zero_of_dpTau_tendsto_atTop
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop) :
    ∀ᶠ n in atTop, ¬ (ε n = 0 ∧ δ n = 0) := by
  filter_upwards [dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ]
    with n hγ hzero
  exact hγ ((dpGamma_zero_iff (hε n) (hδ n)).2 hzero)

theorem dpLambda_nonneg (n : ℕ) (ε δ : ℝ) : 0 ≤ dpLambda n ε δ := by
  unfold dpLambda
  positivity

theorem dpSigmaSq_pos_of_pos {n : ℕ} {ε δ : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    0 < dpSigmaSq n ε δ := by
  unfold dpSigmaSq
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hτ : 0 < dpTau n ε δ := dpTau_pos_of_pos hn hε hδ hγ
  positivity

/-! ### Exact positive-scale identities -/

theorem dpSigmaSq_mul_nat_mul_lambda {n : ℕ} {ε δ : ℝ} (hn : 0 < n)
    (hγ : dpGamma ε δ ≠ 0) :
    dpSigmaSq n ε δ * ((n : ℝ) * dpLambda n ε δ) = 1 + dpLambda n ε δ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hγ' : dpGamma ε δ ≠ 0 := hγ
  unfold dpSigmaSq dpLambda dpTau
  field_simp [hn', hγ']
  ring

theorem dpSigmaSq_eq_one_add_lambda_div {n : ℕ} {ε δ : ℝ} (hn : 0 < n)
    (hγ : dpGamma ε δ ≠ 0) :
    dpSigmaSq n ε δ =
      (1 + dpLambda n ε δ) / ((n : ℝ) * dpLambda n ε δ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hlambda : dpLambda n ε δ ≠ 0 := by
    unfold dpLambda
    exact mul_ne_zero hn' (pow_ne_zero 2 hγ)
  apply (eq_div_iff (mul_ne_zero hn' hlambda)).mpr
  exact dpSigmaSq_mul_nat_mul_lambda hn hγ

theorem dpSamplingShare_eq_lambda_div_one_add {n : ℕ} {ε δ : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    dpSamplingShare n ε δ = dpLambda n ε δ / (1 + dpLambda n ε δ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hlambda : 0 < dpLambda n ε δ := by
    unfold dpLambda
    exact mul_pos (by exact_mod_cast hn)
      (sq_pos_of_ne_zero hγ)
  have hs : 0 < dpSigmaSq n ε δ := dpSigmaSq_pos_of_pos hn hε hδ hγ
  rw [dpSamplingShare, dpSigmaSq_eq_one_add_lambda_div hn hγ]
  field_simp [hn', hlambda.ne']

/-! The complementary coefficient of the common variance scale is the
normalized privacy-noise weight used in the actual mean-risk decomposition. -/

/-- At every positive sample size and nonzero total DP scale, the inverse
variance split has complementary sampling and privacy-noise weights. -/
theorem dpNoiseWeight_eq_one_sub_dpSamplingShare {n : ℕ} {ε δ : ℝ}
    (hn : 0 < n) (hγ : dpGamma ε δ ≠ 0) :
    (dpSigmaSq n ε δ)⁻¹ / (dpTau n ε δ) ^ 2 =
      1 - dpSamplingShare n ε δ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hτ : dpTau n ε δ ≠ 0 := by
    rw [dpTau_eq]
    exact mul_ne_zero hn' hγ
  have hs : dpSigmaSq n ε δ ≠ 0 := by
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnreal
    unfold dpSigmaSq
    have hsq : 0 ≤ (dpTau n ε δ)⁻¹ ^ 2 := sq_nonneg _
    nlinarith
  unfold dpSamplingShare dpSigmaSq
  field_simp [hτ, hs, hn']
  ring

/- The normalized sampling share has the same finite limit as the rational
function of the DP transition scale.  Eventual nonzero budget is explicit so
the identity never relies on totalized division at an exceptional index. -/
theorem dpSamplingShare_tendsto_of_lambda (ε δ : ℕ → ℝ) {l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    Tendsto (fun n => dpSamplingShare n (ε n) (δ n)) atTop
      (𝓝 (l / (1 + l))) := by
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ dpLambda n (ε n) (δ n) := by
    filter_upwards [] with n
    unfold dpLambda
    positivity
  have hlim_nonneg : 0 ≤ l := ge_of_tendsto hlim hnonneg
  have hden : 1 + l ≠ 0 := by nlinarith
  have hcont : ContinuousAt (fun x : ℝ => x / (1 + x)) l := by
    exact continuousAt_id.div₀ (continuousAt_const.add continuousAt_id) hden
  have hratio : Tendsto (fun n =>
      dpLambda n (ε n) (δ n) / (1 + dpLambda n (ε n) (δ n))) atTop
      (𝓝 (l / (1 + l))) := by
    simpa only [Function.comp_def] using hcont.tendsto.comp hlim
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
  exact (dpSamplingShare_eq_lambda_div_one_add (by exact_mod_cast hn)
    (hε n) (hδ n) hgn).symm

/-- Explicit zero-transition endpoint of the sampling share. -/
theorem dpSamplingShare_tendsto_zero_of_lambda
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto (fun n => dpSamplingShare n (ε n) (δ n)) atTop (𝓝 0) := by
  simpa using dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hlim

/- The other endpoint is stated with an ordinary real `atTop` limit.  This
form avoids introducing an extended-real division convention: once the
finite-budget identity is available, `λ/(1+λ)` tends to one by writing it as
`1 - 1/(1+λ)`. -/
theorem dpSamplingShare_tendsto_one_of_lambda_atTop
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => dpSamplingShare n (ε n) (δ n)) atTop (𝓝 1) := by
  have hden : Tendsto (fun n => 1 + dpLambda n (ε n) (δ n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hb := (tendsto_atTop.1 hlim b)
    filter_upwards [hb] with n hn
    linarith
  have hrecip : Tendsto
      (fun n => (1 : ℝ) / (1 + dpLambda n (ε n) (δ n))) atTop (𝓝 0) := by
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).div_atTop hden
  have hratio : Tendsto (fun n =>
      dpLambda n (ε n) (δ n) / (1 + dpLambda n (ε n) (δ n))) atTop (𝓝 1) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hsub := hone.sub hrecip
    have hratio' := hsub.congr' (show
        (fun n => 1 - 1 / (1 + dpLambda n (ε n) (δ n))) =ᶠ[atTop]
          (fun n => dpLambda n (ε n) (δ n) /
            (1 + dpLambda n (ε n) (δ n))) by
      filter_upwards [] with n
      have hlam : 0 ≤ dpLambda n (ε n) (δ n) := by
        unfold dpLambda
        positivity
      have hdenpos : 0 < 1 + dpLambda n (ε n) (δ n) := by
        linarith
      field_simp
      ring)
    simpa using hratio'
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
  exact (dpSamplingShare_eq_lambda_div_one_add (by exact_mod_cast hn)
    (hε n) (hδ n) hgn.ne').symm

/-- The normalized privacy-noise weight converges to `1/(1+l)` whenever the
transition scale has a finite limit `l`. -/
theorem dpNoiseWeight_tendsto_of_lambda (ε δ : ℕ → ℝ) {l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ /
      (dpTau n (ε n) (δ n)) ^ 2) atTop (𝓝 (1 / (1 + l))) := by
  have hβ := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hlim
  have hw : Tendsto (fun n => 1 - dpSamplingShare n (ε n) (δ n)) atTop
      (𝓝 (1 - l / (1 + l))) := tendsto_const_nhds.sub hβ
  have hlim' : 1 - l / (1 + l) = 1 / (1 + l) := by
    have hl : 1 + l ≠ 0 := by
      have hnonneg : 0 ≤ l := ge_of_tendsto hlim (by
        filter_upwards [] with n
        unfold dpLambda
        positivity)
      linarith
    field_simp
    ring
  rw [hlim'] at hw
  apply hw.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
  exact (dpNoiseWeight_eq_one_sub_dpSamplingShare (by exact_mod_cast hn) hgn).symm

/-- In the sampling-dominated endpoint, the normalized privacy-noise weight
vanishes when the transition scale diverges. -/
theorem dpNoiseWeight_tendsto_zero_of_lambda_atTop
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n => (dpSigmaSq n (ε n) (δ n))⁻¹ /
      (dpTau n (ε n) (δ n)) ^ 2) atTop (𝓝 0) := by
  have hβ := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hγ hlim
  have hw : Tendsto (fun n => 1 - dpSamplingShare n (ε n) (δ n)) atTop
      (𝓝 (1 - 1)) := tendsto_const_nhds.sub hβ
  have hw' : Tendsto (fun n => 1 - dpSamplingShare n (ε n) (δ n)) atTop
      (𝓝 0) := by simpa using hw
  apply hw'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
  exact (dpNoiseWeight_eq_one_sub_dpSamplingShare (by exact_mod_cast hn) hgn.ne').symm

/- The same endpoint can be expressed in the variance normalization used by
the paper: when the transition scale diverges, `n * σ_n²` tends to one. -/
theorem dpSigmaSq_mul_nat_tendsto_one_of_lambda_atTop
    (ε δ : ℕ → ℝ)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * dpSigmaSq n (ε n) (δ n)) atTop (𝓝 1) := by
  have hrecip : Tendsto
      (fun n => (1 : ℝ) / dpLambda n (ε n) (δ n)) atTop (𝓝 0) := by
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).div_atTop hlim
  have hratio : Tendsto
      (fun n => (1 + dpLambda n (ε n) (δ n)) /
        dpLambda n (ε n) (δ n)) atTop (𝓝 1) := by
    have hsum := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hrecip
    have hsum' : Tendsto
        (fun n => 1 + 1 / dpLambda n (ε n) (δ n)) atTop (𝓝 1) := by
      simpa using hsum
    apply Filter.Tendsto.congr' ?_ hsum'
    filter_upwards [hlim.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
    field_simp
    ring
  apply Filter.Tendsto.congr' ?_ hratio
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hgn
  have hLam : 0 < dpLambda n (ε n) (δ n) := by
    unfold dpLambda
    exact mul_pos (by exact_mod_cast hn) (sq_pos_of_pos hgn)
  have hid := dpSigmaSq_mul_nat_mul_lambda (n := n)
    (ε := ε n) (δ := δ n) (by exact_mod_cast hn) hgn.ne'
  symm
  apply (eq_div_iff hLam.ne').2
  calc
    ((n : ℝ) * dpSigmaSq n (ε n) (δ n)) * dpLambda n (ε n) (δ n) =
        dpSigmaSq n (ε n) (δ n) * ((n : ℝ) * dpLambda n (ε n) (δ n)) := by ring
  _ = 1 + dpLambda n (ε n) (δ n) := hid

/- In the opposite finite-sampling endpoint, a positive budget with
   `λₙ → 0` makes the `nσₙ²` normalization diverge.  This is the exact
   endpoint complementary to `dpSigmaSq_mul_nat_tendsto_one_of_lambda_atTop`;
   positivity is kept explicit so the inverse is only used on the eventual
   positive tail. -/
theorem dpSigmaSq_mul_nat_tendsto_atTop_of_lambda_zero
    (ε δ : ℕ → ℝ)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hlim : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * dpSigmaSq n (ε n) (δ n)) atTop atTop := by
  have hLpos : ∀ᶠ n : ℕ in atTop, 0 < dpLambda n (ε n) (δ n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hγn
    unfold dpLambda
    exact mul_pos (by exact_mod_cast hn) (sq_pos_of_pos hγn)
  have hLwithin : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop
      (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hlim, hLpos⟩
  have hinv : Tendsto (fun n => (dpLambda n (ε n) (δ n))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hLwithin
  have htarget : Tendsto
      (fun n => 1 + (dpLambda n (ε n) (δ n))⁻¹) atTop atTop :=
    tendsto_const_nhds.add_atTop hinv
  apply htarget.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hγ] with n hn hγn
  have hLn : 0 < dpLambda n (ε n) (δ n) := by
    unfold dpLambda
    exact mul_pos (by exact_mod_cast hn) (sq_pos_of_pos hγn)
  have hid := dpSigmaSq_mul_nat_mul_lambda
    (n := n) (ε := ε n) (δ := δ n) (by exact_mod_cast hn) hγn.ne'
  have hmul :
      ((n : ℝ) * dpSigmaSq n (ε n) (δ n)) *
          dpLambda n (ε n) (δ n) = 1 + dpLambda n (ε n) (δ n) := by
    calc
      ((n : ℝ) * dpSigmaSq n (ε n) (δ n)) *
          dpLambda n (ε n) (δ n) =
          dpSigmaSq n (ε n) (δ n) *
            ((n : ℝ) * dpLambda n (ε n) (δ n)) := by ring
      _ = 1 + dpLambda n (ε n) (δ n) := hid
  symm
  calc
    (n : ℝ) * dpSigmaSq n (ε n) (δ n) =
        (((n : ℝ) * dpSigmaSq n (ε n) (δ n)) *
          dpLambda n (ε n) (δ n)) /
          dpLambda n (ε n) (δ n) := by
            field_simp [hLn.ne']
    _ = (1 + dpLambda n (ε n) (δ n)) /
          dpLambda n (ε n) (δ n) := by rw [hmul]
    _ = 1 + (dpLambda n (ε n) (δ n))⁻¹ := by
      field_simp [hLn.ne']
      ring

/-! ### Elementary asymptotic consequences -/

theorem dpGamma_tendsto_zero (ε δ : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => Real.exp (ε n)) atTop (𝓝 (1 : ℝ)) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.continuousAt.tendsto.comp hε)
  simpa [dpGamma] using (he.sub (tendsto_const_nhds (x := (1 : ℝ)))).add hδ

theorem dpLambda_tendsto_zero_of_square_budget (ε δ : ℕ → ℝ)
    (h : Tendsto (fun (n : ℕ) => (n : ℝ) * (dpGamma (ε n) (δ n)) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0) := by
  simpa [dpLambda] using h

theorem dpSigmaSq_eq_manuscript_formula (n : ℕ) (ε δ : ℝ) :
    dpSigmaSq n ε δ = 1 / (n : ℝ) + 1 / (dpTau n ε δ) ^ 2 := by
  simp [dpSigmaSq, one_div]

/-! ### Finite-budget calibration -/

/-- The profile calibration step from the DP paper, with explicit endpoint
branches at `κ = 0` and `κ = 1`. -/
def dpCalibratedEta (κ ε δ : ℝ) : ℝ :=
  if κ = 0 then δ
  else if κ = 1 then ε
  else min (ε / κ) ((Real.log (1 + κ * δ / (1 - κ))) / κ)

/-- The normalized calibration ratio, totalized at `γ = 0`. -/
def dpCalibrationRatio (κ ε δ : ℝ) : ℝ :=
  if dpGamma ε δ = 0 then 1 else dpCalibratedEta κ ε δ / dpGamma ε δ

theorem dpCalibratedEta_eq_delta {ε δ : ℝ} :
    dpCalibratedEta 0 ε δ = δ := by
  simp [dpCalibratedEta]

theorem dpCalibratedEta_eq_epsilon {ε δ : ℝ} :
    dpCalibratedEta 1 ε δ = ε := by
  simp [dpCalibratedEta]

theorem dpCalibrationRatio_mul_gamma (κ ε δ : ℝ) :
    dpCalibrationRatio κ ε δ * dpGamma ε δ =
      if dpGamma ε δ = 0 then 0 else dpCalibratedEta κ ε δ := by
  by_cases hγ : dpGamma ε δ = 0
  · simp [dpCalibrationRatio, hγ]
  · simp only [dpCalibrationRatio, hγ, ↓reduceIte]
    exact div_mul_cancel₀ _ hγ

theorem dpCalibratedEta_eq_ratio_mul_gamma {κ ε δ : ℝ}
    (hγ : dpGamma ε δ ≠ 0) :
    dpCalibratedEta κ ε δ = dpCalibrationRatio κ ε δ * dpGamma ε δ := by
  rw [dpCalibrationRatio_mul_gamma]
  simp [hγ]

theorem dpCalibrationRatio_eq_eta_div_gamma {κ ε δ : ℝ}
    (hγ : dpGamma ε δ ≠ 0) :
    dpCalibrationRatio κ ε δ = dpCalibratedEta κ ε δ / dpGamma ε δ := by
  simp [dpCalibrationRatio, hγ]

theorem dpCalibrationRatio_eq_delta_div_gamma {ε δ : ℝ}
    (hγ : dpGamma ε δ ≠ 0) :
    dpCalibrationRatio 0 ε δ = δ / dpGamma ε δ := by
  rw [dpCalibrationRatio_eq_eta_div_gamma hγ, dpCalibratedEta_eq_delta]

theorem dpCalibrationRatio_eq_epsilon_div_gamma {ε δ : ℝ}
    (hγ : dpGamma ε δ ≠ 0) :
    dpCalibrationRatio 1 ε δ = ε / dpGamma ε δ := by
  rw [dpCalibrationRatio_eq_eta_div_gamma hγ, dpCalibratedEta_eq_epsilon]

theorem dpCalibratedEta_nonneg {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hκ1 : κ ≤ 1) : 0 ≤ dpCalibratedEta κ ε δ := by
  rcases eq_or_lt_of_le hκ with rfl | hκpos
  · simpa [dpCalibratedEta] using hδ
  by_cases hκone : κ = 1
  · simp [dpCalibratedEta, hκone, hε]
  · have hκzero : κ ≠ 0 := ne_of_gt hκpos
    simp only [dpCalibratedEta, ite_eq_right hκzero, ite_eq_right hκone]
    apply (le_min_iff).mpr
    constructor
    · exact div_nonneg hε hκpos.le
    · apply div_nonneg
      · apply Real.log_nonneg
        have hden : 0 < 1 - κ := sub_pos.mpr (lt_of_le_of_ne hκ1 hκone)
        have : 1 ≤ 1 + κ * δ / (1 - κ) := by
          have : 0 ≤ κ * δ / (1 - κ) := div_nonneg (mul_nonneg hκpos.le hδ) hden.le
          linarith
        exact this
      · exact hκpos.le

theorem dpCalibratedEta_mul_kappa_le_epsilon {κ ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (_hδ : 0 ≤ δ) :
    κ * dpCalibratedEta κ ε δ ≤ ε := by
  rcases eq_or_lt_of_le hκ with rfl | hκpos
  · simp [dpCalibratedEta, hε]
  by_cases hκone : κ = 1
  · simp [dpCalibratedEta, hκone]
  · have hκzero : κ ≠ 0 := ne_of_gt hκpos
    simp only [dpCalibratedEta, ite_eq_right hκzero, ite_eq_right hκone]
    change κ * min (ε / κ)
      (Real.log (1 + κ * δ / (1 - κ)) / κ) ≤ ε
    calc
      κ * min (ε / κ) (Real.log (1 + κ * δ / (1 - κ)) / κ) ≤
          κ * (ε / κ) := mul_le_mul_of_nonneg_left (min_le_left _ _) hκpos.le
      _ = ε := by field_simp

theorem dpCalibratedEta_exp_sub_one_le {κ ε δ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (_hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    Real.exp (κ * dpCalibratedEta κ ε δ) - 1 ≤ κ * δ / (1 - κ) := by
  have hη : dpCalibratedEta κ ε δ ≤
      Real.log (1 + κ * δ / (1 - κ)) / κ := by
    simp only [dpCalibratedEta]
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    have hκ1' : κ ≠ 1 := ne_of_lt hκ1
    simp only [hκ0, hκ1']
    exact min_le_right _ _
  have harg : 0 < 1 + κ * δ / (1 - κ) := by
    have hden : 0 < 1 - κ := sub_pos.mpr hκ1
    have hnon : 0 ≤ κ * δ / (1 - κ) := div_nonneg (mul_nonneg hκ.le hδ) hden.le
    linarith
  have hmul : κ * dpCalibratedEta κ ε δ ≤
      Real.log (1 + κ * δ / (1 - κ)) := by
    simpa [mul_comm] using (le_div_iff₀ hκ).mp hη
  have hexp : Real.exp (κ * dpCalibratedEta κ ε δ) ≤
      Real.exp (Real.log (1 + κ * δ / (1 - κ))) :=
    (Real.exp_le_exp).mpr hmul
  rw [Real.exp_log harg] at hexp
  linarith

theorem dpCalibratedEta_eq_zero_of_zero_budgets {κ ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : ε = 0) (hδ : δ = 0) :
    dpCalibratedEta κ ε δ = 0 := by
  subst ε
  subst δ
  rcases eq_or_lt_of_le hκ with rfl | hκpos
  · simp [dpCalibratedEta]
  by_cases hκone : κ = 1
  · simp [dpCalibratedEta, hκone]
  · simp only [dpCalibratedEta, ite_eq_right hκpos.ne', ite_eq_right hκone]
    simp

theorem dpCalibrationRatio_eq_one_of_zero_budgets {κ ε δ : ℝ}
    (_hκ : 0 ≤ κ) (_hκ1 : κ ≤ 1) (hε : ε = 0) (hδ : δ = 0) :
    dpCalibrationRatio κ ε δ = 1 := by
  subst ε
  subst δ
  have hγ : dpGamma 0 0 = 0 := by simp [dpGamma]
  simp [dpCalibrationRatio, hγ]

/-! ### Calibration range and asymptotic equivalence

The limits below correspond to `lem:ambient-finite-calibration` and its
proof in the privacy-attainment argument. The budget share and the eventual
positive total budget are explicit; endpoint budgets may vanish infinitely
often. -/

theorem dpCalibrationRatio_nonneg {κ ε δ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    0 ≤ dpCalibrationRatio κ ε δ := by
  by_cases hγ : dpGamma ε δ = 0
  · simp [dpCalibrationRatio, hγ]
  · rw [dpCalibrationRatio_eq_eta_div_gamma hγ]
    exact div_nonneg (dpCalibratedEta_nonneg hκ hε hδ hκ1)
      (dpGamma_nonneg hε hδ)


theorem dpDeltaRatio_tendsto (ε δ : ℕ → ℝ) {κ : ℝ}
    (hshare : Tendsto (fun n => (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n))
      atTop (𝓝 κ))
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0) :
    Tendsto (fun n => δ n / dpGamma (ε n) (δ n)) atTop (𝓝 (1 - κ)) := by
  apply (tendsto_const_nhds.sub hshare).congr'
  filter_upwards [hγ] with n hn
  have heq : (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n) +
      δ n / dpGamma (ε n) (δ n) = 1 := by
    rw [← add_div]
    exact div_self hn
  linarith

theorem dpEpsilonRatio_tendsto (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n))
      atTop (𝓝 κ)) :
    Tendsto (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 κ) := by
  have hu : Tendsto (fun n => Real.exp (ε n) - 1) atTop (𝓝 (0 : ℝ)) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp hε).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [add_sub_cancel, Real.log_exp] using
    log_one_add_div_tendsto (fun n => Real.exp (ε n) - 1)
      (fun n => dpGamma (ε n) (δ n)) hu hshare


/-- The unnumbered cₙ ∼ κₙ step in DP supplement S3. The ratio tends to one
even when both cₙ and κₙ tend to zero; only the positive-ε tail is used here. -/
theorem dpEpsilonToShareRatio_tendsto_one (ε δ : ℕ → ℝ)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hεpos : ∀ᶠ n in atTop, 0 < ε n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0) :
    Tendsto (fun n => (ε n / dpGamma (ε n) (δ n)) / dpKappa (ε n) (δ n))
      atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n => Real.exp (ε n) - 1
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa [a] using ((Real.continuous_exp.tendsto 0).comp hε0).sub_const 1
  have hapos : ∀ᶠ n in atTop, 0 < a n := by
    filter_upwards [hεpos] with n hn
    exact sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hn)
  have haa : Tendsto (fun n => a n / a n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hapos] with n hn
    simp [hn.ne']
  have hea : Tendsto (fun n => ε n / a n) atTop (𝓝 1) := by
    simpa [a] using log_one_add_div_tendsto a a ha0 haa
  apply hea.congr'
  filter_upwards [hγ] with n hn
  rw [dpKappa, ite_eq_right hn]
  dsimp [a]
  field_simp

theorem dpCalibrationRatio_tendsto_one (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hshare : Tendsto (fun n => (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n))
      atTop (𝓝 κ))
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n)) :
    Tendsto (fun n => dpCalibrationRatio κ (ε n) (δ n)) atTop (𝓝 1) := by
  have hγ0 : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 :=
    hγ.mono fun _ hn => hn.ne'
  have hd := dpDeltaRatio_tendsto ε δ hshare hγ0
  have he := dpEpsilonRatio_tendsto ε δ hε hshare
  by_cases hκ0 : κ = 0
  · subst κ
    have hd0 : Tendsto (fun n => δ n / dpGamma (ε n) (δ n)) atTop (𝓝 1) := by
      simpa using hd
    apply hd0.congr'
    filter_upwards [hγ0] with n hn
    exact (dpCalibrationRatio_eq_delta_div_gamma hn).symm
  by_cases hκone : κ = 1
  · subst κ
    apply he.congr'
    filter_upwards [hγ0] with n hn
    exact (dpCalibrationRatio_eq_epsilon_div_gamma hn).symm
  have hden : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκone)
  have hu : Tendsto (fun n => κ * δ n / (1 - κ)) atTop (𝓝 0) := by
    simpa using (hδ.const_mul κ).div_const (1 - κ)
  have hr : Tendsto (fun n => (κ * δ n / (1 - κ)) / dpGamma (ε n) (δ n))
      atTop (𝓝 κ) := by
    convert (hd.const_mul (κ / (1 - κ))) using 1
    · ext n; ring
    · field_simp
  have hl := log_one_add_div_tendsto
    (fun n => κ * δ n / (1 - κ)) (fun n => dpGamma (ε n) (δ n)) hu hr
  have hleft : Tendsto (fun n => (ε n / κ) / dpGamma (ε n) (δ n))
      atTop (𝓝 1) := by
    convert he.div_const κ using 1
    · ext n; ring
    · rw [div_self hκ0]
  have hright : Tendsto (fun n =>
      (Real.log (1 + κ * δ n / (1 - κ)) / κ) / dpGamma (ε n) (δ n))
      atTop (𝓝 1) := by
    convert hl.div_const κ using 1
    · ext n; ring
    · rw [div_self hκ0]
  have hm := hleft.min hright
  rw [min_self] at hm
  apply hm.congr'
  filter_upwards [hγ] with n hn
  rw [dpCalibrationRatio_eq_eta_div_gamma hn.ne']
  simp only [dpCalibratedEta, ite_eq_right hκ0, ite_eq_right hκone]
  exact min_div_div_right hn.le _ _


theorem dpCalibratedEta_le_gamma {κ ε δ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    dpCalibratedEta κ ε δ ≤ dpGamma ε δ := by
  have he : ε ≤ Real.exp ε - 1 := by
    have := Real.add_one_le_exp ε
    linarith
  by_cases hκ0 : κ = 0
  · subst κ
    rw [dpCalibratedEta_eq_delta, dpGamma]
    linarith
  by_cases hκone : κ = 1
  · subst κ
    rw [dpCalibratedEta_eq_epsilon, dpGamma]
    linarith
  have hk : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  have hk1 : κ < 1 := lt_of_le_of_ne hκ1 hκone
  have hmul := dpCalibratedEta_mul_kappa_le_epsilon hκ hκ1 hε hδ
  have hdef := dpCalibratedEta_exp_sub_one_le hk hk1 hε hδ
  have hexp := Real.add_one_le_exp (κ * dpCalibratedEta κ ε δ)
  have hprod : (Real.exp (κ * dpCalibratedEta κ ε δ) - 1) * (1 - κ) ≤
      κ * δ := (le_div_iff₀ (sub_pos.mpr hk1)).mp hdef
  have hdef' : (1 - κ) * dpCalibratedEta κ ε δ ≤ δ := by
    have hprod' := mul_le_mul_of_nonneg_right
      (show κ * dpCalibratedEta κ ε δ ≤
        Real.exp (κ * dpCalibratedEta κ ε δ) - 1 by linarith)
      (sub_nonneg.mpr hκ1)
    nlinarith
  unfold dpGamma
  nlinarith

theorem dpCalibrationRatio_le_one {κ ε δ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    dpCalibrationRatio κ ε δ ≤ 1 := by
  by_cases hγ : dpGamma ε δ = 0
  · simp [dpCalibrationRatio, hγ]
  · rw [dpCalibrationRatio_eq_eta_div_gamma hγ]
    exact (div_le_one (dpGamma_pos_of_ne_zero hε hδ hγ)).mpr
      (dpCalibratedEta_le_gamma hκ hκ1 hε hδ)

theorem dpCalibratedEta_eventually_pos (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hshare : Tendsto (fun n => (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n))
      atTop (𝓝 κ))
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n)) :
    ∀ᶠ n in atTop, 0 < dpCalibratedEta κ (ε n) (δ n) := by
  have hr := dpCalibrationRatio_tendsto_one ε δ hκ hκ1 hε hδ hshare hγ
  have hp : ∀ᶠ n in atTop, 0 < dpCalibrationRatio κ (ε n) (δ n) :=
    hr.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hp, hγ] with n hn hgn
  rw [dpCalibratedEta_eq_ratio_mul_gamma hgn.ne']
  exact mul_pos hn hgn

/-- The total share agrees with total real division also at zero budget. -/
theorem dpKappa_eq_ratio (ε δ : ℝ) :
    dpKappa ε δ = (Real.exp ε - 1) / dpGamma ε δ := by
  by_cases hγ : dpGamma ε δ = 0 <;> simp [dpKappa, hγ]

theorem dpGamma_tendsto_zero_iff_of_nonneg (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n) :
    Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) ↔
      Tendsto ε atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) := by
  constructor
  · intro hγ
    constructor
    · apply squeeze_zero hε _ hγ
      intro n
      have := Real.add_one_le_exp (ε n)
      have := hδ n
      unfold dpGamma
      linarith
    · apply squeeze_zero hδ _ hγ
      intro n
      have := Real.add_one_le_exp (ε n)
      have := hε n
      unfold dpGamma
      linarith
  · rintro ⟨hε0, hδ0⟩
    exact dpGamma_tendsto_zero ε δ hε0 hδ0

/-- The manuscript's `γ → 0`, `κₙ → κ` formulation, with the ordinary
nonnegative DP budgets and the eventual positive budget stated explicitly. -/
theorem dpCalibrationRatio_tendsto_one_of_gamma (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n)) :
    Tendsto (fun n => dpCalibrationRatio κ (ε n) (δ n)) atTop (𝓝 1) := by
  obtain ⟨he, hd⟩ := (dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0
  apply dpCalibrationRatio_tendsto_one ε δ hκ hκ1 he hd _ hγ
  simpa only [dpKappa_eq_ratio] using hshare

theorem dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg {κ ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    dpCalibratedEta κ ε δ = dpCalibrationRatio κ ε δ * dpGamma ε δ := by
  by_cases hγ : dpGamma ε δ = 0
  · obtain ⟨he, hd⟩ := (dpGamma_zero_iff hε hδ).mp hγ
    rw [hγ, mul_zero]
    exact dpCalibratedEta_eq_zero_of_zero_budgets hκ hκ1 he hd
  · exact dpCalibratedEta_eq_ratio_mul_gamma hγ

/-- The squared normalized noise scale after actual finite-budget calibration.
This algebraic identity does not assert privacy at a degenerate scale. -/
theorem dpCalibratedNoiseWeight_eq (n : ℕ) {κ ε δ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (((n : ℝ) * dpCalibratedEta κ ε δ * Real.sqrt (dpSigmaSq n ε δ))⁻¹) ^ 2 =
      (dpCalibrationRatio κ ε δ)⁻¹ ^ 2 *
        ((dpSigmaSq n ε δ)⁻¹ / (dpTau n ε δ) ^ 2) := by
  have hσ : 0 ≤ dpSigmaSq n ε δ := by unfold dpSigmaSq; positivity
  rw [dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg hκ hκ1 hε hδ]
  simp only [dpTau, mul_inv_rev, mul_pow, inv_pow, Real.sq_sqrt hσ, div_eq_mul_inv]
  ring

/-- Under the manuscript's vanishing budgets the actual normalized calibrated
scale is eventually positive. This justifies removing only a finite fallback
prefix, including when individual budget components vanish infinitely often. -/
theorem dpCalibratedScale_eventually_pos (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) * dpCalibratedEta κ (ε n) (δ n) * Real.sqrt (dpSigmaSq n (ε n) (δ n)) := by
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  obtain ⟨he, hd⟩ := (dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0
  have hη := dpCalibratedEta_eventually_pos ε δ hκ hκ1 he hd
    (by simpa only [dpKappa_eq_ratio] using hshare) hγ
  filter_upwards [hγ, hη, eventually_gt_atTop (0 : ℕ)] with n hγn hηn hn
  exact mul_pos (mul_pos (by exact_mod_cast hn) hηn)
    (Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn.ne'))

/-- At a finite transition limit, the actual calibrated noise retains exactly
its complementary sampling weight. The calibration ratio tends to one even
at either profile endpoint. -/
theorem dpCalibratedNoiseWeight_tendsto_of_lambda (ε δ : ℕ → ℝ) {κ lam : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ =>
      (((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
        Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹) ^ 2) atTop (𝓝 (1 / (1 + lam))) := by
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hr := dpCalibrationRatio_tendsto_one_of_gamma ε δ hκ hκ1 hε hδ hγ0 hshare hγ
  have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ (hγ.mono fun _ h => h.ne') hlam
  have hh := ((hr.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).pow 2).mul hw
  simp only [inv_one, one_pow, one_mul] at hh
  exact hh.congr (fun n => (dpCalibratedNoiseWeight_eq n hκ hκ1 (hε n) (hδ n)).symm)

/-- In the sampling regime, the actual calibrated noise coefficient vanishes,
with the same endpoint branches as the finite-budget privacy proof. -/
theorem dpCalibratedNoiseWeight_tendsto_zero (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    Tendsto (fun n : ℕ =>
      (((n : ℝ) * dpCalibratedEta κ (ε n) (δ n) *
        Real.sqrt (dpSigmaSq n (ε n) (δ n)))⁻¹) ^ 2) atTop (𝓝 0) := by
  have hγ := dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hr := dpCalibrationRatio_tendsto_one_of_gamma ε δ hκ hκ1 hε hδ hγ0 hshare hγ
  have hw := dpNoiseWeight_tendsto_zero_of_lambda_atTop ε δ hε hδ hγ hlam
  have hh := ((hr.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).pow 2).mul hw
  simp only [inv_one, one_pow, mul_zero] at hh
  exact hh.congr (fun n => (dpCalibratedNoiseWeight_eq n hκ hκ1 (hε n) (hδ n)).symm)

end FormalDP
end
