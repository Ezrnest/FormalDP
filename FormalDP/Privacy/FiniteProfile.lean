import FormalDP.Privacy.DPProfile
import FormalDP.Analysis.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Privacy / FiniteProfile

Finite local-profile algebra for the record-contraction limit.  The
definitions retain the finite sample size and do not identify a finite
profile with its limiting profile at an exceptional zero budget.
-/

noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-! ### Finite factors and defects -/

/-- The finite multiplicative exponent in the local profile. -/
def finiteProfileAlpha (n : ℕ) (κ d : ℝ) : ℝ :=
  (n : ℝ) * Real.log (1 + κ * d / (n : ℝ))

/-- The finite multiplicative factor before taking logarithms. -/
def finiteProfileFactor (n : ℕ) (κ d : ℝ) : ℝ :=
  (1 + κ * d / (n : ℝ)) ^ n

/-- The finite additive defect, with a totalized zero-share endpoint. -/
def finiteProfileDefect (n : ℕ) (κ d : ℝ) : ℝ :=
  if κ = 0 then d else (1 - κ) / κ * (finiteProfileFactor n κ d - 1)

/-! The real-valued right side of the finite record-contraction bound. -/

def finiteProfileBound (n : ℕ) (κ d : ℝ) : ℝ :=
  finiteProfileFactor n κ d - 1 + finiteProfileDefect n κ d

@[simp] theorem finiteProfileAlpha_zero (κ d : ℝ) :
    finiteProfileAlpha 0 κ d = 0 := by
  simp [finiteProfileAlpha]

@[simp] theorem finiteProfileFactor_zero (κ d : ℝ) :
    finiteProfileFactor 0 κ d = 1 := by
  simp [finiteProfileFactor]

@[simp] theorem finiteProfileDefect_zero_share (n : ℕ) (d : ℝ) :
    finiteProfileDefect n 0 d = d := by
  simp [finiteProfileDefect]

theorem finiteProfileDefect_eq_of_ne_zero {n : ℕ} {κ d : ℝ} (hκ : κ ≠ 0) :
    finiteProfileDefect n κ d = (1 - κ) / κ *
      (finiteProfileFactor n κ d - 1) := by
  simp [finiteProfileDefect, hκ]

/-! ### Finite-to-limiting convergence -/

private theorem finiteProfile_nat_mul_div_eventually_eq
    (κ d : ℕ → ℝ) :
    (fun n : ℕ => (n : ℝ) * (κ n * d n / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => κ n * d n) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  field_simp

theorem finiteProfileAlpha_tendsto {κ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => finiteProfileAlpha n (κ n) (d n)) atTop
      (𝓝 (κ₀ * d₀)) := by
  have hprod : Tendsto (fun n => κ n * d n) atTop (𝓝 (κ₀ * d₀)) := hκ.mul hd
  have hscaled : Tendsto (fun n : ℕ =>
      (n : ℝ) * (κ n * d n / (n : ℝ))) atTop (𝓝 (κ₀ * d₀)) := by
    exact hprod.congr' (finiteProfile_nat_mul_div_eventually_eq κ d).symm
  simpa [finiteProfileAlpha] using Real.tendsto_nat_mul_log_one_add_of_tendsto hscaled

theorem finiteProfileFactor_tendsto {κ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => finiteProfileFactor n (κ n) (d n)) atTop
      (𝓝 (Real.exp (κ₀ * d₀))) := by
  have hprod : Tendsto (fun n => κ n * d n) atTop (𝓝 (κ₀ * d₀)) := hκ.mul hd
  have hscaled : Tendsto (fun n : ℕ =>
      (n : ℝ) * (κ n * d n / (n : ℝ))) atTop (𝓝 (κ₀ * d₀)) := by
    exact hprod.congr' (finiteProfile_nat_mul_div_eventually_eq κ d).symm
  simpa [finiteProfileFactor] using Real.tendsto_one_add_pow_exp_of_tendsto hscaled

theorem finiteProfileDefect_tendsto_of_eventually_ne_zero
    {κ d : ℕ → ℝ} {κ₀ d₀ : ℝ} (hκ₀ : κ₀ ≠ 0)
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hκne : ∀ᶠ n in atTop, κ n ≠ 0) :
    Tendsto (fun n => finiteProfileDefect n (κ n) (d n)) atTop
      (𝓝 ((1 - κ₀) / κ₀ * (Real.exp (κ₀ * d₀) - 1))) := by
  have hfactor := finiteProfileFactor_tendsto hκ hd
  have hratio : Tendsto (fun n => (1 - κ n) / κ n) atTop
      (𝓝 ((1 - κ₀) / κ₀)) := by
    exact (tendsto_const_nhds.sub hκ).div hκ (by exact hκ₀)
  have hprod := hratio.mul (hfactor.sub (tendsto_const_nhds (x := (1 : ℝ))))
  apply hprod.congr'
  filter_upwards [hκne] with n hn
  simp [finiteProfileDefect, hn]

theorem finiteProfileDefect_tendsto_of_zero_share
    {d : ℕ → ℝ} {d₀ : ℝ} (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => finiteProfileDefect n 0 (d n)) atTop (𝓝 d₀) := by
  simpa using hd

theorem finiteProfileBound_tendsto_of_eventually_ne_zero
    {κ d : ℕ → ℝ} {κ₀ d₀ : ℝ} (hκ₀ : κ₀ ≠ 0)
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hκne : ∀ᶠ n in atTop, κ n ≠ 0) :
    Tendsto (fun n => finiteProfileBound n (κ n) (d n)) atTop
      (𝓝 (Real.exp (κ₀ * d₀) - 1 +
        (1 - κ₀) / κ₀ * (Real.exp (κ₀ * d₀) - 1))) := by
  have hfactor := finiteProfileFactor_tendsto hκ hd
  have hdefect := finiteProfileDefect_tendsto_of_eventually_ne_zero
    hκ₀ hκ hd hκne
  have hsum := (hfactor.sub_const 1).add hdefect
  simpa [finiteProfileBound] using hsum

theorem finiteProfileBound_tendsto_of_eventually_ne_zero_profile
    {κ d : ℕ → ℝ} {κ₀ d₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hκne : ∀ᶠ n in atTop, κ n ≠ 0) :
    Tendsto (fun n => finiteProfileBound n (κ n) (d n)) atTop
      (𝓝 (dpProfilePhi κ₀ d₀)) := by
  have h := finiteProfileBound_tendsto_of_eventually_ne_zero
    hκ₀.ne' hκ hd hκne
  rw [dpProfilePhi_eq_exp_sub_one_div hκ₀]
  convert h using 1
  field_simp [hκ₀.ne']
  ring_nf

theorem finiteProfileBound_tendsto_of_zero_share
    {d : ℕ → ℝ} {d₀ : ℝ} (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => finiteProfileBound n 0 (d n)) atTop (𝓝 d₀) := by
  apply hd.congr'
  filter_upwards [] with n
  simp [finiteProfileBound, finiteProfileDefect, finiteProfileFactor]

theorem finiteProfileBound_tendsto_of_zero_share_profile
    {d : ℕ → ℝ} {d₀ : ℝ} (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => finiteProfileBound n 0 (d n)) atTop
      (𝓝 (dpProfilePhi 0 d₀)) := by
  have hz : dpProfilePhi 0 d₀ = d₀ := by
    simp [dpProfilePhi]
  rw [hz]
  exact finiteProfileBound_tendsto_of_zero_share hd

/-- Geometric-sum form of the finite defect, valid also at zero share. -/
theorem finiteProfileDefect_eq_geom_sum {n : ℕ} (hn : 0 < n) (κ d : ℝ) :
    finiteProfileDefect n κ d = (1 - κ) * d / (n : ℝ) *
      ∑ i ∈ Finset.range n, (1 + κ * d / (n : ℝ)) ^ i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases hκ : κ = 0
  · simp [hκ, finiteProfileDefect]
    field_simp
  · rw [finiteProfileDefect_eq_of_ne_zero hκ, finiteProfileFactor,
      ← geom_sum_mul]
    field_simp
    <;> ring

/-- Finite defects are squeezed uniformly through the zero-share endpoint. -/
theorem finiteProfileDefect_bounds {n : ℕ} {κ d : ℝ} (hn : 0 < n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : 0 ≤ d) :
    (1 - κ) * d ≤ finiteProfileDefect n κ d ∧
      finiteProfileDefect n κ d ≤ (1 - κ) * d * finiteProfileFactor n κ d := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let q : ℝ := 1 + κ * d / (n : ℝ)
  have hq : 1 ≤ q := by
    dsimp [q]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hκ hd) hnpos.le)
  have hlow : (n : ℝ) ≤ ∑ i ∈ Finset.range n, q ^ i := by
    calc
      (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => one_le_pow₀ hq)
  have hhigh : (∑ i ∈ Finset.range n, q ^ i) ≤ (n : ℝ) * q ^ n := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n, q ^ n :=
        Finset.sum_le_sum (fun i hi => pow_le_pow_right₀ hq (Finset.mem_range.mp hi).le)
      _ = _ := by simp
  have hc : 0 ≤ (1 - κ) * d / (n : ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hκ1) hd) hnpos.le
  have he : (1 - κ) * d / (n : ℝ) * (n : ℝ) = (1 - κ) * d := by
    field_simp
  rw [finiteProfileDefect_eq_geom_sum hn]
  constructor
  · calc
      (1 - κ) * d = (1 - κ) * d / (n : ℝ) * (n : ℝ) := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hc
  · have hh := mul_le_mul_of_nonneg_left hhigh hc
    rw [← mul_assoc, he] at hh
    exact hh

/-- Zero-share convergence permits arbitrary interleaving of zero and positive
shares, rather than requiring the sequence eventually to equal zero. -/
theorem finiteProfileDefect_tendsto_zero_share_of_tendsto
    {κ d : ℕ → ℝ} {d₀ : ℝ}
    (hκ : Tendsto κ atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 d₀))
    (hκbounds : ∀ᶠ n in atTop, 0 ≤ κ n ∧ κ n ≤ 1)
    (hdbounds : ∀ᶠ n in atTop, 0 ≤ d n) :
    Tendsto (fun n => finiteProfileDefect n (κ n) (d n)) atTop (𝓝 d₀) := by
  have hlo : Tendsto (fun n => (1 - κ n) * d n) atTop (𝓝 d₀) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hκ).mul hd
  have hf : Tendsto (fun n => finiteProfileFactor n (κ n) (d n)) atTop (𝓝 1) := by
    simpa using finiteProfileFactor_tendsto hκ hd
  have hhi : Tendsto (fun n => (1 - κ n) * d n * finiteProfileFactor n (κ n) (d n))
      atTop (𝓝 d₀) := by simpa using hlo.mul hf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hκbounds, hdbounds, eventually_gt_atTop (0 : ℕ)] with n hk hd hn
    exact (finiteProfileDefect_bounds hn hk.1 hk.2 hd).1
  · filter_upwards [hκbounds, hdbounds, eventually_gt_atTop (0 : ℕ)] with n hk hd hn
    exact (finiteProfileDefect_bounds hn hk.1 hk.2 hd).2

/-- Joint convergence of the finite defect for every limiting share in the
closed privacy interval, with no restriction on zero/positive interleaving. -/
theorem finiteProfileDefect_tendsto
    {κ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hκbounds : ∀ᶠ n in atTop, 0 ≤ κ n ∧ κ n ≤ 1)
    (hdbounds : ∀ᶠ n in atTop, 0 ≤ d n) :
    Tendsto (fun n => finiteProfileDefect n (κ n) (d n)) atTop
      (𝓝 (dpProfileDelta κ₀ d₀)) := by
  have hκ₀ : 0 ≤ κ₀ := ge_of_tendsto hκ (hκbounds.mono (fun n h => h.1))
  by_cases hz : κ₀ = 0
  · subst κ₀
    simpa [dpProfileDelta, dpProfilePhi] using
      finiteProfileDefect_tendsto_zero_share_of_tendsto hκ hd hκbounds hdbounds
  · have hpos : 0 < κ₀ := lt_of_le_of_ne hκ₀ (Ne.symm hz)
    have hne : ∀ᶠ n in atTop, κ n ≠ 0 :=
      hκ.eventually (eventually_ne_nhds hz)
    have hh := finiteProfileDefect_tendsto_of_eventually_ne_zero hz hκ hd hne
    have he : (1 - κ₀) / κ₀ * (Real.exp (κ₀ * d₀) - 1) = dpProfileDelta κ₀ d₀ := by
      rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hpos]
      ring
    rwa [he] at hh

end FormalDP

namespace FormalDP

/-- Exponentiation recovers the exact finite factor, including n=0. -/
theorem exp_finiteProfileAlpha_eq_factor (n : ℕ) {κ d : ℝ}
    (hκ : 0 ≤ κ) (hd : 0 ≤ d) :
    Real.exp (finiteProfileAlpha n κ d) = finiteProfileFactor n κ d := by
  have hbase : 0 < 1 + κ * d / (n : ℝ) := by positivity
  simp [finiteProfileAlpha, finiteProfileFactor, Real.exp_nat_mul, Real.exp_log hbase]

/-- The exact finite defect has an integral representation without division
by the share. The positive sample size is essential; no share or distance
sign restriction is needed for this oriented-integral identity. -/
theorem finiteProfileDefect_eq_integral {n : ℕ} (hn : 0 < n) (κ d : ℝ) :
    finiteProfileDefect n κ d =
      (1 - κ) * ∫ s in (0 : ℝ)..d, (1 + κ * s / (n : ℝ)) ^ (n - 1) := by
  by_cases hκ : κ = 0
  · simp [hκ, finiteProfileDefect]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let F : ℝ → ℝ := fun s => (1 + κ * s / (n : ℝ)) ^ n / κ
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt F ((1 + κ * s / (n : ℝ)) ^ (n - 1)) s := by
    intro s _
    have hi : HasDerivAt (fun t : ℝ => 1 + κ * t / (n : ℝ)) (κ / (n : ℝ)) s := by
      simpa using (((hasDerivAt_id s).const_mul κ).div_const (n : ℝ)).const_add 1
    have he : (n : ℝ) * (1 + κ * s / (n : ℝ)) ^ (n - 1) *
        (κ / (n : ℝ)) / κ = (1 + κ * s / (n : ℝ)) ^ (n - 1) := by
      field_simp
    convert! (hi.pow n).div_const κ using 1
    exact he.symm
  have hint : IntervalIntegrable
      (fun s : ℝ => (1 + κ * s / (n : ℝ)) ^ (n - 1)) MeasureTheory.volume 0 d := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    finiteProfileDefect_eq_of_ne_zero hκ]
  dsimp [F, finiteProfileFactor]
  simp only [mul_zero, zero_div, add_zero, one_pow]
  ring

/-- The integral representation converges through either endpoint and through
arbitrary zero/positive share interleaving, with varying distances. -/
theorem finiteProfileDefect_integral_tendsto
    {κ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hκbounds : ∀ᶠ n in atTop, 0 ≤ κ n ∧ κ n ≤ 1)
    (hdbounds : ∀ᶠ n in atTop, 0 ≤ d n) :
    Tendsto (fun n => (1 - κ n) *
      ∫ s in (0 : ℝ)..d n, (1 + κ n * s / (n : ℝ)) ^ (n - 1))
      atTop (𝓝 ((1 - κ₀) * ∫ s in (0 : ℝ)..d₀, Real.exp (κ₀ * s))) := by
  apply (finiteProfileDefect_tendsto hκ hd hκbounds hdbounds).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact finiteProfileDefect_eq_integral hn (κ n) (d n)

/-! ### Uniform finite-to-limit estimates (DP supplement S2) -/


private theorem finiteProfile_log_remainder {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx1 : |(-x)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 1
  have h' : |Real.log (1 + x) - x| ≤ |x| ^ 2 / (1 - |x|) := by
    simpa [Finset.sum_range_succ, sub_eq_add_neg, add_comm] using h
  apply h'.trans
  rw [div_le_iff₀ (by linarith : 0 < 1 - |x|), sq_abs]
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * |x| by linarith)]

/-- A quantitative version of the uniform logarithm expansion in DP supplement S2. -/
theorem finiteProfileAlpha_sub_le {n : ℕ} (hn : 0 < n) {κ u R : ℝ}
    (hκ : |κ| ≤ 1) (hu : |u| ≤ R) (hR : 2 * R ≤ (n : ℝ)) :
    |finiteProfileAlpha n κ u - κ * u| ≤ 2 * R ^ 2 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hu
  have hku : |κ * u| ≤ R := by
    calc
      |κ * u| = |κ| * |u| := abs_mul _ _
      _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
      _ ≤ R := by simpa using hu
  have hx : |κ * u / (n : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
    linarith
  have hlog := mul_le_mul_of_nonneg_left (finiteProfile_log_remainder hx) hnR.le
  have he : finiteProfileAlpha n κ u - κ * u =
      (n : ℝ) * (Real.log (1 + κ * u / (n : ℝ)) - κ * u / (n : ℝ)) := by
    dsimp [finiteProfileAlpha]
    field_simp
  rw [he, abs_mul, abs_of_pos hnR]
  apply hlog.trans
  have hsq : (κ * u) ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (κ * u)) hku 2
  calc
    (n : ℝ) * (2 * (κ * u / (n : ℝ)) ^ 2) = 2 * (κ * u) ^ 2 / (n : ℝ) := by
      field_simp
    _ ≤ 2 * R ^ 2 / (n : ℝ) := by gcongr

/-- The same `O(1/n)` constant works for all shares and arguments in the bounded interval. -/
theorem finiteProfileAlpha_uniform_remainder (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ κ : ℝ, |κ| ≤ 1 → ∀ u : ℝ, |u| ≤ R →
      |finiteProfileAlpha n κ u - κ * u| ≤ 2 * R ^ 2 / (n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * R))] with n hn hR
  exact fun κ hκ u hu => finiteProfileAlpha_sub_le hn hκ hu hR

private theorem finiteProfileFactor_row_tendsto
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    {κ d : ℕ → ℝ} {κ₀ d₀ : ℝ}
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => finiteProfileFactor (m n) (κ n) (d n)) atTop
      (𝓝 (Real.exp (κ₀ * d₀))) := by
  have hscaled : Tendsto (fun n => (m n : ℂ) *
      ((κ n * d n / (m n : ℝ) : ℝ) : ℂ)) atTop (𝓝 ((κ₀ * d₀ : ℝ) : ℂ)) := by
    apply (hκ.mul hd).ofReal.congr'
    filter_upwards [hm.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
    have hn0 : (m n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  have hc := complex_one_add_pow_tendsto_of_rowSize m hm
    (fun n => ((κ n * d n / (m n : ℝ) : ℝ) : ℂ)) hscaled
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  simpa only [finiteProfileFactor, Function.comp_def, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_exp, Complex.ofReal_re] using hr

/-- The integrand in the finite defect formula converges uniformly on every
bounded interval. Shares may approach either endpoint or interleave zeros;
in fact convergence of the real shares alone suffices. -/
theorem finiteProfileIntegrand_tendstoUniformlyOn
    {κ : ℕ → ℝ} {κ₀ : ℝ} (hκ : Tendsto κ atTop (𝓝 κ₀)) (a b : ℝ) :
    TendstoUniformlyOn (fun n s => (1 + κ n * s / (n : ℝ)) ^ (n - 1))
      (fun s => Real.exp (κ₀ * s)) atTop (Set.Icc a b) := by
  have hz := tendstoUniformlyOn_zero_of_compact_subsequences (S := Set.Icc a b) isCompact_Icc
    (fun n s => (1 + κ n * s / (n : ℝ)) ^ (n - 1) - Real.exp (κ₀ * s)) ?_
  · rw [Metric.tendstoUniformlyOn_iff] at hz ⊢
    intro ε hε
    filter_upwards [hz ε hε] with n hn s hs
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_sub_comm] using hn s hs
  · intro u hu s s₀ hs₀ hs hlim
    have hku := hκ.comp hu.tendsto_atTop
    have hf := finiteProfileFactor_row_tendsto u hu.tendsto_atTop hku hlim
    have hnR : Tendsto (fun n => (u n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
    have hb : Tendsto (fun n => 1 + κ (u n) * s n / (u n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((hku.mul hlim).div_atTop hnR)
    have hp : Tendsto (fun n => (1 + κ (u n) * s n / (u n : ℝ)) ^ (u n - 1))
        atTop (𝓝 (Real.exp (κ₀ * s₀))) := by
      have hdiv := hf.div hb (one_ne_zero : (1 : ℝ) ≠ 0)
      simp only [div_one] at hdiv
      apply hdiv.congr'
      filter_upwards [hu.tendsto_atTop.eventually (eventually_gt_atTop (0 : ℕ)),
        hb.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)] with n hn hne
      dsimp [finiteProfileFactor]
      have he : u n = (u n - 1) + 1 := by omega
      have hepow (z : ℝ) : z ^ u n = z ^ (u n - 1) * z := by
        conv_lhs => rw [he, pow_succ]
      rw [hepow _, mul_div_cancel_right₀ _ hne]
    have ht := Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x := κ₀)).mul hlim)
    simpa using hp.sub ht

end FormalDP
