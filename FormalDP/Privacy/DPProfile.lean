import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Differential-privacy profile functions

The privacy-dominated limit uses the integral profile
`φ_κ(d) = ∫_0^d exp (κ s) ds` and its defect
`Δ_κ(d) = (1-κ) φ_κ(d)`.  The definitions are total; the displayed
properties below state the nonnegative-distance hypotheses under which they
are used in the manuscript.
-/

noncomputable section
open MeasureTheory Set
open scoped Interval
namespace FormalDP

/-- Integral profile of a one-record `(ε,δ)` budget. -/
def dpProfilePhi (κ d : ℝ) : ℝ := ∫ s in (0 : ℝ)..d, Real.exp (κ * s)

/-- Additive defect of the profile at share `κ`. -/
def dpProfileDelta (κ d : ℝ) : ℝ := (1 - κ) * dpProfilePhi κ d

/-- The capped total-variation modulus associated with the profile. -/
def dpProfileOmega (κ d : ℝ) : ℝ := min 1 (dpProfilePhi κ d)

/- The oriented interval integral is continuous in its right endpoint.  This
is the basic regularity interface needed when profile bounds are passed to a
limit with varying input distances. -/
theorem dpProfilePhi_continuous (κ : ℝ) :
    Continuous (fun d : ℝ => dpProfilePhi κ d) := by
  let f : ℝ → ℝ → ℝ := fun _ s => Real.exp (κ * s)
  have hf : Continuous f.uncurry := by
    dsimp [f]
    fun_prop
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (f := f) (a₀ := (0 : ℝ)) hf continuous_id
  simpa [dpProfilePhi, f] using h

theorem dpProfileDelta_continuous (κ : ℝ) :
    Continuous (fun d : ℝ => dpProfileDelta κ d) := by
  change Continuous (fun d : ℝ => (1 - κ) * dpProfilePhi κ d)
  exact continuous_const.mul (dpProfilePhi_continuous κ)

theorem dpProfileOmega_continuous (κ : ℝ) :
    Continuous (fun d : ℝ => dpProfileOmega κ d) := by
  simpa [dpProfileOmega] using continuous_const.min (dpProfilePhi_continuous κ)

@[simp] theorem dpProfilePhi_zero (κ : ℝ) : dpProfilePhi κ 0 = 0 := by
  simp [dpProfilePhi]

@[simp] theorem dpProfilePhi_kappa_zero {d : ℝ} (hd : 0 ≤ d) :
    dpProfilePhi 0 d = d := by
  simp only [dpProfilePhi, zero_mul, Real.exp_zero]
  simpa using (intervalIntegral.integral_const (a := (0 : ℝ)) (b := d) (1 : ℝ))

/- The integral definition is retained at `κ = 0`; away from that endpoint it
has the usual exponential quotient form.  The proof uses the antiderivative
`exp (κ s) / κ`, so it applies to the oriented interval as well. -/
theorem dpProfilePhi_eq_exp_sub_one_div {κ d : ℝ} (hκ : 0 < κ) :
    dpProfilePhi κ d = (Real.exp (κ * d) - 1) / κ := by
  unfold dpProfilePhi
  let F : ℝ → ℝ := fun s => Real.exp (κ * s) / κ
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt F (Real.exp (κ * s)) s := by
    intro s hs
    have hinner : HasDerivAt (fun t : ℝ => κ * t) κ s := by
      simpa [mul_comm] using (hasDerivAt_id s).const_mul κ
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (κ * t))
        (Real.exp (κ * s) * κ) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (κ * s)).comp s hinner
    simpa [F, hκ.ne'] using hexp.div_const κ
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (κ * s)) volume 0 d := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  field_simp
  ring_nf
  simp
  ring

@[simp] theorem dpProfilePhi_one (d : ℝ) :
    dpProfilePhi 1 d = Real.exp d - 1 := by
  simpa using (dpProfilePhi_eq_exp_sub_one_div (κ := (1 : ℝ)) (d := d) (by norm_num))

theorem dpProfilePhi_nonneg {κ d : ℝ} (hκ : 0 ≤ κ) (hd : 0 ≤ d) :
    0 ≤ dpProfilePhi κ d := by
  apply intervalIntegral.integral_nonneg_of_forall hd
  intro s
  exact (Real.exp_pos _).le

theorem dpProfilePhi_pos {κ d : ℝ} (hκ : 0 ≤ κ) (hd : 0 < d) :
    0 < dpProfilePhi κ d := by
  have hcont : ContinuousOn (fun s : ℝ => Real.exp (κ * s)) (Icc 0 d) := by
    fun_prop
  exact intervalIntegral.integral_pos hd hcont (by
    intro s hs
    exact (Real.exp_pos _).le) (by
    refine ⟨d, ⟨le_of_lt hd, le_rfl⟩, ?_⟩
    exact Real.exp_pos _)

theorem dpProfilePhi_mono {κ d e : ℝ} (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hde : d ≤ e) : dpProfilePhi κ d ≤ dpProfilePhi κ e := by
  unfold dpProfilePhi
  apply intervalIntegral.integral_mono_interval (le_refl 0) hd hde
  · filter_upwards [] with s
    exact (Real.exp_pos _).le
  · have hcont : Continuous (fun s : ℝ => Real.exp (κ * s)) := by
      fun_prop
    exact hcont.intervalIntegrable 0 e

/- The exponential profile has a uniform local slope bound on a bounded
   nonnegative interval.  Keeping this estimate in the real-valued profile
   layer makes it available to both TV and kernel-extension arguments. -/
theorem dpProfilePhi_le_linear
    {κ L d : ℝ} (hκ : 0 ≤ κ) (_hL : 0 ≤ L)
    (hd : 0 ≤ d) (hdl : d ≤ L) :
    dpProfilePhi κ d ≤ d * Real.exp (κ * L) := by
  unfold dpProfilePhi
  have hmono : ∀ x ∈ Set.Icc (0 : ℝ) d,
      Real.exp (κ * x) ≤ Real.exp (κ * L) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (hx.2.trans hdl) hκ
  have hintf : IntervalIntegrable (fun x : ℝ => Real.exp (κ * x)) volume 0 d := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hintg : IntervalIntegrable (fun _ : ℝ => Real.exp (κ * L)) volume 0 d := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_mono_on hd hintf hintg hmono
  rw [intervalIntegral.integral_const] at h
  simpa using h

/- The capped modulus inherits the same local linear bound. -/
theorem dpProfileOmega_le_linear
    {κ L d : ℝ} (hκ : 0 ≤ κ) (_hL : 0 ≤ L)
    (hd : 0 ≤ d) (hdl : d ≤ L) :
    dpProfileOmega κ d ≤ d * Real.exp (κ * L) := by
  unfold dpProfileOmega
  exact (min_le_right _ _).trans
    (dpProfilePhi_le_linear hκ _hL hd hdl)

/- The profile is additive along concatenated intervals.  The exponential
factor accounts for translating the second interval by the first distance;
the identity is oriented and therefore does not require nonnegativity of
either increment. -/
theorem dpProfilePhi_add (κ d e : ℝ) :
    dpProfilePhi κ (d + e) = dpProfilePhi κ d +
      Real.exp (κ * d) * dpProfilePhi κ e := by
  let f : ℝ → ℝ := fun s => Real.exp (κ * s)
  have hf : Continuous f := by
    fun_prop
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hf.intervalIntegrable 0 d) (hf.intervalIntegrable d (d + e))
  have hshift :
      (∫ s in d..(d + e), f s) = ∫ s in (0 : ℝ)..e, f (s + d) := by
    simpa only [zero_add, add_comm d e] using
      (intervalIntegral.integral_comp_add_right f d (a := (0 : ℝ)) (b := e)).symm
  have hfactor :
      (∫ s in (0 : ℝ)..e, f (s + d)) =
        Real.exp (κ * d) * ∫ s in (0 : ℝ)..e, f s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp [f]
    rw [mul_add, Real.exp_add]
    ring
  change (∫ s in (0 : ℝ)..(d + e), f s) =
    (∫ s in (0 : ℝ)..d, f s) + Real.exp (κ * d) * ∫ s in (0 : ℝ)..e, f s
  rw [← hsum, hshift, hfactor]

theorem dpProfileDelta_nonneg {κ d : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hd : 0 ≤ d) : 0 ≤ dpProfileDelta κ d := by
  exact mul_nonneg (sub_nonneg.mpr hκ1) (dpProfilePhi_nonneg hκ hd)

/- The factor and defect combine to the integral profile.  This identity is
used when an event-wise profile comparison is converted into a symmetric
total-variation modulus. -/
theorem dpProfile_factor_sub_one_add_delta {κ d : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hd : 0 ≤ d) :
    Real.exp (κ * d) - 1 + dpProfileDelta κ d = dpProfilePhi κ d := by
  rcases eq_or_lt_of_le hκ with rfl | hκpos
  · simp [dpProfileDelta, dpProfilePhi_kappa_zero hd]
  · rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκpos]
    field_simp
    ring

@[simp] theorem dpProfileDelta_zero {d : ℝ} (hd : 0 ≤ d) :
    dpProfileDelta 0 d = d := by
  simp [dpProfileDelta, dpProfilePhi_kappa_zero hd]

@[simp] theorem dpProfileDelta_one (d : ℝ) :
    dpProfileDelta 1 d = 0 := by
  simp [dpProfileDelta]

theorem dpProfileOmega_nonneg {κ d : ℝ} (hκ : 0 ≤ κ) (hd : 0 ≤ d) :
    0 ≤ dpProfileOmega κ d := by
  exact le_min (by norm_num) (dpProfilePhi_nonneg hκ hd)

theorem dpProfileOmega_le_one (κ d : ℝ) : dpProfileOmega κ d ≤ 1 :=
  min_le_left _ _

theorem dpProfileOmega_le_phi (κ d : ℝ) : dpProfileOmega κ d ≤ dpProfilePhi κ d :=
  min_le_right _ _

/-- The capped profile-TV modulus is monotone in a nonnegative distance. -/
theorem dpProfileOmega_mono {κ d e : ℝ} (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hde : d ≤ e) : dpProfileOmega κ d ≤ dpProfileOmega κ e := by
  exact min_le_min_left _ (dpProfilePhi_mono hκ hd hde)

/-- A common exponential envelope for all profile shares, including both endpoints. -/
theorem dpProfileDelta_le_exp_sub_one {κ d : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : 0 ≤ d) :
    dpProfileDelta κ d ≤ Real.exp d - 1 := by
  have hphi : dpProfilePhi κ d ≤ dpProfilePhi 1 d := by
    unfold dpProfilePhi
    apply intervalIntegral.integral_mono_on hd
    · exact (by fun_prop : Continuous (fun s : ℝ => Real.exp (κ * s))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun s : ℝ => Real.exp (1 * s))).intervalIntegrable _ _
    · intro s hs
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ1 hs.1)
  calc dpProfileDelta κ d ≤ dpProfilePhi κ d :=
      mul_le_of_le_one_left (dpProfilePhi_nonneg hκ hd) (by linarith)
    _ ≤ Real.exp d - 1 := by simpa only [dpProfilePhi_one] using hphi


end FormalDP
end
