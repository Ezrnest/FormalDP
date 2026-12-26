import FormalDP.Statistics.Models.GeneralizedGaussian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import FormalDP.Statistics.DQM.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Asymptotics.Lemmas
/-!
# Generalized Gaussian DQM and L¹ regularity

The whole range α > max 0 (1 − p/2) in `tab:exact-constants` and
`subsubsec:spherical-location-models` is retained. A radial chord bound
controls increments crossing the cusp. Its square is integrable by the
sharp radial moment condition. Dominated convergence gives the full L²
Fréchet derivative; L² translation continuity gives a continuous derivative
without requiring a pointwise envelope for the moving singular score.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace FormalDP

/-- A chord based at a positive radius remains controlled when crossing the cusp. -/
private theorem rpow_chord_le_of_le_one {α r t : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (hr : 0 < r) (ht : 0 ≤ t) :
    |t^α-r^α| ≤ r^(α-1)*|t-r| := by
  have her : r^(α-1)*r = r^α := by rw [Real.rpow_sub_one hr.ne']; field_simp
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · subst t
    rw [Real.zero_rpow ha.ne', zero_sub, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hr α),
      zero_sub, abs_neg, abs_of_pos hr, her]
  have het : t^(α-1)*t = t^α := by rw [Real.rpow_sub_one ht0.ne']; field_simp
  rcases le_total r t with hrt | htr
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hr.le hrt ha.le)),
      abs_of_nonneg (sub_nonneg.mpr hrt)]
    have hh := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hr hrt (by linarith : α-1 ≤ 0)) ht
    rw [het] at hh
    nlinarith [her]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ht htr ha.le)),
      abs_of_nonpos (sub_nonpos.mpr htr)]
    have hh := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht0 htr (by linarith : α-1 ≤ 0)) ht
    rw [het] at hh
    nlinarith [her]

/-- The complementary power range has a uniform derivative bound on [0,r+1]. -/
private theorem rpow_chord_le_of_one_le {α r t : ℝ} (ha : 1 ≤ α)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r+1) :
    |t^α-r^α| ≤ α*(r+1)^(α-1)*|t-r| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => u^α) (f' := fun u => α*u^(α-1))
    (C := α*(r+1)^(α-1))
    (fun u (_ : u ∈ Icc 0 (r+1)) => (Real.hasDerivAt_rpow_const (Or.inr ha)).hasDerivWithinAt)
    (fun u (hu : u ∈ Icc 0 (r+1)) => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hu.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.1 hu.2 (by linarith)) (by linarith))
    (convex_Icc (0 : ℝ) (r+1)) (show r ∈ Icc 0 (r+1) from ⟨hr, by linarith⟩)
    (show t ∈ Icc 0 (r+1) from ⟨ht, htr⟩)
  simpa only [Real.norm_eq_abs] using hh

/-- Polynomial envelope for the power derivative outside the cusp range. -/
private theorem add_one_rpow_le {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (r+1)^q ≤ (2 : ℝ)^q*(1+r^q) := by
  rcases le_total r 1 with hr1 | h1r
  · have hh := Real.rpow_le_rpow (by positivity : 0 ≤ r+1) (by linarith : r+1 ≤ 2) hq
    have hc := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q
    have hd := Real.rpow_nonneg hr q
    nlinarith
  · have hh := Real.rpow_le_rpow (by positivity : 0 ≤ r+1) (by linarith : r+1 ≤ 2*r) hq
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr] at hh
    have hc := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q
    nlinarith

/-- A single radial power envelope works for every positive shape. -/
private theorem rpow_chord_uniform {α r t : ℝ} (ha : 0 < α)
    (hr : 0 < r) (ht : 0 ≤ t) (htr : |t-r| ≤ 1) :
    |t^α-r^α| ≤ (max 1 α * (2 : ℝ)^(max 0 (α-1))) *
      (1+r^(α-1))*|t-r| := by
  rcases le_total α 1 with ha1 | h1a
  · have hh := rpow_chord_le_of_le_one ha ha1 hr ht
    rw [max_eq_left ha1, max_eq_left (by linarith : α-1 ≤ 0), Real.rpow_zero, mul_one, one_mul]
    nlinarith [abs_nonneg (t-r)]
  · have hh := rpow_chord_le_of_one_le h1a hr.le ht (by linarith [(abs_le.mp htr).2])
    have he := mul_le_mul_of_nonneg_left (add_one_rpow_le (by linarith : 0 ≤ α-1) hr.le) ha.le
    rw [max_eq_right h1a, max_eq_right (by linarith : 0 ≤ α-1)]
    exact hh.trans ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_eq (by ring))

/-- Exponential chords carry the tail factor at the smaller exponent. -/
private theorem exp_neg_half_chord (u v : ℝ) :
    |Real.exp (-u/2)-Real.exp (-v/2)| ≤
      (1/2 : ℝ)*Real.exp (-(min u v)/2)*|u-v| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun a : ℝ => Real.exp (-a/2))
    (f' := fun a => -(1/2 : ℝ)*Real.exp (-a/2))
    (C := (1/2 : ℝ)*Real.exp (-(min u v)/2))
    (fun a (_ : a ∈ Icc (min u v) (max u v)) => by
      convert! (((hasDerivAt_id a).neg.div_const 2).exp).hasDerivWithinAt using 1
      simp only [Pi.neg_apply, id_eq]
      ring)
    (fun a (ha : a ∈ Icc (min u v) (max u v)) => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-a/2) ≤ Real.exp (-min u v/2) := Real.exp_le_exp.mpr (by linarith [ha.1])
      norm_num
      linarith [ha.1])
    (convex_Icc (min u v) (max u v)) ⟨min_le_right _ _, le_max_right _ _⟩
    ⟨min_le_left _ _, le_max_left _ _⟩
  simpa only [Real.norm_eq_abs] using hh

/-- A shift of at most one retains a generalized Gaussian tail at twice the scale. -/
private theorem rpow_min_tail_shift {b α r t : ℝ} (hb : 0 < b) (ha : 0 < α)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : |t-r| ≤ 1) :
    (r/(2*b))^α ≤ min ((t/b)^α) ((r/b)^α) + (1/b)^α := by
  have hm : 0 ≤ min ((t/b)^α) ((r/b)^α) :=
    le_min (Real.rpow_nonneg (div_nonneg ht hb.le) _) (Real.rpow_nonneg (div_nonneg hr hb.le) _)
  rcases le_total r 2 with hr2 | h2r
  · have hh : r/(2*b) ≤ 1/b := by apply (div_le_div_iff₀ (by positivity) hb).mpr; nlinarith
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ r/(2*b)) hh ha.le
    linarith
  · have hh : r/(2*b) ≤ t/b := by
      apply (div_le_div_iff₀ (by positivity) hb).mpr
      have he := (abs_le.mp htr).1
      nlinarith
    have hk : r/(2*b) ≤ r/b := by
      apply (div_le_div_iff₀ (by positivity) hb).mpr
      nlinarith
    have hp := le_min
      (Real.rpow_le_rpow (by positivity : 0 ≤ r/(2*b)) hh ha.le)
      (Real.rpow_le_rpow (by positivity : 0 ≤ r/(2*b)) hk ha.le)
    have hn := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1/b) α
    linarith

private theorem exp_min_tail_shift {b α r t : ℝ} (hb : 0 < b) (ha : 0 < α)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : |t-r| ≤ 1) :
    Real.exp (-min ((t/b)^α) ((r/b)^α)/2) ≤
      Real.exp ((1/b)^α/2)*Real.exp (-(r/(2*b))^α/2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [rpow_min_tail_shift hb ha hr ht htr]

variable {p : ℕ}

theorem generalizedGaussianSqrtPDF_eq_exp (b α : ℝ) (θ x : E p) :
    Real.sqrt (generalizedGaussianPDF p b α (x-θ)) =
      Real.exp (-(‖x-θ‖/b)^α/2) /
        Real.sqrt (∫ y : E p, generalizedGaussianWeight b α y) := by
  unfold generalizedGaussianPDF generalizedGaussianWeight
  rw [Real.sqrt_div (by positivity), ← Real.exp_half]

/-- A finite constant, independent of the radius and parameter increment. -/
def generalizedGaussianSlopeConstant (p : ℕ) (b α : ℝ) : ℝ :=
  (max 1 α * (2 : ℝ)^(max 0 (α-1))) * Real.exp ((1/b)^α/2) /
    (2*b^α*Real.sqrt (∫ y : E p, generalizedGaussianWeight b α y))

def generalizedGaussianSlopeEnvelope (b α : ℝ) (θ x : E p) : ℝ :=
  generalizedGaussianSlopeConstant p b α * (1+‖x-θ‖^(α-1)) *
    Real.exp (-(‖x-θ‖/(2*b))^α/2)

theorem generalizedGaussianSqrtPDF_sub_bound (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (θ x h : E p) (hx : x ≠ θ) (hh : ‖h‖ ≤ 1) :
    |Real.sqrt (generalizedGaussianPDF p b α (x-(θ+h))) -
      Real.sqrt (generalizedGaussianPDF p b α (x-θ))| ≤
      generalizedGaussianSlopeEnvelope b α θ x * ‖h‖ := by
  let r := ‖x-θ‖
  let t := ‖x-(θ+h)‖
  let A := max 1 α * (2 : ℝ)^(max 0 (α-1))
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have ht : 0 ≤ t := norm_nonneg _
  have htr : |t-r| ≤ ‖h‖ := by
    have he : (x-(θ+h))-(x-θ) = -h := by abel
    simpa only [he, norm_neg] using abs_norm_sub_norm_le (x-(θ+h)) (x-θ)
  have hpow := rpow_chord_uniform ha hr ht (htr.trans hh)
  have htail := exp_min_tail_shift hb ha hr.le ht (htr.trans hh)
  have hexp := exp_neg_half_chord ((t/b)^α) ((r/b)^α)
  have hsqrt := Real.sqrt_pos.mpr (generalizedGaussianWeight_integral_pos hp hb ha)
  have hbpow := Real.rpow_pos_of_pos hb α
  have hscaled : |(t/b)^α-(r/b)^α| = |t^α-r^α|/b^α := by
    rw [Real.div_rpow ht hb.le, Real.div_rpow hr.le hb.le, ← sub_div,
      abs_div, abs_of_pos hbpow]
  rw [hscaled] at hexp
  have hpower : |t^α-r^α|/b^α ≤ A*(1+r^(α-1))*‖h‖/b^α := by
    apply div_le_div_of_nonneg_right _ hbpow.le
    exact hpow.trans (mul_le_mul_of_nonneg_left htr (by positivity))
  have hprod : (1/2 : ℝ)*Real.exp (-min ((t/b)^α) ((r/b)^α)/2)*
      (|t^α-r^α|/b^α) ≤
      (1/2 : ℝ)*(Real.exp ((1/b)^α/2)*Real.exp (-(r/(2*b))^α/2))*
        (A*(1+r^(α-1))*‖h‖/b^α) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left htail (by norm_num)
    · exact hpower
    · positivity
    · positivity
  simp_rw [generalizedGaussianSqrtPDF_eq_exp]
  rw [← sub_div, abs_div, abs_of_pos hsqrt]
  calc
    _ ≤ ((1/2 : ℝ)*(Real.exp ((1/b)^α/2)*Real.exp (-(r/(2*b))^α/2))*
        (A*(1+r^(α-1))*‖h‖/b^α)) /
        Real.sqrt (∫ y : E p, generalizedGaussianWeight b α y) :=
      div_le_div_of_nonneg_right (hexp.trans hprod) hsqrt.le
    _ = _ := by dsimp [generalizedGaussianSlopeEnvelope, generalizedGaussianSlopeConstant, A, r]; ring


theorem generalizedGaussianSlopeEnvelope_nonneg {b : ℝ} (hb : 0 < b)
    (α : ℝ) (θ x : E p) :
    0 ≤ generalizedGaussianSlopeEnvelope b α θ x := by
  unfold generalizedGaussianSlopeEnvelope generalizedGaussianSlopeConstant
  have hbpow := Real.rpow_pos_of_pos hb α
  positivity

/-- Square-integrable envelope under the original Fisher threshold. -/
theorem generalizedGaussianSlopeEnvelope_memLp (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    MemLp (generalizedGaussianSlopeEnvelope b α θ) 2 volume := by
  let w := fun x : E p => Real.exp (-(‖x-θ‖/(2*b))^α/2)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hw2 (x : E p) : w x^2 = generalizedGaussianWeight (2*b) α (x-θ) := by
    dsimp [w, generalizedGaussianWeight]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have h0 : MemLp w 2 volume := by
    apply (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
    simp_rw [hw2]
    exact (generalizedGaussianWeight_integrable hp (by positivity) ha).comp_sub_right θ
  have hm : Measurable (fun x : E p => ‖x-θ‖^(α-1)*w x) :=
    ((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const (α-1)).mul hw
  have hq : MemLp (fun x : E p => ‖x-θ‖^(α-1)*w x) 2 volume := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    have he (x : E p) : (‖x-θ‖^(α-1)*w x)^2 =
        ‖x-θ‖^(2*α-2)*generalizedGaussianWeight (2*b) α (x-θ) := by
      rw [mul_pow, hw2]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (x-θ))]
      congr 1
      norm_num
      ring
    simp_rw [he]
    exact (generalizedGaussianWeight_radialIntegrable hp (by positivity) ha
      (by linarith : 0 < (p : ℝ)+(2*α-2))).comp_sub_right θ
  convert! (h0.add hq).const_mul (generalizedGaussianSlopeConstant p b α) using 1
  funext x
  dsimp [generalizedGaussianSlopeEnvelope, w]
  ring

def generalizedGaussianSqrtTangent (b α : ℝ) (θ h x : E p) : ℝ :=
  (Real.sqrt (generalizedGaussianPDF p b α (x-θ))/2) *
    ⟪generalizedGaussianScoreValue b α θ x, h⟫

/-- The same local chord envelope bounds the actual derivative. -/
theorem generalizedGaussianSqrtTangent_bound (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (θ h x : E p) (hx : x ≠ θ) :
    |generalizedGaussianSqrtTangent b α θ h x| ≤
      generalizedGaussianSlopeEnvelope b α θ x*‖h‖ := by
  let A := (Real.sqrt (generalizedGaussianPDF p b α (x-θ))/2) •
    innerSL ℝ (generalizedGaussianScoreValue b α θ x)
  have hA : ‖A‖ ≤ generalizedGaussianSlopeEnvelope b α θ x := by
    apply (generalizedGaussian_sqrtDensity_hasFDerivAt hp hb ha θ x hx).le_of_lip'
      (generalizedGaussianSlopeEnvelope_nonneg hb α θ x)
    filter_upwards [Metric.ball_mem_nhds θ (by norm_num : (0 : ℝ) < 1)] with t ht
    have ht' : ‖t-θ‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_eq_norm] using ht : ‖t-θ‖ < 1).le
    simpa only [add_sub_cancel, Real.norm_eq_abs] using
      generalizedGaussianSqrtPDF_sub_bound hp hb ha θ x (t-θ) hx ht'
  have hh := (A.le_opNorm h).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg h))
  simpa only [A, smul_apply, innerSL_apply_apply, smul_eq_mul,
    Real.norm_eq_abs, generalizedGaussianSqrtTangent] using hh

theorem generalizedGaussianSqrtTangent_memLp (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ h : E p) :
    MemLp (generalizedGaussianSqrtTangent b α θ h) 2 volume := by
  have hin : Measurable (fun x => ⟪generalizedGaussianScoreValue b α θ x,h⟫) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ h).continuous.measurable.comp (generalizedGaussianScoreValue_measurable b α θ)
  have hm : Measurable (generalizedGaussianSqrtTangent b α θ h) :=
    ((((generalizedGaussianPDF_continuous p b ha).measurable.comp
      (measurable_id.sub measurable_const)).sqrt).div_const 2).mul hin
  apply ((generalizedGaussianSlopeEnvelope_memLp hp hb ha hF θ).mul_const ‖h‖).mono' hm.aestronglyMeasurable
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  filter_upwards [Measure.ae_ne (volume : Measure (E p)) θ] with x hx
  simpa only [Real.norm_eq_abs] using generalizedGaussianSqrtTangent_bound hp hb ha θ h x hx

/-- The square-root density is in the fixed reference L² space. -/
theorem generalizedGaussianSqrtPDF_memLp (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (θ : E p) :
    MemLp (fun x => Real.sqrt (generalizedGaussianPDF p b α (x-θ))) 2 volume := by
  apply (memLp_two_iff_integrable_sq (((generalizedGaussianPDF_continuous p b ha).comp
    (continuous_id.fun_sub continuous_const)).sqrt.measurable.aestronglyMeasurable)).mpr
  simpa only [Function.comp_def, id_eq, Real.sq_sqrt (generalizedGaussianPDF_pos hp hb ha _).le] using
    (generalizedGaussianPDF_integrable hp hb ha).comp_sub_right θ

theorem generalizedGaussianSqrtPDF_error_bound (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (θ x h : E p) (hx : x ≠ θ)
    (hh : ‖h‖ ≤ 1) (hne : h ≠ 0) :
    ((Real.sqrt (generalizedGaussianPDF p b α (x-(θ+h))) -
      Real.sqrt (generalizedGaussianPDF p b α (x-θ)) -
      generalizedGaussianSqrtTangent b α θ h x)/‖h‖)^2 ≤
      4*(generalizedGaussianSlopeEnvelope b α θ x)^2 := by
  have hq := generalizedGaussianSqrtPDF_sub_bound hp hb ha θ x h hx hh
  have ht := generalizedGaussianSqrtTangent_bound hp hb ha θ h x hx
  have he := generalizedGaussianSlopeEnvelope_nonneg hb α θ x
  have hab : |(Real.sqrt (generalizedGaussianPDF p b α (x-(θ+h))) -
      Real.sqrt (generalizedGaussianPDF p b α (x-θ)) -
      generalizedGaussianSqrtTangent b α θ h x)/‖h‖| ≤
      2*generalizedGaussianSlopeEnvelope b α θ x := by
    rw [abs_div, abs_norm]
    apply (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr
    exact (abs_sub _ _).trans ((add_le_add hq ht).trans_eq (by ring))
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hab
  simpa only [sq_abs, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using hs

/-- Dominated convergence of the normalized remainder over all vector increments. -/
theorem generalizedGaussianSqrtPDF_error_tendsto (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    Tendsto (fun h : E p => ∫ x,
      ((Real.sqrt (generalizedGaussianPDF p b α (x-(θ+h))) -
        Real.sqrt (generalizedGaussianPDF p b α (x-θ)) -
        generalizedGaussianSqrtTangent b α θ h x)/‖h‖)^2) (𝓝 0) (𝓝 0) := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have hm (h : E p) : AEStronglyMeasurable (fun x =>
      ((Real.sqrt (generalizedGaussianPDF p b α (x-(θ+h))) -
        Real.sqrt (generalizedGaussianPDF p b α (x-θ)) -
        generalizedGaussianSqrtTangent b α θ h x)/‖h‖)^2) volume := by
    have hpdf (t : E p) : Measurable (fun x : E p => generalizedGaussianPDF p b α (x-t)) :=
      (generalizedGaussianPDF_continuous p b ha).measurable.comp (measurable_id.sub measurable_const)
    have hin : Measurable (fun x => ⟪generalizedGaussianScoreValue b α θ x,h⟫) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ h).continuous.measurable.comp (generalizedGaussianScoreValue_measurable b α θ)
    have ht : Measurable (generalizedGaussianSqrtTangent b α θ h) :=
      ((hpdf θ).sqrt.div_const 2).mul hin
    exact (((((hpdf (θ+h)).sqrt.sub (hpdf θ).sqrt).sub ht).div_const ‖h‖).pow_const 2).aestronglyMeasurable
  have hi : Integrable (fun x => 4*(generalizedGaussianSlopeEnvelope b α θ x)^2) :=
    (generalizedGaussianSlopeEnvelope_memLp hp hb ha hF θ).integrable_sq.const_mul 4
  have hsmall : ∀ᶠ h : E p in 𝓝 0, ‖h‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : E p) (by norm_num : (0 : ℝ) < 1)] with h hh
    exact (by simpa using hh : ‖h‖ < 1).le
  have hbound : ∀ᶠ h : E p in 𝓝 0, ∀ᵐ x ∂volume,
      ‖((Real.sqrt (generalizedGaussianPDF p b α (x-(θ+h))) -
        Real.sqrt (generalizedGaussianPDF p b α (x-θ)) -
        generalizedGaussianSqrtTangent b α θ h x)/‖h‖)^2‖ ≤
        4*(generalizedGaussianSlopeEnvelope b α θ x)^2 := by
    filter_upwards [hsmall] with h hh
    filter_upwards [Measure.ae_ne (volume : Measure (E p)) θ] with x hx
    by_cases hn : h = 0
    · simp only [hn, norm_zero, div_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), norm_zero]
      positivity
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact generalizedGaussianSqrtPDF_error_bound hp hb ha θ x h hx hh hn
  have hlim : ∀ᵐ x ∂(volume : Measure (E p)), Tendsto (fun h : E p =>
      ((Real.sqrt (generalizedGaussianPDF p b α (x-(θ+h))) -
        Real.sqrt (generalizedGaussianPDF p b α (x-θ)) -
        generalizedGaussianSqrtTangent b α θ h x)/‖h‖)^2) (𝓝 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [Measure.ae_ne (volume : Measure (E p)) θ] with x hx
    have hl := (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (generalizedGaussian_sqrtDensity_hasFDerivAt hp hb ha θ x hx)).norm_right.tendsto_div_nhds_zero.pow 2
    simpa [generalizedGaussianSqrtTangent] using hl
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simpa only [integral_zero] using hh

/-- Square-root density map on the original common Lebesgue reference. -/
def generalizedGaussianSqrtMap (hp : 0 < p) {b α : ℝ} (hb : 0 < b) (ha : 0 < α) (θ : E p) :
    Lp ℝ 2 (volume : Measure (E p)) := (generalizedGaussianSqrtPDF_memLp hp hb ha θ).toLp _

theorem generalizedGaussianSqrtMap_coe (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (θ : E p) :
    generalizedGaussianSqrtMap hp hb ha θ =ᵐ[volume]
      fun x => Real.sqrt (generalizedGaussianPDF p b α (x-θ)) :=
  (generalizedGaussianSqrtPDF_memLp hp hb ha θ).coeFn_toLp

/-- The half-score linear tangent in the same reference L² space. -/
def generalizedGaussianSqrtDerivative (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    E p →L[ℝ] Lp ℝ 2 (volume : Measure (E p)) :=
  LinearMap.toContinuousLinearMap {
    toFun h := (generalizedGaussianSqrtTangent_memLp hp hb ha hF θ h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(generalizedGaussianSqrtTangent_memLp hp hb ha hF θ (h+k)).coeFn_toLp,
        (generalizedGaussianSqrtTangent_memLp hp hb ha hF θ h).coeFn_toLp,
        (generalizedGaussianSqrtTangent_memLp hp hb ha hF θ k).coeFn_toLp,
        Lp.coeFn_add ((generalizedGaussianSqrtTangent_memLp hp hb ha hF θ h).toLp _)
          ((generalizedGaussianSqrtTangent_memLp hp hb ha hF θ k).toLp _)] with x hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk]
      simp only [generalizedGaussianSqrtTangent, inner_add_right, mul_add]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(generalizedGaussianSqrtTangent_memLp hp hb ha hF θ (c • h)).coeFn_toLp,
        (generalizedGaussianSqrtTangent_memLp hp hb ha hF θ h).coeFn_toLp,
        Lp.coeFn_smul c ((generalizedGaussianSqrtTangent_memLp hp hb ha hF θ h).toLp _)] with x hch hh hsmul
      simp only [Pi.smul_apply] at hsmul
      simp only [RingHom.id_apply]
      rw [hsmul, hch, hh]
      simp only [generalizedGaussianSqrtTangent, inner_smul_right, smul_eq_mul]
      ring }

theorem generalizedGaussianSqrtDerivative_coe (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ h : E p) :
    generalizedGaussianSqrtDerivative hp hb ha hF θ h =ᵐ[volume]
      generalizedGaussianSqrtTangent b α θ h :=
  (generalizedGaussianSqrtTangent_memLp hp hb ha hF θ h).coeFn_toLp

/-- Full DQM, including shapes α < 1 and increments crossing the cusp. -/
theorem generalizedGaussianSqrtMap_hasFDerivAt (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    HasFDerivAt (generalizedGaussianSqrtMap hp hb ha)
      (generalizedGaussianSqrtDerivative hp hb ha hF θ) θ := by
  rw [hasFDerivAt_iff_integral_squared_remainder]
  have he (h : E p) : (∫ x, (generalizedGaussianSqrtMap hp hb ha (θ+h) x -
      generalizedGaussianSqrtMap hp hb ha θ x - generalizedGaussianSqrtDerivative hp hb ha hF θ h x)^2) =
      ∫ x, (Real.sqrt (generalizedGaussianPDF p b α (x-(θ+h))) -
        Real.sqrt (generalizedGaussianPDF p b α (x-θ)) - generalizedGaussianSqrtTangent b α θ h x)^2 := by
    apply integral_congr_ae
    filter_upwards [generalizedGaussianSqrtMap_coe hp hb ha (θ+h), generalizedGaussianSqrtMap_coe hp hb ha θ,
      generalizedGaussianSqrtDerivative_coe hp hb ha hF θ h] with x hx hy hz
    rw [hx, hy, hz]
  simp_rw [he]
  apply Asymptotics.isLittleO_of_tendsto
  · intro h hh
    have hz : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    simp [hz, generalizedGaussianSqrtTangent]
  · simpa only [div_pow, integral_div] using generalizedGaussianSqrtPDF_error_tendsto hp hb ha hF θ

def generalizedGaussianDensity (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (θ x : E p) : ℝ≥0 :=
  ⟨generalizedGaussianPDF p b α (x-θ), (generalizedGaussianPDF_pos hp hb ha _).le⟩

theorem generalizedGaussianDensity_law (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (θ : E p) :
    volume.withDensity (fun x => (generalizedGaussianDensity hp hb ha θ x : ℝ≥0∞)) =
      generalizedGaussianLocationLaw b α θ := by
  rw [generalizedGaussianLocationLaw_density]
  congr 1
  funext x
  exact ENNReal.ofReal_coe_nnreal.symm

def generalizedGaussianDensityScore (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    Score (volume.withDensity (fun x => (generalizedGaussianDensity hp hb ha θ x : ℝ≥0∞))) p where
  toFun := (generalizedGaussianScore hp hb ha hF θ).toFun
  memLp := by rw [generalizedGaussianDensity_law hp hb ha θ]; exact (generalizedGaussianScore hp hb ha hF θ).memLp
  centered := by rw [generalizedGaussianDensity_law hp hb ha θ]; exact (generalizedGaussianScore hp hb ha hF θ).centered

/-- Dominated DQM of the actual location family on the whole parameter space. -/
def generalizedGaussianDQM (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) :
    DQMDensityModel (volume : Measure (E p)) (Set.univ : Set (E p)) where
  open_domain := isOpen_univ
  density := generalizedGaussianDensity hp hb ha
  measurable_density θ := by
    apply Measurable.aemeasurable
    apply measurable_coe_nnreal_real_iff.mp
    exact (generalizedGaussianPDF_continuous p b ha).measurable.comp (measurable_id.sub measurable_const)
  probability θ := by rw [generalizedGaussianDensity_law hp hb ha θ.val]; exact generalizedGaussianLocationLaw_probability hp hb ha θ.val
  score θ := generalizedGaussianDensityScore hp hb ha hF θ.val
  sqrtDensityMap := generalizedGaussianSqrtMap hp hb ha
  sqrtDensityMap_eq θ := generalizedGaussianSqrtMap_coe hp hb ha θ.val
  derivative θ := generalizedGaussianSqrtDerivative hp hb ha hF θ.val
  dqm θ := generalizedGaussianSqrtMap_hasFDerivAt hp hb ha hF θ.val
  derivative_eq θ h := by
    filter_upwards [generalizedGaussianSqrtDerivative_coe hp hb ha hF θ.val h] with x hx
    rw [hx]
    change (Real.sqrt (generalizedGaussianPDF p b α (x-θ.val))/2)*⟪generalizedGaussianScoreValue b α θ.val x,h⟫ =
      (1/2 : ℝ)*⟪generalizedGaussianScoreValue b α θ.val x,h⟫*Real.sqrt (generalizedGaussianPDF p b α (x-θ.val))
    ring

theorem generalizedGaussianDQM_law (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : Set.univ (α := E p)) :
    volume.withDensity (fun x => ((generalizedGaussianDQM hp hb ha hF).density θ.val x : ℝ≥0∞)) =
      generalizedGaussianLocationLaw b α θ.val := generalizedGaussianDensity_law hp hb ha θ.val

theorem generalizedGaussianDQM_score (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : Set.univ (α := E p)) :
    ((generalizedGaussianDQM hp hb ha hF).score θ).toFun = generalizedGaussianScoreValue b α θ.val := rfl

/-- Translation continuity in L² controls the moving singularity without a pointwise derivative envelope. -/
theorem generalizedGaussianSqrtDerivative_apply_continuous (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (h : E p) :
    Continuous (fun θ => generalizedGaussianSqrtDerivative hp hb ha hF θ h) := by
  let g : C(E p, C(E p, E p)) :=
    (ContinuousMap.mk (fun z : E p × E p => z.2-z.1) (continuous_snd.sub continuous_fst)).curry
  have hg (θ : E p) : MeasurePreserving (g θ) volume volume := by
    exact measurePreserving_sub_right volume θ
  have hc := continuous_const.compMeasurePreservingLp g.continuous hg
    (by norm_num : (2 : ENNReal) ≠ ∞)
      (f := fun _ : E p => generalizedGaussianSqrtDerivative hp hb ha hF 0 h)
  have he (θ : E p) : Lp.compMeasurePreserving (g θ) (hg θ)
      (generalizedGaussianSqrtDerivative hp hb ha hF 0 h) =
      generalizedGaussianSqrtDerivative hp hb ha hF θ h := by
    apply Lp.ext
    have hbase := (hg θ).quasiMeasurePreserving.ae (generalizedGaussianSqrtDerivative_coe hp hb ha hF 0 h)
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (generalizedGaussianSqrtDerivative hp hb ha hF 0 h) (hg θ),
      hbase, generalizedGaussianSqrtDerivative_coe hp hb ha hF θ h] with x hx hy hz
    rw [hx, hz]
    dsimp only [Function.comp_def] at *
    rw [hy]
    simp only [generalizedGaussianSqrtTangent, generalizedGaussianScoreValue, sub_zero]
    rfl
  simpa only [he] using hc

theorem generalizedGaussianSqrtMap_contDiff (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) :
    ContDiff ℝ 1 (generalizedGaussianSqrtMap hp hb ha) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨generalizedGaussianSqrtDerivative hp hb ha hF, ?_,
    generalizedGaussianSqrtMap_hasFDerivAt hp hb ha hF⟩
  exact continuous_clm_apply.mpr (generalizedGaussianSqrtDerivative_apply_continuous hp hb ha hF)

theorem generalizedGaussianDQM_densityL1_contDiff (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) :
    ContDiff ℝ 1 (generalizedGaussianDQM hp hb ha hF).densityL1Map :=
  (l2MultiplyL1 (μ := (volume : Measure (E p)))).isBoundedBilinearMap.contDiff.comp
    ((generalizedGaussianSqrtMap_contDiff hp hb ha hF).prodMk
      (generalizedGaussianSqrtMap_contDiff hp hb ha hF))

/-- The original density and score satisfy the L¹-C¹ interface. -/
def generalizedGaussianC1Model (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) :
    C1DensityScoreModel (volume : Measure (E p)) (Set.univ : Set (E p)) :=
  (generalizedGaussianDQM hp hb ha hF).toC1DensityScoreModel
    (generalizedGaussianDQM_densityL1_contDiff hp hb ha hF).contDiffOn

theorem generalizedGaussianDQM_fisher_eq (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : Set.univ (α := E p)) :
    fisherInformation ((generalizedGaussianDQM hp hb ha hF).score θ) =
      fisherInformation (generalizedGaussianScore hp hb ha hF θ.val) := by
  ext1 h
  change (∫ x, ⟪generalizedGaussianScoreValue b α θ.val x,h⟫ • generalizedGaussianScoreValue b α θ.val x
    ∂volume.withDensity (fun x => (generalizedGaussianDensity hp hb ha θ.val x : ℝ≥0∞))) = _
  rw [generalizedGaussianDensity_law hp hb ha θ.val]
  rfl

theorem generalizedGaussianDQM_fisher_posDef (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : Set.univ (α := E p)) :
    (operatorMatrix p (fisherInformation ((generalizedGaussianDQM hp hb ha hF).score θ))).PosDef := by
  rw [generalizedGaussianDQM_fisher_eq]
  exact generalizedGaussianScore_fisher_posDef hp hb ha hF θ.val

theorem generalizedGaussianDQM_fisher_continuous (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) :
    Continuous (fun θ : Set.univ (α := E p) =>
      operatorMatrix p (fisherInformation ((generalizedGaussianDQM hp hb ha hF).score θ))) := by
  simp_rw [generalizedGaussianDQM_fisher_eq, generalizedGaussianScore_fisherInformation hp hb ha hF]
  exact continuous_const

theorem generalizedGaussianDQM_injOn (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (ha : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) :
    Set.InjOn (fun θ : E p => volume.withDensity
      (fun x => ((generalizedGaussianDQM hp hb ha hF).density θ x : ℝ≥0∞))) Set.univ := by
  intro θ _ η _ he
  change volume.withDensity (fun x => (generalizedGaussianDensity hp hb ha θ x : ℝ≥0∞)) =
    volume.withDensity (fun x => (generalizedGaussianDensity hp hb ha η x : ℝ≥0∞)) at he
  rw [generalizedGaussianDensity_law hp hb ha θ, generalizedGaussianDensity_law hp hb ha η] at he
  exact generalizedGaussianLocationLaw_injective hp hb ha he

end FormalDP
