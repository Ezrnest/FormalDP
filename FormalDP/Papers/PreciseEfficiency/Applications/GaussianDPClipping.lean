import FormalDP.Papers.PreciseEfficiency.Applications.GaussianLocation
import FormalDP.PrivateStatistics.Risk.ScalarProfileConstant

/-! The bounded-statistic objective in Proposition 5.5 of the approximate-DP manuscript. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FormalDP

local notation "P" => gaussianReal 0 1

/-- The unnormalized symmetric clipping statistic of the Gaussian transition. -/
def gaussianDPClip (c x : ℝ) : ℝ := max (-c) (min x c)

/-- The mass of the interval that is left unchanged by clipping. -/
def gaussianDPClipMass (c : ℝ) : ℝ := (gaussianReal 0 1).real (Icc (-c) c)

/-- The threshold in `eq:gaussian-optimal-clipping`, with the noise variance supplied as a weight. -/
def IsGaussianDPClipThreshold (lam v c : ℝ) : Prop :=
  0 < c ∧ lam * (∫ x : ℝ, max (|x| - c) 0 ∂P) = 4 * v * c

private theorem clip_abs {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    |gaussianDPClip c x| = min |x| c := by
  unfold gaussianDPClip
  rcases le_or_gt x (-c) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, abs_neg, abs_of_nonneg hc,
      abs_of_nonpos (by linarith : x ≤ 0), min_eq_right (by linarith)]
  rcases le_or_gt x c with h' | h'
  · rw [min_eq_left h', max_eq_right h.le, min_eq_left (abs_le.mpr ⟨h.le, h'⟩)]
  · rw [min_eq_right h'.le, max_eq_right (by linarith), abs_of_nonneg hc,
      abs_of_nonneg (by linarith : 0 ≤ x), min_eq_right h'.le]

private theorem clip_cross {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    x * gaussianDPClip c x = |x| * min |x| c := by
  rw [← clip_abs hc]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg]
    exact le_trans (le_min hx hc) (le_max_right _ _)
  · rw [abs_of_nonpos hx, abs_of_nonpos]
    · ring
    · exact max_le (by linarith) ((min_le_left _ _).trans hx)

private theorem clip_residual_abs {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    |x - gaussianDPClip c x| = max (|x| - c) 0 := by
  unfold gaussianDPClip
  rcases le_or_gt x (-c) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith : x ≤ 0), max_eq_left (by linarith)]
    ring
  rcases le_or_gt x c with h' | h'
  · rw [min_eq_left h', max_eq_right h.le, sub_self, abs_zero,
      max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h.le, h'⟩))]
  · rw [min_eq_right h'.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith : 0 ≤ x), max_eq_left (by linarith)]

private theorem clip_cross_decomp {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    x * gaussianDPClip c x = (gaussianDPClip c x) ^ 2 + c * max (|x| - c) 0 := by
  rw [clip_cross hc, ← sq_abs, clip_abs hc]
  rcases le_total |x| c with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

private theorem clip_continuous (c : ℝ) : Continuous (gaussianDPClip c) := by
  unfold gaussianDPClip
  fun_prop

private theorem clip_memLp {c : ℝ} (hc : 0 ≤ c) : MemLp (gaussianDPClip c) 2 P :=
  MemLp.of_bound (clip_continuous c).aestronglyMeasurable c
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, clip_abs hc]; exact min_le_right _ _)

private theorem id_memLp : MemLp (fun x : ℝ => x) 2 P :=
  IsGaussian.memLp_two_id

private theorem clip_odd {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    gaussianDPClip c (-x) = -gaussianDPClip c x := by
  unfold gaussianDPClip
  rcases le_or_gt x (-c) with h | h
  · rw [min_eq_left (by linarith : x ≤ c), max_eq_left h,
      min_eq_right (by linarith : c ≤ -x), max_eq_right (by linarith)]
    ring
  rcases le_or_gt x c with h' | h'
  · rw [min_eq_left h', max_eq_right h.le,
      min_eq_left (by linarith : -x ≤ c), max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith : -x ≤ c), max_eq_left (by linarith : -x ≤ -c),
      min_eq_right h'.le, max_eq_right (by linarith : -c ≤ c)]

private theorem clip_mean_zero {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : ℝ, gaussianDPClip c x ∂P = 0 := by
  have h := integral_map
    (μ := P) (φ := (fun x : ℝ => -x)) (f := gaussianDPClip c)
    measurable_neg.aemeasurable (clip_continuous c).aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at h
  simp_rw [clip_odd hc] at h
  rw [integral_neg] at h
  linarith

private theorem clip_cross_integral {c : ℝ} (hc : 0 ≤ c) :
    (∫ x : ℝ, x * gaussianDPClip c x ∂P) = gaussianDPClipMass c := by
  simp_rw [clip_cross hc]
  exact standardNormal_clipped_crossMoment hc

private theorem clip_tail_integrable {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x : ℝ => max (|x| - c) 0) P := by
  have hres := (id_memLp.integrable (by norm_num)).sub ((clip_memLp hc).integrable (by norm_num))
  simpa only [Pi.sub_apply, Real.norm_eq_abs, clip_residual_abs hc] using hres.norm

private theorem clip_tail_pos {c : ℝ} (hc : 0 ≤ c) :
    0 < ∫ x : ℝ, max (|x| - c) 0 ∂P := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun x : ℝ => le_max_right (|x| - c) 0))
    (clip_tail_integrable hc)).mpr
  letI : Measure.IsOpenPosMeasure P :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  have hpositive : 0 < P (Ioi c) := isOpen_Ioi.measure_pos P nonempty_Ioi
  refine hpositive.trans_le (measure_mono ?_)
  intro x hx
  have hx' : c < x := hx
  rw [Function.mem_support, abs_of_nonneg (hc.trans hx'.le)]
  exact ((sub_pos.mpr hx').trans_le (le_max_left _ _)).ne'

private theorem clip_square_decomp {c : ℝ} (hc : 0 ≤ c) :
    gaussianDPClipMass c =
      (∫ x : ℝ, gaussianDPClip c x ^ 2 ∂P) + c * (∫ x : ℝ, max (|x| - c) 0 ∂P) := by
  rw [← clip_cross_integral hc]
  simp_rw [clip_cross_decomp hc]
  rw [integral_add ((clip_memLp hc).integrable_sq) ((clip_tail_integrable hc).const_mul c), integral_const_mul]

private theorem gaussianDPClipThreshold_iff_radial {lam v c : ℝ}
    (hlam : 0 < lam) (hv : 0 < v) (hc : 0 < c) :
    IsGaussianDPClipThreshold lam v c ↔
      (∫ z : E 1, max (‖z‖ / c - 1) 0 ∂stdGaussian (E 1)) = 2 / (lam / (2 * v)) := by
  rw [standardGaussian_one_radius_integral (fun r => max (r / c - 1) 0) (by fun_prop)]
  have hterm (x : ℝ) : max (|x| - c) 0 = c * max (|x| / c - 1) 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
    congr 1
    field_simp
  unfold IsGaussianDPClipThreshold
  simp_rw [hterm, integral_const_mul]
  constructor
  · rintro ⟨_, h⟩
    apply (eq_div_iff (by positivity : lam / (2 * v) ≠ 0)).mpr
    field_simp at h ⊢
    nlinarith
  · intro h
    refine ⟨hc, ?_⟩
    let A := ∫ x : ℝ, max (|x| / c - 1) 0 ∂P
    have hh : A * (lam / (2 * v)) = 2 :=
      (eq_div_iff (by positivity : lam / (2 * v) ≠ 0)).mp h
    field_simp at hh
    change lam * (c * A) = 4 * v * c
    linear_combination c * hh

/-- The equation `lam E (|G|-c)₊ = 4vc` has a unique positive root. -/
theorem gaussianDPClipThreshold_existsUnique {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    ∃! c, IsGaussianDPClipThreshold lam v c := by
  obtain ⟨c, ⟨hc, hr⟩, hu⟩ :=
    gaussianLocation_unique_lambda_threshold (p := 1) (by norm_num)
      (lam := lam / (2 * v)) (by positivity)
  refine ⟨c, (gaussianDPClipThreshold_iff_radial hlam hv hc).mpr (by simpa using hr), ?_⟩
  intro b hb
  exact hu b ⟨hb.1, by simpa using (gaussianDPClipThreshold_iff_radial hlam hv hb.1).mp hb⟩

/-- The positive root in `eq:gaussian-optimal-clipping` strictly increases
with the ratio of the sampling weight to the privacy-noise weight. -/
theorem gaussianDPClipThreshold_lt_of_ratio_lt
    {lam₁ lam₂ v₁ v₂ c₁ c₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h₁ : IsGaussianDPClipThreshold lam₁ v₁ c₁)
    (h₂ : IsGaussianDPClipThreshold lam₂ v₂ c₂)
    (hratio : lam₁ / v₁ < lam₂ / v₂) : c₁ < c₂ := by
  let tail := radialExcess P (fun x : ℝ => |x|)
  have habs := (id_memLp.integrable (by norm_num)).abs
  have hroot₁ : (lam₁ / v₁) * tail c₁ = 4 * c₁ := by
    rw [div_mul_eq_mul_div, (show lam₁ * tail c₁ = 4 * v₁ * c₁ from h₁.2)]
    field_simp
  have hroot₂ : (lam₂ / v₂) * tail c₂ = 4 * c₂ := by
    rw [div_mul_eq_mul_div, (show lam₂ * tail c₂ = 4 * v₂ * c₂ from h₂.2)]
    field_simp
  have hroot_pos : 0 < (lam₁ / v₁) * tail c₁ := by
    rw [hroot₁]
    exact mul_pos (by norm_num) h₁.1
  have hpos := pos_of_mul_pos_right hroot_pos (div_nonneg hlam₁.le hv₁.le)
  by_contra! hle
  have htail_le : tail c₁ ≤ tail c₂ := radialExcess_antitone habs hle
  have hlt : 4 * c₁ < 4 * c₂ := by
    rw [← hroot₁, ← hroot₂]
    exact (mul_lt_mul_of_pos_right hratio hpos).trans_le
      (mul_le_mul_of_nonneg_left htail_le (div_nonneg hlam₂.le hv₂.le))
  linarith

private theorem clip_mass_pos {c : ℝ} (hc : 0 < c) : 0 < gaussianDPClipMass c := by
  rw [← clip_cross_integral hc.le]
  simp_rw [clip_cross hc.le]
  have hi := id_memLp.integrable_mul (clip_memLp hc.le)
  change Integrable (fun x : ℝ => x * gaussianDPClip c x) P at hi
  have hj : Integrable (fun x : ℝ => |x| * min |x| c) P := by
    simpa only [clip_cross hc.le] using hi
  apply integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (fun x => mul_nonneg (abs_nonneg x) (le_min (abs_nonneg x) hc.le))) hj |>.mpr
  letI : Measure.IsOpenPosMeasure P :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  have ho : 0 < P (Ioo (0 : ℝ) c) :=
    (isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hc))
  refine ho.trans_le (measure_mono ?_)
  intro x hx
  have habs : 0 < |x| := abs_pos.mpr (ne_of_gt hx.1)
  exact Function.mem_support.mpr (mul_pos habs (lt_min habs hc)).ne'

/-- The specified attaining statistic, before restoring the Gaussian location center. -/
def gaussianDPOptimalClip (c x : ℝ) : ℝ := gaussianDPClip c x / gaussianDPClipMass c

private theorem clip_range_bounds {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    gaussianDPClip c x ∈ Icc (-c) c :=
  abs_le.mp ((clip_abs hc x).trans_le (min_le_right _ _))

/-- Exact moment calibration and global range width of the statistic in Proposition 5.5. -/
theorem gaussianDPOptimalClip_calibration {c : ℝ} (hc : 0 < c) :
    Measurable (gaussianDPOptimalClip c) ∧
    (∫ x : ℝ, gaussianDPOptimalClip c x ∂P) = 0 ∧
    (∫ x : ℝ, x * gaussianDPOptimalClip c x ∂P) = 1 ∧
    scalarOscillation (gaussianDPOptimalClip c) = 2 * c / gaussianDPClipMass c := by
  let p := gaussianDPClipMass c
  have hp : 0 < p := clip_mass_pos hc
  refine ⟨(clip_continuous c).measurable.div_const p, ?_, ?_, ?_⟩
  · simp [gaussianDPOptimalClip, integral_div, clip_mean_zero hc.le]
  · simp only [gaussianDPOptimalClip, ← mul_div_assoc, integral_div, clip_cross_integral hc.le]
    exact div_self hp.ne'
  · have hbounds (x : ℝ) : -c / p ≤ gaussianDPOptimalClip c x ∧
        gaussianDPOptimalClip c x ≤ c / p := by
      exact ⟨div_le_div_of_nonneg_right (clip_range_bounds hc.le x).1 hp.le,
        div_le_div_of_nonneg_right (clip_range_bounds hc.le x).2 hp.le⟩
    have hmax : IsGreatest (range (gaussianDPOptimalClip c)) (c / p) := by
      refine ⟨⟨c, ?_⟩, ?_⟩
      · simp [gaussianDPOptimalClip, gaussianDPClip, max_eq_right (show -c ≤ c by linarith), p]
      · rintro _ ⟨x, rfl⟩
        exact (hbounds x).2
    have hmin : IsLeast (range (gaussianDPOptimalClip c)) (-c / p) := by
      refine ⟨⟨-c, ?_⟩, ?_⟩
      · simp [gaussianDPOptimalClip, gaussianDPClip, min_eq_left (show -c ≤ c by linarith), p]
      · rintro _ ⟨x, rfl⟩
        exact (hbounds x).1
    rw [scalarOscillation, hmax.csSup_eq, hmin.csInf_eq]
    ring

/-- The global range width of the calibrated Gaussian statistic increases strictly
with the positive threshold in `prop:gaussian-transition-bounds`. -/
theorem gaussianDPOptimalClip_oscillation_lt {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    scalarOscillation (gaussianDPOptimalClip c₁) <
      scalarOscillation (gaussianDPOptimalClip c₂) := by
  have hc₂ := hc₁.trans hc
  let f (c x : ℝ) := (x * gaussianDPClip c x) / c
  have hform {c : ℝ} (hpos : 0 < c) (x : ℝ) :
      f c x = |x| * min (|x| / c) 1 := by
    dsimp only [f]
    rw [clip_cross hpos.le, mul_div_assoc, ← min_div_div_right hpos.le, div_self hpos.ne']
  have hi {c : ℝ} (hpos : 0 < c) : Integrable (f c) P :=
    (id_memLp.integrable_mul (clip_memLp hpos.le)).div_const c
  have hm {c : ℝ} (hpos : 0 < c) :
      (∫ x, f c x ∂P) = gaussianDPClipMass c / c := by
    simp_rw [f, integral_div, clip_cross_integral hpos.le]
  have hmono (x : ℝ) : f c₂ x ≤ f c₁ x := by
    rw [hform hc₁, hform hc₂]
    exact mul_le_mul_of_nonneg_left
      (min_le_min (div_le_div_of_nonneg_left (abs_nonneg x) hc₁ hc.le) le_rfl) (abs_nonneg x)
  have hstrict : 0 < (∫ x, f c₁ x - f c₂ x ∂P) := by
    apply (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x => sub_nonneg.mpr (hmono x)) ((hi hc₁).sub (hi hc₂))).mpr
    letI : Measure.IsOpenPosMeasure P :=
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
    have hpos : 0 < P (Ioo (0 : ℝ) c₁) :=
      isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hc₁)
    refine hpos.trans_le (measure_mono ?_)
    intro x hx
    apply Function.mem_support.mpr
    apply ne_of_gt
    rw [sub_pos, hform hc₁, hform hc₂, abs_of_pos hx.1,
      min_eq_left ((div_le_one hc₁).mpr hx.2.le),
      min_eq_left ((div_le_one hc₂).mpr (hx.2.trans hc).le)]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hx.1 hc₁ hc) hx.1
  rw [integral_sub (hi hc₁) (hi hc₂), hm hc₁, hm hc₂] at hstrict
  have hcross := (div_lt_div_iff₀ hc₂ hc₁).mp (sub_pos.mp hstrict)
  rw [(gaussianDPOptimalClip_calibration hc₁).2.2.2,
    (gaussianDPOptimalClip_calibration hc₂).2.2.2]
  apply (div_lt_div_iff₀ (clip_mass_pos hc₁) (clip_mass_pos hc₂)).mpr
  nlinarith only [hcross]

/-- The actual statistic problem from `eq:gauss-transition-statistic-problem`. -/
def gaussianDPClipObjective (lam v : ℝ) (f : ℝ → ℝ) : ℝ :=
  (lam * (∫ x : ℝ, f x ^ 2 ∂P) + v * scalarOscillation f ^ 2) / (1 + lam)

/-- The weighted variance and oscillation lower bound over all fixed bounded measurable statistics. -/
theorem gaussianDPClipObjective_lower {lam v c : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hc : IsGaussianDPClipThreshold lam v c) {f : ℝ → ℝ} (hf : Measurable f)
    (hu : BddAbove (range f)) (hl : BddBelow (range f))
    (hcal : ∫ x : ℝ, x * f x ∂P = 1) :
    lam / ((1 + lam) * gaussianDPClipMass c) ≤ gaussianDPClipObjective lam v f := by
  let p := gaussianDPClipMass c
  let D := scalarOscillation f
  let q := gaussianDPClip c
  have hp : 0 < p := clip_mass_pos hc.1
  have hq := clip_memLp hc.1.le
  have hfb : MemLp f 2 P := by
    apply MemLp.of_bound hf.aestronglyMeasurable
      (max |sInf (range f)| |sSup (range f)|)
    refine ae_of_all _ fun x => ?_
    have h₁ := csInf_le hl (mem_range_self x)
    have h₂ := le_csSup hu (mem_range_self x)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (sInf (range f)), le_max_left |sInf (range f)| |sSup (range f)|],
      h₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hres := (id_memLp.sub hq).integrable (by norm_num)
  have hres0 : ∫ x, (x - q x) ∂P = 0 := by
    rw [integral_sub (id_memLp.integrable (by norm_num)) (hq.integrable (by norm_num))]
    change (∫ x : ℝ, x ∂P) - (∫ x : ℝ, gaussianDPClip c x ∂P) = 0
    rw [integral_id_gaussianReal, clip_mean_zero hc.1.le, sub_zero]
  have hrem := abs_integral_mul_le_half_diameter_of_integrable hf.aestronglyMeasurable
    hres (diameterLE_scalarOscillation f hu hl) hres0
  have htail : lam * (∫ x : ℝ, (x - q x) * f x ∂P) ≤ 2 * v * c * D := by
    have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hrem) hlam.le
    change lam * (∫ x : ℝ, (x - q x) * f x ∂P) ≤ lam * (D / 2 * (∫ x : ℝ, |x - gaussianDPClip c x| ∂P)) at hb
    simp_rw [clip_residual_abs hc.1.le] at hb
    calc
      _ ≤ lam * (D / 2 * (∫ x : ℝ, max (|x| - c) 0 ∂P)) := hb
      _ = (D / 2) * (lam * ∫ x : ℝ, max (|x| - c) 0 ∂P) := by ring
      _ = _ := by rw [hc.2]; ring
  have hxf : Integrable (fun x : ℝ => x * f x) P := id_memLp.integrable_mul hfb
  have hqf : Integrable (fun x : ℝ => q x * f x) P := hq.integrable_mul hfb
  have hdec : (∫ x : ℝ, (x - q x) * f x ∂P) =
      1 - (∫ x : ℝ, q x * f x ∂P) := by
    simp_rw [sub_mul]
    rw [integral_sub hxf hqf, hcal]
  rw [hdec] at htail
  have hm := clip_square_decomp hc.1.le
  have henergy : lam * p = lam * (∫ x : ℝ, q x ^ 2 ∂P) + 4 * v * c ^ 2 := by
    calc
      lam * p = lam * ((∫ x : ℝ, q x ^ 2 ∂P) + c * (∫ x : ℝ, max (|x| - c) 0 ∂P)) :=
        congrArg (lam * ·) hm
      _ = lam * (∫ x : ℝ, q x ^ 2 ∂P) + c * (lam * ∫ x : ℝ, max (|x| - c) 0 ∂P) := by ring
      _ = _ := by rw [hc.2]; ring
  have hsquare : 0 ≤ p ^ 2 * (∫ x : ℝ, f x ^ 2 ∂P) -
      2 * p * (∫ x : ℝ, q x * f x ∂P) + (∫ x : ℝ, q x ^ 2 ∂P) := by
    have hi : 0 ≤ ∫ x : ℝ, (p * f x - q x) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have he (x : ℝ) : (p * f x - q x) ^ 2 =
        (p ^ 2 * f x ^ 2 - (2 * p) * (q x * f x)) + q x ^ 2 := by ring
    simp_rw [he] at hi
    have hs₁ : Integrable (fun x : ℝ => p ^ 2 * f x ^ 2) P := hfb.integrable_sq.const_mul _
    have hs₂ : Integrable (fun x : ℝ => 2 * p * (q x * f x)) P := hqf.const_mul _
    have hs₃ : Integrable (fun x : ℝ => q x ^ 2) P := hq.integrable_sq
    have hsum := integral_add (hs₁.sub hs₂) hs₃
    simp only [Pi.sub_apply] at hsum
    rw [hsum, integral_sub hs₁ hs₂, integral_const_mul, integral_const_mul] at hi
    exact hi
  have hrange : 0 ≤ v * (p * D - 2 * c) ^ 2 := mul_nonneg hv.le (sq_nonneg _)
  have hcombine := add_nonneg (mul_nonneg hlam.le hsquare) hrange
  have ht := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * p by positivity)
  have hpbound : lam * p ≤ p ^ 2 * (lam * (∫ x : ℝ, f x ^ 2 ∂P) + v * D ^ 2) := by
    linear_combination hcombine + ht - henergy
  unfold gaussianDPClipObjective
  rw [div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right (by positivity : 0 < 1 + lam)]
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ hp
  change p * lam ≤ p * ((lam * (∫ x : ℝ, f x ^ 2 ∂P) + v * D ^ 2) * p)
  convert hpbound using 1 <;> ring

/-- The calibrated clipped statistic attains the lower bound. -/
theorem gaussianDPClipObjective_optimal {lam v c : ℝ}
    (hlam : 0 < lam) (hc : IsGaussianDPClipThreshold lam v c) :
    gaussianDPClipObjective lam v (gaussianDPOptimalClip c) =
      lam / ((1 + lam) * gaussianDPClipMass c) := by
  have hp := clip_mass_pos hc.1
  have hi := clip_square_decomp hc.1.le
  have hs (x : ℝ) : gaussianDPOptimalClip c x ^ 2 =
      (gaussianDPClipMass c)⁻¹ ^ 2 * gaussianDPClip c x ^ 2 := by
    unfold gaussianDPOptimalClip
    rw [div_pow, div_eq_mul_inv, inv_pow, mul_comm]
  unfold gaussianDPClipObjective
  simp_rw [hs]
  rw [integral_const_mul, (gaussianDPOptimalClip_calibration hc.1).2.2.2]
  have henergy : lam * gaussianDPClipMass c =
      lam * (∫ x : ℝ, gaussianDPClip c x ^ 2 ∂P) + 4 * v * c ^ 2 := by
    calc
      _ = lam * ((∫ x : ℝ, gaussianDPClip c x ^ 2 ∂P) + c * (∫ x : ℝ, max (|x| - c) 0 ∂P)) :=
        congrArg (lam * ·) hi
      _ = lam * (∫ x : ℝ, gaussianDPClip c x ^ 2 ∂P) + c * (lam * ∫ x : ℝ, max (|x| - c) 0 ∂P) := by ring
      _ = _ := by rw [hc.2]; ring
  field_simp
  nlinarith [show 0 < 1 + lam by positivity]


/-- At the reference Gaussian law, the calibrated statistic's sampling variance
is the second moment used in the transition objective. -/
theorem gaussianDPOptimalClip_variance_eq_secondMoment {c : ℝ} (hc : 0 < c) :
    variance (gaussianDPOptimalClip c) P =
      ∫ x : ℝ, gaussianDPOptimalClip c x ^ 2 ∂P := by
  obtain ⟨hm, hmean, _, _⟩ := gaussianDPOptimalClip_calibration hc
  rw [variance_eq_integral hm.aemeasurable, hmean]
  simp

/-- The calibrated Gaussian statistic has strictly smaller sampling variance
at a larger positive threshold in `prop:gaussian-transition-bounds`. -/
theorem gaussianDPOptimalClip_variance_lt {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    variance (gaussianDPOptimalClip c₂) P < variance (gaussianDPOptimalClip c₁) P := by
  have hc₂ : 0 < c₂ := hc₁.trans hc
  let f₁ := gaussianDPOptimalClip c₁
  let p₁ := gaussianDPClipMass c₁
  have hp₁ : 0 < p₁ := clip_mass_pos hc₁
  obtain ⟨hm₁, _, hcal₁, hD₁⟩ := gaussianDPOptimalClip_calibration hc₁
  have hbounds (x : ℝ) : f₁ x ∈ Icc (-c₁ / p₁) (c₁ / p₁) :=
    ⟨div_le_div_of_nonneg_right (clip_range_bounds hc₁.le x).1 hp₁.le,
      div_le_div_of_nonneg_right (clip_range_bounds hc₁.le x).2 hp₁.le⟩
  have hupper : BddAbove (range f₁) :=
    ⟨c₁ / p₁, by rintro _ ⟨x, rfl⟩; exact (hbounds x).2⟩
  have hlower : BddBelow (range f₁) :=
    ⟨-c₁ / p₁, by rintro _ ⟨x, rfl⟩; exact (hbounds x).1⟩
  -- Choose positive weights for which the larger threshold is optimal.
  let v := (∫ x : ℝ, max (|x| - c₂) 0 ∂P) / (4 * c₂)
  have hv : 0 < v := div_pos (clip_tail_pos hc₂.le) (by positivity)
  have hthreshold : IsGaussianDPClipThreshold 1 v c₂ := by
    refine ⟨hc₂, ?_⟩
    dsimp [v]
    field_simp
  have hmin := gaussianDPClipObjective_lower zero_lt_one hv hthreshold hm₁ hupper hlower hcal₁
  rw [← gaussianDPClipObjective_optimal zero_lt_one hthreshold] at hmin
  have hweighted := (div_le_div_iff_of_pos_right (by norm_num : 0 < (1 : ℝ) + 1)).mp hmin
  rw [one_mul, one_mul, ← gaussianDPOptimalClip_variance_eq_secondMoment hc₁,
    ← gaussianDPOptimalClip_variance_eq_secondMoment hc₂] at hweighted
  have hwidth₀ : 0 ≤ scalarOscillation f₁ := by
    change 0 ≤ scalarOscillation (gaussianDPOptimalClip c₁)
    rw [hD₁]
    positivity
  have hosc := gaussianDPOptimalClip_oscillation_lt hc₁ hc
  have hprivacy := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hwidth₀ (hwidth₀.trans hosc.le)).mpr hosc) hv
  linarith only [hweighted, hprivacy]

/-- In the Gaussian transition, increasing the ratio of sampling weight to
privacy-noise variance increases the optimal threshold and the global
replacement sensitivity and decreases sampling variance. -/
theorem gaussianDPClipping_compare_of_ratio_lt
    {lam₁ lam₂ v₁ v₂ c₁ c₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h₁ : IsGaussianDPClipThreshold lam₁ v₁ c₁)
    (h₂ : IsGaussianDPClipThreshold lam₂ v₂ c₂)
    (hratio : lam₁ / v₁ < lam₂ / v₂) :
    c₁ < c₂ ∧
    variance (gaussianDPOptimalClip c₂) P < variance (gaussianDPOptimalClip c₁) P ∧
    scalarOscillation (gaussianDPOptimalClip c₁) < scalarOscillation (gaussianDPOptimalClip c₂) := by
  have hc := gaussianDPClipThreshold_lt_of_ratio_lt hlam₁ hlam₂ hv₁ hv₂ h₁ h₂ hratio
  exact ⟨hc, gaussianDPOptimalClip_variance_lt h₁.1 hc, gaussianDPOptimalClip_oscillation_lt h₁.1 hc⟩

/-- The three strict changes in `prop:gaussian-transition-bounds` when the
sampling weight increases at a fixed positive privacy-noise variance. -/
theorem gaussianDPClipping_compare_lambda {lam₁ lam₂ v c₁ c₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hv : 0 < v)
    (h₁ : IsGaussianDPClipThreshold lam₁ v c₁) (h₂ : IsGaussianDPClipThreshold lam₂ v c₂) :
    c₁ < c₂ ∧
    variance (gaussianDPOptimalClip c₂) P < variance (gaussianDPOptimalClip c₁) P ∧
    scalarOscillation (gaussianDPOptimalClip c₁) < scalarOscillation (gaussianDPOptimalClip c₂) :=
  gaussianDPClipping_compare_of_ratio_lt hlam₁ (hlam₁.trans hlam) hv hv h₁ h₂
    (div_lt_div_of_pos_right hlam hv)

/-- At a fixed positive sampling weight, increasing privacy-noise variance
lowers the optimal threshold and sensitivity and raises sampling variance. -/
theorem gaussianDPClipping_compare_noiseVariance {lam v₁ v₂ c₁ c₂ : ℝ}
    (hlam : 0 < lam) (hv₁ : 0 < v₁) (hv : v₁ < v₂)
    (h₁ : IsGaussianDPClipThreshold lam v₁ c₁) (h₂ : IsGaussianDPClipThreshold lam v₂ c₂) :
    c₂ < c₁ ∧
    variance (gaussianDPOptimalClip c₁) P < variance (gaussianDPOptimalClip c₂) P ∧
    scalarOscillation (gaussianDPOptimalClip c₂) < scalarOscillation (gaussianDPOptimalClip c₁) :=
  gaussianDPClipping_compare_of_ratio_lt hlam hlam (hv₁.trans hv) hv₁ h₂ h₁
    (div_lt_div_of_pos_left hlam hv₁ hv)

/-- As the transition approaches privacy dominance, the same exact root value
converges to the Gaussian sign constant. -/
theorem gaussianDPClipValue_tendsto_private {v : ℝ} (hv : 0 < v)
    (lam c : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (hlim : Tendsto lam atTop (𝓝 0))
    (hc : ∀ n, IsGaussianDPClipThreshold (lam n) v (c n)) :
    Tendsto (fun n => lam n / ((1 + lam n) * gaussianDPClipMass (c n)))
      atTop (𝓝 (2 * Real.pi * v)) := by
  let a : ℕ → ℝ := fun n => lam n / (2 * v)
  have ha n : 0 < a n := div_pos (hlam n) (by positivity)
  have hac : Tendsto a atTop (𝓝 0) := by simpa [a] using hlim.div_const (2 * v)
  have hr n : (∫ z : E 1, max (‖z‖ / c n - 1) 0 ∂stdGaussian (E 1)) =
      2 * (1 : ℕ) / a n := by
    simpa [a] using (gaussianDPClipThreshold_iff_radial (hlam n) hv (hc n).1).mp (hc n)
  have ht := gaussianLocation_lambdaConstant_tendsto_private (p := 1) (σ := 1)
    (by norm_num) a c ha (fun n => (hc n).1) hac hr
  have hmean : (∫ z : E 1, ‖z‖ ∂stdGaussian (E 1)) ^ 2 = 2 / Real.pi := by
    have heq := standardGaussian_one_radius_integral id measurable_id
    simp only [id_eq] at heq
    rw [heq]
    exact standardNormal_abs_mean_sq
  have he n : (∫ z : E 1, ‖z‖ * min ‖z‖ (c n) ∂stdGaussian (E 1)) =
      gaussianDPClipMass (c n) := gaussianLocation_scalar_denominator (hc n).1.le
  simp_rw [he, hmean] at ht
  norm_num at ht
  have ht' : Tendsto (fun n => a n * (1 / gaussianDPClipMass (c n))) atTop (𝓝 Real.pi) := by
    convert ht using 1
    field_simp
  have hden : Tendsto (fun n => 1 + lam n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlim
  have hvlim := (ht'.const_mul (2 * v)).div hden (by norm_num : (1 : ℝ) ≠ 0)
  convert hvlim using 1
  · funext n
    have hpn := clip_mass_pos (hc n).1
    have hn := hlam n
    change lam n / ((1 + lam n) * gaussianDPClipMass (c n)) =
      (2 * v * (lam n / (2 * v) * (1 / gaussianDPClipMass (c n)))) / (1 + lam n)
    field_simp
  · congr 1
    ring

/-- The same root value converges to the unit Fisher benchmark as the sampling
regime is approached. -/
theorem gaussianDPClipValue_tendsto_sampling {v : ℝ} (hv : 0 < v)
    (lam c : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (hlim : Tendsto lam atTop atTop)
    (hc : ∀ n, IsGaussianDPClipThreshold (lam n) v (c n)) :
    Tendsto (fun n => lam n / ((1 + lam n) * gaussianDPClipMass (c n)))
      atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n => lam n / (2 * v)
  have ha n : 0 < a n := div_pos (hlam n) (by positivity)
  have hac : Tendsto a atTop atTop :=
    (tendsto_div_const_atTop_of_pos (show 0 < 2 * v by positivity)).mpr hlim
  have hr n : (∫ z : E 1, max (‖z‖ / c n - 1) 0 ∂stdGaussian (E 1)) =
      2 * (1 : ℕ) / a n := by
    simpa [a] using (gaussianDPClipThreshold_iff_radial (hlam n) hv (hc n).1).mp (hc n)
  have ht := gaussianLocation_lambdaConstant_tendsto_sampling (p := 1)
    (0 : E 1) (σ := 1) (by norm_num) (by norm_num) a c ha (fun n => (hc n).1) hac hr
  have he n : (∫ z : E 1, ‖z‖ * min ‖z‖ (c n) ∂stdGaussian (E 1)) =
      gaussianDPClipMass (c n) := gaussianLocation_scalar_denominator (hc n).1.le
  simp_rw [he] at ht
  norm_num at ht
  have hshare : Tendsto (fun n => lam n / (1 + lam n)) atTop (𝓝 1) := by
    have hi := tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hlim :
      Tendsto (fun n => 1 + lam n) atTop atTop)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    rw [sub_zero] at h
    apply h.congr
    intro n
    have hn := hlam n
    change 1 - (1 + lam n)⁻¹ = lam n / (1 + lam n)
    field_simp
    ring
  convert hshare.mul ht using 1
  · funext n
    change lam n / ((1 + lam n) * gaussianDPClipMass (c n)) =
      (lam n / (1 + lam n)) * (gaussianDPClipMass (c n))⁻¹
    rw [div_mul_eq_div_div_swap]
    simp only [div_eq_mul_inv]
    ring
  · simp

end FormalDP
