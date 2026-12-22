import Mathlib.MeasureTheory.Function.EssSup
import FormalDP.Probability.ConditionalMoments
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial clipping thresholds

Tail balance for a nonnegative integrable radius, independent of any symmetry
or privacy assumption. This supplies the scalar threshold used by spherical
clipped-score reductions; it does not assert that symmetrization is lossless.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Expected excess above a radius threshold. -/
def radialExcess (μ : Measure X) (R : X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, max (R x - t) 0 ∂μ

theorem radialExcess_integrable {R : X → ℝ} (hR : Integrable R μ) (t : ℝ) :
    Integrable (fun x => max (R x - t) 0) μ :=
  (hR.sub (integrable_const t)).sup (integrable_const 0)

omit [IsProbabilityMeasure μ] in
theorem radialExcess_nonneg (R : X → ℝ) (t : ℝ) : 0 ≤ radialExcess μ R t :=
  integral_nonneg fun _ => le_max_right _ _

theorem radialExcess_antitone {R : X → ℝ} (hR : Integrable R μ) :
    Antitone (radialExcess μ R) := by
  intro a b hab
  exact integral_mono (radialExcess_integrable hR b) (radialExcess_integrable hR a)
    (fun x => max_le_max (by linarith) le_rfl)

omit [IsProbabilityMeasure μ] in
theorem radialExcess_zero {R : X → ℝ} (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) :
    radialExcess μ R 0 = ∫ x, R x ∂μ := by
  apply integral_congr_ae
  filter_upwards [hR0] with x hx
  simp [max_eq_left hx]

theorem continuous_radialExcess {R : X → ℝ} (hR : Integrable R μ) :
    Continuous (radialExcess μ R) := by
  apply continuous_iff_seqContinuous.mpr
  intro u t hu
  obtain ⟨B, hB0, hB⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_pos_norm_le
  apply tendsto_integral_of_dominated_convergence (fun x => |R x| + B)
  · intro n
    exact ((hR.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const)
  · exact hR.abs.add (integrable_const B)
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      apply max_le
      · have hb := hB (u n) (Set.mem_range_self n)
        rw [Real.norm_eq_abs] at hb
        linarith [le_abs_self (R x), neg_le_abs (u n)]
      · positivity
  · exact Eventually.of_forall fun x =>
      ((tendsto_const_nhds.sub hu).max tendsto_const_nhds)

/-- Nonnegative thresholds diverging to infinity remove the integrable tail. -/
theorem radialExcess_tendsto_zero {R : X → ℝ} (hR : Integrable R μ)
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (hlim : Tendsto t atTop atTop) :
    Tendsto (fun n => radialExcess μ R (t n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => ∫ x, max (R x-t n) 0 ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |R x|)
    · intro n
      exact (radialExcess_integrable hR (t n)).aestronglyMeasurable
    · exact hR.abs
    · intro n
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (R x), ht n]) (abs_nonneg _)
    · exact Eventually.of_forall fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hlim.eventually (eventually_ge_atTop (R x))] with n hn
        exact (max_eq_right (sub_nonpos.mpr hn)).symm
  simpa only [radialExcess, integral_zero] using hh

/-- A positive mean radius and a positive penalty determine a unique positive
threshold. No density or absence of atoms is required. -/
theorem existsUnique_radialExcess_balance {R : X → ℝ} (hR : Integrable R μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hmean : 0 < ∫ x, R x ∂μ)
    {c : ℝ} (hc : 0 < c) :
    ∃! t : ℝ, 0 < t ∧ radialExcess μ R t = c * t := by
  let m := ∫ x, R x ∂μ
  have hm : 0 < m := hmean
  have hU : 0 < m / c := div_pos hm hc
  let F := fun t => radialExcess μ R t - c*t
  have hF : Continuous F := (continuous_radialExcess hR).sub (continuous_const.mul continuous_id)
  have hF0 : F 0 = m := by simp [F, radialExcess_zero hR0, m]
  have hFU : F (m/c) ≤ 0 := by
    have hh := radialExcess_antitone hR hU.le
    rw [radialExcess_zero hR0] at hh
    dsimp [F]
    have he : c * (m/c) = m := by field_simp
    rw [he]
    exact sub_nonpos.mpr hh
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hU.le hF.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F (m/c)) (F 0) from ⟨hFU, by rw [hF0]; exact hm.le⟩)
  have ht0 : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro hz
    subst t
    rw [hF0] at he
    exact (ne_of_gt hm) he
  have hbalance : radialExcess μ R t = c*t := sub_eq_zero.mp he
  refine ⟨t, ⟨ht0, hbalance⟩, ?_⟩
  intro s hs
  apply le_antisymm
  · by_contra hh
    have hts : t < s := lt_of_not_ge hh
    have hmono := radialExcess_antitone hR hts.le
    rw [hs.2, hbalance] at hmono
    nlinarith
  · by_contra hh
    have hst : s < t := lt_of_not_ge hh
    have hmono := radialExcess_antitone hR hst.le
    rw [hs.2, hbalance] at hmono
    nlinarith

omit [IsProbabilityMeasure μ] in
/-- The excess balance is exactly the normalized tail equation in the
spherical clipping formula. -/
theorem integral_radial_tail {R : X → ℝ} (t : ℝ) (ht : 0 < t) :
    (∫ x, max (R x / t - 1) 0 ∂μ) = radialExcess μ R t / t := by
  have he x : max (R x / t - 1) 0 = max (R x-t) 0 / t := by
    rw [← max_div_div_right ht.le]
    congr 1
    · field_simp
    · simp
  simp_rw [he]
  exact integral_div t _

theorem existsUnique_radial_tail_threshold {R : X → ℝ} (hR : Integrable R μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hmean : 0 < ∫ x, R x ∂μ)
    {c : ℝ} (hc : 0 < c) :
    ∃! t : ℝ, 0 < t ∧ (∫ x, max (R x/t-1) 0 ∂μ) = c := by
  obtain ⟨t, ht, huniq⟩ := existsUnique_radialExcess_balance hR hR0 hmean hc
  refine ⟨t, ⟨ht.1, ?_⟩, ?_⟩
  · rw [integral_radial_tail t ht.1, ht.2]
    exact mul_div_cancel_right₀ c (ne_of_gt ht.1)
  · intro s hs
    apply huniq s
    refine ⟨hs.1, ?_⟩
    rw [integral_radial_tail s hs.1] at hs
    exact (div_eq_iff (ne_of_gt hs.1)).mp hs.2

/-- Elementary radius bounds, useful for locating the unique root. -/
theorem radialExcess_threshold_bounds {R : X → ℝ} (hR : Integrable R μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hbalance : radialExcess μ R t = c*t) :
    (∫ x, R x ∂μ)/(1+c) ≤ t ∧ t ≤ (∫ x, R x ∂μ)/c := by
  have hlo : (∫ x, R x ∂μ)-t ≤ radialExcess μ R t := by
    calc
      _ = ∫ x, R x-t ∂μ := by rw [integral_sub hR (integrable_const t)]; simp
      _ ≤ _ := integral_mono (hR.sub (integrable_const t))
        (radialExcess_integrable hR t) (fun _ => le_max_left _ _)
  have hhi := radialExcess_antitone hR ht.le
  rw [radialExcess_zero hR0, hbalance] at hhi
  rw [hbalance] at hlo
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 1+c)).mpr
    nlinarith
  · apply (le_div_iff₀ hc).mpr
    nlinarith

omit [IsProbabilityMeasure μ] in
/-- The pointwise moment identity includes both the join and zero radius. -/
theorem radialClip_balance {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    (unitClip (r/t))^2 + max (r/t-1) 0 = r/t * unitClip (r/t) := by
  have hrt : 0 ≤ r/t := div_nonneg hr ht.le
  unfold unitClip
  rw [max_eq_left hrt]
  by_cases h : r/t ≤ 1
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
    ring

/-- At a balanced threshold, the clipped second moment and penalty equal
its radius cross moment divided by the threshold. -/
theorem integral_radialClip_balance {R : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) {c t : ℝ} (ht : 0 < t)
    (htail : (∫ x, max (R x/t-1) 0 ∂μ) = c) :
    (∫ x, (unitClip (R x/t))^2 ∂μ)+c =
      (∫ x, R x * unitClip (R x/t) ∂μ)/t := by
  have hf : MemLp (fun x => unitClip (R x/t)) 2 μ := by
    simpa only [zero_add, one_div, div_eq_mul_inv, mul_comm, mul_one] using
      unitClip_affine_memLp hR 0 (1/t)
  have hi := hR.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have he := radialExcess_integrable (hi.div_const t) 1
  calc
    _ = ∫ x, (unitClip (R x/t))^2 + max (R x/t-1) 0 ∂μ := by
      rw [integral_add hf.integrable_sq he, htail]
    _ = ∫ x, (R x * unitClip (R x/t))/t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hR0] with x hx
      rw [radialClip_balance hx ht]
      ring
    _ = _ := integral_div t _

omit [IsProbabilityMeasure μ] in
/-- Cauchy--Schwarz with a shared positive scalar coordinate. -/
theorem integral_mul_add_sq_le {f g : X → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) {c : ℝ} (hc : 0 < c) :
    ((∫ x, g x*f x ∂μ)+c)^2 ≤
      ((∫ x, g x^2 ∂μ)+c)*((∫ x, f x^2 ∂μ)+c) := by
  let B := (∫ x, f x^2 ∂μ)+c
  let C := (∫ x, g x^2 ∂μ)+c
  let D := (∫ x, g x*f x ∂μ)+c
  have hB : 0 < B := add_pos_of_nonneg_of_pos (integral_nonneg fun x => sq_nonneg _) hc
  have hgf : Integrable (fun x => g x*f x) μ := hg.integrable_mul hf
  have hquad (a : ℝ) : 0 ≤ C - 2*a*D+a^2*B := by
    have he : (∫ x, (g x-a*f x)^2 ∂μ) =
        (∫ x, g x^2 ∂μ)-2*a*(∫ x, g x*f x ∂μ)+a^2*(∫ x, f x^2 ∂μ) := by
      calc
        _ = ∫ x, (g x^2 - (2*a)*(g x*f x)) + a^2*f x^2 ∂μ := by
          congr 1; ext x; ring
        _ = _ := by
          have hi : Integrable (fun x => g x^2-(2*a)*(g x*f x)) μ :=
            hg.integrable_sq.sub (hgf.const_mul (2*a))
          rw [integral_add hi
            (hf.integrable_sq.const_mul _),
            integral_sub hg.integrable_sq ((hgf).const_mul _),
            integral_const_mul, integral_const_mul]
    have hn : 0 ≤ ∫ x, (g x-a*f x)^2 ∂μ := integral_nonneg fun x => sq_nonneg _
    rw [he] at hn
    have hn' := mul_nonneg hc.le (sq_nonneg (1-a))
    dsimp [B, C, D]
    nlinarith
  have h := hquad (D/B)
  have he : C-2*(D/B)*D+(D/B)^2*B = (C*B-D^2)/B := by field_simp; ring
  rw [he] at h
  have hh := (le_div_iff₀ hB).mp h
  change D^2 ≤ C*B
  linarith

/-- Cauchy--Schwarz for centered variables with a shared positive noise coordinate. -/
theorem covariance_add_sq_le {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {c : ℝ} (hc : 0 < c) :
    (ProbabilityTheory.covariance f g μ+c)^2 ≤
      (ProbabilityTheory.variance f μ+c)*(ProbabilityTheory.variance g μ+c) := by
  simpa only [ProbabilityTheory.covariance, ProbabilityTheory.variance_eq_integral hf.aemeasurable,
    ProbabilityTheory.variance_eq_integral hg.aemeasurable, Pi.sub_apply] using
    integral_mul_add_sq_le (hg.sub (memLp_const (∫ x, g x ∂μ)))
      (hf.sub (memLp_const (∫ x, f x ∂μ))) hc

/-- A balanced clipped radius minimizes the regularized cross-moment quotient
among all bounded scalar competitors with positive cross moment. This is the
radial optimization step, without assuming any vector symmetrization result. -/
theorem radialClip_quotient_optimal {R f : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hf : MemLp f 2 μ)
    (hf1 : ∀ᵐ x ∂μ, f x ≤ 1) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (htail : (∫ x, max (R x/t-1) 0 ∂μ) = c)
    (hcross : 0 < ∫ x, R x*f x ∂μ) :
    ((∫ x, R x*f x ∂μ))^2 ≤
      (t*(∫ x, R x*unitClip (R x/t) ∂μ))*((∫ x, f x^2 ∂μ)+c) := by
  let g := fun x => unitClip (R x/t)
  have hg : MemLp g 2 μ := by
    dsimp [g]
    simpa only [zero_add, one_div, div_eq_mul_inv, mul_comm, mul_one] using
      unitClip_affine_memLp hR 0 (1/t)
  have hgf : Integrable (fun x => g x*f x) μ := hg.integrable_mul hf
  have hi := hR.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hbal : radialExcess μ R t = c*t := by
    rw [integral_radial_tail t ht] at htail
    exact (div_eq_iff (ne_of_gt ht)).mp htail
  have hpoint r (hr : 0 ≤ r) : r = t*unitClip (r/t)+max (r-t) 0 := by
    unfold unitClip
    rw [max_eq_left (div_nonneg hr ht.le)]
    by_cases hrt : r ≤ t
    · rw [min_eq_left ((div_le_one ht).mpr hrt), max_eq_right (by linarith)]
      field_simp
      ring
    · rw [min_eq_right ((one_le_div ht).mpr (le_of_not_ge hrt)),
        max_eq_left (by linarith)]
      ring
  have hle : (∫ x, R x*f x ∂μ) ≤ t*((∫ x, g x*f x ∂μ)+c) := by
    calc
      _ ≤ ∫ x, t*(g x*f x)+max (R x-t) 0 ∂μ := by
        apply integral_mono_ae (hR.integrable_mul hf)
          (((hgf).const_mul t).add (radialExcess_integrable hi t))
        filter_upwards [hR0, hf1] with x hx hx1
        have he := hpoint (R x) hx
        have hh := mul_le_mul_of_nonneg_left hx1 (le_max_right (R x-t) 0)
        dsimp [g]
        nlinarith
      _ = _ := by
        rw [integral_add ((hgf).const_mul t) (radialExcess_integrable hi t),
          integral_const_mul]
        change t*(∫ x, g x*f x ∂μ)+radialExcess μ R t = _
        rw [hbal]
        ring
  have hcs := integral_mul_add_sq_le hf hg hc
  have hm := integral_radialClip_balance hR hR0 ht htail
  have hs : (∫ x, R x*f x ∂μ)^2 ≤ (t*((∫ x, g x*f x ∂μ)+c))^2 :=
    pow_le_pow_left₀ hcross.le hle 2
  have hscaled := mul_le_mul_of_nonneg_left hcs (sq_nonneg t)
  change (∫ x, g x^2 ∂μ)+c = (∫ x, R x*g x ∂μ)/t at hm
  have hmoment : t*((∫ x, g x^2 ∂μ)+c) = ∫ x, R x*g x ∂μ := by
    rw [hm]; field_simp
  change (∫ x, R x*f x ∂μ)^2 ≤ (t*(∫ x, R x*g x ∂μ))*_
  rw [← hmoment]
  apply hs.trans
  convert hscaled using 1 <;> ring

omit [IsProbabilityMeasure μ] in
/-- The denominator in the optimized spherical formula is the clipped cross
moment times its threshold. -/
theorem integral_radius_min {R : X → ℝ} (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, R x*min (R x) t ∂μ) = t*(∫ x, R x*unitClip (R x/t) ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hR0] with x hx
  unfold unitClip
  rw [max_eq_left (div_nonneg hx ht.le)]
  by_cases h : R x ≤ t
  · rw [min_eq_left h, min_eq_left ((div_le_one ht).mpr h)]
    field_simp
  · rw [min_eq_right (le_of_not_ge h),
      min_eq_right ((one_le_div ht).mpr (le_of_not_ge h))]
    ring

/-- The clipped candidate has strictly positive calibration and realizes the
explicit reciprocal denominator; zero-radius atoms cause no exception. -/
theorem radialClip_quotient_eq {R : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (htail : (∫ x, max (R x/t-1) 0 ∂μ) = c) :
    0 < (∫ x, R x*unitClip (R x/t) ∂μ) ∧
    ((∫ x, (unitClip (R x/t))^2 ∂μ)+c)/
      (∫ x, R x*unitClip (R x/t) ∂μ)^2 =
      1/(∫ x, R x*min (R x) t ∂μ) := by
  have hm := integral_radialClip_balance hR hR0 ht htail
  have hC : 0 < (∫ x, (unitClip (R x/t))^2 ∂μ)+c :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ => sq_nonneg _) hc
  have hpos : 0 < ∫ x, R x*unitClip (R x/t) ∂μ := by
    rw [hm] at hC
    exact (div_pos_iff).mp hC |>.resolve_right (by intros h; linarith [h.2]) |>.1
  refine ⟨hpos, ?_⟩
  rw [hm, integral_radius_min hR0 ht]
  field_simp

/-- Exact global radial optimum, written as a universal comparison to retain
an actual attaining function rather than only an infimum value. -/
theorem radialClip_quotient_le {R f : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hf : MemLp f 2 μ)
    (hf1 : ∀ᵐ x ∂μ, f x ≤ 1) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (htail : (∫ x, max (R x/t-1) 0 ∂μ) = c)
    (hcross : 0 < ∫ x, R x*f x ∂μ) :
    1/(∫ x, R x*min (R x) t ∂μ) ≤
      ((∫ x, f x^2 ∂μ)+c)/(∫ x, R x*f x ∂μ)^2 := by
  have hpos := (radialClip_quotient_eq hR hR0 hc ht htail).1
  have hopt := radialClip_quotient_optimal hR hR0 hf hf1 hc ht htail hcross
  rw [integral_radius_min hR0 ht]
  apply (div_le_div_iff₀ (mul_pos ht hpos) (sq_pos_of_pos hcross)).mpr
  nlinarith

/-- The manuscript's positive finite second moment suffices for the unique
radial threshold; no positive first moment is added as an assumption. -/
theorem existsUnique_radial_threshold_of_secondMoment {R : X → ℝ}
    (hR : MemLp R 2 μ) (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x)
    (hsecond : 0 < ∫ x, (R x)^2 ∂μ) {c : ℝ} (hc : 0 < c) :
    ∃! t : ℝ, 0 < t ∧ (∫ x, max (R x/t-1) 0 ∂μ) = c := by
  have hi := hR.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hm : 0 < ∫ x, R x ∂μ := by
    have hn := integral_nonneg_of_ae hR0
    apply lt_of_le_of_ne hn
    intro hz
    have hae := (integral_eq_zero_iff_of_nonneg_ae hR0 hi).mp hz.symm
    have he : (∫ x, (R x)^2 ∂μ) = 0 := by
      calc
        _ = ∫ x : X, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hae] with x hx
          simp [hx]
        _ = 0 := integral_zero _ _
    linarith
  exact existsUnique_radial_tail_threshold hi hR0 hm hc

/-- Full scalar radial optimization: construct the unique threshold and an
actual clipped optimizer with the explicit optimal value. The vector
influence/ellipsoid reduction is a separate theorem obligation. -/
theorem exists_radialClip_optimizer {R : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hsecond : 0 < ∫ x, (R x)^2 ∂μ)
    {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ (∫ x, max (R x/t-1) 0 ∂μ) = c ∧
      (0 < ∫ x, R x*unitClip (R x/t) ∂μ) ∧
      ((∫ x, (unitClip (R x/t))^2 ∂μ)+c)/
        (∫ x, R x*unitClip (R x/t) ∂μ)^2 =
        1/(∫ x, R x*min (R x) t ∂μ) ∧
      ∀ f : X → ℝ, MemLp f 2 μ → (∀ᵐ x ∂μ, f x ≤ 1) →
        (0 < ∫ x, R x*f x ∂μ) →
        1/(∫ x, R x*min (R x) t ∂μ) ≤
          ((∫ x, f x^2 ∂μ)+c)/(∫ x, R x*f x ∂μ)^2 := by
  obtain ⟨t, ht, _⟩ := existsUnique_radial_threshold_of_secondMoment hR hR0 hsecond hc
  obtain ⟨hpos, heq⟩ := radialClip_quotient_eq hR hR0 hc ht.1 ht.2
  exact ⟨t, ht.1, ht.2, hpos, heq, fun _ hf hf1 hcross =>
    radialClip_quotient_le hR hR0 hf hf1 hc ht.1 ht.2 hcross⟩

/-- Unnormalized radial truncation and the unit clipping convention agree. -/
theorem radial_min_eq_mul_unitClip {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    min r t = t*unitClip (r/t) := by
  unfold unitClip
  rw [max_eq_left (div_nonneg hr ht.le)]
  by_cases h : r ≤ t
  · rw [min_eq_left h, min_eq_left ((div_le_one ht).mpr h)]
    field_simp
  · rw [min_eq_right (le_of_not_ge h), min_eq_right ((one_le_div ht).mpr (le_of_not_ge h)), mul_one]

omit [IsProbabilityMeasure μ] in
/-- Second moment of the unnormalized clipped radius. -/
theorem integral_radial_min_sq {R : X → ℝ} (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) {t : ℝ} (ht : 0 < t) :
    (∫ x, (min (R x) t)^2 ∂μ) = t^2*(∫ x, (unitClip (R x/t))^2 ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hR0] with x hx
  rw [radial_min_eq_mul_unitClip hx ht, mul_pow]

omit [IsProbabilityMeasure μ] in
/-- Any diverging nonnegative truncation sequence recovers the full radius
second moment in its score cross moment. -/
theorem integral_radius_min_tendsto {R : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hlim : Tendsto t atTop atTop) :
    Tendsto (fun n => ∫ x, R x*min (R x) (t n) ∂μ) atTop (𝓝 (∫ x, (R x)^2 ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => (R x)^2)
  · intro n
    exact hR.aestronglyMeasurable.mul (hR.aestronglyMeasurable.inf aestronglyMeasurable_const)
  · exact hR.integrable_sq
  · intro n
    filter_upwards [hR0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (le_min hx (ht n)))]
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (min_le_left (R x) (t n)) hx
  · exact Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim.eventually_ge_atTop (R x)] with n hn
      simp [min_eq_left hn, pow_two]

omit [IsProbabilityMeasure μ] in
/-- The clipped second moment tends to the full second moment as well. -/
theorem integral_radial_min_sq_tendsto {R : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hlim : Tendsto t atTop atTop) :
    Tendsto (fun n => ∫ x, (min (R x) (t n))^2 ∂μ) atTop (𝓝 (∫ x, (R x)^2 ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => (R x)^2)
  · intro n
    exact (hR.aestronglyMeasurable.inf aestronglyMeasurable_const).pow 2
  · exact hR.integrable_sq
  · intro n
    filter_upwards [hR0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min hx (ht n)) (min_le_left _ _) 2
  · exact Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim.eventually_ge_atTop (R x)] with n hn
      simp [min_eq_left hn]


omit [IsProbabilityMeasure μ] in
/-- Shrinking positive clipping radii recover the first radial moment, including
atoms at zero. -/
theorem integral_radius_unitClip_tendsto_mean {R : X → ℝ} (hR : Integrable R μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hlim : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, R x*unitClip (R x/t n) ∂μ) atTop (𝓝 (∫ x, R x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence R
  · intro n
    exact hR.aestronglyMeasurable.mul (continuous_unitClip.comp_aestronglyMeasurable
      ((by fun_prop : Continuous (fun r : ℝ => r/t n)).comp_aestronglyMeasurable hR.aestronglyMeasurable))
  · exact hR
  · intro n
    filter_upwards [hR0] with x hx
    unfold unitClip
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (le_min (le_max_right _ _) (by norm_num)))]
    exact mul_le_of_le_one_right hx (min_le_right _ _)
  · filter_upwards [hR0] with x hx
    rcases eq_or_lt_of_le hx with he | hp
    · simp [← he]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hlim.eventually (gt_mem_nhds hp)] with n hn
      have hh : 1 ≤ R x/t n := (one_le_div (ht n)).mpr hn.le
      simp [unitClip, min_eq_right (hh.trans (le_max_left _ _))]

/-- A tail threshold with penalty a/lam shrinks to zero when lam tends to zero. -/
theorem radial_threshold_tendsto_zero {R : X → ℝ} (hR : Integrable R μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) {a : ℝ} (ha : 0 < a)
    (lam t : ℕ → ℝ) (hlam : ∀ n, 0 < lam n) (ht : ∀ n, 0 < t n)
    (hlim : Tendsto lam atTop (𝓝 0))
    (hroot : ∀ n, (∫ x, max (R x/t n-1) 0 ∂μ) = a/lam n) :
    Tendsto t atTop (𝓝 0) := by
  have hb n : t n ≤ (∫ x, R x ∂μ)/a*lam n := by
    have hr := hroot n
    rw [integral_radial_tail _ (ht n)] at hr
    have he := (div_eq_iff (ht n).ne').mp hr
    have hh := (radialExcess_threshold_bounds hR hR0 (div_pos ha (hlam n)) (ht n) he).2
    calc
      _ ≤ (∫ x, R x ∂μ)/(a/lam n) := hh
      _ = _ := by field_simp
  apply squeeze_zero (fun n => (ht n).le) hb
  simpa using hlim.const_mul ((∫ x, R x ∂μ)/a)

/-- The scaled reciprocal radial moment has its exact first-moment limit. -/
theorem radial_threshold_ratio_tendsto {R : X → ℝ} (hR : Integrable R μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hmean : 0 < ∫ x, R x ∂μ)
    {a : ℝ} (ha : 0 < a) (lam t : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (ht : ∀ n, 0 < t n) (hlim : Tendsto lam atTop (𝓝 0))
    (hroot : ∀ n, (∫ x, max (R x/t n-1) 0 ∂μ) = a/lam n) :
    Tendsto (fun n => lam n/(∫ x, R x*min (R x) (t n) ∂μ)) atTop
      (𝓝 (a/(∫ x, R x ∂μ)^2)) := by
  have hz := radial_threshold_tendsto_zero hR hR0 ha lam t hlam ht hlim hroot
  have he := (continuous_radialExcess hR).tendsto 0 |>.comp hz
  rw [radialExcess_zero hR0] at he
  have hk := integral_radius_unitClip_tendsto_mean hR hR0 t ht hz
  have hh := (tendsto_const_nhds (x := a)).div (he.mul hk) (mul_ne_zero hmean.ne' hmean.ne')
  have hv : (∫ x, R x ∂μ)*(∫ x, R x ∂μ) = (∫ x, R x ∂μ)^2 := by ring
  rw [hv] at hh
  apply hh.congr'
  filter_upwards [] with n
  rw [integral_radius_min hR0 (ht n)]
  have hr := hroot n
  rw [integral_radial_tail _ (ht n)] at hr
  simp only [Pi.div_apply, Function.comp_apply]
  rw [(div_eq_iff (ht n).ne').mp hr]
  field_simp [ha.ne', (hlam n).ne']


/-- Positive excess above every finite threshold forces roots of vanishing
positive tail penalties to diverge. Bounded radius laws are not covered. -/
theorem radial_threshold_tendsto_atTop {R : X → ℝ} (hR : Integrable R μ)
    (hexcess : ∀ u : ℝ, 0 < radialExcess μ R u)
    (c t : ℕ → ℝ) (hc : ∀ n, 0 < c n) (ht : ∀ n, 0 < t n)
    (hlim : Tendsto c atTop (𝓝 0))
    (hroot : ∀ n, (∫ x, max (R x/t n-1) 0 ∂μ) = c n) :
    Tendsto t atTop atTop := by
  apply tendsto_atTop.mpr
  intro u
  have he := hexcess (max u 1)
  have hh : Tendsto (fun n => c n*max u 1) atTop (𝓝 0) := by
    simpa using hlim.mul_const (max u 1)
  filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn
  have hr := hroot n
  rw [integral_radial_tail _ (ht n)] at hr
  have hb := (div_eq_iff (ht n).ne').mp hr
  by_contra h
  have htu : t n ≤ max u 1 := (le_of_not_ge h).trans (le_max_left _ _)
  have hlo := radialExcess_antitone hR htu
  rw [hb] at hlo
  have hhi := mul_le_mul_of_nonneg_left htu (hc n).le
  linarith


/-- At diverging tail-balance roots the penalty times squared radius vanishes.
This follows from the two clipped second moments having the same limit. -/
theorem radial_threshold_scaled_sq_tendsto {R : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (c t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hlim : Tendsto t atTop atTop)
    (hroot : ∀ n, (∫ x, max (R x/t n-1) 0 ∂μ) = c n) :
    Tendsto (fun n => c n*(t n)^2) atTop (𝓝 0) := by
  have hM := integral_radius_min_tendsto hR hR0 t (fun n => (ht n).le) hlim
  have hF := integral_radial_min_sq_tendsto hR hR0 t (fun n => (ht n).le) hlim
  have hh := hM.sub hF
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards [] with n
  rw [integral_radius_min hR0 (ht n), integral_radial_min_sq hR0 (ht n)]
  have he := integral_radialClip_balance hR hR0 (ht n) (hroot n)
  have hb := (eq_div_iff (ht n).ne').mp he
  rw [← hb]
  ring


/-- A nonnegative radius with positive second moment has positive calibration
at every positive clipping threshold, without tail-support assumptions. -/
theorem integral_radius_unitClip_pos {R : X → ℝ} (hR : MemLp R 2 μ)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x) (hsecond : 0 < ∫ x, (R x)^2 ∂μ)
    {t : ℝ} (ht : 0 < t) : 0 < ∫ x, R x*unitClip (R x/t) ∂μ := by
  have hf : MemLp (fun x => unitClip (R x/t)) 2 μ := by
    simpa only [zero_add, one_div, div_eq_mul_inv, mul_comm, mul_one] using
      unitClip_affine_memLp hR 0 (1/t)
  have hnon : ∀ᵐ x ∂μ, 0 ≤ R x*unitClip (R x/t) := by
    filter_upwards [hR0] with x hx
    exact mul_nonneg hx (by unfold unitClip; positivity)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnon)
  intro hz
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnon (hR.integrable_mul hf)).mp hz.symm
  have he : (∫ x, (R x)^2 ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hae, hR0] with x hx hr
    simp only [Pi.zero_apply] at hx
    have hzero : R x = 0 := by
      by_contra hh
      have hp : 0 < R x := lt_of_le_of_ne hr (Ne.symm hh)
      have hfpos : 0 < unitClip (R x/t) := by
        unfold unitClip
        exact lt_min (lt_max_of_lt_left (div_pos hp ht)) (by norm_num)
      linarith [mul_pos hp hfpos]
    simp [hzero]
  linarith

end FormalDP

namespace FormalDP
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
/-- The real essential supremum of the absolute amplitude under the radius law. -/
def radialEssentialBound (ν : Measure ℝ) (h : ℝ → ℝ) : ℝ := essSup (fun r => |h r|) ν

/-- Replace amplitude values exceeding their essential bound by zero. -/
def boundedRadialVersion (ν : Measure ℝ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  if |h r| ≤ radialEssentialBound ν h then h r else 0

/-- An almost everywhere amplitude bound controls its essential supremum. -/
theorem radialEssentialBound_bounds {h : ℝ → ℝ} {C : ℝ} (hb : ∀ᵐ r ∂ν, |h r| ≤ C) :
    0 ≤ radialEssentialBound ν h ∧ radialEssentialBound ν h ≤ C ∧
      ∀ᵐ r ∂ν, |h r| ≤ radialEssentialBound ν h := by
  have hu : IsBoundedUnder (· ≤ ·) (ae ν) (fun r => |h r|) := ⟨C, hb⟩
  have hl : IsBoundedUnder (· ≥ ·) (ae ν) (fun r => |h r|) :=
    ⟨0, (show ∀ᵐ r ∂ν, 0 ≤ |h r| from Eventually.of_forall fun r => abs_nonneg (h r))⟩
  have ha : ∀ᵐ r ∂ν, |h r| ≤ radialEssentialBound ν h := ae_le_essSup hu
  have hn : 0 ≤ radialEssentialBound ν h := by
    obtain ⟨r, hr⟩ := ha.exists
    exact (abs_nonneg (h r)).trans hr
  exact ⟨hn, essSup_le_of_ae_le C hb hl.isCoboundedUnder_le, ha⟩

/-- The measurable patched amplitude is bounded everywhere, equal almost everywhere, and preserves zeros. -/
theorem boundedRadialVersion_spec {h : ℝ → ℝ} (hh : StronglyMeasurable h)
    {C : ℝ} (hb : ∀ᵐ r ∂ν, |h r| ≤ C) :
    StronglyMeasurable (boundedRadialVersion ν h) ∧
    (∀ r, |boundedRadialVersion ν h r| ≤ radialEssentialBound ν h) ∧
    boundedRadialVersion ν h =ᵐ[ν] h ∧
    (∀ r, h r = 0 → boundedRadialVersion ν h r = 0) := by
  obtain ⟨hM, _, ha⟩ := radialEssentialBound_bounds hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hh.ite (measurableSet_le (continuous_abs.measurable.comp hh.measurable) measurable_const) stronglyMeasurable_const
  · intro r
    unfold boundedRadialVersion
    split_ifs with hr
    · exact hr
    · simpa using hM
  · filter_upwards [ha] with r hr
    exact if_pos hr
  · intro r hr
    simp [boundedRadialVersion, hr]
/-- The essential amplitude inherits the scalar ellipsoid bound. -/
theorem radialEssentialBound_sq_le {h : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hb : ∀ᵐ r ∂ν, 4 * |h r|^2 ≤ q) : 4 * (radialEssentialBound ν h)^2 ≤ q := by
  have hs := Real.sq_sqrt hq
  have hn := Real.sqrt_nonneg q
  have ha : ∀ᵐ r ∂ν, |h r| ≤ Real.sqrt q / 2 := hb.mono fun r hr => by
    nlinarith [abs_nonneg (h r)]
  obtain ⟨hM, hle, _⟩ := radialEssentialBound_bounds ha
  nlinarith

/-- A positive calibration integral forces a strictly positive essential amplitude. -/
theorem radialEssentialBound_pos {h : ℝ → ℝ} {C a : ℝ}
    (hb : ∀ᵐ r ∂ν, |h r| ≤ C) (ha : 0 < a) (hc : (∫ r, r * h r ∂ν) = a) :
    0 < radialEssentialBound ν h := by
  obtain ⟨hn, _, he⟩ := radialEssentialBound_bounds hb
  apply lt_of_le_of_ne hn
  intro hz
  have hh : h =ᵐ[ν] 0 := he.mono fun r hr => by
    rw [← hz] at hr
    exact abs_eq_zero.mp (le_antisymm hr (abs_nonneg _))
  have hi : (∫ r, r * h r ∂ν) = 0 := by
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂ν := integral_congr_ae (hh.mono fun r hr => by simp [hr])
      _ = 0 := by simp
  linarith

/-- Null-radius patching preserves calibration and the second moment. -/
theorem boundedRadialVersion_moments {h : ℝ → ℝ} (hh : StronglyMeasurable h)
    {C : ℝ} (hb : ∀ᵐ r ∂ν, |h r| ≤ C) :
    (∫ r, r * boundedRadialVersion ν h r ∂ν) = ∫ r, r * h r ∂ν ∧
    (∫ r, (boundedRadialVersion ν h r)^2 ∂ν) = ∫ r, (h r)^2 ∂ν := by
  have he := (boundedRadialVersion_spec hh hb).2.2.1
  exact ⟨integral_congr_ae (he.mono fun r hr => congrArg (fun v => r * v) hr),
    integral_congr_ae (he.mono fun r hr => congrArg (fun v => v^2) hr)⟩

/-- Equality under the radius law transfers back to the original observation space. -/
theorem boundedRadialVersion_comp_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (R : X → ℝ) (hR : Measurable R)
    {h : ℝ → ℝ} (hh : StronglyMeasurable h) {C : ℝ} (hb : ∀ᵐ x ∂μ, |h (R x)| ≤ C) :
    (fun x => boundedRadialVersion (μ.map R) h (R x)) =ᵐ[μ] fun x => h (R x) := by
  haveI : IsProbabilityMeasure (μ.map R) := Measure.isProbabilityMeasure_map hR.aemeasurable
  have hb' : ∀ᵐ r ∂μ.map R, |h r| ≤ C :=
    (ae_map_iff hR.aemeasurable (measurableSet_le (continuous_abs.measurable.comp hh.measurable) measurable_const)).mpr hb
  exact ae_of_ae_map hR.aemeasurable (boundedRadialVersion_spec hh hb').2.2.1
end FormalDP
