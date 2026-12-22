import FormalDP.Privacy.Profile
import FormalDP.Privacy.ApproximateDPTruncatedLaplace

/-!
# Privacy / ProfileTruncatedLaplace

This file packages the already proved truncated-Laplace shift estimate as a
profile kernel.  The two quantitative assumptions are kept explicit: the
boundary mass must be below the profile defect on shifts within the support,
and the defect must be at least one beyond the support radius.  Thus the
wrapper exposes the exact obligations needed for a genuine profile claim
without asserting an unproved calibration or optimality statement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

/- The boundary mass has a simple exponential form; this identity isolates
the only numerical quantity needed by the profile calibration below. -/
theorem truncatedLaplaceBoundaryMass_eq_exp_factor
    {κ L d : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
  truncatedLaplaceBoundaryMass κ L d =
      (Real.exp (κ * d) - 1) / (2 * (Real.exp (κ * L) - 1)) := by
  unfold truncatedLaplaceBoundaryMass truncatedLaplaceNormalizer
  have hden : Real.exp (-κ * L) ≠ 1 := by
    have hκL : 0 < κ * L := mul_pos hκ hL
    have hneg : -κ * L < 0 := by linarith
    exact (ne_of_lt (Real.exp_lt_one_iff.mpr hneg))
  have hκne : κ ≠ 0 := ne_of_gt hκ
  rw [show -κ * d = -(κ * d) by ring,
    show -κ * (L - d) = -(κ * (L - d)) by ring,
    show -κ * L = -(κ * L) by ring]
  rw [Real.exp_neg, Real.exp_neg, Real.exp_neg]
  rw [show κ * (L - d) = κ * L - κ * d by ring, Real.exp_sub]
  field_simp [hκne, hden, Real.exp_ne_zero]

theorem truncatedLaplaceBoundaryMass_le_profileDefect_of_calibration
    {κ L d : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1))
    (hd : 0 ≤ d) (_hdl : d ≤ L) :
    truncatedLaplaceBoundaryMass κ L d ≤ dpProfileDelta κ d := by
  rw [truncatedLaplaceBoundaryMass_eq_exp_factor hκ hL,
    dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκ]
  have hden : 0 < 2 * (Real.exp (κ * L) - 1) := by
    have : 1 < Real.exp (κ * L) := by
      simpa using (Real.exp_lt_exp.mpr (mul_pos hκ hL))
    positivity
  have hk : 0 < κ := hκ
  have hnum : 0 ≤ Real.exp (κ * d) - 1 := by
    have : 1 ≤ Real.exp (κ * d) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hκ.le hd)
    linarith
  have hdenκ : 0 < κ * (2 * (Real.exp (κ * L) - 1)) := mul_pos hκ hden
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hden hk).2
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hκlt)) hnum]

/- The boundary strip itself only needs the factor-two calibration below.
   This is the sharp calibration for the canonical interior radius used in
   the manuscript; the stronger calibration above is retained for the
   simple large-displacement branch of `truncatedLaplaceProfileKernel`. -/
theorem truncatedLaplaceBoundaryMass_le_profileDefect_of_two_calibration
    {κ L d : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hcal : κ ≤ 2 * (1 - κ) * (Real.exp (κ * L) - 1))
    (hd : 0 ≤ d) (_hdl : d ≤ L) :
    truncatedLaplaceBoundaryMass κ L d ≤ dpProfileDelta κ d := by
  rw [truncatedLaplaceBoundaryMass_eq_exp_factor hκ hL,
    dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκ]
  have hden : 0 < 2 * (Real.exp (κ * L) - 1) := by
    have : 1 < Real.exp (κ * L) := by
      simpa using (Real.exp_lt_exp.mpr (mul_pos hκ hL))
    positivity
  have hnum : 0 ≤ Real.exp (κ * d) - 1 := by
    have : 1 ≤ Real.exp (κ * d) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hκ.le hd)
    linarith
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hden hκ).2
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hκlt)) hnum]

/- The manuscript's interior support radius satisfies exactly this sharper
   factor-two calibration.  This closes the exposed-boundary estimate on the
   whole first range `0 ≤ d ≤ L`; the separate middle-range argument is not
   hidden in this theorem. -/
theorem truncatedLaplaceBoundaryMass_le_profileDefect_of_interior_radius
    {κ d : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hd : 0 ≤ d)
    (hdl : d ≤ Real.log (1 + κ / (2 * (1 - κ))) / κ) :
    truncatedLaplaceBoundaryMass κ
        (Real.log (1 + κ / (2 * (1 - κ))) / κ) d ≤
      dpProfileDelta κ d := by
  have hden : 0 < 2 * (1 - κ) := by linarith
  have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
  have ht : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
    Real.log_pos (by linarith)
  have hL : 0 < Real.log (1 + κ / (2 * (1 - κ))) / κ := div_pos ht hκ
  have harg : 0 < 1 + κ / (2 * (1 - κ)) := by linarith
  have hexp : Real.exp (κ *
      (Real.log (1 + κ / (2 * (1 - κ))) / κ)) =
      1 + κ / (2 * (1 - κ)) := by
    rw [show κ * (Real.log (1 + κ / (2 * (1 - κ))) / κ) =
        Real.log (1 + κ / (2 * (1 - κ))) by field_simp [hκ.ne']]
    exact Real.exp_log harg
  have hcal : κ ≤ 2 * (1 - κ) *
      (Real.exp (κ * (Real.log (1 + κ / (2 * (1 - κ))) / κ)) - 1) := by
    rw [hexp]
    field_simp [ne_of_gt (sub_pos.mpr hκlt)]
    ring_nf
    exact (show κ ≤ κ from le_rfl)
  exact truncatedLaplaceBoundaryMass_le_profileDefect_of_two_calibration
    hκ hκlt hL hcal hd hdl

theorem truncatedLaplaceProfileDefect_ge_one_of_calibration
    {κ L : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1))
    {d : ℝ} (hdl : L ≤ d) :
    1 ≤ dpProfileDelta κ d := by
  have hLδ : 1 ≤ dpProfileDelta κ L := by
    rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκ]
    have hκne : κ ≠ 0 := ne_of_gt hκ
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hκ).2
    simpa using hcal
  have hmono : dpProfileDelta κ L ≤ dpProfileDelta κ d := by
    unfold dpProfileDelta
    apply mul_le_mul_of_nonneg_left
      (dpProfilePhi_mono hκ.le hL.le hdl)
      (sub_nonneg.mpr hκlt.le)
  exact hLδ.trans hmono

/- The following radius is the smallest one for which the simple ``defect at
   least one'' argument closes the large-displacement branch.  It is a
   profile calibration radius, distinct from the finite `(ε,δ)` release
   radius used in the paper's direct approximate-DP construction. -/
def truncatedLaplaceProfileRadius (κ : ℝ) : ℝ :=
  Real.log (1 + κ / (1 - κ)) / κ

theorem truncatedLaplaceProfileRadius_pos
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    0 < truncatedLaplaceProfileRadius κ := by
  unfold truncatedLaplaceProfileRadius
  have hden : 0 < 1 - κ := sub_pos.mpr hκlt
  have hfrac : 0 < κ / (1 - κ) := div_pos hκ hden
  have hlog : 0 < Real.log (1 + κ / (1 - κ)) :=
    Real.log_pos (by linarith)
  exact div_pos hlog hκ

theorem truncatedLaplaceProfileRadius_calibration
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    Real.exp (κ * truncatedLaplaceProfileRadius κ) =
      1 + κ / (1 - κ) := by
  have harg : 0 < 1 + κ / (1 - κ) := by
    have hden : 0 < 1 - κ := sub_pos.mpr hκlt
    have hfrac : 0 < κ / (1 - κ) := div_pos hκ hden
    linarith
  rw [show κ * truncatedLaplaceProfileRadius κ =
      Real.log (1 + κ / (1 - κ)) by
        unfold truncatedLaplaceProfileRadius
        field_simp [ne_of_gt hκ]]
  exact Real.exp_log harg

theorem truncatedLaplaceProfileRadius_calibration_le
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    κ ≤ (1 - κ) *
      (Real.exp (κ * truncatedLaplaceProfileRadius κ) - 1) := by
  rw [truncatedLaplaceProfileRadius_calibration hκ hκlt]
  have hden : 1 - κ ≠ 0 := ne_of_gt (sub_pos.mpr hκlt)
  field_simp [hden]
  ring_nf
  exact le_rfl

/- Any larger support radius preserves the profile calibration.  This is the
   radius monotonicity needed when a separate finite-budget radius is used;
   it does not identify the two radius conventions. -/
theorem truncatedLaplaceProfile_calibration_of_radius_ge
    {κ L : ℝ} (hκ : 0 < κ) (hκlt : κ < 1)
    (hL : truncatedLaplaceProfileRadius κ ≤ L) :
    κ ≤ (1 - κ) * (Real.exp (κ * L) - 1) := by
  have hmul : κ * truncatedLaplaceProfileRadius κ ≤ κ * L :=
    mul_le_mul_of_nonneg_left hL hκ.le
  have hexp : Real.exp (κ * truncatedLaplaceProfileRadius κ) ≤
      Real.exp (κ * L) := (Real.exp_le_exp).mpr hmul
  rw [truncatedLaplaceProfileRadius_calibration hκ hκlt] at hexp
  have hden : 0 < 1 - κ := sub_pos.mpr hκlt
  have hfrac : κ / (1 - κ) ≤ Real.exp (κ * L) - 1 := by
    linarith
  have hmul' := (div_le_iff₀ hden).mp hfrac
  simpa [mul_comm] using hmul'

/-- A truncated-Laplace location kernel under explicit profile obligations. -/
def truncatedLaplaceProfileKernel (κ L : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) (_hκ1 : κ ≤ 1)
    (hsmall : ∀ d : ℝ, 0 ≤ d → d ≤ L →
      truncatedLaplaceBoundaryMass κ L d ≤ dpProfileDelta κ d)
    (hlarge : ∀ d : ℝ, L ≤ d → 1 ≤ dpProfileDelta κ d) :
    ProfileKernel κ ℝ ℝ where
  kernel := truncatedLaplaceKernel κ L
  markov := truncatedLaplaceKernel_isMarkov κ L hκ hL
  profile := by
    letI : IsMarkovKernel (truncatedLaplaceKernel κ L) :=
      truncatedLaplaceKernel_isMarkov κ L hκ hL
    intro x y A hA
    let d : ℝ := |x - y|
    have hd : 0 ≤ d := by simpa [d, Real.dist_eq] using (dist_nonneg : 0 ≤ dist x y)
    have law_apply (u : ℝ) :
        truncatedLaplaceKernel κ L u A =
          truncatedLaplaceLocationDensityLaw κ L u A := by
      rw [truncatedLaplaceKernel_apply κ L u hκ hL,
        truncatedLaplaceLocationLaw_eq_map κ L u hκ hL]
    by_cases hdl : d ≤ L
    · have hshift := truncatedLaplaceLocationDensityLaw_event_le
          κ L x y hκ hL (by simpa [d] using hdl) hA
      have hdef : ENNReal.ofReal
          (truncatedLaplaceBoundaryMass κ L d) ≤ profileDefect κ d := by
        unfold profileDefect
        exact ENNReal.ofReal_le_ofReal (hsmall d hd hdl)
      rw [law_apply x, law_apply y]
      have hshift' : truncatedLaplaceLocationDensityLaw κ L x A ≤
          profileFactor κ (dist x y) *
              truncatedLaplaceLocationDensityLaw κ L y A +
            ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L d) := by
        simpa [d, Real.dist_eq, profileFactor] using hshift
      exact hshift'.trans (add_le_add_right hdef _)
    · have hdl' : L ≤ d := le_of_not_ge hdl
      have hdef : (1 : ℝ≥0∞) ≤ profileDefect κ d := by
        unfold profileDefect
        simpa using (ENNReal.ofReal_le_ofReal (hlarge d hdl'))
      calc
        truncatedLaplaceKernel κ L x A ≤ 1 := prob_le_one
        _ ≤ profileDefect κ d := hdef
        _ ≤ profileFactor κ d * truncatedLaplaceKernel κ L y A +
            profileDefect κ d := le_add_left le_rfl

/- The stronger calibration inequality makes both profile obligations hold,
so the conditional wrapper above yields an actual profile kernel. -/
def truncatedLaplaceProfileKernel_of_calibration
    {κ L : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1)) :
    ProfileKernel κ ℝ ℝ := by
  let hsmall : ∀ d : ℝ, 0 ≤ d → d ≤ L →
      truncatedLaplaceBoundaryMass κ L d ≤ dpProfileDelta κ d := by
    intro d hd hdl
    exact truncatedLaplaceBoundaryMass_le_profileDefect_of_calibration
      hκ hκlt hL hcal hd hdl
  let hlarge : ∀ d : ℝ, L ≤ d → 1 ≤ dpProfileDelta κ d := by
    intro d hdl
    exact truncatedLaplaceProfileDefect_ge_one_of_calibration
      hκ hκlt hL hcal hdl
  exact truncatedLaplaceProfileKernel κ L hκ hL hκlt.le hsmall hlarge

/-- The profile-calibrated truncated-Laplace kernel at the canonical interior
radius.  Its construction discharges both numerical obligations explicitly. -/
def truncatedLaplaceProfileKernel_of_profileRadius
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    ProfileKernel κ ℝ ℝ :=
  truncatedLaplaceProfileKernel_of_calibration hκ hκlt
    (truncatedLaplaceProfileRadius_pos hκ hκlt)
    (truncatedLaplaceProfileRadius_calibration_le hκ hκlt)

/- The smaller radius used for the interior profile has only half the
   defect needed by the simple large-displacement branch above.  The missing
   middle range can nevertheless be closed by splitting a displacement into
   two equal steps; at twice this radius the defect is already at least one. -/
def truncatedLaplaceProfileKernel_of_interior_radius
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    ProfileKernel κ ℝ ℝ := by
  let L : ℝ := Real.log (1 + κ / (2 * (1 - κ))) / κ
  have hL : 0 < L := by
    dsimp [L]
    have hden : 0 < 2 * (1 - κ) := by linarith
    have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
    have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
      Real.log_pos (by linarith)
    exact div_pos hlog hκ
  have hcal2 : κ ≤ (1 - κ) * (Real.exp (κ * (2 * L)) - 1) := by
    dsimp [L]
    have hden : 0 < 2 * (1 - κ) := by linarith
    have harg : 0 < 1 + κ / (2 * (1 - κ)) := by
      linarith [div_pos hκ hden]
    have hLexp : Real.exp (κ *
        (Real.log (1 + κ / (2 * (1 - κ))) / κ)) =
        1 + κ / (2 * (1 - κ)) := by
      rw [show κ * (Real.log (1 + κ / (2 * (1 - κ))) / κ) =
          Real.log (1 + κ / (2 * (1 - κ))) by field_simp [hκ.ne']]
      exact Real.exp_log harg
    have h2exp : Real.exp (κ *
        (2 * (Real.log (1 + κ / (2 * (1 - κ))) / κ))) =
        (1 + κ / (2 * (1 - κ))) ^ 2 := by
      rw [show κ * (2 * (Real.log (1 + κ / (2 * (1 - κ))) / κ)) =
          (κ * (Real.log (1 + κ / (2 * (1 - κ))) / κ)) +
            (κ * (Real.log (1 + κ / (2 * (1 - κ))) / κ)) by ring,
        Real.exp_add, hLexp]
      ring
    rw [h2exp]
    have hidentity :
        (1 - κ) * ((1 + κ / (2 * (1 - κ))) ^ 2 - 1) =
          κ + κ ^ 2 / (4 * (1 - κ)) := by
      field_simp [ne_of_gt (sub_pos.mpr hκlt)]
      ring
    rw [hidentity]
    exact le_add_of_nonneg_right
      (div_nonneg (sq_nonneg κ)
        (le_of_lt (by positivity : 0 < 4 * (1 - κ))))
  refine
    { kernel := truncatedLaplaceKernel κ L
      markov := truncatedLaplaceKernel_isMarkov κ L hκ hL
      profile := ?_ }
  letI : IsMarkovKernel (truncatedLaplaceKernel κ L) :=
    truncatedLaplaceKernel_isMarkov κ L hκ hL
  intro x y A hA
  have law_apply (u : ℝ) :
      truncatedLaplaceKernel κ L u =
        (truncatedLaplaceLaw κ L).map (fun z : ℝ => u + z) := by
    exact truncatedLaplaceKernel_apply κ L u hκ hL
  have hstep (u v : ℝ) (huv : dist u v ≤ L) :
      truncatedLaplaceKernel κ L u A ≤
        profileFactor κ (dist u v) * truncatedLaplaceKernel κ L v A +
          profileDefect κ (dist u v) := by
    have habs : |u - v| ≤ L := by simpa [Real.dist_eq] using huv
    have hnonneg : 0 ≤ |u - v| := abs_nonneg _
    have hdef : ENNReal.ofReal (truncatedLaplaceBoundaryMass κ L |u - v|) ≤
        profileDefect κ |u - v| := by
      unfold profileDefect
      exact ENNReal.ofReal_le_ofReal
        (truncatedLaplaceBoundaryMass_le_profileDefect_of_interior_radius
          hκ hκlt hnonneg habs)
    have hshift := truncatedLaplaceLocationDensityLaw_event_le κ L u v hκ hL habs hA
    rw [truncatedLaplaceLocationLaw_eq_map κ L u hκ hL,
      truncatedLaplaceLocationLaw_eq_map κ L v hκ hL] at hshift
    rw [law_apply u, law_apply v]
    have hbound := hshift.trans (by
      simpa [add_comm] using add_le_add_right hdef
        (ENNReal.ofReal (Real.exp (κ * |u - v|)) *
          ((truncatedLaplaceLaw κ L).map (fun z : ℝ => v + z)) A))
    simpa [profileFactor, Real.dist_eq, add_comm] using hbound
  let d : ℝ := dist x y
  have hd : 0 ≤ d := by dsimp [d]; exact dist_nonneg
  by_cases hdL : d ≤ L
  · exact hstep x y (by simpa [d] using hdL)
  by_cases hd2L : d ≤ 2 * L
  · let m : ℝ := (x + y) / 2
    have hxm : dist x m = d / 2 := by
      dsimp [m, d]
      rw [Real.dist_eq, Real.dist_eq]
      rw [show x - (x + y) / 2 = (x - y) / 2 by ring, abs_div]
      norm_num
    have hmy : dist m y = d / 2 := by
      dsimp [m, d]
      rw [Real.dist_eq, Real.dist_eq]
      rw [show (x + y) / 2 - y = (x - y) / 2 by ring, abs_div]
      norm_num
    have hhalfL : d / 2 ≤ L := by nlinarith
    have h1 := hstep x m (by rw [hxm]; exact hhalfL)
    have h2 := hstep m y (by rw [hmy]; exact hhalfL)
    rw [hxm] at h1
    rw [hmy] at h2
    have hc : profileFactor κ (d / 2) * profileFactor κ (d / 2) =
        profileFactor κ d := by
      rw [profileFactor_mul_add]
      congr 1
      ring
    have he : profileDefect κ (d / 2) +
        profileFactor κ (d / 2) * profileDefect κ (d / 2) =
        profileDefect κ d := by
      simpa only [show d / 2 + d / 2 = d by ring] using
        (profileDefect_add (κ := κ) (d := d / 2) (e := d / 2)
          hκ.le hκlt.le (by positivity) (by positivity))
    calc
      truncatedLaplaceKernel κ L x A ≤
          profileFactor κ (d / 2) * truncatedLaplaceKernel κ L m A +
            profileDefect κ (d / 2) := h1
      _ ≤ profileFactor κ (d / 2) *
            (profileFactor κ (d / 2) * truncatedLaplaceKernel κ L y A +
              profileDefect κ (d / 2)) + profileDefect κ (d / 2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left h2 (by exact bot_le)) le_rfl
      _ = profileFactor κ d * truncatedLaplaceKernel κ L y A +
          profileDefect κ d := by
        rw [show profileFactor κ (d / 2) *
            (profileFactor κ (d / 2) * truncatedLaplaceKernel κ L y A +
              profileDefect κ (d / 2)) + profileDefect κ (d / 2) =
            (profileFactor κ (d / 2) * profileFactor κ (d / 2)) *
                truncatedLaplaceKernel κ L y A +
              (profileDefect κ (d / 2) +
                profileFactor κ (d / 2) * profileDefect κ (d / 2)) by ring,
          hc, he]
  · have hd2L' : 2 * L ≤ d := le_of_not_ge hd2L
    have hL2 : 0 < 2 * L := by positivity
    have hlarge : 1 ≤ dpProfileDelta κ d :=
      truncatedLaplaceProfileDefect_ge_one_of_calibration
        hκ hκlt hL2 hcal2 hd2L'
    have hlarge' : (1 : ℝ≥0∞) ≤ profileDefect κ d := by
      unfold profileDefect
      simpa using ENNReal.ofReal_le_ofReal hlarge
    calc
      truncatedLaplaceKernel κ L x A ≤ 1 := prob_le_one
      _ ≤ profileDefect κ d := hlarge'
      _ ≤ profileFactor κ d * truncatedLaplaceKernel κ L y A +
          profileDefect κ d := le_add_left le_rfl

@[simp] theorem truncatedLaplaceProfileKernel_of_profileRadius_kernel
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) :
    (truncatedLaplaceProfileKernel_of_profileRadius hκ hκlt).kernel =
      truncatedLaplaceKernel κ (truncatedLaplaceProfileRadius κ) := by
  rfl

theorem exists_truncatedLaplaceProfileKernel_of_calibration
    {κ L : ℝ} (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1)) :
    ∃ K : ProfileKernel κ ℝ ℝ,
      K.kernel = truncatedLaplaceKernel κ L := by
  exact ⟨truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal, rfl⟩

end FormalDP
