import FormalDP.Privacy.ApproximateDPTruncatedLaplace

/-!
# Calibration of the truncated-Laplace boundary defect

The finite-budget release uses a support radius `L` calibrated by
`exp (κ * L) = 1 + (exp ε - 1) / (2 * δ)`.  The estimate below keeps the
additional sensitivity condition `κ * h ≤ ε` explicit.  In the canonical
release, `κ = ε` and `0 ≤ h ≤ 1`, so this condition is immediate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace FormalDP

theorem truncatedLaplaceBoundaryMass_le_of_calibration
    (κ L ε δ h : ℝ)
    (hκ : 0 < κ) (hL : 0 < L)
    (_hε : 0 < ε) (hδ : 0 < δ)
    (_hh : 0 ≤ h) (hh1 : h ≤ 1) (hκε : κ ≤ ε)
    (hcal : Real.exp (κ * L) = 1 + (Real.exp ε - 1) / (2 * δ)) :
    truncatedLaplaceBoundaryMass κ L h ≤ δ := by
  have hκL : 0 < κ * L := mul_pos hκ hL
  have hden : 0 < 2 * (1 - Real.exp (-κ * L)) := by
    have hexp : Real.exp (-κ * L) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    positivity
  have hκhε : κ * h ≤ ε := by
    calc
      κ * h ≤ κ * 1 := mul_le_mul_of_nonneg_left hh1 hκ.le
      _ = κ := by ring
      _ ≤ ε := hκε
  have hexp : Real.exp (κ * h) - 1 ≤ Real.exp ε - 1 := by
    exact sub_le_sub_right (Real.exp_le_exp.mpr hκhε) 1
  have hmass : truncatedLaplaceBoundaryMass κ L h =
      ((1 - Real.exp (-κ * h)) * Real.exp (-κ * (L - h))) /
        (2 * (1 - Real.exp (-κ * L))) := by
    unfold truncatedLaplaceBoundaryMass truncatedLaplaceNormalizer
    field_simp [hκ.ne', hden.ne']
  have hnum :
      (1 - Real.exp (-κ * h)) * Real.exp (-κ * (L - h)) =
        Real.exp (-κ * L) * (Real.exp (κ * h) - 1) := by
    have he : Real.exp (-κ * h) * Real.exp (κ * h) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [show -κ * (L - h) = -κ * L + κ * h by ring,
      Real.exp_add]
    calc
      (1 - Real.exp (-κ * h)) *
          (Real.exp (-κ * L) * Real.exp (κ * h)) =
          Real.exp (-κ * L) *
            ((1 - Real.exp (-κ * h)) * Real.exp (κ * h)) := by ring
      _ = Real.exp (-κ * L) * (Real.exp (κ * h) - 1) := by
        rw [sub_mul, he]
        ring
  have hcal' : 2 * δ * (Real.exp (κ * L) - 1) = Real.exp ε - 1 := by
    rw [hcal]
    field_simp [hδ.ne']
    ring
  have hcancel :
      Real.exp (-κ * L) * (Real.exp (κ * L) - 1) =
        1 - Real.exp (-κ * L) := by
    rw [mul_sub, ← Real.exp_add]
    simp
  have hcal'' :
      δ * (2 * (1 - Real.exp (-κ * L))) =
        Real.exp (-κ * L) * (Real.exp ε - 1) := by
    calc
      δ * (2 * (1 - Real.exp (-κ * L))) =
          2 * δ * (Real.exp (-κ * L) *
            (Real.exp (κ * L) - 1)) := by rw [hcancel]; ring
      _ = Real.exp (-κ * L) *
          (2 * δ * (Real.exp (κ * L) - 1)) := by ring
      _ = Real.exp (-κ * L) * (Real.exp ε - 1) := by rw [hcal']
  rw [hmass, hnum]
  apply (div_le_iff₀ hden).2
  rw [hcal'']
  exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le

/-- The canonical choice `κ = ε` needs no separate sensitivity comparison. -/
theorem truncatedLaplaceBoundaryMass_le_of_canonical_calibration
    (ε δ L h : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hL : 0 < L)
    (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hcal : Real.exp (ε * L) =
      1 + (Real.exp ε - 1) / (2 * δ)) :
    truncatedLaplaceBoundaryMass ε L h ≤ δ := by
  exact truncatedLaplaceBoundaryMass_le_of_calibration ε L ε δ h
    hε hL hε hδ hh hh1 le_rfl hcal

/- The calibration estimate can be passed directly to the release theorem.
The global condition `κ ≤ ε` is kept explicit: together with the sensitivity
bound `|q S-q T|≤1` it supplies the multiplicative displacement condition at
every adjacent pair. -/
theorem isApproxDP_truncatedLaplaceRelease_of_calibrated_sensitivity
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {κ L ε δ : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ)
    (hκε : κ ≤ ε)
    (hcal : Real.exp (κ * L) =
      1 + (Real.exp ε - 1) / (2 * δ))
    (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ min L 1 ∧ κ * |q S - q T| ≤ ε) :
    IsApproxDP (truncatedLaplaceRelease q hq κ L hκ hL) ε δ := by
  apply isApproxDP_truncatedLaplaceRelease_of_sensitivity q hq hκ hL
    hε.le hδ.le
  intro S T hST
  rcases hsens S T hST with ⟨hd, he⟩
  have hdL : |q S - q T| ≤ L := (le_min_iff.mp hd).1
  have hd1 : |q S - q T| ≤ 1 := (le_min_iff.mp hd).2
  have hmass := truncatedLaplaceBoundaryMass_le_of_calibration κ L ε δ
    |q S - q T| hκ hL hε hδ (abs_nonneg _) hd1 hκε hcal
  exact ⟨hdL, he, hmass⟩

/-! The canonical release uses the unit-sensitivity bound directly.  This
wrapper discharges the repeated condition `ε * h ≤ ε` from `0 ≤ h ≤ 1`;
the radius and calibration equation remain explicit. -/
theorem isApproxDP_truncatedLaplaceRelease_of_canonical_sensitivity
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε δ L : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hL : 0 < L)
    (hcal : Real.exp (ε * L) =
      1 + (Real.exp ε - 1) / (2 * δ))
    (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ min L 1) :
    IsApproxDP (truncatedLaplaceRelease q hq ε L hε hL) ε δ := by
  apply isApproxDP_truncatedLaplaceRelease_of_calibrated_sensitivity q hq
    hε hL hε hδ le_rfl hcal
  intro S T hST
  have hd := hsens S T hST
  refine ⟨hd, ?_⟩
  have hd1 : |q S - q T| ≤ 1 := (le_min_iff.mp hd).2
  calc
    ε * |q S - q T| ≤ ε * 1 :=
      mul_le_mul_of_nonneg_left hd1 hε.le
    _ = ε := by ring

/-! ### Actual calibrated radius -/

/-- The finite-budget radius used by the calibrated truncated-Laplace law. -/
def dpTruncatedLaplaceRadius (ε δ : ℝ) : ℝ :=
  Real.log (1 + (Real.exp ε - 1) / (2 * δ)) / ε

theorem dpTruncatedLaplaceRadius_mul_rate {ε δ : ℝ} (hε : ε ≠ 0) :
    ε * dpTruncatedLaplaceRadius ε δ =
      Real.log (1 + (Real.exp ε - 1) / (2 * δ)) := by
  unfold dpTruncatedLaplaceRadius
  field_simp

theorem dpTruncatedLaplaceRadius_pos {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    0 < dpTruncatedLaplaceRadius ε δ := by
  unfold dpTruncatedLaplaceRadius
  have hexp : 1 < Real.exp ε := by
    simpa using Real.exp_lt_exp.mpr hε
  have hfrac : 0 < (Real.exp ε - 1) / (2 * δ) := by
    positivity
  have hlog : 0 < Real.log (1 + (Real.exp ε - 1) / (2 * δ)) :=
    Real.log_pos (by linarith)
  exact div_pos hlog hε

/- A simple budget condition discharges the unit-sensitivity support
   requirement used by the finite histogram release. -/
theorem one_le_dpTruncatedLaplaceRadius {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    1 ≤ dpTruncatedLaplaceRadius ε δ := by
  unfold dpTruncatedLaplaceRadius
  have hexp : 1 ≤ Real.exp ε := by
    exact Real.one_le_exp hε.le
  have hnum : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr hexp
  have hden : 0 < 2 * δ := by positivity
  have h2δ : 2 * δ ≤ 1 := by nlinarith
  have hfrac : Real.exp ε - 1 ≤ (Real.exp ε - 1) / (2 * δ) := by
    apply (le_div_iff₀ hden).2
    exact (mul_le_of_le_one_right hnum h2δ)
  have harg : 0 < 1 + (Real.exp ε - 1) / (2 * δ) := by
    have : 0 ≤ (Real.exp ε - 1) / (2 * δ) := div_nonneg hnum hden.le
    linarith
  have hlog : ε ≤ Real.log (1 + (Real.exp ε - 1) / (2 * δ)) := by
    apply (Real.le_log_iff_exp_le harg).2
    calc
      Real.exp ε = 1 + (Real.exp ε - 1) := by ring
      _ ≤ 1 + (Real.exp ε - 1) / (2 * δ) := by
        simpa [add_comm] using (add_le_add_left hfrac (1 : ℝ))
  exact (le_div_iff₀ hε).2 (by simpa using hlog)

/-! A positive `(ε, δ)` budget with `δ < 1` gives a radius strictly larger
than one half.  This is the exact geometric fact needed to cover a unit
sensitivity strip even when that strip crosses the origin. -/
theorem half_lt_dpTruncatedLaplaceRadius {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 / 2 < dpTruncatedLaplaceRadius ε δ := by
  unfold dpTruncatedLaplaceRadius
  have hE : 1 < Real.exp ε := by
    simpa using Real.exp_lt_exp.mpr hε
  have hnum : 0 < Real.exp ε - 1 := sub_pos.mpr hE
  have h2δ : 2 * δ < 2 := by nlinarith
  have hfrac : (Real.exp ε - 1) / 2 <
      (Real.exp ε - 1) / (2 * δ) := by
    exact div_lt_div_of_pos_left hnum (by positivity) h2δ
  let x : ℝ := Real.exp (ε / 2)
  have hx : 0 < x := by
    dsimp [x]
    exact Real.exp_pos _
  have hx2 : x ^ 2 = Real.exp ε := by
    dsimp [x]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hxne : x ≠ 1 := by
    intro hxe
    have : ε / 2 = 0 := by
      apply (Real.exp_eq_one_iff _).mp
      simpa [x] using hxe
    linarith
  have hxsq : 0 < (x - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hxne)
  have hAM : x < (1 + Real.exp ε) / 2 := by
    nlinarith [hxsq, hx2]
  have harg : 0 < 1 + (Real.exp ε - 1) / (2 * δ) := by
    have : 0 < (Real.exp ε - 1) / (2 * δ) := by positivity
    linarith
  have hlog : ε / 2 < Real.log (1 + (Real.exp ε - 1) / (2 * δ)) := by
    apply (Real.lt_log_iff_exp_lt harg).2
    calc
      Real.exp (ε / 2) = x := by rfl
      _ < (1 + Real.exp ε) / 2 := hAM
      _ = 1 + (Real.exp ε - 1) / 2 := by ring
      _ < 1 + (Real.exp ε - 1) / (2 * δ) := by linarith
  apply (lt_div_iff₀ hε).2
  nlinarith [hlog]

theorem dpTruncatedLaplaceRadius_canonical_calibration {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    Real.exp (ε * dpTruncatedLaplaceRadius ε δ) =
      1 + (Real.exp ε - 1) / (2 * δ) := by
  have harg : 0 < 1 + (Real.exp ε - 1) / (2 * δ) := by
    have hexp : 1 < Real.exp ε := by
      simpa using Real.exp_lt_exp.mpr hε
    have hfrac : 0 < (Real.exp ε - 1) / (2 * δ) := by
      positivity
    linarith
  rw [dpTruncatedLaplaceRadius_mul_rate hε.ne', Real.exp_log harg]

/-! The unit-sensitivity finite-budget interface.  The strict condition
`δ < 1` is used only through `2 * L > 1`; no assumption `L ≥ 1` is needed. -/
theorem isApproxDP_truncatedLaplaceRelease_of_dpRadius_unit
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ 1) :
    IsApproxDP
      (truncatedLaplaceRelease q hq ε (dpTruncatedLaplaceRadius ε δ)
        hε (dpTruncatedLaplaceRadius_pos hε hδ)) ε δ := by
  have hL : 0 < dpTruncatedLaplaceRadius ε δ :=
    dpTruncatedLaplaceRadius_pos hε hδ
  have hhalf : 1 / 2 < dpTruncatedLaplaceRadius ε δ :=
    half_lt_dpTruncatedLaplaceRadius hε hδ hδ1
  have hcal : Real.exp (ε * dpTruncatedLaplaceRadius ε δ) =
      1 + (Real.exp ε - 1) / (2 * δ) :=
    dpTruncatedLaplaceRadius_canonical_calibration hε hδ
  apply isApproxDP_truncatedLaplaceRelease_of_sensitivity_of_two_radius q hq
    hε hL hε.le hδ.le
  intro S T hST
  have hd : |q S - q T| ≤ 1 := hsens S T hST
  have hd2 : |q S - q T| ≤ 2 * dpTruncatedLaplaceRadius ε δ := by
    nlinarith
  have he : ε * |q S - q T| ≤ ε := by
    calc
      ε * |q S - q T| ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left hd hε.le
      _ = ε := by ring
  have hmass := truncatedLaplaceBoundaryMass_le_of_canonical_calibration ε δ
    (dpTruncatedLaplaceRadius ε δ) |q S - q T| hε hδ hL
      (abs_nonneg _) hd hcal
  exact ⟨hd2, he, hmass⟩

/- The budget-specific release interface packages positivity and calibration
of the radius.  The sensitivity condition remains visible at the call site. -/
theorem isApproxDP_truncatedLaplaceRelease_of_dpRadius
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (q : Dataset X n → ℝ) (hq : Measurable q) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hsens : ∀ S T : Dataset X n, Adjacent S T →
      |q S - q T| ≤ min (dpTruncatedLaplaceRadius ε δ) 1) :
    IsApproxDP
      (truncatedLaplaceRelease q hq ε (dpTruncatedLaplaceRadius ε δ)
        hε (dpTruncatedLaplaceRadius_pos hε hδ)) ε δ := by
  exact isApproxDP_truncatedLaplaceRelease_of_canonical_sensitivity q hq
    hε hδ (dpTruncatedLaplaceRadius_pos hε hδ)
    (dpTruncatedLaplaceRadius_canonical_calibration hε hδ) hsens

end FormalDP
