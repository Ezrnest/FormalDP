import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration
import FormalDP.Papers.PreciseEfficiency.Setup.DPScaleLimits
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactRisk
import FormalDP.Privacy.LinearProfileNoise
import FormalDP.PrivateStatistics.Risk.ProfileNoise
import FormalDP.Analysis.LocalInverse
import FormalDP.Statistics.Models.Categorical.Model

/-!
# Actual private bounded-moment pilots

`lem:compact-general-pilot`, with finite-alphabet localization as a special
case. The same calibrated vector release is used for privacy and its fourth
moment bound. Compact readouts are exact measurable nearest-point selections.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace FormalDP

attribute [local instance] Classical.propDecidable
variable {X : Type*} [MeasurableSpace X] {d p : ℕ}

/-- Fixed finite-moment profile noise for a vector-valued identifying moment. -/
def dpPilotMeanNoise (d : ℕ) (κ : ℝ) : FiniteDimensionalCenteredNoise d :=
  linearProfileNoise (ContinuousLinearMap.id ℝ (E d)) κ

theorem dpPilotMeanNoise_fourthMoment_ne_top (d : ℕ) (κ : ℝ) :
    (dpPilotMeanNoise d κ).fourthMoment ≠ ⊤ :=
  vectorLaplaceNoise_fourthMoment_ne_top _

/-- The unnormalized query is calibrated on every dataset. -/
def dpPilotMeanRaw (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (κ ε δ : ℝ) :
    EstimatorKernel X n d :=
  (dpPilotMeanNoise d κ).mechanism
    (fun S => ((n : ℝ) * dpCalibratedEta κ ε δ) • empiricalMean Φ n S)
    ((empiricalMean_measurable Φ n).const_smul ((n : ℝ) * dpCalibratedEta κ ε δ))

theorem dpPilotMeanRaw_isApproxDP (Φ : UnitDiameterStatistic X (E d)) (n : ℕ)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpPilotMeanRaw Φ n κ ε δ) ε δ := by
  let q := fun S : Dataset X n => ((n : ℝ) * dpCalibratedEta κ ε δ) • empiricalMean Φ n S
  have hq : Measurable q :=
    (empiricalMean_measurable Φ n).const_smul ((n : ℝ) * dpCalibratedEta κ ε δ)
  have h := isApproxDP_of_profileKernel_of_calibration
    (linearProfileKernel (ContinuousLinearMap.id ℝ (E d)) κ hκ) q hq hκ hκ1 hε hδ
  apply h
  intro S T hST
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨i, _, _⟩ := hST
    exact Fin.elim0 i
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hη := dpCalibratedEta_nonneg hκ hε hδ hκ1
  change dist (((n : ℝ) * dpCalibratedEta κ ε δ) • empiricalMean Φ n S)
    (((n : ℝ) * dpCalibratedEta κ ε δ) • empiricalMean Φ n T) ≤ _
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hη)]
  calc
    _ ≤ ((n : ℝ) * dpCalibratedEta κ ε δ) * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (empiricalMean_adjacent_sensitivity Φ hST) (by positivity)
    _ = _ := by field_simp

/-- Normalization is used only at nonzero scales; every other index has a
fixed, data-independent output. -/
def dpPilotMeanMechanism (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (κ ε δ : ℝ) :
    EstimatorKernel X n d :=
  if (n : ℝ) * dpCalibratedEta κ ε δ = 0 then
    Mechanism.deterministic (fun _ => 0) measurable_const
  else
    (dpPilotMeanRaw Φ n κ ε δ).postprocess
      (fun z => ((n : ℝ) * dpCalibratedEta κ ε δ)⁻¹ • z) (by fun_prop)

theorem dpPilotMeanMechanism_isApproxDP (Φ : UnitDiameterStatistic X (E d)) (n : ℕ)
    {κ ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (dpPilotMeanMechanism Φ n κ ε δ) ε δ := by
  unfold dpPilotMeanMechanism
  split_ifs
  · exact isApproxDP_constant 0 ε δ hε hδ
  · exact (dpPilotMeanRaw_isApproxDP Φ n hκ hκ1 hε hδ).postprocess _ _ _

theorem dpPilotMeanMechanism_eq_noisyMean
    (Φ : UnitDiameterStatistic X (E d)) (n : ℕ) (κ ε δ : ℝ)
    (hs : (n : ℝ) * dpCalibratedEta κ ε δ ≠ 0) :
    dpPilotMeanMechanism Φ n κ ε δ =
      ((dpPilotMeanNoise d κ).scaledNoise ((n : ℝ) * dpCalibratedEta κ ε δ)⁻¹).mechanism
        (empiricalMean Φ n) (empiricalMean_measurable Φ n) := by
  rw [dpPilotMeanMechanism, ite_eq_right hs, dpPilotMeanRaw,
    ← FiniteDimensionalCenteredNoise.scaledNoise_mechanism_eq_postprocess]
  congr 1
  funext S
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- The noise fourth moment is genuinely finite, and the sampling term is
uniform over all population laws. -/
theorem dpPilotMeanMechanism_fourthRisk_le
    (Φ : UnitDiameterStatistic X (E d)) (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (κ ε δ : ℝ)
    (hs : (n : ℝ) * dpCalibratedEta κ ε δ ≠ 0) :
    mechanismRisk (dpPilotMeanMechanism Φ n κ ε δ) (iidLaw P n)
      (fun z => ENNReal.ofReal (‖z - ∫ x, Φ.toFun x ∂P‖ ^ 4)) ≤
      ENNReal.ofReal (8 * (3 * (d : ℝ)^2 * (n : ℝ)⁻¹ ^ 2 +
        ((n : ℝ) * dpCalibratedEta κ ε δ)⁻¹ ^ 4 * (dpPilotMeanNoise d κ).fourthMoment.toReal)) := by
  rw [dpPilotMeanMechanism_eq_noisyMean Φ n κ ε δ hs]
  have h := (dpPilotMeanNoise d κ).empiricalMean_noise_fourthRisk_le
    ((n : ℝ) * dpCalibratedEta κ ε δ)⁻¹ P Φ hn
  have he : (dpPilotMeanNoise d κ).fourthMoment =
      ENNReal.ofReal (dpPilotMeanNoise d κ).fourthMoment.toReal :=
    (ENNReal.ofReal_toReal (dpPilotMeanNoise_fourthMoment_ne_top d κ)).symm
  rw [he] at h
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  simpa only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_ofNat] using h

/-- Exact compact nearest-mean selection gives a measurable readout with
error at most twice the inverse-Lipschitz constant times the release error. -/
theorem exists_dpPilot_readout
    (P : E p → Measure X) (Φ : UnitDiameterStatistic X (E d))
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn (fun θ => ∫ x, Φ.toFun x ∂P θ) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, Φ.toFun x ∂P θ) (∫ x, Φ.toFun x ∂P t)) :
    ∃ F : E d → K, Measurable F ∧ ∀ y (θ : K),
      dist (F y).val θ.val ≤ 2 * (L : ℝ) * ‖y - ∫ x, Φ.toFun x ∂P θ.val‖ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := hne.to_subtype
  obtain ⟨F, hF, hmin⟩ := exists_measurable_closest_mean
    (fun θ : K => ∫ x, Φ.toFun x ∂P θ.val) hc.restrict
  refine ⟨F, hF, ?_⟩
  intro y θ
  have ht := dist_triangle (∫ x, Φ.toFun x ∂P (F y).val) y (∫ x, Φ.toFun x ∂P θ.val)
  have hm := hmin y θ
  have hh := hi (F y).val (F y).property θ.val θ.property
  rw [dist_comm (∫ x, Φ.toFun x ∂P (F y).val) y] at ht
  rw [← dist_eq_norm]
  nlinarith [mul_le_mul_of_nonneg_left ht L.coe_nonneg,
    mul_le_mul_of_nonneg_left hm L.coe_nonneg]

/-- The actual fourth risk after the compact readout, before taking any
asymptotic limit. No population-dependent mechanism is selected. -/
theorem dpPilot_readout_fourthRisk_le
    (P : E p → Measure X) (Φ : UnitDiameterStatistic X (E d))
    {K : Set (E p)} (F : E d → K) (hF : Measurable F) (L : ℝ≥0)
    (herror : ∀ y (θ : K), dist (F y).val θ.val ≤
      2 * (L : ℝ) * ‖y - ∫ x, Φ.toFun x ∂P θ.val‖)
    (θ : K) [IsProbabilityMeasure (P θ.val)]
    {n : ℕ} (hn : 0 < n) (κ ε δ : ℝ)
    (hs : (n : ℝ) * dpCalibratedEta κ ε δ ≠ 0) :
    mechanismRisk ((dpPilotMeanMechanism Φ n κ ε δ).postprocess F hF) (iidLaw (P θ.val) n)
      (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)) ≤
      ENNReal.ofReal ((2*(L : ℝ))^4 * 8 * (3*(d : ℝ)^2*(n : ℝ)⁻¹^2 +
        ((n : ℝ)*dpCalibratedEta κ ε δ)⁻¹^4 * (dpPilotMeanNoise d κ).fourthMoment.toReal)) := by
  rw [mechanismRisk_postprocess _ F hF _ _ (by fun_prop)]
  have hloss (y : E d) : ENNReal.ofReal (dist (F y).val θ.val ^ 4) ≤
      ENNReal.ofReal ((2*(L : ℝ))^4) *
        ENNReal.ofReal (‖y - ∫ x, Φ.toFun x ∂P θ.val‖^4) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_pow] using pow_le_pow_left₀ dist_nonneg (herror y θ) 4
  calc
    _ ≤ mechanismRisk (dpPilotMeanMechanism Φ n κ ε δ) (iidLaw (P θ.val) n)
        (fun y => ENNReal.ofReal ((2*(L : ℝ))^4) *
          ENNReal.ofReal (‖y - ∫ x, Φ.toFun x ∂P θ.val‖^4)) :=
      lintegral_mono (fun S => lintegral_mono hloss)
    _ = ENNReal.ofReal ((2*(L : ℝ))^4) *
        mechanismRisk (dpPilotMeanMechanism Φ n κ ε δ) (iidLaw (P θ.val) n)
          (fun y => ENNReal.ofReal (‖y - ∫ x, Φ.toFun x ∂P θ.val‖^4)) :=
      mechanismRisk_const_mul _ _ _ (by fun_prop) _
    _ ≤ _ := by
      have h := mul_le_mul_right (dpPilotMeanMechanism_fourthRisk_le Φ (P θ.val) hn κ ε δ hs)
        (ENNReal.ofReal ((2*(L : ℝ))^4))
      rw [← ENNReal.ofReal_mul (show 0 ≤ (2 * (L : ℝ)) ^ 4 by positivity)] at h
      simpa only [mul_assoc] using h

/-- Calibration is comparable to the manuscript scale for any pilot block
size. Neither budget component has to be positive at every index. -/
theorem dpPilot_calibratedScale_eventually
    (m : ℕ → ℕ) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hm : Tendsto m atTop atTop)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (m n : ℝ) * dpGamma (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∀ᶠ n in atTop, 0 < m n ∧
      0 < (m n : ℝ) * dpCalibratedEta κ (ε n) (δ n) ∧
      ((m n : ℝ) * dpCalibratedEta κ (ε n) (δ n))⁻¹ ^ 4 ≤
        16 * ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4 := by
  have hτpos := hτ.eventually (eventually_gt_atTop (0 : ℝ))
  have hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) := by
    filter_upwards [hτpos] with n hn
    exact pos_of_mul_pos_right hn (Nat.cast_nonneg _)
  have hr := dpCalibrationRatio_tendsto_one_of_gamma ε δ hκ hκ1 hε hδ hγ0 hshare hγ
  filter_upwards [hm.eventually (eventually_gt_atTop (0 : ℕ)), hτpos,
    hr.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)] with n hmn hτn hrn
  have heq := dpCalibratedEta_eq_ratio_mul_gamma_of_nonneg hκ hκ1 (hε n) (hδ n)
  have hscale : (1 / 2 : ℝ) * ((m n : ℝ) * dpGamma (ε n) (δ n)) ≤
      (m n : ℝ) * dpCalibratedEta κ (ε n) (δ n) := by
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right hrn.le hτn.le]
  have hp : 0 < (1 / 2 : ℝ) * ((m n : ℝ) * dpGamma (ε n) (δ n)) := by positivity
  have hinv := one_div_le_one_div_of_le hp hscale
  have hi : ((m n : ℝ) * dpCalibratedEta κ (ε n) (δ n))⁻¹ ≤
      2 * ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹ := by
    simpa only [one_div, mul_inv_rev, inv_inv, mul_comm] using hinv
  refine ⟨hmn, hp.trans_le hscale, ?_⟩
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (hp.trans_le hscale).le) hi 4
  simpa only [mul_pow, show (2 : ℝ)^4 = 16 by norm_num] using hpow

/-- The original budgets imply eventual nonzero calibration, including both
share endpoints and arbitrary finite zero-budget prefixes. -/
theorem dpCompact_calibratedEta_eventually_ne_zero
    (ε δ : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∀ᶠ n in atTop, dpCalibratedEta κ (ε n) (δ n) ≠ 0 := by
  filter_upwards [dpPilot_calibratedScale_eventually (fun n => n) ε δ hκ hκ1 hε hδ
    tendsto_id hγ0 hτ hshare] with n hn
  intro he
  have hp := hn.2.1
  rw [he, mul_zero] at hp
  exact lt_irrefl 0 hp

/-- Fix the normalized pilot readout and moment constant before choosing any
block schedule. Every budget index and every block size use the same readout. -/
theorem exists_dpCompact_pilot_family_of_unitDiameter
    (P : E p → Measure X) (Φ : UnitDiameterStatistic X (E d))
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ))
    (hc : ContinuousOn (fun θ => ∫ x, Φ.toFun x ∂P θ) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, Φ.toFun x ∂P θ) (∫ x, Φ.toFun x ∂P t))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    Nonempty (DPCompactPilotFamily P K ε δ) := by
  obtain ⟨F, hF, herr⟩ := exists_dpPilot_readout P Φ hK hne hc L hi
  let pilot := fun n u => (dpPilotMeanMechanism Φ u κ (ε n) (δ n)).postprocess F hF
  let V := (dpPilotMeanNoise d κ).fourthMoment.toReal
  let C := (2 * (L : ℝ)) ^ 4 * 8 * (3 * (d : ℝ)^2 + 16 * V)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨⟨pilot, (fun n u => (dpPilotMeanMechanism_isApproxDP Φ u
    hκ hκ1 (hε n) (hδ n)).postprocess _ F hF), C, by dsimp [C]; positivity, ?_⟩⟩
  intro m hm hτ
  filter_upwards [dpPilot_calibratedScale_eventually m ε δ hκ hκ1 hε hδ hm hγ0 hτ hshare]
    with n hn
  apply iSup_le
  intro θ
  letI := hP θ.val θ.property
  apply (dpPilot_readout_fourthRisk_le P Φ F hF L herr θ hn.1 κ (ε n) (δ n) hn.2.1.ne').trans
  apply ENNReal.ofReal_le_ofReal
  have hnoise := mul_le_mul_of_nonneg_right hn.2.2 hV
  have hsum : 3 * (d : ℝ)^2 * (m n : ℝ)⁻¹^2 +
      ((m n : ℝ) * dpCalibratedEta κ (ε n) (δ n))⁻¹^4 * V ≤
      (3 * (d : ℝ)^2 + 16 * V) * ((m n : ℝ)⁻¹^2 +
        ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹^4) := by
    nlinarith [mul_nonneg (show 0 ≤ 3 * (d : ℝ)^2 by positivity)
      (show 0 ≤ ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹^4 by positivity),
      mul_nonneg hV (show 0 ≤ (m n : ℝ)⁻¹^2 by positivity)]
  simpa only [C, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum (show 0 ≤ (2 * (L : ℝ))^4 * 8 by positivity)

/-- The manuscript bounded identifying moment gives a single pilot program
with a common fourth-moment constant for all admissible block schedules. -/
theorem exists_dpCompact_pilot_family_of_bounded
    (P : E p → Measure X) (b : X → E d) (hb : Measurable b)
    (hbounded : ∃ B : ℝ, ∀ x, ‖b x‖ ≤ B)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ))
    (hc : ContinuousOn (fun θ => ∫ x, b x ∂P θ) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, b x ∂P θ) (∫ x, b x ∂P t))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    Nonempty (DPCompactPilotFamily P K ε δ) := by
  obtain ⟨B, hB⟩ := hbounded
  let D := 2 * |B| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : DiameterLE b D := by
    intro x y
    have hxy := norm_sub_le (b x) (b y)
    have hx := (hB x).trans (le_abs_self B)
    have hy := (hB y).trans (le_abs_self B)
    dsimp [D]
    linarith
  let Φ := statisticOfDiameter b hb hD hd
  have hmean (θ : E p) : (∫ x, Φ.toFun x ∂P θ) = D⁻¹ • ∫ x, b x ∂P θ := by
    exact integral_smul D⁻¹ b
  have hcont : ContinuousOn (fun θ => ∫ x, Φ.toFun x ∂P θ) K := by
    simp_rw [hmean]
    exact hc.const_smul D⁻¹
  let L' : ℝ≥0 := ⟨(L : ℝ) * D, mul_nonneg L.coe_nonneg hD.le⟩
  have hinv : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L' *
      dist (∫ x, Φ.toFun x ∂P θ) (∫ x, Φ.toFun x ∂P t) := by
    intro θ hθ t ht
    rw [hmean θ, hmean t, dist_eq_norm (D⁻¹ • _) (D⁻¹ • _), ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
    change dist θ t ≤ ((L : ℝ) * D) * (D⁻¹ * ‖_‖)
    have he : ((L : ℝ) * D) * (D⁻¹ *
        ‖(∫ x, b x ∂P θ) - ∫ x, b x ∂P t‖) =
        L * dist (∫ x, b x ∂P θ) (∫ x, b x ∂P t) := by
      rw [dist_eq_norm]
      field_simp
    rw [he]
    exact hi θ hθ t ht
  exact exists_dpCompact_pilot_family_of_unitDiameter P Φ hK hne hP hcont L' hinv
    ε δ hκ hκ1 hε hδ hγ0 hshare

/-- Along any admissible block schedule, the same pilot replaces every
continuous nonnegative compact benchmark uniformly in the true parameter. -/
theorem DPCompactPilotFamily.benchmark {P : E p → Measure X} {K : Set (E p)}
    {ε δ : ℕ → ℝ} (F : DPCompactPilotFamily P K ε δ)
    (hK : IsCompact K) (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hτ : Tendsto (fun n => dpTau (m n) (ε n) (δ n)) atTop atTop) :
    ∀ C : E p → ℝ, ContinuousOn C K → (∀ θ ∈ K, 0 ≤ C θ) →
      ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
        mechanismRisk (F.pilot n (m n)) (iidLaw (P θ.val) (m n))
          (fun t => ENNReal.ofReal (C t.val)) ≤ ENNReal.ofReal (C θ.val + e) := by
  letI (θ : K) : IsProbabilityMeasure (P θ.val) := hP θ.val θ.property
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let pilot := fun n => F.pilot n (m n)
  let A := F.momentConstant
  have hrisk := F.fourthMoment m hm hτ
  let μ : ℕ → K → ProbabilityMeasure K := fun n θ =>
    ⟨iidOutputLaw (pilot n) (P θ.val), inferInstance⟩
  let a : ℕ → ℝ := fun n => A * ((m n : ℝ)⁻¹ ^ 2 +
    ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)
  have hmi : Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hti : Tendsto (fun n => ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hτ
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using ((hmi.pow 2).add (hti.pow 4)).const_mul A
  have hid (n : ℕ) (θ : K) (f : K → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ t, f t ∂(μ n θ : Measure K)) =
        mechanismRisk (pilot n) (iidLaw (P θ.val) (m n)) f := by
    change (∫⁻ t, f t ∂iidOutputLaw (pilot n) (P θ.val)) = _
    rw [iidOutputLaw, Measure.lintegral_bind (pilot n).kernel.aemeasurable hf.aemeasurable]
    rfl
  have hmom : ∀ᶠ n in atTop, ∀ θ : K,
      (∫⁻ t, ENNReal.ofReal (dist t θ ^ 4) ∂(μ n θ : Measure K)) ≤ ENNReal.ofReal (a n) := by
    filter_upwards [hrisk] with n hn
    intro θ
    rw [hid n θ _ (by fun_prop)]
    exact (le_iSup (fun θ : K => mechanismRisk (pilot n)
      (iidLaw (P θ.val) (m n))
        (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) θ).trans hn
  intro C hC hC0 e he
  have hcK : Continuous (fun t : K => C t.val) := hC.restrict
  filter_upwards [lintegral_continuous_le_of_fourthMoment μ a ha hmom (fun t => C t.val)
    hcK (fun t => hC0 t.val t.property) e he] with n hn
  intro θ
  rw [← hid n θ _ hcK.measurable.ennreal_ofReal]
  exact hn θ

/-- `lem:compact-general-pilot` for a normalized identifying moment. The same
K-valued mechanism is private at every index, and its fourth risk is bounded
uniformly over K before the sample-size limit is taken. -/
theorem exists_dpCompact_pilot_of_unitDiameter
    (P : E p → Measure X) (Φ : UnitDiameterStatistic X (E d))
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ))
    (hc : ContinuousOn (fun θ => ∫ x, Φ.toFun x ∂P θ) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, Φ.toFun x ∂P θ) (∫ x, Φ.toFun x ∂P t))
    (m : ℕ → ℕ) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hm : Tendsto m atTop atTop)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (m n : ℝ) * dpGamma (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ pilot : (n : ℕ) → Mechanism X K (m n),
      (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (P θ.val) (m n))
          (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
        ENNReal.ofReal (C * ((m n : ℝ)⁻¹ ^ 2 +
          ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)) := by
  obtain ⟨F⟩ := exists_dpCompact_pilot_family_of_unitDiameter P Φ hK hne hP hc L hi ε δ hκ hκ1 hε hδ hγ0 hshare
  exact ⟨fun n => F.pilot n (m n), fun n => F.isPrivate n (m n), F.momentConstant,
    F.momentConstant_nonneg, F.fourthMoment m hm hτ⟩

/-- `lem:compact-general-pilot` for the manuscript's bounded measurable
identifying statistic. Normalization and its inverse-Lipschitz rescaling are
internal; no nonzero diameter or nonconstant statistic is assumed. Only
continuity of the mean and its Lipschitz inverse are needed from the compact
regular-model assumptions. -/
theorem exists_dpCompact_pilot_of_bounded
    (P : E p → Measure X) (b : X → E d) (hb : Measurable b)
    (hbounded : ∃ B : ℝ, ∀ x, ‖b x‖ ≤ B)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ))
    (hc : ContinuousOn (fun θ => ∫ x, b x ∂P θ) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, b x ∂P θ) (∫ x, b x ∂P t))
    (m : ℕ → ℕ) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hm : Tendsto m atTop atTop)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (m n : ℝ) * dpGamma (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ pilot : (n : ℕ) → Mechanism X K (m n),
      (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (P θ.val) (m n))
          (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
        ENNReal.ofReal (C * ((m n : ℝ)⁻¹ ^ 2 +
          ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)) := by
  obtain ⟨F⟩ := exists_dpCompact_pilot_family_of_bounded P b hb hbounded hK hne hP hc L hi ε δ hκ hκ1 hε hδ hγ0 hshare
  exact ⟨fun n => F.pilot n (m n), fun n => F.isPrivate n (m n), F.momentConstant,
    F.momentConstant_nonneg, F.fourthMoment m hm hτ⟩

/-- One actual bounded-moment pilot has both the uniform fourth-risk bound
and uniform expectation replacement for every continuous nonnegative compact
benchmark. The pilot is chosen before that benchmark. -/
theorem exists_dpCompact_pilot_of_bounded_with_constant
    (P : E p → Measure X) (b : X → E d) (hb : Measurable b)
    (hbounded : ∃ B : ℝ, ∀ x, ‖b x‖ ≤ B)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ))
    (hc : ContinuousOn (fun θ => ∫ x, b x ∂P θ) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, b x ∂P θ) (∫ x, b x ∂P t))
    (m : ℕ → ℕ) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hm : Tendsto m atTop atTop)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (m n : ℝ) * dpGamma (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ pilot : (n : ℕ) → Mechanism X K (m n),
      (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
        (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (P θ.val) (m n))
          (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
        ENNReal.ofReal (A * ((m n : ℝ)⁻¹ ^ 2 +
          ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4))) ∧
      (∀ C : E p → ℝ, ContinuousOn C K → (∀ θ ∈ K, 0 ≤ C θ) →
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (pilot n) (iidLaw (P θ.val) (m n))
            (fun t => ENNReal.ofReal (C t.val)) ≤ ENNReal.ofReal (C θ.val + e)) := by
  obtain ⟨F⟩ := exists_dpCompact_pilot_family_of_bounded P b hb hbounded hK hne hP hc L hi
    ε δ hκ hκ1 hε hδ hγ0 hshare
  exact ⟨fun n => F.pilot n (m n), fun n => F.isPrivate n (m n),
    ⟨F.momentConstant, F.momentConstant_nonneg, F.fourthMoment m hm hτ⟩,
    F.benchmark hK hP m hm hτ⟩

/-- One actual categorical pilot program and one fourth-moment constant are
fixed before every deterministic block schedule. The identifying mean is
verified from the true categorical law. -/
theorem exists_dpCompact_categorical_pilot_family
    (q : E p → CategoricalParameter d)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn (fun θ => (q θ).val) K)
    (L : ℝ≥0) (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L * dist (q θ).val (q t).val)
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    Nonempty (DPCompactPilotFamily (fun θ => categoricalLaw (q θ)) K ε δ) := by
  have hb : ∃ B : ℝ, ∀ x : Option (Fin d), ‖categoricalIndicatorVector x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun x : Option (Fin d) => ‖categoricalIndicatorVector x‖)).bddAbove
    exact ⟨B, fun x => hB (Set.mem_range_self x)⟩
  apply exists_dpCompact_pilot_family_of_bounded
    (fun θ => categoricalLaw (q θ)) categoricalIndicatorVector (measurable_of_finite _) hb hK hne
    (fun _ _ => inferInstance) _ L _ ε δ hκ hκ1 hε hδ hγ0 hshare
  · simpa only [categoricalIndicatorVector_mean] using hc
  · simpa only [categoricalIndicatorVector_mean] using hi

/-- `lem:compact-finite-pilot` in the nonbaseline coordinates of the actual
categorical law. Its identifying moment is internally verified to equal the
given probability coordinate map, rather than supplied as a moment premise. -/
theorem exists_dpCompact_categorical_pilot
    (q : E p → CategoricalParameter d)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn (fun θ => (q θ).val) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L * dist (q θ).val (q t).val)
    (m : ℕ → ℕ) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hm : Tendsto m atTop atTop)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (m n : ℝ) * dpGamma (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ pilot : (n : ℕ) → Mechanism (Option (Fin d)) K (m n),
      (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (categoricalLaw (q θ.val)) (m n))
          (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
        ENNReal.ofReal (C * ((m n : ℝ)⁻¹ ^ 2 +
          ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)) := by
  have hb : ∃ B : ℝ, ∀ a : Option (Fin d), ‖categoricalIndicatorVector a‖ ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun a : Option (Fin d) =>
      ‖categoricalIndicatorVector a‖)).bddAbove
    exact ⟨B, fun a => hB (Set.mem_range_self a)⟩
  apply exists_dpCompact_pilot_of_bounded
    (fun θ => categoricalLaw (q θ)) categoricalIndicatorVector (measurable_of_finite _) hb hK hne
    (fun _ _ => inferInstance) _ L _ m ε δ hκ hκ1 hε hδ hm hγ0 hτ hshare
  · simpa only [categoricalIndicatorVector_mean] using hc
  · simpa only [categoricalIndicatorVector_mean] using hi

/-- The same actual categorical pilot has the fourth-moment bound and permits
uniform replacement of every continuous nonnegative benchmark at its output
by the benchmark at the true parameter. The pilot is chosen before the
benchmark; no consistency or risk-limit certificate is supplied. -/
theorem exists_dpCompact_categorical_pilot_with_constant
    (q : E p → CategoricalParameter d)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn (fun θ => (q θ).val) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L * dist (q θ).val (q t).val)
    (m : ℕ → ℕ) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hm : Tendsto m atTop atTop)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (m n : ℝ) * dpGamma (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ pilot : (n : ℕ) → Mechanism (Option (Fin d)) K (m n),
      (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
      (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
        (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (categoricalLaw (q θ.val)) (m n))
          (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
        ENNReal.ofReal (A * ((m n : ℝ)⁻¹ ^ 2 +
          ((m n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4))) ∧
      (∀ C : E p → ℝ, ContinuousOn C K → (∀ θ ∈ K, 0 ≤ C θ) →
        ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
          mechanismRisk (pilot n) (iidLaw (categoricalLaw (q θ.val)) (m n))
            (fun t => ENNReal.ofReal (C t.val)) ≤ ENNReal.ofReal (C θ.val + e)) := by
  have hb : ∃ B : ℝ, ∀ a : Option (Fin d), ‖categoricalIndicatorVector a‖ ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun a : Option (Fin d) =>
      ‖categoricalIndicatorVector a‖)).bddAbove
    exact ⟨B, fun a => hB (Set.mem_range_self a)⟩
  apply exists_dpCompact_pilot_of_bounded_with_constant
    (fun θ => categoricalLaw (q θ)) categoricalIndicatorVector (measurable_of_finite _) hb hK hne
    (fun _ _ => inferInstance) _ L _ m ε δ hκ hκ1 hε hδ hm hγ0 hτ hshare
  · simpa only [categoricalIndicatorVector_mean] using hc
  · simpa only [categoricalIndicatorVector_mean] using hi

/-- An actual bounded-moment private pilot uses a negligible fraction of
records and has uniform fourth localization risk o(σ²). The deterministic
block schedule and the mechanism are constructed from the original budget. -/
theorem exists_dpCompact_pilot_negligible_of_bounded
    (P : E p → Measure X) (Φ : X → E d) (hΦ : Measurable Φ)
    (hΦbound : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ))
    (hc : ContinuousOn (fun θ => ∫ x, Φ x ∂P θ) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L * dist (∫ x, Φ x ∂P θ) (∫ x, Φ x ∂P t))
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ b : ℕ → ℕ, (∀ n, b n ≤ n) ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n => dpTau (b n) (ε n) (δ n)) atTop atTop ∧
      Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      ∃ pilot : (n : ℕ) → Mechanism X K (b n),
        (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop,
          (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (P θ.val) (b n))
            (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
              ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * e) := by
  obtain ⟨b, hble, hb, hbt, hfrac, hrate⟩ := exists_dpPilot_negligible_fourthMoment ε δ hτ
  obtain ⟨pilot, hprivate, A, hA, hmom⟩ := exists_dpCompact_pilot_of_bounded P Φ hΦ hΦbound hK hne hP hc L hi
    b ε δ hκ hκ1 hε hδ hb hγ0 hbt hshare
  refine ⟨b, hble, hb, hbt, hfrac, pilot, hprivate, ?_⟩
  intro e he
  have hlim := hrate.const_mul A
  simp only [mul_zero] at hlim
  filter_upwards [hmom, hlim.eventually (eventually_lt_nhds he),
    eventually_gt_atTop (0 : ℕ)] with n hn hen hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hs : 0 < dpSigmaSq n (ε n) (δ n) := by unfold dpSigmaSq; positivity
  apply hn.trans
  apply ENNReal.ofReal_le_ofReal
  have heq : A * (((b n : ℝ)⁻¹ ^ 2 + ((b n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) /
      dpSigmaSq n (ε n) (δ n)) =
      (A * ((b n : ℝ)⁻¹ ^ 2 + ((b n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4)) /
        dpSigmaSq n (ε n) (δ n) := by ring
  rw [heq] at hen
  simpa only [mul_comm] using (div_le_iff₀ hs).mp hen.le


/-- The actual private categorical pilot can use a vanishing fraction of the
original data while its uniform fourth risk is o(σ²). Both the block and the
mechanism are constructed; no localization rate is supplied. This is the
pilot choice in the sampling proof of compact finite-alphabet efficiency. -/
theorem exists_dpCompact_categorical_pilot_negligible
    (q : E p → CategoricalParameter d)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn (fun θ => (q θ).val) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L * dist (q θ).val (q t).val)
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ b : ℕ → ℕ, (∀ n, b n ≤ n) ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n => dpTau (b n) (ε n) (δ n)) atTop atTop ∧
      Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      ∃ pilot : (n : ℕ) → Mechanism (Option (Fin d)) K (b n),
        (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
        ∀ e > 0, ∀ᶠ n in atTop,
          (⨆ θ : K, mechanismRisk (pilot n) (iidLaw (categoricalLaw (q θ.val)) (b n))
            (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
              ENNReal.ofReal (dpSigmaSq n (ε n) (δ n) * e) := by
  have hb : ∃ B : ℝ, ∀ a : Option (Fin d), ‖categoricalIndicatorVector a‖ ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun a : Option (Fin d) =>
      ‖categoricalIndicatorVector a‖)).bddAbove
    exact ⟨B, fun a => hB (Set.mem_range_self a)⟩
  apply exists_dpCompact_pilot_negligible_of_bounded
    (fun θ => categoricalLaw (q θ)) categoricalIndicatorVector (measurable_of_finite _) hb hK hne
    (fun _ _ => inferInstance) _ L _ ε δ hκ hκ1 hε hδ hγ0 hτ hshare
  · simpa only [categoricalIndicatorVector_mean] using hc
  · simpa only [categoricalIndicatorVector_mean] using hi

set_option maxHeartbeats 1000000 in
/-- The same actual bounded-moment pilot satisfies the uniform fourth-moment
bound and both rates in `eq:compact-pilot-diagonal`. The radius and stage
index are monotone, and the pilot consumes exactly the manuscript's floor
block. Its single fourth-moment constant is chosen after the sample schedule;
no actual moment, pilot, or limiting risk is supplied as a premise.
This is the localization part of the compact construction: connection to the
same final chart release is a separate assembly obligation. -/
theorem exists_dpCompact_pilot_window_of_bounded
    (P : E p → Measure X) (Φ : X → E d) (hΦ : Measurable Φ)
    (hbounded : ∃ B : ℝ, ∀ x, ‖Φ x‖ ≤ B)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hP : ∀ θ ∈ K, IsProbabilityMeasure (P θ))
    (hc : ContinuousOn (fun θ => ∫ x, Φ x ∂P θ) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L *
      dist (∫ x, Φ x ∂P θ) (∫ x, Φ x ∂P t))
    (ε δ : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ R : ℕ → ℝ, (∀ j, 1 ≤ R j) ∧ Monotone R ∧ Tendsto R atTop atTop ∧
      Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / R j) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
        Tendsto (fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) atTop atTop ∧
        Tendsto (fun n => dpTau (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n)
          (ε n) (δ n)) atTop atTop ∧
        Tendsto (fun n => (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) / (n : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R (k n) ^ 2)
          atTop (𝓝 0) ∧
        ∃ pilot : (n : ℕ) → Mechanism X K (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n),
          (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
          (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
            (⨆ θ : K, mechanismRisk (pilot n)
              (iidLaw (P θ.val) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
              ENNReal.ofReal (A *
                ((dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ)⁻¹ ^ 2 +
                 ((dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4))) ∧
          Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)⁻¹) *
            (⨆ θ : K, mechanismRisk (pilot n)
              (iidLaw (P θ.val) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)))) atTop (𝓝 0) ∧
          (∀ C : E p → ℝ, ContinuousOn C K → (∀ θ ∈ K, 0 ≤ C θ) →
            ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
              mechanismRisk (pilot n)
                (iidLaw (P θ.val) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
                (fun t => ENNReal.ofReal (C t.val)) ≤ ENNReal.ofReal (C θ.val + e)) := by
  classical
  let G := fun j : ℕ => (2 * ((j : ℝ) + 2)) ^ 2 + (2 * ((j : ℝ) + 2)) ^ 4
  obtain ⟨R, hR, hRm, hRt, hratio, hcoef⟩ := exists_dpCompact_window_growth G (fun j => by dsimp [G]; positivity)
  obtain ⟨k, hkm, hk, _, hb, hbt, hfrac0, hwindow, henvelope⟩ :=
    exists_dpCompact_pilot_window_diagonal ε δ hτ R (fun _ => 1)
      (fun j => lt_of_lt_of_le zero_lt_one (hR j)) (fun _ => zero_le_one)
      (by simpa only [one_mul] using hcoef)
      (fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  let b := fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n
  obtain ⟨pilot, hprivate, ⟨A, hA, hmom⟩, hconstant⟩ :=
    exists_dpCompact_pilot_of_bounded_with_constant P Φ hΦ hbounded hK hne hP hc L hi b
      ε δ hκ hκ1 hε hδ hb hγ0 hbt hshare
  refine ⟨R, hR, hRm, hRt, hratio, k, hkm, hk, hb, hbt, hfrac0, hwindow,
    pilot, hprivate, ⟨A, hA, hmom⟩, ?_, hconstant⟩
  have he0 : Tendsto (fun n => A *
      ((b n : ℝ)⁻¹ ^ 2 + ((b n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) /
      (dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)) atTop (𝓝 0) := by
    simpa only [one_mul, mul_zero, mul_div_assoc] using henvelope.const_mul A
  have he : Tendsto (fun n => ENNReal.ofReal (A *
      ((b n : ℝ)⁻¹ ^ 2 + ((b n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4) /
      (dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp he0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [hmom] with n hn
  apply (mul_le_mul' le_rfl hn).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [div_eq_mul_inv, mul_comm]


/-- The actual categorical pilot, original privacy budgets and common window
jointly satisfy `eq:compact-pilot-block-choice`, `eq:compact-pilot-diagonal`
and `eq:compact-pilot-fourth-moment`. The supremum over the whole compact set
is taken before the limit. The same pilot also replaces every continuous
nonnegative benchmark in expectation, uniformly over the true parameter. -/
theorem exists_dpCompact_categorical_pilot_window
    (q : E p → CategoricalParameter d)
    {K : Set (E p)} (hK : IsCompact K) (hne : K.Nonempty)
    (hc : ContinuousOn (fun θ => (q θ).val) K)
    (L : ℝ≥0)
    (hi : ∀ θ ∈ K, ∀ t ∈ K, dist θ t ≤ L * dist (q θ).val (q t).val)
    (ε δ : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ R : ℕ → ℝ, (∀ j, 1 ≤ R j) ∧ Monotone R ∧ Tendsto R atTop atTop ∧
      Tendsto (fun j : ℕ => ((j : ℝ) + 2) ^ 2 / R j) atTop (𝓝 0) ∧
      ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
        Tendsto (fun n => dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n) atTop atTop ∧
        Tendsto (fun n => dpTau (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n)
          (ε n) (δ n)) atTop atTop ∧
        Tendsto (fun n => (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) / (n : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n)) * R (k n) ^ 2)
          atTop (𝓝 0) ∧
        ∃ pilot : (n : ℕ) → Mechanism (Option (Fin d)) K (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n),
          (∀ n, IsApproxDP (pilot n) (ε n) (δ n)) ∧
          (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
            (⨆ θ : K, mechanismRisk (pilot n)
              (iidLaw (categoricalLaw (q θ.val)) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4))) ≤
              ENNReal.ofReal (A *
                ((dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ)⁻¹ ^ 2 +
                 ((dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n : ℝ) * dpGamma (ε n) (δ n))⁻¹ ^ 4))) ∧
          Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n) ^ 2 * R (k n) ^ 2)⁻¹) *
            (⨆ θ : K, mechanismRisk (pilot n)
              (iidLaw (categoricalLaw (q θ.val)) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
              (fun t => ENNReal.ofReal (dist t.val θ.val ^ 4)))) atTop (𝓝 0) ∧
          (∀ C : E p → ℝ, ContinuousOn C K → (∀ θ ∈ K, 0 ≤ C θ) →
            ∀ e > 0, ∀ᶠ n in atTop, ∀ θ : K,
              mechanismRisk (pilot n)
                (iidLaw (categoricalLaw (q θ.val)) (dpPilotBlock (1 - 1 / ((k n : ℝ) + 2)) n))
                (fun t => ENNReal.ofReal (C t.val)) ≤ ENNReal.ofReal (C θ.val + e)) := by
  have hb : ∃ B : ℝ, ∀ x : Option (Fin d), ‖categoricalIndicatorVector x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range (fun x : Option (Fin d) => ‖categoricalIndicatorVector x‖)).bddAbove
    exact ⟨B, fun x => hB (Set.mem_range_self x)⟩
  apply exists_dpCompact_pilot_window_of_bounded
    (fun θ => categoricalLaw (q θ)) categoricalIndicatorVector (measurable_of_finite _) hb hK hne
    (fun _ _ => inferInstance) _ L _ ε δ hκ hκ1 hε hδ hγ0 hτ hshare
  · simpa only [categoricalIndicatorVector_mean] using hc
  · simpa only [categoricalIndicatorVector_mean] using hi


end FormalDP
