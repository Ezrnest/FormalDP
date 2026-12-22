import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceProfile
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceRisk
import FormalDP.PrivateStatistics.Histogram
import FormalDP.PrivateStatistics.Risk.ApproximateDPTruncatedLaplace
import FormalDP.PrivateStatistics.Risk.ProfileNoise

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / TruncatedLaplaceProfileRisk

This file assembles the two finite-sample obligations for a calibrated
truncated-Laplace profile release: the event-wise approximate-DP certificate
and the actual squared-error risk bound.  The numerical calibration, query
sensitivity, and uniform query-error hypotheses remain explicit.  In
particular, this is a finite-sample interface and does not assert an
asymptotic attainment result.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- A calibrated truncated-Laplace profile release is private and has the
usual finite risk bound whenever the query has the displayed profile
sensitivity and uniform error bound.  The equality between the profile
wrapper and the ordinary release is used only on the risk side, so existing
noise-moment identities remain applicable. -/
theorem isApproxDP_truncatedLaplaceProfileRelease_with_query_error
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (θ κ L ε δ R : ℝ)
    (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1))
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ)
    (hR : 0 ≤ R)
    (hbound : ∀ S : Dataset X n, |q S - θ| ≤ R) :
    IsApproxDP
        ((truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal).mechanism
          q hq) ε δ ∧
      mechanismRisk
          ((truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal).mechanism
            q hq) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤
        ENNReal.ofReal
          (R ^ 2 +
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L)) := by
  constructor
  · exact isApproxDP_truncatedLaplaceProfileRelease_of_calibration
      q hq hκ hκlt hL hε hδ hcal hSens
  · rw [truncatedLaplaceProfileRelease_eq_truncatedLaplaceRelease
      q hq hκ hκlt hL hcal]
    exact mechanismRisk_truncatedLaplaceRelease_le_of_query_error
      P q hq θ κ L R hκ hL hR hbound

/- The canonical profile radius is a profile-side choice.  This specialization
   makes its use with the finite-budget sensitivity `dpCalibratedEta` explicit,
   while leaving the finite `(ε,δ)` truncated-Laplace radius separate. -/
theorem isApproxDP_truncatedLaplaceProfileRelease_with_query_error_of_profileRadius
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (θ κ ε δ R : ℝ)
    (hκ : 0 < κ) (hκlt : κ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ)
    (hR : 0 ≤ R)
    (hbound : ∀ S : Dataset X n, |q S - θ| ≤ R) :
    IsApproxDP
        ((truncatedLaplaceProfileKernel_of_profileRadius hκ hκlt).mechanism
          q hq) ε δ ∧
      mechanismRisk
          ((truncatedLaplaceProfileKernel_of_profileRadius hκ hκlt).mechanism
            q hq) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤
        ENNReal.ofReal
          (R ^ 2 +
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ
              (truncatedLaplaceProfileRadius κ))) := by
  exact isApproxDP_truncatedLaplaceProfileRelease_with_query_error
    P q hq θ κ (truncatedLaplaceProfileRadius κ) ε δ R
    hκ hκlt (truncatedLaplaceProfileRadius_pos hκ hκlt)
    hε hδ (truncatedLaplaceProfileRadius_calibration_le hκ hκlt)
    hSens hR hbound

/- The smaller interior radius used by the scalar profile construction also
   has a complete profile certificate: the middle displacement range is
   handled inside `truncatedLaplaceProfileKernel_of_interior_radius`.  This
   wrapper keeps the corresponding finite risk bound explicit. -/
theorem isApproxDP_truncatedLaplaceInteriorProfileRelease_with_query_error
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (θ κ ε δ R : ℝ)
    (hκ : 0 < κ) (hκlt : κ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ)
    (hR : 0 ≤ R)
    (hbound : ∀ S : Dataset X n, |q S - θ| ≤ R) :
    IsApproxDP
        ((truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt).mechanism
          q hq) ε δ ∧
      mechanismRisk
          ((truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt).mechanism
            q hq) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤
        ENNReal.ofReal
          (R ^ 2 +
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ
              (Real.log (1 + κ / (2 * (1 - κ))) / κ))) := by
  let L : ℝ := Real.log (1 + κ / (2 * (1 - κ))) / κ
  have hL : 0 < L := by
    dsimp [L]
    have hden : 0 < 2 * (1 - κ) := by linarith
    have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
    have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
      Real.log_pos (by linarith)
    exact div_pos hlog hκ
  have hdp : IsApproxDP
      ((truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt).mechanism
        q hq) ε δ := by
    exact isApproxDP_of_profileKernel_of_calibration
      (truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt)
      q hq hκ.le hκlt.le hε hδ hSens
  have hrisk : mechanismRisk
      ((truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt).mechanism
        q hq) P (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤
      ENNReal.ofReal (R ^ 2 +
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L)) := by
    change mechanismRisk (truncatedLaplaceRelease q hq κ L hκ hL) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤ _
    exact mechanismRisk_truncatedLaplaceRelease_le_of_query_error
      P q hq θ κ L R hκ hL hR hbound
  simpa [L] using And.intro hdp hrisk

/- The ordinary finite-budget radius can also be used by the profile wrapper,
   but only when it dominates the profile-side radius.  The dominance is kept
   as an explicit hypothesis because the two radius conventions have distinct
   normalizations. -/
theorem dpTruncatedLaplaceRadius_profile_calibration_of_radius_dominates
    {κ ε δ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1)
    (hRadius : truncatedLaplaceProfileRadius κ ≤
      dpTruncatedLaplaceRadius ε δ) :
    κ ≤ (1 - κ) *
      (Real.exp (κ * dpTruncatedLaplaceRadius ε δ) - 1) := by
  exact truncatedLaplaceProfile_calibration_of_radius_ge hκ hκlt hRadius

theorem isApproxDP_truncatedLaplaceProfileRelease_with_query_error_of_dpRadius
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (θ κ ε δ R : ℝ)
    (hκ : 0 < κ) (hκlt : κ < 1)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hRadius : truncatedLaplaceProfileRadius κ ≤
      dpTruncatedLaplaceRadius ε δ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ)
    (hR : 0 ≤ R)
    (hbound : ∀ S : Dataset X n, |q S - θ| ≤ R) :
    IsApproxDP
        ((truncatedLaplaceProfileKernel_of_calibration hκ hκlt
          (dpTruncatedLaplaceRadius_pos hε hδ)
          (dpTruncatedLaplaceRadius_profile_calibration_of_radius_dominates
            hκ hκlt hRadius)).mechanism q hq) ε δ ∧
      mechanismRisk
          ((truncatedLaplaceProfileKernel_of_calibration hκ hκlt
            (dpTruncatedLaplaceRadius_pos hε hδ)
            (dpTruncatedLaplaceRadius_profile_calibration_of_radius_dominates
              hκ hκlt hRadius)).mechanism q hq) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤
        ENNReal.ofReal
          (R ^ 2 +
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ
              (dpTruncatedLaplaceRadius ε δ))) := by
  exact isApproxDP_truncatedLaplaceProfileRelease_with_query_error
    P q hq θ κ (dpTruncatedLaplaceRadius ε δ) ε δ R
    hκ hκlt (dpTruncatedLaplaceRadius_pos hε hδ) hε.le hδ.le
    (dpTruncatedLaplaceRadius_profile_calibration_of_radius_dominates
      hκ hκlt hRadius) hSens hR hbound

/-- The preceding assembly specializes to one finite-alphabet histogram
coordinate.  The replacement sensitivity is at most one, while the profile
budget still records explicitly that this unit displacement fits inside the
calibrated sensitivity radius. -/
theorem isApproxDP_categoricalCountProfileTruncatedLaplaceRelease_with_query_error
    {d : ℕ} (j : Fin d)
    (P : Measure (Dataset (Option (Fin d)) n)) [IsProbabilityMeasure P]
    (θ κ L ε δ R : ℝ)
    (hκ : 0 < κ) (hκlt : κ < 1) (hL : 0 < L)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hcal : κ ≤ (1 - κ) * (Real.exp (κ * L) - 1))
    (hη : 1 ≤ dpCalibratedEta κ ε δ)
    (hR : 0 ≤ R)
    (hbound : ∀ S : Dataset (Option (Fin d)) n,
      |categoricalCountCoordinate j S - θ| ≤ R) :
    IsApproxDP
        ((truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal).mechanism
          (categoricalCountCoordinate (n := n) j)
          (categoricalCountCoordinate_measurable (n := n) j)) ε δ ∧
      mechanismRisk
          ((truncatedLaplaceProfileKernel_of_calibration hκ hκlt hL hcal).mechanism
            (categoricalCountCoordinate (n := n) j)
            (categoricalCountCoordinate_measurable (n := n) j)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2)) ≤
        ENNReal.ofReal
          (R ^ 2 +
            (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L)) := by
  apply isApproxDP_truncatedLaplaceProfileRelease_with_query_error
    (X := Option (Fin d)) (n := n) P
    (categoricalCountCoordinate (n := n) j)
    (categoricalCountCoordinate_measurable (n := n) j)
    θ κ L ε δ R hκ hκlt hL hε hδ hcal
  · intro S T hST
    exact (by
      simpa [Real.dist_eq] using
        (categoricalCountCoordinate_adjacent_sensitivity j hST).trans hη)
  · exact hR
  · exact hbound

/-! ## The transported one-dimensional Euclidean candidate -/

/- The E1 transport is the finite-dimensional representation used by the
   profile lower-bound interfaces.  This theorem puts its privacy certificate
   and its actual finite risk bound behind one call, while retaining the
   geometric query-error hypothesis explicitly. -/
theorem isApproxDP_truncatedLaplaceProfileKernelE1_mechanism_with_query_error
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E 1) (hq : Measurable q)
    (a : E 1) (κ ε δ R : ℝ)
    (hκ : 0 < κ) (hκlt : κ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ)
    (hR : 0 ≤ R)
    (hbound : ∀ S : Dataset X n, ‖q S - a‖ ≤ R) :
    IsApproxDP
        ((truncatedLaplaceProfileKernelE1 hκ hκlt).mechanism q hq) ε δ ∧
      mechanismRisk
          ((truncatedLaplaceProfileKernelE1 hκ hκlt).mechanism q hq) P
          (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) ≤
        ENNReal.ofReal
          (R ^ 2 +
            (truncatedLaplaceProfileNoise κ
              (truncatedLaplaceProfileRadius κ) hκ
              (truncatedLaplaceProfileRadius_pos hκ hκlt)).secondMoment) := by
  let K := truncatedLaplaceProfileKernelE1 hκ hκlt
  let N := truncatedLaplaceProfileNoise κ
    (truncatedLaplaceProfileRadius κ) hκ
    (truncatedLaplaceProfileRadius_pos hκ hκlt)
  have hdp : IsApproxDP (K.mechanism q hq) ε δ := by
    exact isApproxDP_of_profileKernel_of_calibration
      K q hq hκ.le hκlt.le hε hδ hSens
  have hRiskEq : mechanismRisk (K.mechanism q hq) P
      (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      profileRisk K (P.map q)
        (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) := by
    exact ProfileKernel.mechanismRisk_eq_profileRisk_map K q hq P
      (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) (by fun_prop)
  have hRiskExact : profileRisk K (P.map q)
      (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal N.secondMoment := by
    simpa [K, N] using
      (FiniteDimensionalCenteredNoise.truncatedLaplaceProfileKernelE1_profileRisk_additive
        (n := n) hκ hκlt P q hq a)
  have hquery : (∫⁻ S : Dataset X n,
      ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) ≤ ENNReal.ofReal (R ^ 2) := by
    calc
      (∫⁻ S : Dataset X n, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) ≤
          ∫⁻ _ : Dataset X n, ENNReal.ofReal (R ^ 2) ∂P := by
        apply lintegral_mono
        intro S
        apply ENNReal.ofReal_le_ofReal
        have hnorm : ‖a - q S‖ ≤ R := by
          simpa [norm_sub_rev] using hbound S
        nlinarith [norm_nonneg (a - q S), sq_nonneg ‖a - q S‖,
          sq_nonneg R]
      _ = ENNReal.ofReal (R ^ 2) := by simp
  constructor
  · exact hdp
  · rw [hRiskEq, hRiskExact]
    calc
      (∫⁻ S : Dataset X n, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
          ENNReal.ofReal N.secondMoment ≤
          ENNReal.ofReal (R ^ 2) + ENNReal.ofReal N.secondMoment :=
        add_le_add_left hquery _
      _ = ENNReal.ofReal (R ^ 2 + N.secondMoment) := by
        rw [ENNReal.ofReal_add]
        · positivity
        · exact N.secondMoment_nonneg

/- The smaller interior-radius E1 candidate has the same finite privacy/risk
   assembly, with its distinct noise moment kept explicit. -/
theorem isApproxDP_truncatedLaplaceInteriorProfileKernelE1_mechanism_with_query_error
    {X : Type*} [MeasurableSpace X] {n : ℕ}
    (P : Measure (Dataset X n)) [IsProbabilityMeasure P]
    (q : Dataset X n → E 1) (hq : Measurable q)
    (a : E 1) (κ ε δ R : ℝ)
    (hκ : 0 < κ) (hκlt : κ < 1)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ)
    (hR : 0 ≤ R)
    (hbound : ∀ S : Dataset X n, ‖q S - a‖ ≤ R) :
    IsApproxDP
        ((truncatedLaplaceInteriorProfileKernelE1 hκ hκlt).mechanism q hq) ε δ ∧
      mechanismRisk
          ((truncatedLaplaceInteriorProfileKernelE1 hκ hκlt).mechanism q hq) P
          (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) ≤
        ENNReal.ofReal
          (R ^ 2 +
            (truncatedLaplaceProfileNoise κ
              (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ
              (by
                have hden : 0 < 2 * (1 - κ) := by linarith
                have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
                have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
                  Real.log_pos (by linarith)
                exact div_pos hlog hκ)).secondMoment) := by
  let K := truncatedLaplaceInteriorProfileKernelE1 hκ hκlt
  let N := truncatedLaplaceProfileNoise κ
    (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ
    (by
      have hden : 0 < 2 * (1 - κ) := by linarith
      have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
      have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) :=
        Real.log_pos (by linarith)
      exact div_pos hlog hκ)
  have hdp : IsApproxDP (K.mechanism q hq) ε δ := by
    exact isApproxDP_of_profileKernel_of_calibration
      K q hq hκ.le hκlt.le hε hδ hSens
  have hRiskEq : mechanismRisk (K.mechanism q hq) P
      (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      profileRisk K (P.map q)
        (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) := by
    exact ProfileKernel.mechanismRisk_eq_profileRisk_map K q hq P
      (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) (by fun_prop)
  have hRiskExact : profileRisk K (P.map q)
      (fun z : E 1 => ENNReal.ofReal (‖z - a‖ ^ 2)) =
      (∫⁻ S, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
        ENNReal.ofReal N.secondMoment := by
    simpa [K, N] using
      (FiniteDimensionalCenteredNoise.truncatedLaplaceInteriorProfileKernelE1_profileRisk_additive
        (n := n) hκ hκlt P q hq a)
  have hquery : (∫⁻ S : Dataset X n,
      ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) ≤ ENNReal.ofReal (R ^ 2) := by
    calc
      (∫⁻ S : Dataset X n, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) ≤
          ∫⁻ _ : Dataset X n, ENNReal.ofReal (R ^ 2) ∂P := by
        apply lintegral_mono
        intro S
        apply ENNReal.ofReal_le_ofReal
        have hnorm : ‖a - q S‖ ≤ R := by
          simpa [norm_sub_rev] using hbound S
        nlinarith [norm_nonneg (a - q S), sq_nonneg ‖a - q S‖,
          sq_nonneg R]
      _ = ENNReal.ofReal (R ^ 2) := by simp
  constructor
  · exact hdp
  · rw [hRiskEq, hRiskExact]
    calc
      (∫⁻ S : Dataset X n, ENNReal.ofReal (‖a - q S‖ ^ 2) ∂P) +
          ENNReal.ofReal N.secondMoment ≤
          ENNReal.ofReal (R ^ 2) + ENNReal.ofReal N.secondMoment :=
        add_le_add_left hquery _
      _ = ENNReal.ofReal (R ^ 2 + N.secondMoment) := by
        rw [ENNReal.ofReal_add]
        · positivity
        · exact N.secondMoment_nonneg

end FormalDP
end
