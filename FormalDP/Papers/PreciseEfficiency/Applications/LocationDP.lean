import FormalDP.Papers.PreciseEfficiency.Applications.ScalarDP
import FormalDP.Statistics.Models.LaplaceLocation
import FormalDP.Statistics.Models.LogisticLocation
import FormalDP.Statistics.Models.UnimodalLocation
import FormalDP.Statistics.DensityModels.CentralL1FromDQM
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.ProjectivePartition


/-!
# One-dimensional location models under approximate DP

Source: the one-dimensional sensitivity reduction and
`tab:privacy-example-catalogue`.
The actual Laplace and logistic DQM models give their half-L1 mode-density
norms, sharp target constants, and same-sequence local privacy-regime
attainment. The general absolutely continuous unimodal location result uses
the manuscript's inherited central L1 regularity, identifies the actual
score norm without an extra score certificate, and preserves density zeros.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal Topology
namespace FormalDP

def laplaceDPCentral (θ₀ : E 1) (b : ℝ) (hb : 0 < b) :
    CentralL1DensityModel (volume : Measure ℝ) (Set.univ : Set (E 1)) :=
  (laplaceLocationDQM b hb).toCentralL1 ⟨θ₀, Set.mem_univ _⟩

def logisticDPCentral (θ₀ : E 1) (s : ℝ) (hs : 0 < s) :
    CentralL1DensityModel (volume : Measure ℝ) (Set.univ : Set (E 1)) :=
  (logisticLocationDQM s hs).toCentralL1 ⟨θ₀, Set.mem_univ _⟩

/-- The bias printed in DP supplement S7 for the prescribed half-sign release. -/
def laplaceDPHalfSignBias (b t : ℝ) : ℝ :=
  b * Real.sign t * (1 - Real.exp (-|t| / b)) - t

/-- The unnumbered expansion in DP supplement S7, on both sides of the cusp:
the quadratic term is `-t |t|/(2b)` and the remainder is `O(|t|³)`. -/
theorem laplaceDPHalfSignBias_taylor {b : ℝ} (hb : 0 < b) :
    (fun t : ℝ => laplaceDPHalfSignBias b t + t * |t| / (2 * b))
      =O[𝓝 0] (fun t => |t| ^ 3) := by
  open Asymptotics in
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := ℝ)).isBigO_sub_partialSum_pow 3
  simp only [FormalMultilinearSeries.partialSum, NormedSpace.expSeries_apply_eq_div,
    zero_add, ← Real.exp_eq_exp_ℝ] at h
  norm_num [Finset.sum_range_succ] at h
  have ht : Tendsto (fun t : ℝ => -|t| / b) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.neg.div_const b)
  have hc := h.comp_tendsto ht
  have hr : (fun t : ℝ => Real.exp (-|t| / b) - (1 - |t| / b + (|t| / b)^2 / 2))
      =O[𝓝 0] (fun t => |t| ^ 3) := by
    have hs : (fun t : ℝ => |-|t| / b| ^ 3) =O[𝓝 0] (fun t => |t| ^ 3) := by
      apply Asymptotics.IsBigO.of_bound ((|b| ^ 3)⁻¹)
      exact Eventually.of_forall fun t => by
        simp [Real.norm_eq_abs, abs_abs, abs_neg, abs_mul, abs_inv,
          div_eq_mul_inv, mul_pow, inv_pow]
        ring_nf
        exact le_rfl
    convert! hc.trans hs using 1
    funext t
    dsimp only [Function.comp_def]
    ring
  have hsign : (fun t : ℝ => Real.sign t) =O[𝓝 0] (fun _ => (1 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall fun t => by
      rcases Real.sign_apply_eq t with ht | ht | ht <;> norm_num [ht]
  have hh := (hr.mul hsign).const_mul_left (-b)
  simp only [mul_one] at hh
  convert! hh using 1
  funext t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [laplaceDPHalfSignBias, abs_of_neg ht, Real.sign_of_neg ht]
    field_simp
    ring
  · simp [laplaceDPHalfSignBias]
  · simp only [laplaceDPHalfSignBias, abs_of_pos ht, Real.sign_of_pos ht]
    field_simp
    ring

/-- The same half-sign bias has a quadratic remainder despite the density cusp. -/
theorem laplaceDPHalfSignBias_quadratic {b : ℝ} (hb : 0 < b) :
    laplaceDPHalfSignBias b =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
  have hp : (fun t : ℝ => |t| ^ 3) =O[𝓝 0] (fun t => t ^ 2) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [continuous_abs.continuousAt (x := (0 : ℝ)) |>.eventually_lt_const
      (show |(0 : ℝ)| < 1 by norm_num)] with t ht
    simp only [Real.norm_eq_abs, abs_pow, abs_abs, one_mul]
    nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hq : (fun t : ℝ => t * |t| / (2 * b)) =O[𝓝 0] (fun t => t ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (|(2 * b)⁻¹|)
    exact Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_abs, abs_pow]
      exact le_of_eq (by ring)
  have h := ((laplaceDPHalfSignBias_taylor hb).trans hp).sub hq
  simpa only [add_sub_cancel_right] using h

theorem laplaceDPCentral_law (θ₀ : E 1) {b : ℝ} (hb : 0 < b) (θ : Set.univ (α := E 1)) :
    (laplaceDPCentral θ₀ b hb).modelLaw θ = laplaceLocationLaw (θ.val 0) b :=
  laplaceLocationDQM_law θ hb

theorem logisticDPCentral_law (θ₀ : E 1) {s : ℝ} (hs : 0 < s) (θ : Set.univ (α := E 1)) :
    (logisticDPCentral θ₀ s hs).modelLaw θ = logisticLocationLaw (θ.val 0) s :=
  logisticLocationDQM_law θ hs

theorem laplaceDPCentral_identifiable (θ₀ : E 1) {b : ℝ} (hb : 0 < b) :
    Function.Injective (dpAmbientScoreMap (laplaceDPCentral θ₀ b hb).centerLaw
      (laplaceDPCentral θ₀ b hb).score
      ((laplaceDPCentral θ₀ b hb).score_integrable.integrable (by norm_num))
      (laplaceDPCentral θ₀ b hb).score_centered) := by
  exact dpAmbientScoreMap_injective_of_fisher_pos _
    ((laplaceLocationDQM b hb).score ⟨θ₀, Set.mem_univ _⟩)
    ((operatorMatrix_posDef_iff _).mp (laplaceLocationDQM_fisher_posDef _ hb))

theorem logisticDPCentral_identifiable (θ₀ : E 1) {s : ℝ} (hs : 0 < s) :
    Function.Injective (dpAmbientScoreMap (logisticDPCentral θ₀ s hs).centerLaw
      (logisticDPCentral θ₀ s hs).score
      ((logisticDPCentral θ₀ s hs).score_integrable.integrable (by norm_num))
      (logisticDPCentral θ₀ s hs).score_centered) := by
  exact dpAmbientScoreMap_injective_of_fisher_pos _
    ((logisticLocationDQM s hs).score ⟨θ₀, Set.mem_univ _⟩)
    ((operatorMatrix_posDef_iff _).mp (logisticLocationDQM_fisher_posDef _ hs))

/-- The actual half-L1 location score norm at the unit direction is the mode density. -/
theorem laplaceDPCentral_unit_score_norm (θ₀ : E 1) {b : ℝ} (hb : 0 < b) :
    ‖(laplaceDPCentral θ₀ b hb).scoreHalfTangentCoordinate (scalarE1 1)‖ = 1 / (2 * b) := by
  rw [CentralL1DensityModel.scoreHalfTangentCoordinate_norm]
  change (∫ x, |⟪(laplaceLocationScore (θ₀ 0) b hb).toFun x, scalarE1 1⟫|
    ∂volume.withDensity (fun x => (laplaceLocationDensity (θ₀ 0) b hb x : ℝ≥0∞))) / 2 = _
  rw [laplaceLocationDensity_law _ hb]
  have he (x : ℝ) : |⟪(laplaceLocationScore (θ₀ 0) b hb).toFun x, scalarE1 1⟫| = b⁻¹ := by
    by_cases hx : θ₀ 0 ≤ x <;>
      simp [laplaceLocationScore, scalarE1, inner_smul_left,
        laplaceLocationScoreValue, hx, abs_of_pos (inv_pos.mpr hb)]
  simp_rw [he]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- The actual logistic score gives `q₀(1)=1/(4s)`. -/
theorem logisticDPCentral_unit_score_norm (θ₀ : E 1) {s : ℝ} (hs : 0 < s) :
    ‖(logisticDPCentral θ₀ s hs).scoreHalfTangentCoordinate (scalarE1 1)‖ = 1 / (4 * s) := by
  rw [CentralL1DensityModel.scoreHalfTangentCoordinate_norm]
  change (∫ x, |⟪(logisticLocationScore (θ₀ 0) s hs).toFun x, scalarE1 1⟫|
    ∂volume.withDensity (fun x => (logisticLocationDensity (θ₀ 0) s hs x : ℝ≥0∞))) / 2 = _
  rw [logisticLocationDensity_law _ hs]
  have he (x : ℝ) : |⟪(logisticLocationScore (θ₀ 0) s hs).toFun x, scalarE1 1⟫| =
      ‖(logisticLocationScore (θ₀ 0) s hs).toFun x‖ := by
    simp [logisticLocationScore, scalarE1, norm_smul, Real.norm_eq_abs,
      inner_smul_left]
  simp_rw [he]
  rw [logisticLocationScore_normMean _ hs]
  ring

/-- One-dimensional target sensitivities, in the original location units. -/
theorem laplaceDPCentral_sensitivity (θ₀ : E 1) {b : ℝ} (hb : 0 < b)
    (a : E 1 →L[ℝ] ℝ) :
    (laplaceDPCentral θ₀ b hb).scalarDPSensitivity a = 2 * b * |a (scalarE1 1)| := by
  rw [CentralL1DensityModel.scalarDPSensitivity_oneDimensional _
    (laplaceDPCentral_identifiable θ₀ hb), laplaceDPCentral_unit_score_norm]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_one, mul_one]
  ring

/-- The displayed half-sign bias is the bias of the actual finite-budget
scalar release, rather than an externally supplied remainder. -/
theorem laplaceDPHalfSign_query_bias (θ₀ θ : E 1) {b : ℝ} (hb : 0 < b) :
    (laplaceDPCentral θ₀ b hb).scalarDPQueryBias
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (fun v => v 0)
      (fun x => halfSign (x - θ₀ 0)) θ = laplaceDPHalfSignBias b (θ 0 - θ₀ 0) := by
  rw [CentralL1DensityModel.scalarDPQueryBias, laplaceDPCentral_sensitivity]
  have ha : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (scalarE1 1) = 1 := by
    simp [EuclideanSpace.proj, scalarE1, EuclideanSpace.basisFun_apply]
  rw [ha, abs_one, mul_one]
  change 2 * b * ((∫ x, halfSign (x - θ₀ 0) ∂volume.withDensity
      (fun x => (laplaceLocationDensity (θ 0) b hb x : ℝ≥0∞))) -
      ∫ x, halfSign (x - θ₀ 0) ∂volume.withDensity
        (fun x => (laplaceLocationDensity (θ₀ 0) b hb x : ℝ≥0∞))) -
      (θ 0 - θ₀ 0) = _
  rw [laplaceLocationDensity_law _ hb, laplaceLocationDensity_law _ hb]
  have hm : (∫ x, halfSign (x - θ₀ 0) ∂laplaceLocationLaw (θ 0) b) =
      Real.sign (θ 0 - θ₀ 0) * (1 - Real.exp (-|θ 0 - θ₀ 0| / b)) / 2 := by
    convert laplaceLocation_halfSign_mean (θ₀ 0) (θ 0 - θ₀ 0) hb using 1
    congr 1
    ring
  have h0 : (∫ x, halfSign (x - θ₀ 0) ∂laplaceLocationLaw (θ₀ 0) b) = 0 := by
    simpa using laplaceLocation_halfSign_mean (θ₀ 0) 0 hb
  rw [hm, h0]
  dsimp [laplaceDPHalfSignBias]
  ring

/-- DP supplement S7: the actual prescribed query has a quadratic remainder
in the original one-dimensional parameter norm. -/
theorem laplaceDPHalfSign_query_quadratic (θ₀ : E 1) {b : ℝ} (hb : 0 < b) :
    (fun t : E 1 => (laplaceDPCentral θ₀ b hb).scalarDPQueryBias
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (fun v => v 0)
      (fun x => halfSign (x - θ₀ 0)) (θ₀ + t))
      =O[𝓝 0] (fun t => ‖t‖ ^ 2) := by
  have ht : Tendsto (fun t : E 1 => t 0) (𝓝 0) (𝓝 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto 0
  have h := (laplaceDPHalfSignBias_quadratic hb).comp_tendsto ht
  have hn (t : E 1) : ‖t‖ ^ 2 = (t 0) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  simpa only [Function.comp_def, laplaceDPHalfSign_query_bias,
    PiLp.add_apply, add_sub_cancel_left, hn] using h

theorem logisticDPCentral_sensitivity (θ₀ : E 1) {s : ℝ} (hs : 0 < s)
    (a : E 1 →L[ℝ] ℝ) :
    (logisticDPCentral θ₀ s hs).scalarDPSensitivity a = 4 * s * |a (scalarE1 1)| := by
  rw [CentralL1DensityModel.scalarDPSensitivity_oneDimensional _
    (logisticDPCentral_identifiable θ₀ hs), logisticDPCentral_unit_score_norm]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_one, mul_one]
  ring

/-- `tab:privacy-example-catalogue`, Laplace row and arbitrary scalar target derivative. -/
theorem laplaceDP_constant (θ₀ : E 1) {b : ℝ} (hb : 0 < b)
    (a : E 1 →L[ℝ] ℝ) (κ : ℝ) :
    (laplaceDPCentral θ₀ b hb).scalarDPSensitivity a ^ 2 * scalarProfileMoment κ =
      4 * b ^ 2 * (a (scalarE1 1)) ^ 2 * scalarProfileMoment κ := by
  rw [laplaceDPCentral_sensitivity, mul_pow, mul_pow, sq_abs]
  ring

/-- `tab:privacy-example-catalogue`, logistic row and arbitrary scalar target derivative. -/
theorem logisticDP_constant (θ₀ : E 1) {s : ℝ} (hs : 0 < s)
    (a : E 1 →L[ℝ] ℝ) (κ : ℝ) :
    (logisticDPCentral θ₀ s hs).scalarDPSensitivity a ^ 2 * scalarProfileMoment κ =
      16 * s ^ 2 * (a (scalarE1 1)) ^ 2 * scalarProfileMoment κ := by
  rw [logisticDPCentral_sensitivity, mul_pow, mul_pow, sq_abs]
  ring


/-- Actual laplace location observations attain the sharp privacy-regime
constant for a differentiable scalar target on one common slow window. -/
theorem exists_laplaceDP_efficiency_sequence (θ₀ : E 1) {b : ℝ} (hb : 0 < b)
    (ψ : E 1 → ℝ) (a : E 1 →L[ℝ] ℝ) (hψ : HasFDerivAt ψ a θ₀)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (R : ℕ → ℝ) (Est : ∀ n, EstimatorKernel ℝ n 1),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk (fun θ : Set.univ (α := E 1) => laplaceLocationLaw (θ.val 0) b)
          (fun θ => scalarE1 (ψ θ.val)) (Est n) (ContinuousLinearMap.id ℝ (E 1))
          ((laplaceDPCentral θ₀ b hb).scoreHalfTangentWindow R
            (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (4 * b ^ 2 * (a (scalarE1 1)) ^ 2 * scalarProfileMoment κ))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk (fun θ : Set.univ (α := E 1) => laplaceLocationLaw (θ.val 0) b)
          (fun θ => scalarE1 (ψ θ.val)) n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          ((laplaceDPCentral θ₀ b hb).scoreHalfTangentWindow R
            (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (4 * b ^ 2 * (a (scalarE1 1)) ^ 2 * scalarProfileMoment κ))) := by
  obtain ⟨R, Est, hRnn, hR, hphys, hpriv, _, hrisk, hmin⟩ :=
    (laplaceDPCentral θ₀ b hb).exists_scalarDP_efficiency_sequence
      (laplaceDPCentral_identifiable θ₀ hb) ψ a hψ ε δ hε hδ hτ hlam hκ0 hκ1 hκ
  have hlaw : (laplaceDPCentral θ₀ b hb).modelLaw =
      (fun θ : Set.univ (α := E 1) => laplaceLocationLaw (θ.val 0) b) :=
    funext (laplaceDPCentral_law θ₀ hb)
  refine ⟨R, Est, hRnn, hR, hphys, hpriv, ?_, ?_⟩
  · simpa only [hlaw, laplaceDP_constant] using hrisk
  · simpa only [hlaw, laplaceDP_constant] using hmin

/-- The location target row of `tab:privacy-example-catalogue`, including both profile endpoints. -/
theorem laplaceDP_location_constant (θ₀ : E 1) {b : ℝ} (hb : 0 < b) (κ : ℝ) :
    (laplaceDPCentral θ₀ b hb).scalarDPSensitivity
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ^ 2 * scalarProfileMoment κ =
      4 * b ^ 2 * scalarProfileMoment κ := by
  rw [laplaceDP_constant]
  simp [scalarE1, EuclideanSpace.basisFun_apply]

/-- The pure-DP value in the original location units. -/
theorem laplaceDP_location_pure_constant (θ₀ : E 1) {b : ℝ} (hb : 0 < b) :
    (laplaceDPCentral θ₀ b hb).scalarDPSensitivity
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ^ 2 * scalarProfileMoment 1 =
      8 * b ^ 2 := by
  rw [laplaceDP_location_constant, scalarProfileMoment_one]
  ring

/-- Actual logistic location observations attain the sharp privacy-regime
constant for a differentiable scalar target on one common slow window. -/
theorem exists_logisticDP_efficiency_sequence (θ₀ : E 1) {s : ℝ} (hs : 0 < s)
    (ψ : E 1 → ℝ) (a : E 1 →L[ℝ] ℝ) (hψ : HasFDerivAt ψ a θ₀)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (R : ℕ → ℝ) (Est : ∀ n, EstimatorKernel ℝ n 1),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk (fun θ : Set.univ (α := E 1) => logisticLocationLaw (θ.val 0) s)
          (fun θ => scalarE1 (ψ θ.val)) (Est n) (ContinuousLinearMap.id ℝ (E 1))
          ((logisticDPCentral θ₀ s hs).scoreHalfTangentWindow R
            (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (16 * s ^ 2 * (a (scalarE1 1)) ^ 2 * scalarProfileMoment κ))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk (fun θ : Set.univ (α := E 1) => logisticLocationLaw (θ.val 0) s)
          (fun θ => scalarE1 (ψ θ.val)) n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          ((logisticDPCentral θ₀ s hs).scoreHalfTangentWindow R
            (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (16 * s ^ 2 * (a (scalarE1 1)) ^ 2 * scalarProfileMoment κ))) := by
  obtain ⟨R, Est, hRnn, hR, hphys, hpriv, _, hrisk, hmin⟩ :=
    (logisticDPCentral θ₀ s hs).exists_scalarDP_efficiency_sequence
      (logisticDPCentral_identifiable θ₀ hs) ψ a hψ ε δ hε hδ hτ hlam hκ0 hκ1 hκ
  have hlaw : (logisticDPCentral θ₀ s hs).modelLaw =
      (fun θ : Set.univ (α := E 1) => logisticLocationLaw (θ.val 0) s) :=
    funext (logisticDPCentral_law θ₀ hs)
  refine ⟨R, Est, hRnn, hR, hphys, hpriv, ?_, ?_⟩
  · simpa only [hlaw, logisticDP_constant] using hrisk
  · simpa only [hlaw, logisticDP_constant] using hmin

/-- The location target row of `tab:privacy-example-catalogue`, including both profile endpoints. -/
theorem logisticDP_location_constant (θ₀ : E 1) {s : ℝ} (hs : 0 < s) (κ : ℝ) :
    (logisticDPCentral θ₀ s hs).scalarDPSensitivity
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ^ 2 * scalarProfileMoment κ =
      16 * s ^ 2 * scalarProfileMoment κ := by
  rw [logisticDP_constant]
  simp [scalarE1, EuclideanSpace.basisFun_apply]

/-- The pure-DP value in the original location units. -/
theorem logisticDP_location_pure_constant (θ₀ : E 1) {s : ℝ} (hs : 0 < s) :
    (logisticDPCentral θ₀ s hs).scalarDPSensitivity
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ^ 2 * scalarProfileMoment 1 =
      32 * s ^ 2 := by
  rw [logisticDP_location_constant, scalarProfileMoment_one]
  ring


/-- The Laplace mode-height identity uses the actual normalized density. -/
theorem laplaceDPCentral_unit_score_norm_eq_density (θ₀ : E 1) {b : ℝ} (hb : 0 < b) :
    ‖(laplaceDPCentral θ₀ b hb).scoreHalfTangentCoordinate (scalarE1 1)‖ =
      laplaceLocationPDF (θ₀ 0) b (θ₀ 0) := by
  rw [laplaceDPCentral_unit_score_norm, laplaceLocationPDF_eq_exp _ _ hb]
  simp

/-- The logistic mode-height identity uses the actual normalized density. -/
theorem logisticDPCentral_unit_score_norm_eq_density (θ₀ : E 1) {s : ℝ} (hs : 0 < s) :
    ‖(logisticDPCentral θ₀ s hs).scoreHalfTangentCoordinate (scalarE1 1)‖ =
      logisticLocationPDF (θ₀ 0) s (θ₀ 0) := by
  rw [logisticDPCentral_unit_score_norm]
  norm_num [logisticLocationPDF, logisticLocationCDF, Real.sigmoid_zero]
  ring

/-- DP supplement S7: every diverging `R²/τ → 0` window is efficient for
the prescribed half-sign query with the original truncated-Laplace noise.
The same finite-budget release realizes the risk limit and the full DP
minimax limit, including κ endpoints and the constant zero-budget branch. -/
theorem laplaceDPHalfSign_efficiency (θ₀ : E 1) {b : ℝ} (hb : 0 < b)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hR2 : Tendsto (fun n => R n ^ 2 / dpTau n (ε n) (δ n)) atTop (𝓝 0)) :
    let M := laplaceDPCentral θ₀ b hb
    let a := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let Est := fun n => M.scalarDPQueryMechanism a (fun v => v 0)
      (fun x => halfSign (x - θ₀ 0))
      (measurable_halfSign.comp (measurable_id.sub measurable_const))
      (fun _ => halfSign_abs_le _) n (ε n) (δ n) (hε n) (hδ n)
    Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk
          (fun θ : Set.univ (α := E 1) => laplaceLocationLaw (θ.val 0) b)
          (fun θ => scalarE1 (θ.val 0)) (Est n) (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (4 * b ^ 2 * scalarProfileMoment κ))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk
          (fun θ : Set.univ (α := E 1) => laplaceLocationLaw (θ.val 0) b)
          (fun θ => scalarE1 (θ.val 0)) n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (4 * b ^ 2 * scalarProfileMoment κ))) := by
  intro M a Est
  obtain ⟨hphys, _, hprivate, hrisk, hmin⟩ :=
    M.scalarDPQuery_efficiency_of_quadratic_bias (laplaceDPCentral_identifiable θ₀ hb)
      a (fun v => v 0) a.hasFDerivAt (fun x => halfSign (x - θ₀ 0))
      (measurable_halfSign.comp (measurable_id.sub measurable_const))
      (fun x => halfSign_abs_le _) ε δ hε hδ hτ hlam hκ0 hκ1 hκ R hR
      (laplaceDPHalfSign_query_quadratic θ₀ hb) hR2
  have hs : M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ =
      4 * b ^ 2 * scalarProfileMoment κ := by
    rw [laplaceDPCentral_sensitivity]
    norm_num [a, EuclideanSpace.proj, scalarE1, EuclideanSpace.basisFun_apply, mul_pow]
  have hlaw : M.modelLaw =
      (fun θ : Set.univ (α := E 1) => laplaceLocationLaw (θ.val 0) b) :=
    funext (laplaceDPCentral_law θ₀ hb)
  refine ⟨hphys, hprivate, ?_, ?_⟩
  · simpa only [hlaw, hs] using hrisk
  · simpa only [hlaw, hs] using hmin

end FormalDP

namespace FormalDP.UnimodalLocationDensity
variable (D : UnimodalLocationDensity) {U : Set (E 1)}
  (M : CentralL1DensityModel (volume : Measure ℝ) U)
  (hmodel : ∀ θ : U, (fun x => (M.density θ.val x : ℝ)) =ᵐ[volume]
    fun x => D.density (x - θ.val 0))

include hmodel

/-- The positive mode height automatically gives central local identifiability. -/
theorem central_identifiable : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered) := by
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  intro h k he
  have hn : ‖M.scoreHalfTangentCoordinate (h - k)‖ = 0 := by
    change ‖A (h - k)‖ = 0
    rw [map_sub, show A h = A k from he, sub_self, norm_zero]
  rw [D.central_score_norm M hmodel] at hn
  have hz : (h - k) 0 = 0 :=
    abs_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (ne_of_gt D.mode_pos))
  apply PiLp.ext
  intro i
  fin_cases i
  exact sub_eq_zero.mp hz

/-- `subsubsec:location-models`: the actual score norm at unit direction. -/
theorem central_unit_score_norm :
    ‖M.scoreHalfTangentCoordinate (scalarE1 1)‖ = D.density 0 := by
  rw [D.central_score_norm M hmodel]
  simp [scalarE1, EuclideanSpace.basisFun_apply]

/-- The sharp one-dimensional sensitivity for every scalar target derivative. -/
theorem central_sensitivity (a : E 1 →L[ℝ] ℝ) :
    M.scalarDPSensitivity a = |a (scalarE1 1)| / D.density 0 := by
  rw [M.scalarDPSensitivity_oneDimensional (D.central_identifiable M hmodel),
    D.central_unit_score_norm M hmodel]

/-- The manuscript's mode-height efficiency formula, including zero target derivative. -/
theorem dp_constant (a : E 1 →L[ℝ] ℝ) (κ : ℝ) :
    M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ =
      (a (scalarE1 1)) ^ 2 / D.density 0 ^ 2 * scalarProfileMoment κ := by
  rw [D.central_sensitivity M hmodel, div_pow, sq_abs]

/-- The score window is the original location window with norm `f(0)|h|`. -/
theorem central_score_window (R τ : ℕ → ℝ) (n : ℕ) :
    M.scoreHalfTangentWindow R τ n =
      {θ : U | ∃ u : E 1, D.density 0 * |u 0| ≤ R n ∧
        θ.val = M.center + (τ n)⁻¹ • u} := by
  simp only [CentralL1DensityModel.scoreHalfTangentWindow, D.central_score_norm M hmodel]

/-- The mode-height lower bound holds on every diverging original score
window, with no attainment or risk certificate supplied by the caller. -/
theorem dp_minimax_liminf
    (ψ : E 1 → ℝ) (a : E 1 →L[ℝ] ℝ) (hψ : HasFDerivAt ψ a M.center)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal ((a (scalarE1 1)) ^ 2 / D.density 0 ^ 2 * scalarProfileMoment κ) ≤
      liminf (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk (fun θ : U => D.law (θ.val 0))
          (fun θ => scalarE1 (ψ θ.val)) n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop := by
  have hlaw : M.modelLaw = (fun θ : U => D.law (θ.val 0)) :=
    funext (D.central_modelLaw_eq M hmodel)
  simpa only [hlaw, D.dp_constant M hmodel] using
    M.scalarDP_minimax_liminf (D.central_identifiable M hmodel)
      ψ a hψ ε δ hε hδ R hR hτ hκ hκ0 hκ1

/-- Actual location observations attain the mode-height constant on one
common slow window, under the original inherited central L¹ regularity. -/
theorem exists_dp_efficiency_sequence
    (ψ : E 1 → ℝ) (a : E 1 →L[ℝ] ℝ) (hψ : HasFDerivAt ψ a M.center)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (R : ℕ → ℝ) (Est : ∀ n, EstimatorKernel ℝ n 1),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + (dpTau n (ε n) (δ n))⁻¹ • h) ''
        {h : E 1 | D.density 0 * |h 0| ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk (fun θ : U => D.law (θ.val 0))
          (fun θ => scalarE1 (ψ θ.val)) (Est n) (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal ((a (scalarE1 1)) ^ 2 / D.density 0 ^ 2 * scalarProfileMoment κ))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk (fun θ : U => D.law (θ.val 0))
          (fun θ => scalarE1 (ψ θ.val)) n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal ((a (scalarE1 1)) ^ 2 / D.density 0 ^ 2 * scalarProfileMoment κ))) := by
  obtain ⟨R, Est, hRnn, hR, hphys, hpriv, hdom, hrisk, hmin⟩ :=
    M.exists_scalarDP_efficiency_sequence (D.central_identifiable M hmodel)
      ψ a hψ ε δ hε hδ hτ hlam hκ0 hκ1 hκ
  have hlaw : M.modelLaw = (fun θ : U => D.law (θ.val 0)) :=
    funext (D.central_modelLaw_eq M hmodel)
  refine ⟨R, Est, hRnn, hR, hphys, hpriv, ?_, ?_, ?_⟩
  · simpa only [D.central_score_norm M hmodel] using hdom
  · simpa only [hlaw, D.dp_constant M hmodel] using hrisk
  · simpa only [hlaw, D.dp_constant M hmodel] using hmin

end FormalDP.UnimodalLocationDensity
