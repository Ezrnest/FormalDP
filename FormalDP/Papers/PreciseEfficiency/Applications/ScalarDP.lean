import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMean
import FormalDP.Analysis.L1Duality
import FormalDP.Probability.BoundedStatistics
import FormalDP.PrivateStatistics.Risk.ScalarProfileReduction
import FormalDP.Papers.PreciseEfficiency.Efficiency.DP.PrivacyRegimeEquality

/-! Scalar targets under central L¹ regularity. The minimum global
sensitivity and a globally bounded calibrated query are constructed here.
The original query has exact finite-sample risk and attains the sharp constant
on one slow score window, or on every admissible quadratic-bias window.
The general count construction remains a separate attaining mechanism. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace
namespace FormalDP.CentralL1DensityModel

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {μ : Measure X}
  {U : Set (E p)} (M : CentralL1DensityModel μ U)

/-- `eq:scalar-target-sensitivity`: support value of the actual half-L¹ score ball. -/
def scalarDPSensitivity (a : E p →L[ℝ] ℝ) : ℝ :=
  scalarSliceDualNorm (dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered) a

theorem scalarDPSensitivity_eq_support (a : E p →L[ℝ] ℝ) :
    M.scalarDPSensitivity a = sSup {r : ℝ | ∃ h : E p,
      (∫ x, |⟪M.score x, h⟫| ∂M.centerLaw) / 2 ≤ 1 ∧ a h = r} := by
  unfold scalarDPSensitivity scalarSliceDualNorm
  congr 1
  ext r
  refine exists_congr fun h => and_congr ?_ Iff.rfl
  exact iff_of_eq (congrArg (fun t : ℝ => t ≤ 1)
    (dpAmbientScoreMap_norm M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered h))

theorem scalarDPSensitivity_pos
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0) : 0 < M.scalarDPSensitivity a :=
  scalarSliceDualNorm_pos _ a hident ha

/-- The model's ambient constant is the exact scalar sensitivity/noise product. -/
theorem scalarDP_ambient_constant
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ambientProfileConstant κ M.scoreHalfTangentCoordinate (fun h => scalarE1 (a h))
      (ContinuousLinearMap.id ℝ (E 1)) =
        ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ) := by
  exact ambientProfileConstant_scalar_eq hκ hκ1
    (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered) a hident

private theorem scalarDP_unitWeight_pos :
    PositiveDefinite (ContinuousLinearMap.id ℝ (E 1)) := by
  refine ⟨by simp, ?_⟩
  intro h hh
  exact real_inner_self_pos.mpr hh

/-- Sharp scalar lower bound on every diverging original score window.
No sampling-to-privacy ratio limit is required for this lower bound. -/
theorem scalarDP_minimax_liminf [StandardBorelSpace X]
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (ψ : E p → ℝ) (a : E p →L[ℝ] ℝ) (hψ : HasFDerivAt ψ a M.center)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ) ≤
      liminf (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val))
          n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop := by
  rw [← M.scalarDP_ambient_constant hident a hκ0 hκ1]
  exact M.ambientProfileConstant_le_privacy_q0_minimax_liminf
    (fun θ => scalarE1 (ψ θ)) (a.smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
    (hψ.smul_const _) _ scalarDP_unitWeight_pos ε δ hε hδ R hR hτ hκ hκ0 hκ1

/-- `thm:scalar-target-efficiency` and `eq:scalar-target-efficiency`: one slow
original score window has the exact scalar minimax limit. The same actual
count-based DP sequence attains it at every privacy share, including both
endpoints and finite zero-budget prefixes. This theorem does not identify
that sequence with `eq:extremal-stat-estimator`. -/
theorem exists_scalarDP_efficiency_sequence [StandardBorelSpace X]
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (ψ : E p → ℝ) (a : E p →L[ℝ] ℝ) (hψ : HasFDerivAt ψ a M.center)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (R : ℕ → ℝ) (Est : ∀ n, EstimatorKernel X n 1),
      (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (Est n) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + (dpTau n (ε n) (δ n))⁻¹ • h) ''
        {h | ‖M.scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val)) (Est n)
          (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val)) n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) := by
  have heq := M.scalarDP_ambient_constant hident a hκ0 hκ1
  have h := M.exists_privacyRegime_efficiency_attaining_sequence hident
    (fun θ => scalarE1 (ψ θ)) (a.smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
    (hψ.smul_const _) _ scalarDP_unitWeight_pos ε δ hε hδ hτ hlam hκ0 hκ1 hκ
  have hJ : (⇑(a.smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0)) : E p → E 1) =
      (fun h => scalarE1 (a h)) := rfl
  simpa only [hJ, heq] using h

/-- A bounded representative calibrated to every target direction. -/
theorem exists_scalarDP_bounded_calibrated
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) :
    ∃ b : X → ℝ, Measurable b ∧
      (∀ x, |b x| ≤ M.scalarDPSensitivity a / 2) ∧
      ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * b x ∂M.centerLaw) = a h := by
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  obtain ⟨_, _, L, hL, hLn⟩ := scalarSliceDualNorm_duality A a hident
  obtain ⟨F, hF, hFn⟩ := exists_extension_norm_eq (TangentL1 M.centerLaw) L
  obtain ⟨b, hbm, hbb, hbrep⟩ :=
    exists_bounded_l1Functional_representation_integrable M.centerLaw F
  have hnorm : ‖F‖ = M.scalarDPSensitivity a := hFn.trans hLn
  refine ⟨fun x => b x / 2, hbm.div_const 2, ?_, ?_⟩
  · intro x
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (by simpa [hnorm] using hbb x) (by norm_num)
  · intro h
    have hi : Integrable (fun x => ⟪M.score x, h⟫) M.centerLaw := M.scoreDirection_integrable h
    have he := hF (A h)
    change F ((1 / 2 : ℝ) • hi.toL1
      (fun x => ⟪M.score x, h⟫)) = L (A h) at he
    rw [map_smul, smul_eq_mul, hL h,
      hbrep _ hi] at he
    calc
      _ = (∫ x, b x * ⟪M.score x, h⟫ ∂M.centerLaw) / 2 := by
        rw [← integral_div]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ = _ := by linarith

/-- Actual globally bounded, centered, fully calibrated real statistics. -/
def ScalarDPCalibratedStatistic (a : E p →L[ℝ] ℝ) (f : X → ℝ) : Prop :=
  Measurable f ∧ (∃ B : ℝ, ∀ x, |f x| ≤ B) ∧
    (∫ x, f x ∂M.centerLaw) = 0 ∧
    ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) = a h

/-- Directionwise calibration is exactly the manuscript's vector moment
condition; the target vector is the Riesz representative of its derivative. -/
theorem scalarDPCalibratedStatistic_iff_vector_moment
    (a : E p →L[ℝ] ℝ) (f : X → ℝ) :
    M.ScalarDPCalibratedStatistic a f ↔
      Measurable f ∧ (∃ B : ℝ, ∀ x, |f x| ≤ B) ∧
        (∫ x, f x ∂M.centerLaw) = 0 ∧
        (∫ x, f x • M.score x ∂M.centerLaw) =
          (InnerProductSpace.toDual ℝ (E p)).symm a := by
  have hpair (hm : Measurable f) (hB : ∃ B : ℝ, ∀ x, |f x| ≤ B) (h : E p) :
      (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) =
        ⟪∫ x, f x • M.score x ∂M.centerLaw, h⟫ := by
    obtain ⟨B, hb⟩ := hB
    have hi : Integrable M.score M.centerLaw := M.score_integrable.integrable (by norm_num)
    have hbound : ∀ᵐ x ∂M.centerLaw, ‖f x‖ ≤ B :=
      ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x)
    have hfi : Integrable (fun x => f x • M.score x) M.centerLaw :=
      hi.bdd_smul (𝕜 := ℝ) B hm.aestronglyMeasurable hbound
    rw [real_inner_comm, ← integral_inner hfi h]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by simp [real_inner_smul_right, real_inner_comm, mul_comm])
  constructor
  · rintro ⟨hm, hB, hmean, hcal⟩
    refine ⟨hm, hB, hmean, ?_⟩
    apply ext_inner_right ℝ
    intro h
    rw [← hpair hm hB h, InnerProductSpace.toDual_symm_apply]
    exact hcal h
  · rintro ⟨hm, hB, hmean, hvec⟩
    refine ⟨hm, hB, hmean, fun h => ?_⟩
    rw [hpair hm hB h, hvec, InnerProductSpace.toDual_symm_apply]

/-- The dual score sensitivity bounds the global oscillation of every
calibrated statistic from below. -/
theorem scalarDPSensitivity_le_oscillation
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (f : X → ℝ) (hf : M.ScalarDPCalibratedStatistic a f) :
    M.scalarDPSensitivity a ≤ scalarOscillation f := by
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure M.centerLaw
  obtain ⟨hm, ⟨B, hB⟩, _, hcal⟩ := hf
  have hu : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hB x)⟩
  have hl : BddBelow (Set.range f) := ⟨-B, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hB x)).1⟩
  have hD := scalarOscillation_nonneg f hu hl
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  obtain ⟨_, ⟨h, hh, hah⟩, _⟩ := scalarSliceDualNorm_duality A a hident
  have hi : Integrable (fun x => ⟪M.score x, h⟫) M.centerLaw := M.scoreDirection_integrable h
  have hbound := abs_integral_mul_le_half_diameter_of_integrable
    hm.aestronglyMeasurable hi
    (diameterLE_scalarOscillation f hu hl) (M.scoreDirection_integral_zero h)
  have hq : (∫ x, |⟪M.score x, h⟫| ∂M.centerLaw) / 2 ≤ 1 := by
    exact (dpAmbientScoreMap_norm M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered h).symm.le.trans hh
  have hah' : M.scalarDPSensitivity a = a h := hah.symm
  calc
    _ = a h := hah'
    _ ≤ |a h| := le_abs_self _
    _ ≤ scalarOscillation f / 2 * ∫ x, |⟪M.score x, h⟫| ∂M.centerLaw := by
      simpa only [hcal h] using hbound
    _ = scalarOscillation f * ((∫ x, |⟪M.score x, h⟫| ∂M.centerLaw) / 2) := by ring
    _ ≤ _ := mul_le_of_le_one_right hD hq

/-- A minimum-width globally bounded statistic exists. The exact range width
is the scalar dual sensitivity, including the zero-target case. -/
theorem exists_scalarDP_minimum_sensitivity
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) :
    ∃ f : X → ℝ, M.ScalarDPCalibratedStatistic a f ∧
      scalarOscillation f = M.scalarDPSensitivity a := by
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure M.centerLaw
  obtain ⟨b, hbm, hbb, hbcal⟩ := M.exists_scalarDP_bounded_calibrated hident a
  have hbi : Integrable b M.centerLaw :=
    (memLp_top_of_bound hbm.aestronglyMeasurable (M.scalarDPSensitivity a / 2)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hbb x))).integrable le_top
  let c : ℝ := ∫ x, b x ∂M.centerLaw
  let f : X → ℝ := fun x => b x - c
  have hfb (x : X) : |f x| ≤ M.scalarDPSensitivity a / 2 + |c| := by
    exact (abs_sub _ _).trans (add_le_add (hbb x) le_rfl)
  have hfcal : M.ScalarDPCalibratedStatistic a f := by
    refine ⟨hbm.sub_const c, ⟨_, hfb⟩, ?_, ?_⟩
    · simp [f, c, integral_sub hbi (integrable_const _)]
    · intro h
      have hi : Integrable (fun x => ⟪M.score x, h⟫) M.centerLaw := M.scoreDirection_integrable h
      have hprod := hi.mul_bdd hbm.aestronglyMeasurable
        (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hbb x))
      change (∫ x, ⟪M.score x, h⟫ * (b x - c) ∂M.centerLaw) = a h
      simp only [mul_sub]
      have hzero : (∫ x, ⟪M.score x, h⟫ ∂M.centerLaw) = 0 := M.scoreDirection_integral_zero h
      rw [integral_sub hprod (hi.mul_const c), integral_mul_const,
        hzero, zero_mul, sub_zero, hbcal h]
  have hdiam : DiameterLE f (M.scalarDPSensitivity a) := by
    intro x y
    change |(b x - c) - (b y - c)| ≤ M.scalarDPSensitivity a
    rw [sub_sub_sub_cancel_right]
    calc
      _ ≤ |b x| + |b y| := abs_sub _ _
      _ ≤ M.scalarDPSensitivity a / 2 + M.scalarDPSensitivity a / 2 := add_le_add (hbb x) (hbb y)
      _ = _ := by ring
  exact ⟨f, hfcal, le_antisymm (scalarOscillation_le_of_diameterLE f hdiam)
    (M.scalarDPSensitivity_le_oscillation hident a f hfcal)⟩

/-- `prop:linear-functional-sensitivity` and
`eq:linear-functional-minimum-sensitivity`: the infimum is a genuine minimum
of global supremum-minus-infimum oscillations over the complete calibrated class. -/
theorem scalarDPSensitivity_isLeast_oscillation
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) :
    IsLeast (scalarOscillation '' {f : X → ℝ | M.ScalarDPCalibratedStatistic a f})
      (M.scalarDPSensitivity a) := by
  obtain ⟨f, hf, heq⟩ := M.exists_scalarDP_minimum_sensitivity hident a
  refine ⟨⟨f, hf, heq⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact M.scalarDPSensitivity_le_oscillation hident a g hg

/-- `eq:scalar-extremal-score-stat`: a statistic valued in [-1/2,1/2] on
all inputs attains the target response divided by the dual sensitivity. -/
theorem exists_scalarDP_extremal_statistic
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1 / 2) ∧
      ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) =
        a h / M.scalarDPSensitivity a := by
  obtain ⟨b, hbm, hbb, hbcal⟩ := M.exists_scalarDP_bounded_calibrated hident a
  have hd := M.scalarDPSensitivity_pos hident a ha
  refine ⟨fun x => b x / M.scalarDPSensitivity a,
    hbm.div_const _, ?_, ?_⟩
  · intro x
    rw [abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    simpa [div_eq_mul_inv, mul_comm] using hbb x
  · intro h
    calc
      _ = (∫ x, ⟪M.score x, h⟫ * b x ∂M.centerLaw) / M.scalarDPSensitivity a := by
        rw [← integral_div]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ = _ := by rw [hbcal h]

/-- The actual estimator `eq:extremal-stat-estimator`, using the manuscript's
finite-budget noise and a fixed affine restoration to target units. -/
def scalarDPQueryMechanism (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism X (E 1) n :=
  dpFiniteBudgetAffineMeanMechanism (dpUnitScalarStatistic f hf hb)
    (scalarE1 (ψ M.center - M.scalarDPSensitivity a * ∫ x, f x ∂M.centerLaw))
    (M.scalarDPSensitivity a) n ε δ hε hδ

/-- The affine readout is exactly the centered formula displayed in
`eq:extremal-stat-estimator`. -/
theorem scalarDPQueryMechanism_eq_centered_readout
    (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    M.scalarDPQueryMechanism a ψ f hf hb n ε δ hε hδ =
      (dpFiniteBudgetMeanMechanism (dpUnitScalarStatistic f hf hb) n ε δ hε hδ).postprocess
        (fun z => scalarE1 (ψ M.center) + M.scalarDPSensitivity a •
          (z - scalarE1 (∫ x, f x ∂M.centerLaw))) (by fun_prop) := by
  unfold scalarDPQueryMechanism dpFiniteBudgetAffineMeanMechanism
  congr 1
  funext z
  simp only [scalarE1, sub_smul, smul_sub, smul_smul]
  abel

/-- The actual local bias, defined by the observation laws rather than a
supplied asymptotic error certificate. -/
def scalarDPQueryBias (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ) (f : X → ℝ) (θ : E p) : ℝ :=
  M.scalarDPSensitivity a * ((∫ x, f x ∂(μ.withDensity fun x => M.density θ x)) -
    ∫ x, f x ∂M.centerLaw) - (ψ θ - ψ M.center)

theorem scalarDPQueryMechanism_isApproxDP (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (M.scalarDPQueryMechanism a ψ f hf hb n ε δ hε hδ) ε δ :=
  dpFiniteBudgetAffineMeanMechanism_isApproxDP _ _ _ n hε hδ

/-- `eq:extremal-stat-risk-decomp`: exact squared bias, sampling variance and
finite-budget noise variance for this same original query mechanism. -/
theorem scalarDPQueryMechanism_squaredRisk
    (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (θ : U) {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (M.scalarDPQueryMechanism a ψ f hf hb n ε δ hε hδ)
      (iidLaw (M.modelLaw θ) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (ψ θ.val))) =
      ENNReal.ofReal ((M.scalarDPQueryBias a ψ f θ.val) ^ 2 +
        M.scalarDPSensitivity a ^ 2 * variance f (M.modelLaw θ) / n +
        M.scalarDPSensitivity a ^ 2 *
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2) := by
  have hloss : quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (ψ θ.val)) =
      (fun z => ENNReal.ofReal (‖z - scalarE1 (ψ θ.val)‖ ^ 2)) := by
    funext z
    simp [quadraticLoss]
  rw [scalarDPQueryMechanism, hloss]
  rw [dpFiniteBudgetAffineMeanMechanism_squaredRisk _ _ _ _ _ hn hε hδ hγ,
    dpUnitScalarStatistic_mean, dpUnitScalarStatistic_trace]
  have he : scalarE1 (ψ θ.val) -
      scalarE1 (ψ M.center - M.scalarDPSensitivity a * ∫ x, f x ∂M.centerLaw) -
      M.scalarDPSensitivity a • scalarE1 (∫ x, f x ∂M.modelLaw θ) =
      scalarE1 (-M.scalarDPQueryBias a ψ f θ.val) := by
    unfold scalarE1 scalarDPQueryBias modelLaw
    simp only [← sub_smul, smul_smul]
    congr 1
    ring
  rw [he]
  have hnrm (v : ℝ) : ‖scalarE1 v‖ ^ 2 = v ^ 2 := by
    simp [scalarE1, norm_smul, Real.norm_eq_abs, sq_abs]
  rw [hnrm, neg_sq]
  congr 1
  ring

/-- A bound uniform in the population law; only the actual bias depends on
its parameter. The variance coefficient is the sharp range-width bound. -/
theorem scalarDPQueryMechanism_squaredRisk_le
    (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (θ : U) {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (M.scalarDPQueryMechanism a ψ f hf hb n ε δ hε hδ)
      (iidLaw (M.modelLaw θ) n)
      (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (ψ θ.val))) ≤
      ENNReal.ofReal ((M.scalarDPQueryBias a ψ f θ.val) ^ 2 +
        M.scalarDPSensitivity a ^ 2 / (4 * n) +
        M.scalarDPSensitivity a ^ 2 *
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment / (dpTau n ε δ) ^ 2) := by
  rw [M.scalarDPQueryMechanism_squaredRisk a ψ f hf hb θ hn hε hδ hγ]
  apply ENNReal.ofReal_le_ofReal
  have hs : M.scalarDPSensitivity a ^ 2 * variance f (M.modelLaw θ) / n ≤
      M.scalarDPSensitivity a ^ 2 / (4 * n) := by
    calc
      _ ≤ M.scalarDPSensitivity a ^ 2 * (1 / 4) / n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (dpUnitScalarStatistic_variance_le f hf hb _)
            (sq_nonneg _)) (Nat.cast_nonneg n)
      _ = _ := by ring
  exact add_le_add (add_le_add le_rfl hs) le_rfl

theorem scalarDPQueryBias_center (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ) (f : X → ℝ) :
    M.scalarDPQueryBias a ψ f M.center = 0 := by
  simp [scalarDPQueryBias, centerLaw]

/-- The calibrated query's bias has derivative zero under the original
central L¹ assumptions, even when nuisance directions vary. -/
theorem scalarDPQueryBias_hasFDerivAt
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0) (ψ : E p → ℝ)
    (hψ : HasFDerivAt ψ a M.center)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (hcal : ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) =
      a h / M.scalarDPSensitivity a) :
    HasFDerivAt (M.scalarDPQueryBias a ψ f) (0 : E p →L[ℝ] ℝ) M.center := by
  have hd := M.scalarDPSensitivity_pos hident a ha
  have hg := M.hasFDerivAt_integral_of_bounded f hf (1 / 2) hb
    ((M.scalarDPSensitivity a)⁻¹ • a) (by
      intro h
      simpa only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
        using hcal h)
  have h := ((hg.sub_const (∫ x, f x ∂M.centerLaw)).const_mul
    (M.scalarDPSensitivity a)).sub (hψ.sub_const (ψ M.center))
  unfold scalarDPQueryBias
  simpa only [Pi.sub_def, smul_smul, mul_inv_cancel₀ hd.ne', one_smul,
    sub_self] using h

/-- The original scalar-query bias is little-o of the full parameter increment. -/
theorem scalarDPQueryBias_isLittleO
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0) (ψ : E p → ℝ)
    (hψ : HasFDerivAt ψ a M.center)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (hcal : ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) =
      a h / M.scalarDPSensitivity a) :
    (fun t : E p => M.scalarDPQueryBias a ψ f (M.center + t)) =o[𝓝 0]
      (fun t : E p => t) := by
  have h := hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (M.scalarDPQueryBias_hasFDerivAt hident a ha ψ hψ f hf hb hcal)
  simpa only [M.scalarDPQueryBias_center a ψ f, zero_apply, sub_zero] using h

/-- One deterministic original score window controls the actual scalar query
bias uniformly, shrinks physically, and stays in the parameter domain at every
sample size. No DQM or differentiability away from the center is needed. -/
theorem exists_scalarDPQuery_slowWindow
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0) (ψ : E p → ℝ)
    (hψ : HasFDerivAt ψ a M.center)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (hcal : ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) =
      a h / M.scalarDPSensitivity a)
    (τ : ℕ → ℝ) (hτnn : ∀ n, 0 ≤ τ n) (hτ : Tendsto τ atTop atTop) :
    ∃ R : ℕ → ℝ, (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / τ n) atTop (𝓝 0) ∧
      (∀ n, (fun h => M.center + (τ n)⁻¹ • h) ''
        {h | ‖M.scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ U) ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h : E p,
        ‖M.scoreHalfTangentCoordinate h‖ ≤ R n →
          τ n * |M.scalarDPQueryBias a ψ f (M.center + (τ n)⁻¹ • h)| ≤ e := by
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  have hA (h : E p) : A h = M.scoreHalfTangentCoordinate h := rfl
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hident
  let D : ℝ := K + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hnorm (h : E p) : ‖h‖ ≤ D * ‖M.scoreHalfTangentCoordinate h‖ := by
    have hh := hK.le_mul_dist h 0
    change dist h 0 ≤ (K : ℝ) * dist (A h) (A 0) at hh
    have hh' : ‖h‖ ≤ (K : ℝ) * ‖M.scoreHalfTangentCoordinate h‖ := by
      rw [map_zero A, dist_zero_right, dist_zero_right, hA] at hh
      exact hh
    have hKD : (K : ℝ) ≤ D := by dsimp [D]; linarith
    exact hh'.trans (mul_le_mul_of_nonneg_right hKD (norm_nonneg _))
  have hσnn (n : ℕ) : 0 ≤ (τ n)⁻¹ := inv_nonneg.mpr (hτnn n)
  have hσ : Tendsto (fun n => (τ n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hτ
  have hdiff := (M.scalarDPQueryBias_hasFDerivAt hident a ha ψ hψ f hf hb hcal).smul_const
    (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  obtain ⟨r, hr, hphys, hrem⟩ := HasFDerivAt.exists_slowWindow_remainder hdiff
    (fun n => (τ n)⁻¹) hσnn hσ
  let R : ℕ → ℝ := fun n => r n / D
  have hR : Tendsto R atTop atTop := hr.atTop_div_const hD
  have hRphys : Tendsto (fun n => R n / τ n) atTop (𝓝 (0 : ℝ)) := by
    have h := hphys.div_const D
    simpa only [R, zero_div, zero_mul, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hrbound (n : ℕ) (h : E p) (hh : ‖M.scoreHalfTangentCoordinate h‖ ≤ R n) :
      ‖h‖ ≤ (r n : ℝ) := by
    calc
      _ ≤ D * ‖M.scoreHalfTangentCoordinate h‖ := hnorm h
      _ ≤ D * R n := mul_le_mul_of_nonneg_left hh hD.le
      _ = _ := by dsimp [R]; field_simp
  have hdom := affineParameterWindows_eventually_subset M.open_domain M.center M.center_mem
    (fun n => (r n : ℝ)) (fun n => (τ n)⁻¹) hσnn hphys
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdom
  let R' : ℕ → ℝ := fun n => if N ≤ n then R n else 0
  have heq : R' =ᶠ[atTop] R := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [R', ite_eq_left hn]
  refine ⟨R', ?_, hR.congr' heq.symm, hRphys.congr' ?_, ?_, ?_⟩
  · intro n
    dsimp [R', R]
    split_ifs <;> positivity
  · filter_upwards [heq] with n hn
    rw [hn]
  · intro n
    rintro θ ⟨h, hh, rfl⟩
    by_cases hn : N ≤ n
    · have hh' : ‖M.scoreHalfTangentCoordinate h‖ ≤ R n := by
        simpa only [Set.mem_ofPred_eq, R', ite_eq_left hn] using hh
      exact hN n hn h (hrbound n h hh')
    · have hh' : ‖M.scoreHalfTangentCoordinate h‖ ≤ 0 := by
        simpa only [Set.mem_ofPred_eq, R', ite_eq_right hn] using hh
      have hz : A h = A 0 := by
        rw [map_zero]
        exact norm_eq_zero.mp (le_antisymm hh' (norm_nonneg _))
      have hu : h = 0 := hident hz
      simpa only [hu, smul_zero, add_zero] using M.center_mem
  · intro e he
    filter_upwards [hrem e he, heq, hτ.eventually_gt_atTop 0] with n hn heqn ht
    intro h hh
    have hh' : ‖M.scoreHalfTangentCoordinate h‖ ≤ R n := by simpa only [heqn] using hh
    have hbnd := hn h (hrbound n h hh')
    have hscalar : |M.scalarDPQueryBias a ψ f (M.center + (τ n)⁻¹ • h)| ≤ e * (τ n)⁻¹ := by
      simpa [M.scalarDPQueryBias_center a ψ f, norm_smul, Real.norm_eq_abs] using hbnd
    calc
      _ ≤ τ n * (e * (τ n)⁻¹) := mul_le_mul_of_nonneg_left hscalar ht.le
      _ = e := by field_simp

/-- The exact original query has the sharp upper limit on every window where
its actual normalized bias vanishes uniformly. -/
theorem scalarDPQuery_risk_limsup_of_uniform_bias
    (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ)
    (hbias : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h : E p,
      ‖M.scoreHalfTangentCoordinate h‖ ≤ R n →
        dpTau n (ε n) (δ n) *
          |M.scalarDPQueryBias a ψ f (M.center + (dpTau n (ε n) (δ n))⁻¹ • h)| ≤ e) :
    limsup (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
      worstCaseQuadraticRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val))
        (M.scalarDPQueryMechanism a ψ f hf hb n (ε n) (δ n) (hε n) (hδ n))
        (ContinuousLinearMap.id ℝ (E 1))
        (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop ≤
      ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ) := by
  let d := M.scalarDPSensitivity a
  let τ := fun n => dpTau n (ε n) (δ n)
  let N := fun n => dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 (0 : ℝ)) := by
    apply countState_tendsto_zero_of_nat_mul_sq_tendsto _
      (fun n => dpGamma_nonneg (hε n) (hδ n))
    simpa only [dpLambda] using hlam
  have he0 := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0).1
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto ε δ hε hδ hγ he0 hκ hκ0 hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  apply le_of_forall_pos_ofReal_add_le
  intro ξ hξ
  let g : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal
    (ξ + d ^ 2 / 4 * dpLambda n (ε n) (δ n) + d ^ 2 * (N n).secondMoment)
  have hglim : Tendsto g atTop
      (𝓝 (ENNReal.ofReal (d ^ 2 * scalarProfileMoment κ) + ENNReal.ofReal ξ)) := by
    have h := ((tendsto_const_nhds (x := ξ)).add (hlam.const_mul (d ^ 2 / 4))).add (hN.const_mul (d ^ 2))
    have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, g, N, mul_zero, add_zero, ENNReal.ofReal_add hξ.le
      (mul_nonneg (sq_nonneg d) (scalarProfileMoment_nonneg hκ0 hκ1)), add_comm] using h'
  have hup : ∀ᶠ n in atTop,
      ENNReal.ofReal ((τ n) ^ 2) *
        worstCaseQuadraticRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val))
          (M.scalarDPQueryMechanism a ψ f hf hb n (ε n) (δ n) (hε n) (hδ n))
          (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R τ n) ≤ g n := by
    filter_upwards [hbias (Real.sqrt ξ) (Real.sqrt_pos.mpr hξ), hγ,
      eventually_gt_atTop (0 : ℕ)] with n hbn hgn hn
    have ht : 0 < τ n := dpTau_pos_of_pos hn (hε n) (hδ n) hgn
    unfold worstCaseQuadraticRisk
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro θ
    obtain ⟨u, hu, hθ⟩ := θ.property
    have hbnd : τ n * |M.scalarDPQueryBias a ψ f θ.val.val| ≤ Real.sqrt ξ := by
      rw [hθ]
      exact hbn u hu
    have hbnd2 := (sq_le_sq₀ (mul_nonneg ht.le (abs_nonneg _)) (Real.sqrt_nonneg ξ)).mpr hbnd
    simp only [mul_pow, sq_abs, Real.sq_sqrt hξ.le] at hbnd2
    have hrisk := M.scalarDPQueryMechanism_squaredRisk_le a ψ f hf hb θ.val hn (hε n) (hδ n) hgn
    change ENNReal.ofReal (τ n ^ 2) * mechanismRisk _ _ _ ≤ _
    calc
      _ ≤ ENNReal.ofReal (τ n ^ 2) * ENNReal.ofReal
          ((M.scalarDPQueryBias a ψ f θ.val.val) ^ 2 + d ^ 2 / (4 * n) +
            d ^ 2 * (N n).secondMoment / (τ n) ^ 2) := by
        exact mul_le_mul_right hrisk _
      _ = ENNReal.ofReal ((τ n) ^ 2 * (M.scalarDPQueryBias a ψ f θ.val.val) ^ 2 +
          d ^ 2 / 4 * dpLambda n (ε n) (δ n) + d ^ 2 * (N n).secondMoment) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        have htsq : τ n ^ 2 = (n : ℝ) * dpLambda n (ε n) (δ n) :=
          dpTau_sq_eq_nat_mul_dpLambda n (ε n) (δ n)
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp [ht.ne', hn0]
        nlinarith [htsq]
      _ ≤ g n := ENNReal.ofReal_le_ofReal (add_le_add (add_le_add hbnd2 le_rfl) le_rfl)
  exact (limsup_le_limsup hup (by isBoundedDefault) (by isBoundedDefault)).trans_eq hglim.limsup_eq


/-- The same original scalar query and the full private minimax risk have the
same exact limit on any diverging original window with negligible actual bias. -/
theorem scalarDPQuery_efficiency_of_uniform_bias [StandardBorelSpace X]
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ) (hψ : HasFDerivAt ψ a M.center)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hbias : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h : E p,
      ‖M.scoreHalfTangentCoordinate h‖ ≤ R n →
        dpTau n (ε n) (δ n) *
          |M.scalarDPQueryBias a ψ f (M.center + (dpTau n (ε n) (δ n))⁻¹ • h)| ≤ e) :
    Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
      worstCaseQuadraticRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val))
        (M.scalarDPQueryMechanism a ψ f hf hb n (ε n) (δ n) (hε n) (hδ n))
        (ContinuousLinearMap.id ℝ (E 1))
        (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
      (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
      approxDPMinimaxRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val)) n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
      (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) := by
  have hup := M.scalarDPQuery_risk_limsup_of_uniform_bias a ψ f hf hb ε δ hε hδ
    hτ hlam hκ0 hκ1 hκ R hbias
  have hlow := M.scalarDP_minimax_liminf hident ψ a hψ ε δ hε hδ R hR hτ hκ hκ0 hκ1
  have hcomp (n : ℕ) : ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
      approxDPMinimaxRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val)) n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n) ≤
      ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val))
          (M.scalarDPQueryMechanism a ψ f hf hb n (ε n) (δ n) (hε n) (hδ n))
          (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n) :=
    mul_le_mul_right (approxDPMinimaxRisk_le M.modelLaw _ _
      (M.scalarDPQueryMechanism_isApproxDP a ψ f hf hb n (hε n) (hδ n)) _ _) _
  constructor
  · exact tendsto_of_le_liminf_of_limsup_le
      (hlow.trans (liminf_le_liminf (Eventually.of_forall hcomp)
        (by isBoundedDefault) (by isBoundedDefault))) hup
      (by isBoundedDefault) (by isBoundedDefault)
  · exact tendsto_of_le_liminf_of_limsup_le hlow
      ((limsup_le_limsup (Eventually.of_forall hcomp)
        (by isBoundedDefault) (by isBoundedDefault)).trans hup)
      (by isBoundedDefault) (by isBoundedDefault)

/-- `thm:scalar-target-efficiency` with the actual estimator
`eq:extremal-stat-estimator`: every fixed calibrated extremal query attains
the sharp minimax constant on one admissible slow score window. -/
theorem exists_scalarDPQuery_efficiency_window [StandardBorelSpace X]
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0) (ψ : E p → ℝ) (hψ : HasFDerivAt ψ a M.center)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (hcal : ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) =
      a h / M.scalarDPSensitivity a)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ R : ℕ → ℝ, (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (M.scalarDPQueryMechanism a ψ f hf hb n
        (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + (dpTau n (ε n) (δ n))⁻¹ • h) ''
        {h | ‖M.scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val))
          (M.scalarDPQueryMechanism a ψ f hf hb n (ε n) (δ n) (hε n) (hδ n))
          (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val)) n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) := by
  obtain ⟨R, hRnn, hR, hphys, hdom, hbias⟩ := M.exists_scalarDPQuery_slowWindow
    hident a ha ψ hψ f hf hb hcal (fun n => dpTau n (ε n) (δ n))
      (fun n => dpTau_nonneg n (hε n) (hδ n)) hτ
  exact ⟨R, hRnn, hR, hphys,
    (fun n => M.scalarDPQueryMechanism_isApproxDP a ψ f hf hb n (hε n) (hδ n)), hdom,
    M.scalarDPQuery_efficiency_of_uniform_bias hident a ψ hψ f hf hb ε δ hε hδ
      hτ hlam hκ0 hκ1 hκ R hR hbias⟩

/-- A quadratic remainder of the actual combined bias controls every diverging
score window with `R²/τ → 0`; separate smoothness of the two means is unnecessary. -/
theorem scalarDPQuery_quadratic_bias_window
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ) (f : X → ℝ)
    (hquad : (fun t : E p => M.scalarDPQueryBias a ψ f (M.center + t))
      =O[𝓝 0] (fun t : E p => ‖t‖ ^ 2))
    (τ R : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) (hR : Tendsto R atTop atTop)
    (hR2 : Tendsto (fun n => R n ^ 2 / τ n) atTop (𝓝 0)) :
    Tendsto (fun n => R n / τ n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (fun h => M.center + (τ n)⁻¹ • h) ''
        {h | ‖M.scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ U) ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ h : E p,
        ‖M.scoreHalfTangentCoordinate h‖ ≤ R n →
          τ n * |M.scalarDPQueryBias a ψ f (M.center + (τ n)⁻¹ • h)| ≤ e := by
  have hphys : Tendsto (fun n => R n / τ n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hR2
    · filter_upwards [hR.eventually_ge_atTop 1, hτ.eventually_gt_atTop 0] with n hRn htn
      exact div_nonneg (by linarith) htn.le
    · filter_upwards [hR.eventually_ge_atTop 1, hτ.eventually_gt_atTop 0] with n hRn htn
      apply div_le_div_of_nonneg_right _ htn.le
      nlinarith
  refine ⟨hphys, ?_⟩
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  have hA (h : E p) : A h = M.scoreHalfTangentCoordinate h := rfl
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hident
  let D : ℝ := K + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hnorm (h : E p) : ‖h‖ ≤ D * ‖M.scoreHalfTangentCoordinate h‖ := by
    have hh := hK.le_mul_dist h 0
    change dist h 0 ≤ (K : ℝ) * dist (A h) (A 0) at hh
    rw [map_zero A, dist_zero_right, dist_zero_right, hA] at hh
    have hKD : (K : ℝ) ≤ D := by dsimp [D]; linarith
    exact hh.trans (mul_le_mul_of_nonneg_right hKD (norm_nonneg _))
  have hrad : Tendsto (fun n => D * (R n / τ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hphys.const_mul D
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (M.open_domain.mem_nhds M.center_mem)
  constructor
  · filter_upwards [hrad.eventually_lt_const hr₀, hτ.eventually_gt_atTop 0] with n hrn htn
    rintro θ ⟨h, hh, rfl⟩
    apply hball
    change dist (M.center + (τ n)⁻¹ • h) M.center < r₀
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr htn.le)]
    calc
      _ ≤ (τ n)⁻¹ * (D * R n) := mul_le_mul_of_nonneg_left
        ((hnorm h).trans (mul_le_mul_of_nonneg_left hh hD.le)) (inv_nonneg.mpr htn.le)
      _ = D * (R n / τ n) := by ring
      _ < r₀ := hrn
  · obtain ⟨C, hC, hCb⟩ := hquad.exists_pos
    obtain ⟨r, hr, hbr⟩ := Metric.eventually_nhds_iff.mp hCb.bound
    have hscaled : Tendsto (fun n => (C * D ^ 2) * (R n ^ 2 / τ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hR2.const_mul (C * D ^ 2)
    intro e he
    filter_upwards [hrad.eventually_lt_const hr, hscaled.eventually_lt_const he,
      hτ.eventually_gt_atTop 0, hR.eventually_ge_atTop 1] with n hrn hen htn hRn
    intro h hh
    have hRn0 : 0 ≤ R n := by linarith
    have hnormt : ‖(τ n)⁻¹ • h‖ ≤ D * (R n / τ n) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr htn.le)]
      calc
        _ ≤ (τ n)⁻¹ * (D * R n) := mul_le_mul_of_nonneg_left
          ((hnorm h).trans (mul_le_mul_of_nonneg_left hh hD.le)) (inv_nonneg.mpr htn.le)
        _ = _ := by ring
    have hbu : |M.scalarDPQueryBias a ψ f (M.center + (τ n)⁻¹ • h)| ≤
        C * ‖(τ n)⁻¹ • h‖ ^ 2 := by
      have htball : dist ((τ n)⁻¹ • h) 0 < r := by
        rw [dist_zero_right]
        exact hnormt.trans_lt hrn
      simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hbr htball
    calc
      _ ≤ τ n * (C * ‖(τ n)⁻¹ • h‖ ^ 2) := mul_le_mul_of_nonneg_left hbu htn.le
      _ ≤ τ n * (C * (D * (R n / τ n)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ htn.le
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD.le (div_nonneg hRn0 htn.le))).mpr hnormt
      _ = (C * D ^ 2) * (R n ^ 2 / τ n) := by field_simp
      _ ≤ e := hen.le

/-- The quadratic-bias version following `eq:extremal-stat-estimator`:
every diverging `R²/τ → 0` window has the exact same-query and full-minimax
limits, with eventual inclusion of the whole displayed parameter window. -/
theorem scalarDPQuery_efficiency_of_quadratic_bias [StandardBorelSpace X]
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ψ : E p → ℝ) (hψ : HasFDerivAt ψ a M.center)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hquad : (fun t : E p => M.scalarDPQueryBias a ψ f (M.center + t))
      =O[𝓝 0] (fun t : E p => ‖t‖ ^ 2))
    (hR2 : Tendsto (fun n => R n ^ 2 / dpTau n (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (fun h => M.center + (dpTau n (ε n) (δ n))⁻¹ • h) ''
      {h | ‖M.scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ U) ∧
    (∀ n, IsApproxDP (M.scalarDPQueryMechanism a ψ f hf hb n
      (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
      worstCaseQuadraticRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val))
        (M.scalarDPQueryMechanism a ψ f hf hb n (ε n) (δ n) (hε n) (hδ n))
        (ContinuousLinearMap.id ℝ (E 1))
        (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
      (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
      approxDPMinimaxRisk M.modelLaw (fun θ : U => scalarE1 (ψ θ.val)) n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
      (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) := by
  obtain ⟨hphys, hdom, hbias⟩ := M.scalarDPQuery_quadratic_bias_window hident a ψ f hquad
    (fun n => dpTau n (ε n) (δ n)) R hτ hR hR2
  exact ⟨hphys, hdom,
    (fun n => M.scalarDPQueryMechanism_isApproxDP a ψ f hf hb n (hε n) (hδ n)),
    M.scalarDPQuery_efficiency_of_uniform_bias hident a ψ hψ f hf hb ε δ hε hδ
      hτ hlam hκ0 hκ1 hκ R hR hbias⟩

/-- The centered extremal statistic in the target units of
`eq:linear-functional-release`. -/
def scalarDPLinearStatistic (a : E p →L[ℝ] ℝ) (f : X → ℝ) (x : X) : ℝ :=
  M.scalarDPSensitivity a * (f x - ∫ y, f y ∂M.centerLaw)

/-- Centering a calibrated extremal query gives a minimum-sensitivity
statistic on the entire sample space, preserving every score direction. -/
theorem scalarDPLinearStatistic_calibrated_minimum
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0)
    (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (hcal : ∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) =
      a h / M.scalarDPSensitivity a) :
    M.ScalarDPCalibratedStatistic a (M.scalarDPLinearStatistic a f) ∧
      scalarOscillation (M.scalarDPLinearStatistic a f) = M.scalarDPSensitivity a := by
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure M.centerLaw
  let d := M.scalarDPSensitivity a
  let c : ℝ := ∫ x, f x ∂M.centerLaw
  have hd : 0 < d := M.scalarDPSensitivity_pos hident a ha
  have hfi : Integrable f M.centerLaw :=
    (memLp_top_of_bound hf.aestronglyMeasurable (1 / 2)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))).integrable le_top
  have hφ : M.ScalarDPCalibratedStatistic a (M.scalarDPLinearStatistic a f) := by
    refine ⟨(hf.sub_const c).const_mul d, ⟨d * (1 / 2 + |c|), ?_⟩, ?_, ?_⟩
    · intro x
      change |d * (f x - c)| ≤ _
      rw [abs_mul, abs_of_pos hd]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hb x) le_rfl)) hd.le
    · change (∫ x, d * (f x - c) ∂M.centerLaw) = 0
      rw [integral_const_mul, integral_sub hfi (integrable_const _)]
      simp [c]
    · intro h
      have hi : Integrable (fun x => ⟪M.score x, h⟫) M.centerLaw := M.scoreDirection_integrable h
      have hprod := hi.mul_bdd hf.aestronglyMeasurable
        (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))
      have heq : (fun x => ⟪M.score x, h⟫ * M.scalarDPLinearStatistic a f x) =
          fun x => d * (⟪M.score x, h⟫ * f x - ⟪M.score x, h⟫ * c) := by
        funext x
        dsimp [scalarDPLinearStatistic, d, c]
        ring
      have hzero : (∫ x, ⟪M.score x, h⟫ ∂M.centerLaw) = 0 := M.scoreDirection_integral_zero h
      rw [heq, integral_const_mul, integral_sub hprod (hi.mul_const c), integral_mul_const,
        hzero, zero_mul, sub_zero, hcal]
      change d * (a h / d) = _
      field_simp
  refine ⟨hφ, le_antisymm ?_ (M.scalarDPSensitivity_le_oscillation hident a _ hφ)⟩
  apply scalarOscillation_le_of_diameterLE
  intro x y
  change |d * (f x - c) - d * (f y - c)| ≤ d
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hd]
  have hxy : |f x - f y| ≤ 1 := by linarith [(abs_sub (f x) (f y)).trans (add_le_add (hb x) (hb y))]
  simpa using mul_le_mul_of_nonneg_left hxy hd.le

/-- The actual query bias equals the bias of the centered linear release. -/
theorem scalarDPLinearStatistic_bias
    (a : E p →L[ℝ] ℝ) (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (θ : U) :
    M.scalarDPQueryBias a a f θ.val =
      (∫ x, M.scalarDPLinearStatistic a f x ∂M.modelLaw θ) - a (θ.val - M.center) := by
  have hfi : Integrable f (M.modelLaw θ) :=
    (memLp_top_of_bound hf.aestronglyMeasurable (1 / 2)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))).integrable le_top
  simp only [scalarDPLinearStatistic, integral_const_mul, integral_sub hfi (integrable_const _),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, map_sub]
  rfl

/-- `eq:linear-functional-risk-decomposition` for the very same mechanism. -/
theorem scalarDPLinearStatistic_squaredRisk
    (a : E p →L[ℝ] ℝ) (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (θ : U) {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk (M.scalarDPQueryMechanism a a f hf hb n ε δ hε hδ)
      (iidLaw (M.modelLaw θ) n) (quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (scalarE1 (a θ.val))) =
      ENNReal.ofReal (((∫ x, M.scalarDPLinearStatistic a f x ∂M.modelLaw θ) -
          a (θ.val - M.center)) ^ 2 + variance (M.scalarDPLinearStatistic a f) (M.modelLaw θ) / n +
        M.scalarDPSensitivity a ^ 2 * (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
          (dpTau n ε δ) ^ 2) := by
  rw [M.scalarDPQueryMechanism_squaredRisk a a f hf hb θ hn hε hδ hγ,
    M.scalarDPLinearStatistic_bias a f hf hb θ]
  congr 1
  have hvar : variance (M.scalarDPLinearStatistic a f) (M.modelLaw θ) =
      M.scalarDPSensitivity a ^ 2 * variance f (M.modelLaw θ) := by
    unfold scalarDPLinearStatistic
    rw [variance_const_mul, variance_sub_const hf.aestronglyMeasurable]
  rw [hvar]


/-- `eq:linear-functional-release`: for positive sample size and nonzero
budget, the kernel is exactly the centered empirical mean plus independent
finite-budget noise in target units. -/
theorem scalarDPLinearStatistic_release_law
    (a : E p →L[ℝ] ℝ) (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) (S : Dataset X n) :
    (M.scalarDPQueryMechanism a a f hf hb n ε δ hε hδ).kernel S =
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).law.map
        (fun z => scalarE1 (a M.center + (n : ℝ)⁻¹ *
          ∑ i, M.scalarDPLinearStatistic a f (S i)) +
          (M.scalarDPSensitivity a / dpTau n ε δ) • z) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold scalarDPQueryMechanism dpFiniteBudgetAffineMeanMechanism
  rw [Mechanism.postprocess_apply, dpFiniteBudgetMeanMechanism_of_positive_scale _ hn hε hδ hγ,
    FiniteDimensionalCenteredNoise.mechanism_apply,
    FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw,
    FiniteDimensionalCenteredNoise.scaledNoise_law,
    FiniteDimensionalCenteredNoise.scaledLaw]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  apply PiLp.ext
  intro i
  fin_cases i
  simp [Function.comp_def, empiricalMean, dpUnitScalarStatistic,
    scalarE1, scalarDPLinearStatistic, EuclideanSpace.basisFun_apply,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring


/-- Every minimum-sensitivity centered statistic is the target-unit version
of one globally half-bounded calibrated query. The query is fixed before
any privacy budget or sample-size sequence is chosen. -/
theorem exists_scalarDPLinear_query_of_minimizer
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0) (φ : X → ℝ)
    (hφ : M.ScalarDPCalibratedStatistic a φ)
    (hmin : scalarOscillation φ = M.scalarDPSensitivity a) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1 / 2) ∧
      (∀ h : E p, (∫ x, ⟪M.score x, h⟫ * f x ∂M.centerLaw) =
        a h / M.scalarDPSensitivity a) ∧ M.scalarDPLinearStatistic a f = φ := by
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure M.centerLaw
  obtain ⟨hφm, ⟨B, hB⟩, hφzero, hφcal⟩ := hφ
  have hu : BddAbove (range φ) := ⟨B, by
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (hB x)).2⟩
  have hl : BddBelow (range φ) := ⟨-B, by
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (hB x)).1⟩
  have hdiam : DiameterLE φ (M.scalarDPSensitivity a) := by
    rw [← hmin]
    exact diameterLE_scalarOscillation φ hu hl
  obtain ⟨c, hc⟩ := exists_scalar_center hdiam
  let d := M.scalarDPSensitivity a
  have hd : 0 < d := M.scalarDPSensitivity_pos hident a ha
  let f : X → ℝ := fun x => (φ x - c) / d
  have hφi : Integrable φ M.centerLaw :=
    (memLp_top_of_bound hφm.aestronglyMeasurable B
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hB x))).integrable le_top
  have hmean : (∫ x, f x ∂M.centerLaw) = -c / d := by
    dsimp [f]
    rw [integral_div, integral_sub hφi (integrable_const _), hφzero]
    simp
  refine ⟨f, (hφm.sub_const c).div_const d, ?_, ?_, ?_⟩
  · intro x
    dsimp [f]
    rw [abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    simpa only [d, div_eq_mul_inv, mul_comm, one_mul] using hc x
  · intro h
    have hi : Integrable (fun x => ⟪M.score x, h⟫) M.centerLaw := M.scoreDirection_integrable h
    have hprod := hi.mul_bdd hφm.aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hB x))
    have hzero : (∫ x, ⟪M.score x, h⟫ ∂M.centerLaw) = 0 := M.scoreDirection_integral_zero h
    change (∫ x, ⟪M.score x, h⟫ * ((φ x - c) / d) ∂M.centerLaw) = a h / d
    simp only [← mul_div_assoc, mul_sub]
    rw [integral_div, integral_sub hprod (hi.mul_const c), integral_mul_const,
      hzero, zero_mul, sub_zero, hφcal]
  · funext x
    change d * (f x - ∫ y, f y ∂M.centerLaw) = φ x
    rw [hmean]
    dsimp [f]
    field_simp
    ring

/-- The sampling variance of the centered statistic has the sharp uniform
bound needed for the privacy-dominated risk. -/
theorem scalarDPLinearStatistic_variance_le
    (a : E p →L[ℝ] ℝ) (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2)
    (P : Measure X) [IsProbabilityMeasure P] :
    variance (M.scalarDPLinearStatistic a f) P ≤ M.scalarDPSensitivity a ^ 2 / 4 := by
  unfold scalarDPLinearStatistic
  rw [variance_const_mul, variance_sub_const hf.aestronglyMeasurable]
  simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left
    (dpUnitScalarStatistic_variance_le f hf hb P) (sq_nonneg (M.scalarDPSensitivity a))


/-- Every centered minimum-sensitivity statistic gives the original linear
release attaining both exact local risk limits on one admissible window.
The kernel and finite-sample risk identities identify the mechanism with
`eq:linear-functional-release`. -/
theorem exists_scalarDPLinear_efficiency_window [StandardBorelSpace X]
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E p →L[ℝ] ℝ) (ha : a ≠ 0) (φ : X → ℝ)
    (hφ : M.ScalarDPCalibratedStatistic a φ)
    (hmin : scalarOscillation φ = M.scalarDPSensitivity a)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 0))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ)) :
    ∃ (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1 / 2),
      M.scalarDPLinearStatistic a f = φ ∧
      ∃ R : ℕ → ℝ, (∀ n, 0 ≤ R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => R n / dpTau n (ε n) (δ n)) atTop (𝓝 0) ∧
      (∀ n, IsApproxDP (M.scalarDPQueryMechanism a a f hf hb n
        (ε n) (δ n) (hε n) (hδ n)) (ε n) (δ n)) ∧
      (∀ n, (fun h => M.center + (dpTau n (ε n) (δ n))⁻¹ • h) ''
        {h | ‖M.scoreHalfTangentCoordinate h‖ ≤ R n} ⊆ U) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        worstCaseQuadraticRisk M.modelLaw (fun θ : U => scalarE1 (a θ.val))
          (M.scalarDPQueryMechanism a a f hf hb n (ε n) (δ n) (hε n) (hδ n))
          (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) ∧
      Tendsto (fun n => ENNReal.ofReal ((dpTau n (ε n) (δ n)) ^ 2) *
        approxDPMinimaxRisk M.modelLaw (fun θ : U => scalarE1 (a θ.val)) n (ε n) (δ n)
          (ContinuousLinearMap.id ℝ (E 1))
          (M.scoreHalfTangentWindow R (fun n => dpTau n (ε n) (δ n)) n)) atTop
        (𝓝 (ENNReal.ofReal (M.scalarDPSensitivity a ^ 2 * scalarProfileMoment κ))) := by
  obtain ⟨f, hf, hb, hcal, hφeq⟩ := M.exists_scalarDPLinear_query_of_minimizer hident a ha φ hφ hmin
  refine ⟨f, hf, hb, hφeq, ?_⟩
  exact M.exists_scalarDPQuery_efficiency_window hident a ha a a.hasFDerivAt f hf hb hcal
    ε δ hε hδ hτ hlam hκ0 hκ1 hκ

end FormalDP.CentralL1DensityModel

namespace FormalDP.CentralL1DensityModel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set (E 1)}

/-- The original one-dimensional score geometry is homogeneous in its sole coordinate. -/
theorem oneDimensional_score_norm (M : CentralL1DensityModel μ U) (h : E 1) :
    ‖M.scoreHalfTangentCoordinate h‖ = |h 0| *
      ‖M.scoreHalfTangentCoordinate (scalarE1 1)‖ := by
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  change ‖A h‖ = |h 0| * ‖A (scalarE1 1)‖
  have he : h = h 0 • scalarE1 1 := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [scalarE1, EuclideanSpace.basisFun_apply]
  conv_lhs => rw [he]
  rw [map_smul, norm_smul, Real.norm_eq_abs]

/-- The manuscript's one-dimensional dual sensitivity formula,
with the actual half-L1 score norm and arbitrary target derivative. -/
theorem scalarDPSensitivity_oneDimensional (M : CentralL1DensityModel μ U)
    (hident : Function.Injective (dpAmbientScoreMap M.centerLaw M.score
      (M.score_integrable.integrable (by norm_num)) M.score_centered))
    (a : E 1 →L[ℝ] ℝ) :
    M.scalarDPSensitivity a = |a (scalarE1 1)| /
      ‖M.scoreHalfTangentCoordinate (scalarE1 1)‖ := by
  let A := dpAmbientScoreMap M.centerLaw M.score
    (M.score_integrable.integrable (by norm_num)) M.score_centered
  have hrecon (x : E 1) : x = x 0 • scalarE1 1 := by
    apply PiLp.ext
    intro i
    fin_cases i
    simp [scalarE1, EuclideanSpace.basisFun_apply]
  have hcoord (x : E 1) : a x = x 0 * a (scalarE1 1) := by
    conv_lhs => rw [hrecon x]
    rw [map_smul, smul_eq_mul]
  have hnorm (x : E 1) : ‖A x‖ = |x 0| * ‖A (scalarE1 1)‖ := by
    conv_lhs => rw [hrecon x]
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have he : scalarE1 (1 : ℝ) ≠ 0 := by
    intro hz
    have hh := congrArg (fun x : E 1 => x 0) hz
    simp [scalarE1, EuclideanSpace.basisFun_apply] at hh
  have hq : 0 < ‖A (scalarE1 1)‖ := norm_pos_iff.mpr (fun hz => he (hident (by simpa using hz)))
  obtain ⟨hd, ⟨x, hx, hax⟩, L, hL, hLn⟩ := scalarSliceDualNorm_duality A a hident
  change scalarSliceDualNorm A a = |a (scalarE1 1)| / ‖A (scalarE1 1)‖
  apply le_antisymm
  · apply (le_div_iff₀ hq).mpr
    rw [← hax, hcoord]
    rw [hnorm] at hx
    have hp : x 0 * a (scalarE1 1) ≤ |x 0| * |a (scalarE1 1)| := by
      simpa only [abs_mul] using le_abs_self (x 0 * a (scalarE1 1))
    nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg (a (scalarE1 1))),
      mul_le_mul_of_nonneg_right hp hq.le]
  · apply (div_le_iff₀ hq).mpr
    have hh := L.le_opNorm (A (scalarE1 1))
    rw [hL, hLn, Real.norm_eq_abs] at hh
    exact hh

end FormalDP.CentralL1DensityModel
