import FormalDP.Papers.PreciseEfficiency.Setup.DPScales
import FormalDP.Privacy.Profile
import FormalDP.Privacy.ApproximateDPTruncatedLaplaceCalibration

/-!
# DP profile calibration

This module connects the finite-budget calibration from `DPScales` to the
event-wise profile-kernel interface.  The query sensitivity is stated on the
actual dataset space, so the resulting mechanism remains private on every
input, including inputs outside the statistical parameter neighborhood.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FormalDP

variable {X E Z : Type*} [MeasurableSpace X] [MeasurableSpace E]
  [MeasurableSpace Z] [PseudoMetricSpace E]
variable {κ ε δ : ℝ} {n : ℕ}

theorem profileFactor_calibrated_le
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    profileFactor κ (dpCalibratedEta κ ε δ) ≤ approxDPFactor ε := by
  unfold profileFactor approxDPFactor
  apply ENNReal.ofReal_le_ofReal
  exact (Real.exp_le_exp).mpr
    (dpCalibratedEta_mul_kappa_le_epsilon hκ hκ1 hε hδ)

theorem profileDefect_calibrated_le
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    profileDefect κ (dpCalibratedEta κ ε δ) ≤ approxDPDefect δ := by
  by_cases hκ0 : κ = 0
  · subst κ
    simp [profileDefect, approxDPDefect, dpCalibratedEta_eq_delta,
      dpProfileDelta_zero hδ]
  by_cases hκone : κ = 1
  · subst κ
    simp [profileDefect, dpProfileDelta_one]
  have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  have hκlt : κ < 1 := lt_of_le_of_ne hκ1 hκone
  have hexp := dpCalibratedEta_exp_sub_one_le hκpos hκlt hε hδ
  have hnum : (1 - κ) * (Real.exp (κ * dpCalibratedEta κ ε δ) - 1) ≤ κ * δ := by
    calc
      (1 - κ) * (Real.exp (κ * dpCalibratedEta κ ε δ) - 1) ≤
          (1 - κ) * (κ * δ / (1 - κ)) :=
        mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hκ1)
      _ = κ * δ := by
        field_simp [ne_of_gt (sub_pos.mpr hκlt)]
  have hdiv :
      (1 - κ) * (Real.exp (κ * dpCalibratedEta κ ε δ) - 1) / κ ≤ δ := by
    apply (div_le_iff₀ hκpos).mpr
    simpa [mul_comm] using hnum
  unfold profileDefect dpProfileDelta
  rw [dpProfilePhi_eq_exp_sub_one_div hκpos]
  apply ENNReal.ofReal_le_ofReal
  convert hdiv using 1; ring

/- Both inequalities are often consumed together when a profile kernel is
   pulled back to datasets.  Keeping this pair as one theorem makes the
   endpoint cases `κ = 0` and `κ = 1` part of the same interface. -/
theorem profile_calibrated_bounds
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    profileFactor κ (dpCalibratedEta κ ε δ) ≤ approxDPFactor ε ∧
      profileDefect κ (dpCalibratedEta κ ε δ) ≤ approxDPDefect δ := by
  exact ⟨profileFactor_calibrated_le hκ hκ1 hε hδ,
    profileDefect_calibrated_le hκ hκ1 hε hδ⟩

/-- A calibrated profile kernel is DP whenever the query has the calibrated
sensitivity on every ordered adjacent dataset pair. -/
theorem isApproxDP_of_profileKernel_of_calibration
    (K : ProfileKernel κ E Z) (q : Dataset X n → E) (hq : Measurable q)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hSens : ∀ S T : Dataset X n, Adjacent S T →
      dist (q S) (q T) ≤ dpCalibratedEta κ ε δ) :
    IsApproxDP (K.mechanism q hq) ε δ := by
  apply isApproxDP_of_profileKernel K q hq
  · intro S T hST
    exact (profileFactor_mono_of_le hκ (hSens S T hST)).trans
      (profileFactor_calibrated_le hκ hκ1 hε hδ)
  · intro S T hST
    exact (profileDefect_mono_of_le hκ hκ1 dist_nonneg (hSens S T hST)).trans
      (profileDefect_calibrated_le hκ hκ1 hε hδ)

/-- Interior budget shares determine the actual normalized decay and support
radius. These are distributional parameters, independent of a risk formula. -/
theorem dpTruncatedLaplace_normalized_parameters_tendsto
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ᶠ n in Filter.atTop, 0 < ε n)
    (hδpos : ∀ᶠ n in Filter.atTop, 0 < δ n)
    (hε0 : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (hshare : Filter.Tendsto (fun n => dpKappa (ε n) (δ n)) Filter.atTop (𝓝 κ))
    (hκpos : 0 < κ) (hκlt : κ < 1) :
    Filter.Tendsto (fun n => ε n / dpGamma (ε n) (δ n)) Filter.atTop (𝓝 κ) ∧
    Filter.Tendsto (fun n => ε n * dpTruncatedLaplaceRadius (ε n) (δ n))
      Filter.atTop (𝓝 (Real.log (1 + κ / (2 * (1 - κ))))) ∧
    Filter.Tendsto
      (fun n => dpGamma (ε n) (δ n) * dpTruncatedLaplaceRadius (ε n) (δ n))
      Filter.atTop (𝓝 (Real.log (1 + κ / (2 * (1 - κ))) / κ)) := by
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) := by
    filter_upwards [hεpos, hδpos] with n hεn hδn
    unfold dpGamma
    have hexp : 1 < Real.exp (ε n) := by
      simpa using (Real.exp_lt_exp.mpr hεn)
    linarith
  have hγ0 : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 :=
    hγpos.mono fun _ h => h.ne'
  have hshare' : Tendsto
      (fun n => (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n))
      atTop (𝓝 κ) := by
    simpa only [dpKappa_eq_ratio] using hshare
  have hepsratio : Tendsto
      (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 κ) :=
    dpEpsilonRatio_tendsto ε δ hε0 hshare'
  have hdeltaRatio : Tendsto
      (fun n => δ n / dpGamma (ε n) (δ n)) atTop (𝓝 (1 - κ)) :=
    dpDeltaRatio_tendsto ε δ hshare' hγ0
  have hden : 1 - κ ≠ 0 := by linarith
  have hratioA0 : Tendsto
      (fun n =>
        ((Real.exp (ε n) - 1) / dpGamma (ε n) (δ n)) /
          (δ n / dpGamma (ε n) (δ n)))
      atTop (𝓝 (κ / (1 - κ))) := by
    exact hshare'.div hdeltaRatio hden
  have hratioA : Tendsto
      (fun n => (Real.exp (ε n) - 1) / δ n)
      atTop (𝓝 (κ / (1 - κ))) := by
    apply Filter.Tendsto.congr' ?_ hratioA0
    filter_upwards [hγ0, hδpos] with n hγn hδn
    field_simp [hγn, hδn.ne']
  have harg : Tendsto
      (fun n => 1 + (Real.exp (ε n) - 1) / (2 * δ n))
      atTop (𝓝 (1 + κ / (2 * (1 - κ)))) := by
    have hhalf := hratioA.div_const (2 : ℝ)
    have hsum := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hhalf
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsum
  have hargpos : 0 < 1 + κ / (2 * (1 - κ)) := by
    have hk1 : 0 < 1 - κ := sub_pos.mpr hκlt
    positivity
  have hlog : Tendsto
      (fun n => Real.log (1 + (Real.exp (ε n) - 1) / (2 * δ n)))
      atTop (𝓝 (Real.log (1 + κ / (2 * (1 - κ))))) := by
    exact (Real.continuousAt_log hargpos.ne').tendsto.comp harg
  have hprod : Tendsto
      (fun n => ε n * dpTruncatedLaplaceRadius (ε n) (δ n))
      atTop (𝓝 (Real.log (1 + κ / (2 * (1 - κ))))) := by
    apply Filter.Tendsto.congr' ?_ hlog
    filter_upwards [hεpos] with n hεn
    exact (dpTruncatedLaplaceRadius_mul_rate hεn.ne').symm
  refine ⟨hepsratio, hprod, ?_⟩
  have hlim := hprod.div hepsratio hκpos.ne'
  apply hlim.congr'
  filter_upwards [hεpos, hγ0] with n hεn hγn
  change ε n * dpTruncatedLaplaceRadius (ε n) (δ n) /
    (ε n / dpGamma (ε n) (δ n)) = _
  field_simp [hεn.ne', hγn]

/-- A limiting pure share forces the normalized radius to diverge, even though
all finite-sample delta budgets remain positive. -/
theorem dpTruncatedLaplace_normalized_parameters_tendsto_one
    (ε δ : ℕ → ℝ)
    (hεpos : ∀ᶠ n in atTop, 0 < ε n)
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 1)) :
    Tendsto (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 1) ∧
    Tendsto (fun n => ε n * dpTruncatedLaplaceRadius (ε n) (δ n)) atTop atTop ∧
    Tendsto (fun n => dpGamma (ε n) (δ n) * dpTruncatedLaplaceRadius (ε n) (δ n))
      atTop atTop := by
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) := by
    filter_upwards [hεpos, hδpos] with n hnε hnδ
    unfold dpGamma
    have he : 1 < Real.exp (ε n) := by simpa using Real.exp_lt_exp.mpr hnε
    linarith
  have hγ0 := hγpos.mono (fun _ h => h.ne')
  have hs : Tendsto
      (fun n => (Real.exp (ε n) - 1) / dpGamma (ε n) (δ n)) atTop (𝓝 1) := by
    simpa only [dpKappa_eq_ratio] using hshare
  have hr := dpEpsilonRatio_tendsto ε δ hε0 hs
  have hd : Tendsto (fun n => δ n / dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    simpa using dpDeltaRatio_tendsto ε δ hs hγ0
  have hdpos : ∀ᶠ n in atTop, 0 < δ n / dpGamma (ε n) (δ n) := by
    filter_upwards [hδpos, hγpos] with n hnδ hnγ
    exact div_pos hnδ hnγ
  have hinv := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hd, hdpos⟩)
  have hAδ : Tendsto (fun n => (Real.exp (ε n) - 1) / δ n) atTop atTop := by
    have h := hs.pos_mul_atTop (by norm_num) hinv
    apply h.congr'
    filter_upwards [hδpos, hγ0] with n hnδ hnγ
    change ((Real.exp (ε n) - 1) / dpGamma (ε n) (δ n)) *
      (δ n / dpGamma (ε n) (δ n))⁻¹ = _
    field_simp
  have harg : Tendsto (fun n => 1 + (Real.exp (ε n) - 1) / (2 * δ n))
      atTop atTop := by
    have hhalf := hAδ.atTop_mul_const (by norm_num : 0 < (1 / 2 : ℝ))
    have h := tendsto_const_nhds.add_atTop hhalf (C := (1 : ℝ))
    convert h using 1
    funext n
    ring
  have hprod : Tendsto (fun n => ε n * dpTruncatedLaplaceRadius (ε n) (δ n))
      atTop atTop := by
    apply (Real.tendsto_log_atTop.comp harg).congr'
    filter_upwards [hεpos] with n hn
    exact (dpTruncatedLaplaceRadius_mul_rate hn.ne').symm
  refine ⟨hr, hprod, ?_⟩
  have hi : Tendsto (fun n => (ε n / dpGamma (ε n) (δ n))⁻¹) atTop (𝓝 1) := by
    simpa using hr.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  apply (hprod.atTop_mul_pos (by norm_num) hi).congr'
  filter_upwards [hεpos, hγ0] with n hnε hnγ
  change (ε n * dpTruncatedLaplaceRadius (ε n) (δ n)) *
    (ε n / dpGamma (ε n) (δ n))⁻¹ = _
  field_simp

/-- At zero limiting share the normalized truncated radius tends to one half;
the apparent zero-over-zero ratio is resolved using the logarithm slope. -/
theorem dpTruncatedLaplace_normalized_parameters_tendsto_zero
    (ε δ : ℕ → ℝ)
    (hεpos : ∀ᶠ n in atTop, 0 < ε n)
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => dpGamma (ε n) (δ n) * dpTruncatedLaplaceRadius (ε n) (δ n))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  let a : ℕ → ℝ := fun n => Real.exp (ε n) - 1
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa [a] using ((Real.continuous_exp.tendsto 0).comp hε0).sub_const 1
  have hapos : ∀ᶠ n in atTop, 0 < a n := by
    filter_upwards [hεpos] with n hn
    exact sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr hn)
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) := by
    filter_upwards [hεpos, hδpos] with n hnε hnδ
    exact dpGamma_pos_of_epsilon_pos hnε hnδ.le
  have hs : Tendsto (fun n => a n / dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    simpa only [a, dpKappa_eq_ratio] using hshare
  have hd : Tendsto (fun n => δ n / dpGamma (ε n) (δ n)) atTop (𝓝 1) := by
    simpa using dpDeltaRatio_tendsto ε δ hs (hγpos.mono (fun _ h => h.ne'))
  have haa : Tendsto (fun n => a n / a n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hapos] with n hn
    simp [hn.ne']
  have hea : Tendsto (fun n => ε n / a n) atTop (𝓝 1) := by
    simpa [a] using log_one_add_div_tendsto a a ha0 haa
  have hae : Tendsto (fun n => a n / ε n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hea.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  let u : ℕ → ℝ := fun n => a n / (2 * δ n)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (hs.div hd (by norm_num)).div_const 2
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [hγpos, hδpos] with n hnγ hnδ
    dsimp [u]
    field_simp
  have hrel : Tendsto (fun n => u n / (ε n / dpGamma (ε n) (δ n)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (hae.mul (hd.inv₀ (by norm_num : (1 : ℝ) ≠ 0))).div_const 2
    simp only [inv_one, one_mul] at h
    apply h.congr'
    filter_upwards [hεpos, hδpos, hγpos] with n hnε hnδ hnγ
    dsimp [u]
    field_simp
  have hl := log_one_add_div_tendsto u
    (fun n => ε n / dpGamma (ε n) (δ n)) hu hrel
  refine ⟨dpEpsilonRatio_tendsto ε δ hε0 hs, ?_⟩
  apply hl.congr'
  filter_upwards [hεpos, hγpos] with n hnε hnγ
  dsimp [u, a, dpTruncatedLaplaceRadius]
  field_simp

end FormalDP
end
