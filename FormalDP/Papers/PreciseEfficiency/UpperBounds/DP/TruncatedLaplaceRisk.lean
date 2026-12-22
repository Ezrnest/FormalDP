import FormalDP.PrivateStatistics.Risk.ApproximateDPTruncatedLaplace
import FormalDP.Privacy.ApproximateDPTruncatedLaplaceCalibration
import FormalDP.Probability.TruncatedLaplaceLimits
import FormalDP.Probability.TruncatedLaplaceMoments
import FormalDP.Probability.TruncatedLaplaceWeakConvergence
import FormalDP.Probability.ProfileNoise
import FormalDP.Privacy.ProfileNoise
import FormalDP.Statistics.Decision.Risk
import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration

/-!
# Papers / PreciseEfficiency / UpperBounds / DP / TruncatedLaplaceRisk

The interior budget-share limit for the calibrated truncated-Laplace release.
The theorem keeps the positivity of the actual budgets and the strict interior
condition `0 < κ < 1` explicit; the uniform and untruncated-Laplace endpoints
are handled by their dedicated modules.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-! ### Mechanism risk representation -/

/-- A constant-query truncated-Laplace release has real squared risk equal
to the centred noise second moment.  The positivity hypotheses are retained
because the release kernel is only defined for a positive decay and radius. -/
theorem mechanismRisk_truncatedLaplaceRelease_constant_toReal_eq
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (mechanismRisk
      (truncatedLaplaceRelease (fun _ : Dataset X m => θ)
        measurable_const κ L hκ hL) P
      (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal =
      ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ L := by
  rw [mechanismRisk_truncatedLaplaceRelease_constant P θ κ L hκ hL]
  rw [ENNReal.toReal_ofReal]
  exact integral_nonneg (fun x => sq_nonneg x)

/-! ### Interior normalized noise moment -/

/-- For an interior limiting share, the calibrated truncated-Laplace noise has
the paper's normalized second-moment limit.  The proof reduces the budget
formula to the two dimensionless limits `ε/γ → κ` and
`(ε-1)/(2δ) → κ/(2(1-κ))`, then invokes the probability-layer transfer
principle.
-/
theorem dpTruncatedLaplace_scaled_secondMoment_tendsto
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ᶠ n in atTop, 0 < ε n)
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (_hδ0 : Tendsto δ atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκpos : 0 < κ) (hκlt : κ < 1) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n))))
      atTop
      (𝓝 (truncatedLaplaceMomentProfile
        (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2)) := by
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) := by
    filter_upwards [hεpos, hδpos] with n hεn hδn
    unfold dpGamma
    have hexp : 1 < Real.exp (ε n) := by
      simpa using (Real.exp_lt_exp.mpr hεn)
    linarith
  have hγ0 : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0 :=
    hγpos.mono fun _ h => h.ne'
  obtain ⟨hepsratio, hprod, _⟩ := dpTruncatedLaplace_normalized_parameters_tendsto
    ε δ hεpos hδpos hε0 hshare hκpos hκlt
  have hLpos : ∀ᶠ n in atTop,
      0 < dpTruncatedLaplaceRadius (ε n) (δ n) := by
    filter_upwards [hεpos, hδpos] with n hnε hnδ
    exact dpTruncatedLaplaceRadius_pos hnε hnδ
  have ht : 0 < Real.log (1 + κ / (2 * (1 - κ))) := by
    apply Real.log_pos
    have hk1 : 0 < 1 - κ := sub_pos.mpr hκlt
    have hkfrac : 0 < κ / (2 * (1 - κ)) := by positivity
    linarith
  exact truncatedLaplaceLaw_scaled_integral_sq_tendsto
    ε (fun n => dpGamma (ε n) (δ n))
    (fun n => dpTruncatedLaplaceRadius (ε n) (δ n))
    (Real.log (1 + κ / (2 * (1 - κ)))) κ
    hεpos hγ0 hLpos hprod hepsratio ht hκpos.ne'

/- The interior normalized moment is also an actual mechanism-risk limit for
a constant query.  Pointwise positivity of the two budget coordinates is
used only to form the release kernel at every index; the limiting share and
all analytic assumptions are inherited from the preceding moment theorem. -/
theorem dpTruncatedLaplace_constant_risk_scaled_secondMoment_tendsto
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n)
    (hδpos : ∀ n, 0 < δ n)
    (hLpos : ∀ n, 0 < dpTruncatedLaplaceRadius (ε n) (δ n))
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκpos : 0 < κ) (hκlt : κ < 1) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (mechanismRisk
          (truncatedLaplaceRelease (fun _ : Dataset X m => θ)
            measurable_const (ε n)
            (dpTruncatedLaplaceRadius (ε n) (δ n))
            (hεpos n)
            (hLpos n)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal)
      atTop
      (𝓝 (truncatedLaplaceMomentProfile
        (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2)) := by
  have hεpos' : ∀ᶠ n in atTop, 0 < ε n :=
    Filter.Eventually.of_forall hεpos
  have hδpos' : ∀ᶠ n in atTop, 0 < δ n :=
    Filter.Eventually.of_forall hδpos
  have hmoment := dpTruncatedLaplace_scaled_secondMoment_tendsto
    ε δ hεpos' hδpos' hε0 hδ0 hshare hκpos hκlt
  apply hmoment.congr'
  filter_upwards [] with n
  rw [mechanismRisk_truncatedLaplaceRelease_constant_toReal_eq
    P θ (ε n) (dpTruncatedLaplaceRadius (ε n) (δ n))
    (hεpos n) (hLpos n)]

/- The finite-budget privacy certificate also assembles pointwise over a
   moving sequence.  The query sensitivity is deliberately kept as a
   hypothesis: this theorem only packages the canonical radius, and does not
   infer sensitivity from a query's range or from its risk. -/
theorem isApproxDP_dpTruncatedLaplaceRelease_sequence_of_sensitivity
    (q : ℕ → Dataset X m → ℝ) (hq : ∀ n, Measurable (q n))
    (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (hSens : ∀ n, ∀ S T : Dataset X m, Adjacent S T →
      |q n S - q n T| ≤
        min (dpTruncatedLaplaceRadius (ε n) (δ n)) 1) :
    ∀ n, IsApproxDP
      (truncatedLaplaceRelease (q n) (hq n) (ε n)
        (dpTruncatedLaplaceRadius (ε n) (δ n)) (hε n)
        (dpTruncatedLaplaceRadius_pos (hε n) (hδ n))) (ε n) (δ n) := by
  intro n
  exact isApproxDP_truncatedLaplaceRelease_of_dpRadius
    (q n) (hq n) (hε n) (hδ n) (hSens n)

/- A general query inherits the interior normalized noise limit through the
   exact additive risk identity.  Both the sample law and query may move with
   n; the only query-side asymptotic input is the displayed finite,
   normalized query contribution.  The theorem is a risk transfer result and
   therefore keeps the privacy sensitivity certificate separate above. -/
theorem dpTruncatedLaplaceRelease_scaledRisk_tendsto_of_query_sequence_term
    (P : ℕ → Measure (Dataset X m)) [∀ n, IsProbabilityMeasure (P n)]
    (q : ℕ → Dataset X m → ℝ) (hq : ∀ n, Measurable (q n))
    (θ ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκpos : 0 < κ) (hκlt : κ < 1)
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (mechanismRisk
          (truncatedLaplaceRelease (q n) (hq n) (ε n)
            (dpTruncatedLaplaceRadius (ε n) (δ n)) (hε n)
            (dpTruncatedLaplaceRadius_pos (hε n) (hδ n))) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop
      (𝓝 (truncatedLaplaceMomentProfile
        (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2)) := by
  have hL : ∀ n, 0 < dpTruncatedLaplaceRadius (ε n) (δ n) := by
    intro n
    exact dpTruncatedLaplaceRadius_pos (hε n) (hδ n)
  have hnoise := dpTruncatedLaplace_scaled_secondMoment_tendsto
    ε δ (Filter.Eventually.of_forall hε)
      (Filter.Eventually.of_forall hδ) hε0 hδ0 hshare hκpos hκlt
  exact mechanismRisk_truncatedLaplaceRelease_scaledRisk_tendsto_of_query_term
    P q hq θ ε (fun n => dpTruncatedLaplaceRadius (ε n) (δ n))
      (fun n => (dpGamma (ε n) (δ n)) ^ 2)
      (truncatedLaplaceMomentProfile
        (Real.log (1 + κ / (2 * (1 - κ)))) / κ ^ 2)
      hε hL hquery hquery_term hnoise

/-- Every limiting share in `[0, 1]` gives an eventual uniform fourth-moment
bound for the actual normalized noise, including both endpoints. -/
theorem dpTruncatedLaplace_scaled_fourthMoment_eventually_bounded
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ᶠ n in atTop, 0 < ε n)
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ n in atTop,
      (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂
        (truncatedLaplaceLaw (ε n) (dpTruncatedLaplaceRadius (ε n) (δ n))).map
          (fun x => dpGamma (ε n) (δ n) * x)) ≤ C := by
  by_cases hzero : κ = 0
  · subst κ
    obtain ⟨_, hrad⟩ := dpTruncatedLaplace_normalized_parameters_tendsto_zero
      ε δ hεpos hδpos hε0 hshare
    refine ⟨1, by simp, ?_⟩
    have hbound := hrad.eventually (eventually_le_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hεpos, hδpos, hbound] with n hnε hnδ hn
    have hg := dpGamma_pos_of_epsilon_pos hnε hnδ.le
    have hL := dpTruncatedLaplaceRadius_pos hnε hnδ
    rw [truncatedLaplaceLaw_map_mul hnε hL hg]
    apply (truncatedLaplaceLaw_lintegral_fourth_le_of_support _ _
      (div_pos hnε hg) (mul_pos hg hL)).trans
    have hp : (dpGamma (ε n) (δ n) * dpTruncatedLaplaceRadius (ε n) (δ n)) ^ 4 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_pos hg hL).le hn 4
    exact (ENNReal.ofReal_le_ofReal hp).trans (by simp)
  have hκ : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hzero)
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) := by
    filter_upwards [hεpos, hδpos] with n hnε hnδ
    unfold dpGamma
    have he : 1 < Real.exp (ε n) := by simpa using Real.exp_lt_exp.mpr hnε
    linarith
  have hrate : Tendsto (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 κ) :=
    dpEpsilonRatio_tendsto ε δ hε0 (by simpa only [dpKappa_eq_ratio] using hshare)
  have hprod_lower : ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      b ≤ ε n * dpTruncatedLaplaceRadius (ε n) (δ n) := by
    by_cases hone : κ = 1
    · subst κ
      obtain ⟨_, hp, _⟩ := dpTruncatedLaplace_normalized_parameters_tendsto_one
        ε δ hεpos hδpos hε0 hshare
      exact ⟨1, by norm_num, hp.eventually (eventually_ge_atTop 1)⟩
    · have hκlt : κ < 1 := lt_of_le_of_ne hκ1 hone
      obtain ⟨_, hp, _⟩ := dpTruncatedLaplace_normalized_parameters_tendsto
        ε δ hεpos hδpos hε0 hshare hκ hκlt
      let t := Real.log (1 + κ / (2 * (1 - κ)))
      have ht : 0 < t := by
        apply Real.log_pos
        have hden : 0 < 2 * (1 - κ) := by linarith
        have hh := div_pos hκ hden
        linarith
      exact ⟨t / 2, by positivity, hp.eventually (eventually_ge_nhds (by linarith))⟩
  obtain ⟨b, hb, hprod⟩ := hprod_lower
  refine ⟨ENNReal.ofReal (24 / ((κ / 2) ^ 4 * (1 - Real.exp (-b)))),
    ENNReal.ofReal_ne_top, ?_⟩
  have hr := hrate.eventually (eventually_ge_nhds (by linarith : κ / 2 < κ))
  filter_upwards [hεpos, hδpos, hγpos, hr, hprod] with n hnε hnδ hnγ hnr hnp
  exact truncatedLaplaceLaw_scaled_lintegral_fourth_le
    (ε n) (dpTruncatedLaplaceRadius (ε n) (δ n)) (dpGamma (ε n) (δ n))
    (κ / 2) b hnε (dpTruncatedLaplaceRadius_pos hnε hnδ) hnγ
    (by positivity) hb hnr hnp

/-- With positive budgets at each index, the finite initial segment also has
finite moments, so the asymptotic fourth-moment bound is uniform over all n. -/
theorem dpTruncatedLaplace_scaled_fourthMoment_uniformly_bounded
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂
        (truncatedLaplaceLaw (ε n) (dpTruncatedLaplaceRadius (ε n) (δ n))).map
          (fun x => dpGamma (ε n) (δ n) * x)) ≤ C := by
  let f : ℕ → ℝ≥0∞ := fun n => ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 4) ∂
    (truncatedLaplaceLaw (ε n) (dpTruncatedLaplaceRadius (ε n) (δ n))).map
      (fun x => dpGamma (ε n) (δ n) * x)
  have hf (n : ℕ) : f n ≠ ∞ := by
    have hγ : 0 < dpGamma (ε n) (δ n) := by
      unfold dpGamma
      have he : 1 < Real.exp (ε n) := by simpa using Real.exp_lt_exp.mpr (hεpos n)
      linarith [hδpos n]
    have hL := dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n)
    dsimp [f]
    rw [truncatedLaplaceLaw_map_mul (hεpos n) hL hγ]
    exact ne_of_lt ((truncatedLaplaceLaw_lintegral_fourth_le_of_support _ _
      (div_pos (hεpos n) hγ) (mul_pos hγ hL)).trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨C, hC, htail⟩ := dpTruncatedLaplace_scaled_fourthMoment_eventually_bounded
    ε δ (Eventually.of_forall hεpos) (Eventually.of_forall hδpos) hε0 hshare hκ hκ1
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  refine ⟨C + ∑ n ∈ Finset.range N, f n, ENNReal.add_ne_top.mpr
    ⟨hC, ENNReal.sum_ne_top.mpr (fun n _ => hf n)⟩, ?_⟩
  intro n
  by_cases hn : n < N
  · exact (Finset.single_le_sum (fun i _ => (zero_le : 0 ≤ f i))
      (Finset.mem_range.mpr hn)).trans (le_add_left le_rfl)
  · exact (hN n (Nat.le_of_not_gt hn)).trans (le_add_right le_rfl)

/-- Actual gamma-normalized finite-budget truncated-Laplace noise law. -/
def dpTruncatedLaplaceNormalizedLaw (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ProbabilityMeasure ℝ :=
  (truncatedLaplaceProbabilityMeasure ε (dpTruncatedLaplaceRadius ε δ) hε
    (dpTruncatedLaplaceRadius_pos hε hδ)).map
      (f := fun x => dpGamma ε δ * x) (by fun_prop)

@[simp] theorem dpTruncatedLaplaceNormalizedLaw_coe
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (dpTruncatedLaplaceNormalizedLaw ε δ hε hδ : Measure ℝ) =
      (truncatedLaplaceLaw ε (dpTruncatedLaplaceRadius ε δ)).map
        (fun x => dpGamma ε δ * x) := rfl

/-- Rescaling gives the normalized rate and radius at the actual-law level. -/
theorem dpTruncatedLaplaceNormalizedLaw_eq_parameters
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    dpTruncatedLaplaceNormalizedLaw ε δ hε hδ =
      truncatedLaplaceProbabilityMeasure (ε / dpGamma ε δ)
        (dpGamma ε δ * dpTruncatedLaplaceRadius ε δ)
        (div_pos hε (dpGamma_pos_of_epsilon_pos hε hδ.le))
        (mul_pos (dpGamma_pos_of_epsilon_pos hε hδ.le)
          (dpTruncatedLaplaceRadius_pos hε hδ)) := by
  apply Subtype.ext
  exact truncatedLaplaceLaw_map_mul hε (dpTruncatedLaplaceRadius_pos hε hδ)
    (dpGamma_pos_of_epsilon_pos hε hδ.le)

/-- Interior shares determine the weak limit of the actual scaled noise law,
not only its second moment. -/
theorem dpTruncatedLaplaceNormalizedLaw_tendsto
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n))
      atTop (𝓝 (truncatedLaplaceProbabilityMeasure κ
        (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ (by
          apply div_pos _ hκ
          apply Real.log_pos
          have hd : 0 < 2 * (1 - κ) := by linarith
          have hh := div_pos hκ hd
          linarith))) := by
  obtain ⟨hrate, _, hradius⟩ := dpTruncatedLaplace_normalized_parameters_tendsto
    ε δ (Eventually.of_forall hεpos) (Eventually.of_forall hδpos) hε0 hshare hκ hκ1
  simp_rw [dpTruncatedLaplaceNormalizedLaw_eq_parameters]
  exact truncatedLaplaceProbabilityMeasure_tendsto hκ _
    (fun n => ε n / dpGamma (ε n) (δ n))
    (fun n => dpGamma (ε n) (δ n) * dpTruncatedLaplaceRadius (ε n) (δ n))
    (fun n => div_pos (hεpos n) (dpGamma_pos_of_epsilon_pos (hεpos n) (hδpos n).le))
    (fun n => mul_pos (dpGamma_pos_of_epsilon_pos (hεpos n) (hδpos n).le)
      (dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n))) hrate hradius

/-- The pure limiting share gives the actual rate-one Laplace weak limit,
while each finite-budget law may still have positive delta and finite support. -/
theorem dpTruncatedLaplaceNormalizedLaw_tendsto_one
    (ε δ : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 1)) :
    Tendsto (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n))
      atTop (𝓝 (laplaceRateProbabilityMeasure 1 (by norm_num))) := by
  obtain ⟨hrate, _, hradius⟩ := dpTruncatedLaplace_normalized_parameters_tendsto_one
    ε δ (Eventually.of_forall hεpos) (Eventually.of_forall hδpos) hε0 hshare
  simp_rw [dpTruncatedLaplaceNormalizedLaw_eq_parameters]
  exact truncatedLaplaceProbabilityMeasure_tendsto_of_radius_tendsto_atTop (by norm_num)
    (fun n => ε n / dpGamma (ε n) (δ n))
    (fun n => dpGamma (ε n) (δ n) * dpTruncatedLaplaceRadius (ε n) (δ n))
    (fun n => div_pos (hεpos n) (dpGamma_pos_of_epsilon_pos (hεpos n) (hδpos n).le))
    (fun n => mul_pos (dpGamma_pos_of_epsilon_pos (hεpos n) (hδpos n).le)
      (dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n))) hrate hradius

/-- The zero limiting share gives the actual uniform weak limit on `[-1/2, 1/2]`. -/
theorem dpTruncatedLaplaceNormalizedLaw_tendsto_zero
    (ε δ : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n))
      atTop (𝓝 (uniformRadiusProbabilityMeasure (1 / 2) (by norm_num))) := by
  obtain ⟨hrate, hradius⟩ := dpTruncatedLaplace_normalized_parameters_tendsto_zero
    ε δ (Eventually.of_forall hεpos) (Eventually.of_forall hδpos) hε0 hshare
  simp_rw [dpTruncatedLaplaceNormalizedLaw_eq_parameters]
  exact truncatedLaplaceProbabilityMeasure_tendsto_of_rate_tendsto_zero (by norm_num)
    (fun n => ε n / dpGamma (ε n) (δ n))
    (fun n => dpGamma (ε n) (δ n) * dpTruncatedLaplaceRadius (ε n) (δ n))
    (fun n => div_pos (hεpos n) (dpGamma_pos_of_epsilon_pos (hεpos n) (hδpos n).le))
    (fun n => mul_pos (dpGamma_pos_of_epsilon_pos (hεpos n) (hδpos n).le)
      (dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n))) hrate hradius

/-! ### E1-valued centered-noise packaging -/

private theorem euclideanCoordinateEquiv_one_eq_scalarE1 (x : ℝ) :
    euclideanCoordinateEquiv 1 (fun _ => x) = scalarE1 x := by
  unfold scalarE1
  apply PiLp.ext
  intro i
  fin_cases i
  simp [euclideanCoordinateEquiv]

/-- The actual gamma-normalized finite-budget noise, represented in `E 1`. -/
def dpTruncatedLaplaceNormalizedNoise (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    FiniteDimensionalCenteredNoise 1 :=
  (truncatedLaplaceProfileNoise ε (dpTruncatedLaplaceRadius ε δ) hε
    (dpTruncatedLaplaceRadius_pos hε hδ)).scaledNoise (dpGamma ε δ)

theorem truncatedLaplaceProfileNoise_law_eq_scalarE1
    (κ L : ℝ) (hκ : 0 < κ) (hL : 0 < L) :
    (truncatedLaplaceProfileNoise κ L hκ hL).law =
      ((truncatedLaplaceProbabilityMeasure κ L hκ hL).map
        scalarE1_measurable.aemeasurable : Measure (E 1)) := by
  change Measure.map (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
      (truncatedLaplaceLaw κ L) = Measure.map scalarE1 (truncatedLaplaceLaw κ L)
  congr 1
  funext x
  exact euclideanCoordinateEquiv_one_eq_scalarE1 x

theorem laplaceRateProfileNoise_law_eq_scalarE1
    (κ : ℝ) (hκ : 0 < κ) :
    (laplaceRateProfileNoise κ hκ).law =
      ((laplaceRateProbabilityMeasure κ hκ).map
        scalarE1_measurable.aemeasurable : Measure (E 1)) := by
  change Measure.map (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
      (laplaceLocationLaw 0 κ⁻¹) = Measure.map scalarE1
        (laplaceLocationLaw 0 κ⁻¹)
  congr 1
  funext x
  exact euclideanCoordinateEquiv_one_eq_scalarE1 x

private theorem centeredNoiseProbabilityMeasure_tendsto_of_scalar
    (P : ℕ → ProbabilityMeasure ℝ) (P₀ : ProbabilityMeasure ℝ)
    (N : ∀ _n : ℕ, FiniteDimensionalCenteredNoise 1)
    (N₀ : FiniteDimensionalCenteredNoise 1)
    (hP : Tendsto P atTop (𝓝 P₀))
    (hN : ∀ n, (N n).law =
      ((P n).map scalarE1_measurable.aemeasurable : Measure (E 1)))
    (hN₀ : N₀.law =
      (P₀.map scalarE1_measurable.aemeasurable : Measure (E 1))) :
    Tendsto (fun n => centeredNoiseProbabilityMeasure (N n)) atTop
      (𝓝 (centeredNoiseProbabilityMeasure N₀)) := by
  have hscalar : Continuous scalarE1 := by
    unfold scalarE1
    fun_prop
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    P P₀ hP hscalar
  have htarget : centeredNoiseProbabilityMeasure N₀ =
      P₀.map scalarE1_measurable.aemeasurable := by
    apply Subtype.ext
    exact hN₀
  rw [htarget]
  apply hmap.congr'
  exact Filter.Eventually.of_forall (fun n => by
    apply Subtype.ext
    exact (hN n).symm)

@[simp] theorem dpTruncatedLaplaceNormalizedNoise_law_eq
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (dpTruncatedLaplaceNormalizedNoise ε δ hε hδ).law =
      ((dpTruncatedLaplaceNormalizedLaw ε δ hε hδ).map
        scalarE1_measurable.aemeasurable : Measure (E 1)) := by
  rw [dpTruncatedLaplaceNormalizedNoise, FiniteDimensionalCenteredNoise.scaledNoise_law,
    FiniteDimensionalCenteredNoise.scaledLaw,
    truncatedLaplaceProfileNoise]
  change Measure.map (fun z : E 1 => dpGamma ε δ • z)
      (Measure.map (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
        (truncatedLaplaceLaw ε (dpTruncatedLaplaceRadius ε δ))) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map ((fun z : E 1 => dpGamma ε δ • z) ∘
      (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x)))
      (truncatedLaplaceLaw ε (dpTruncatedLaplaceRadius ε δ)) =
    Measure.map scalarE1
      (Measure.map (fun x : ℝ => dpGamma ε δ * x)
        (truncatedLaplaceLaw ε (dpTruncatedLaplaceRadius ε δ)))
  rw [Measure.map_map scalarE1_measurable (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rw [euclideanCoordinateEquiv_one_eq_scalarE1]
  simp [scalarE1, smul_smul]

theorem dpTruncatedLaplaceNormalizedNoise_lintegral_norm_four_eq
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
      (dpTruncatedLaplaceNormalizedNoise ε δ hε hδ).law) =
      ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂
        (dpTruncatedLaplaceNormalizedLaw ε δ hε hδ : Measure ℝ) := by
  rw [dpTruncatedLaplaceNormalizedNoise_law_eq]
  change (∫⁻ z : E 1, ENNReal.ofReal (‖z‖ ^ 4) ∂
      Measure.map scalarE1
        (dpTruncatedLaplaceNormalizedLaw ε δ hε hδ : Measure ℝ)) = _
  rw [MeasureTheory.lintegral_map (by fun_prop) scalarE1_measurable]
  apply lintegral_congr_ae
  filter_upwards [] with x
  have hnorm : ‖scalarE1 x‖ = |x| := by
    unfold scalarE1
    rw [norm_smul]
    have hunit : ‖EuclideanSpace.basisFun (Fin 1) ℝ 0‖ = 1 := by
      exact (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
    rw [hunit, Real.norm_eq_abs, mul_one]
  rw [hnorm]
  congr 1
  calc
    |x| ^ 4 = |x ^ 4| := (abs_pow x 4).symm
    _ = x ^ 4 := abs_of_nonneg (by positivity)

/-- The scalar fourth-moment bound transfers exactly to the `E 1` noise law. -/
theorem dpTruncatedLaplaceNormalizedNoise_lintegral_norm_four_eventually_bounded
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ n in atTop,
      (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
        (dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n)).law) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := dpTruncatedLaplace_scaled_fourthMoment_eventually_bounded
    ε δ (Eventually.of_forall hεpos) (Eventually.of_forall hδpos)
      hε0 hshare hκ hκ1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with n hn
  rw [dpTruncatedLaplaceNormalizedNoise_lintegral_norm_four_eq]
  exact hn

/-- With pointwise positive budgets, the transferred fourth-moment bound holds
at every index after enlarging the constant over the finite initial segment. -/
theorem dpTruncatedLaplaceNormalizedNoise_lintegral_norm_four_uniformly_bounded
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂
        (dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n)).law) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := dpTruncatedLaplace_scaled_fourthMoment_uniformly_bounded
    ε δ hεpos hδpos hε0 hshare hκ hκ1
  refine ⟨C, hC, ?_⟩
  intro n
  rw [dpTruncatedLaplaceNormalizedNoise_lintegral_norm_four_eq]
  exact hbound n

/-- Interior budget shares give weak convergence of the actual centered noise
law in the one-dimensional Euclidean representation. -/
theorem dpTruncatedLaplaceNormalizedNoise_tendsto
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 < κ) (hκ1 : κ < 1) :
    Tendsto
      (fun n => centeredNoiseProbabilityMeasure
        (dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n))) atTop
      (𝓝 (centeredNoiseProbabilityMeasure
        (truncatedLaplaceProfileNoise κ
          (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ (by
            apply div_pos
            · apply Real.log_pos
              have hden : 0 < 2 * (1 - κ) := by linarith
              have hfrac : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
              linarith
            · exact hκ)))) := by
  have hlog : 0 < Real.log (1 + κ / (2 * (1 - κ))) := by
    apply Real.log_pos
    have hden : 0 < 2 * (1 - κ) := by linarith
    have hfrac : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
    linarith
  have hL : 0 < Real.log (1 + κ / (2 * (1 - κ))) / κ := div_pos hlog hκ
  let P₀ : ProbabilityMeasure ℝ := truncatedLaplaceProbabilityMeasure κ
    (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ hL
  let N₀ : FiniteDimensionalCenteredNoise 1 := truncatedLaplaceProfileNoise κ
    (Real.log (1 + κ / (2 * (1 - κ))) / κ) hκ hL
  have hscalar : Tendsto
      (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n)) atTop
      (𝓝 P₀) := by
    simpa [P₀] using dpTruncatedLaplaceNormalizedLaw_tendsto
      ε δ hεpos hδpos hε0 hshare hκ hκ1
  have hnoise := centeredNoiseProbabilityMeasure_tendsto_of_scalar
    (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n)) P₀
    (fun n => dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n)) N₀
    hscalar
    (fun n => dpTruncatedLaplaceNormalizedNoise_law_eq
      (ε n) (δ n) (hεpos n) (hδpos n))
    (by simpa [N₀, P₀] using
      truncatedLaplaceProfileNoise_law_eq_scalarE1 κ _ hκ hL)
  simpa [N₀, P₀] using hnoise

theorem uniformProfileNoise_law_eq_scalarE1 :
    uniformProfileNoise.law =
      ((uniformRadiusProbabilityMeasure (1 / 2) (by norm_num)).map
        scalarE1_measurable.aemeasurable : Measure (E 1)) := by
  change Measure.map (fun x : ℝ => euclideanCoordinateEquiv 1 (fun _ => x))
      uniformHalfLaw =
    Measure.map scalarE1 (uniformLocationLaw 0 (2 * (1 / 2 : ℝ)))
  rw [uniformLocationLaw]
  rw [Measure.map_map scalarE1_measurable (by fun_prop)]
  congr 1
  funext x
  rw [euclideanCoordinateEquiv_one_eq_scalarE1]
  simp

/-- The zero-share endpoint converges to the bounded uniform profile noise. -/
theorem dpTruncatedLaplaceNormalizedNoise_tendsto_zero
    (ε δ : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto
      (fun n => centeredNoiseProbabilityMeasure
        (dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n))) atTop
      (𝓝 (centeredNoiseProbabilityMeasure uniformProfileNoise)) := by
  let P₀ : ProbabilityMeasure ℝ :=
    uniformRadiusProbabilityMeasure (1 / 2) (by norm_num)
  have hscalar : Tendsto
      (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n)) atTop
      (𝓝 P₀) := by
    simpa [P₀] using dpTruncatedLaplaceNormalizedLaw_tendsto_zero
      ε δ hεpos hδpos hε0 hshare
  have hnoise := centeredNoiseProbabilityMeasure_tendsto_of_scalar
    (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n)) P₀
    (fun n => dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n))
    uniformProfileNoise hscalar
    (fun n => dpTruncatedLaplaceNormalizedNoise_law_eq
      (ε n) (δ n) (hεpos n) (hδpos n))
    (by simpa [P₀] using uniformProfileNoise_law_eq_scalarE1)
  simpa using hnoise

/-- The unit-share endpoint converges to the untruncated rate-one Laplace
profile noise. -/
theorem dpTruncatedLaplaceNormalizedNoise_tendsto_one
    (ε δ : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 1)) :
    Tendsto
      (fun n => centeredNoiseProbabilityMeasure
        (dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n))) atTop
      (𝓝 (centeredNoiseProbabilityMeasure (laplaceRateProfileNoise 1 (by norm_num)))) := by
  let P₀ : ProbabilityMeasure ℝ := laplaceRateProbabilityMeasure 1 (by norm_num)
  let N₀ : FiniteDimensionalCenteredNoise 1 := laplaceRateProfileNoise 1 (by norm_num)
  have hscalar : Tendsto
      (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n)) atTop
      (𝓝 P₀) := by
    simpa [P₀] using dpTruncatedLaplaceNormalizedLaw_tendsto_one
      ε δ hεpos hδpos hε0 hshare
  have hnoise := centeredNoiseProbabilityMeasure_tendsto_of_scalar
    (fun n => dpTruncatedLaplaceNormalizedLaw (ε n) (δ n) (hεpos n) (hδpos n)) P₀
    (fun n => dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n)) N₀
    hscalar
    (fun n => dpTruncatedLaplaceNormalizedNoise_law_eq
      (ε n) (δ n) (hεpos n) (hδpos n))
    (laplaceRateProfileNoise_law_eq_scalarE1 1 (by norm_num))
  simpa [N₀, P₀] using hnoise


/-- The actual limit noise for each share, including uniform and pure endpoints. -/
def dpTruncatedLaplaceLimitNoise (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    FiniteDimensionalCenteredNoise 1 :=
  if h0 : κ = 0 then uniformProfileNoise else
  if h1 : κ = 1 then laplaceRateProfileNoise 1 (by norm_num) else
    truncatedLaplaceProfileNoise κ (Real.log (1 + κ / (2 * (1 - κ))) / κ)
      (lt_of_le_of_ne hκ (Ne.symm h0)) (by
        apply div_pos _ (lt_of_le_of_ne hκ (Ne.symm h0))
        apply Real.log_pos
        have hpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm h0)
        have hlt : κ < 1 := lt_of_le_of_ne hκ1 h1
        have hd : 0 < 2 * (1 - κ) := by linarith
        have hh := div_pos hpos hd
        linarith)

/-- All budget-share regimes give weak convergence to the same piecewise limit
noise interface; no fiber or output convergence is supplied. -/
theorem dpTruncatedLaplaceNormalizedNoise_tendsto_limitNoise
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Tendsto (fun n => centeredNoiseProbabilityMeasure
      (dpTruncatedLaplaceNormalizedNoise (ε n) (δ n) (hεpos n) (hδpos n))) atTop
      (𝓝 (centeredNoiseProbabilityMeasure (dpTruncatedLaplaceLimitNoise κ hκ hκ1))) := by
  by_cases h0 : κ = 0
  · subst κ
    simpa [dpTruncatedLaplaceLimitNoise] using
      dpTruncatedLaplaceNormalizedNoise_tendsto_zero ε δ hεpos hδpos hε0 hshare
  by_cases h1 : κ = 1
  · subst κ
    simpa [dpTruncatedLaplaceLimitNoise] using
      dpTruncatedLaplaceNormalizedNoise_tendsto_one ε δ hεpos hδpos hε0 hshare
  simpa [dpTruncatedLaplaceLimitNoise, h0, h1] using
    dpTruncatedLaplaceNormalizedNoise_tendsto ε δ hεpos hδpos hε0 hshare
      (lt_of_le_of_ne hκ (Ne.symm h0)) (lt_of_le_of_ne hκ1 h1)

/-- Every regime limit has a finite fourth moment. -/
theorem dpTruncatedLaplaceLimitNoise_fourthMoment_ne_top
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (dpTruncatedLaplaceLimitNoise κ hκ hκ1).fourthMoment ≠ ∞ := by
  by_cases h0 : κ = 0
  · simp only [dpTruncatedLaplaceLimitNoise, dif_pos h0]
    exact uniformProfileNoise_lintegral_norm_four_ne_top
  by_cases h1 : κ = 1
  · simp only [dpTruncatedLaplaceLimitNoise, dif_neg h0, dif_pos h1]
    exact laplaceRateProfileNoise_lintegral_norm_four_ne_top 1 (by norm_num)
  simp only [dpTruncatedLaplaceLimitNoise, dif_neg h0, dif_neg h1]
  exact truncatedLaplaceProfileNoise_lintegral_norm_four_ne_top _ _

section
variable {n : ℕ}

theorem dpTruncatedLaplaceNormalizedNoise_mechanism_eq_postprocess
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (q : Dataset X n → ℝ) (hq : Measurable q) :
    (dpTruncatedLaplaceNormalizedNoise ε δ hε hδ).mechanism
      (fun S => scalarE1 (q S)) (scalarE1_measurable.comp hq) =
    (truncatedLaplaceRelease (fun S => q S / dpGamma ε δ) (by fun_prop)
      ε (dpTruncatedLaplaceRadius ε δ) hε (dpTruncatedLaplaceRadius_pos hε hδ)).postprocess
        (fun x => scalarE1 (dpGamma ε δ * x)) (scalarE1_measurable.comp (by fun_prop)) := by
  have hg := dpGamma_pos_of_epsilon_pos hε hδ.le
  have hext (M L : Mechanism X (E 1) n) (h : M.kernel = L.kernel) : M = L := by
    cases M
    cases L
    cases h
    rfl
  apply hext
  apply Kernel.ext
  intro S
  rw [FiniteDimensionalCenteredNoise.mechanism_apply, Mechanism.postprocess_apply,
    truncatedLaplaceRelease_apply, truncatedLaplaceLocationLaw_eq_map _ _ _ hε
      (dpTruncatedLaplaceRadius_pos hε hδ),
    FiniteDimensionalCenteredNoise.noiseKernel_apply,
    FiniteDimensionalCenteredNoise.translatedLaw,
    dpTruncatedLaplaceNormalizedNoise_law_eq]
  simp only [ProbabilityMeasure.toMeasure_map, dpTruncatedLaplaceNormalizedLaw_coe]
  rw [Measure.map_map scalarE1_measurable (by fun_prop)]
  rw [Measure.map_map
      (by fun_prop)
      (scalarE1_measurable.comp (by fun_prop))]
  have hγ : Measurable (fun x : ℝ => dpGamma ε δ * x) := by fun_prop
  have houter : Measurable (fun x : ℝ => scalarE1 (dpGamma ε δ * x)) :=
    scalarE1_measurable.comp hγ
  have hadd : Measurable (fun z : ℝ => q S / dpGamma ε δ + z) := by fun_prop
  rw [Measure.map_map houter hadd]
  congr 1
  funext x
  dsimp [Function.comp]
  have he : dpGamma ε δ * (q S / dpGamma ε δ + x) = q S + dpGamma ε δ * x := by
    field_simp
  rw [he]
  simp [scalarE1, add_smul]

 theorem dpTruncatedLaplaceNormalizedNoise_isApproxDP_of_sensitivity
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (q : Dataset X n → ℝ) (hq : Measurable q)
    (hsens : ∀ S T, Adjacent S T → |q S - q T| ≤
      dpGamma ε δ * min (dpTruncatedLaplaceRadius ε δ) 1) :
    IsApproxDP ((dpTruncatedLaplaceNormalizedNoise ε δ hε hδ).mechanism
      (fun S => scalarE1 (q S)) (scalarE1_measurable.comp hq)) ε δ := by
  rw [dpTruncatedLaplaceNormalizedNoise_mechanism_eq_postprocess hε hδ q hq]
  apply IsApproxDP.postprocess
  apply isApproxDP_truncatedLaplaceRelease_of_dpRadius _ _ hε hδ
  intro S T hST
  rw [← sub_div, abs_div, abs_of_pos (dpGamma_pos_of_epsilon_pos hε hδ.le)]
  exact (div_le_iff₀ (dpGamma_pos_of_epsilon_pos hε hδ.le)).mpr
    (by simpa [mul_comm] using hsens S T hST)


end

end FormalDP
