import FormalDP.Probability.TruncatedLaplaceLimits
import FormalDP.Papers.PreciseEfficiency.Setup.DPCalibration
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.TruncatedLaplaceRisk

/-!
# Pure-DP endpoint for the calibrated truncated-Laplace moment

The endpoint `κ = 1` has a diverging dimensionless radius.  This file keeps
that analytic fact separate from the budget-specific proof that a particular
calibration produces such a radius.  The hypotheses expose the exact inputs
needed by the moment calculation: positive decay and radius, divergence of
`κₙ Lₙ`, and the normalization ratio `κₙ / γₙ → 1`.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- At the pure-DP endpoint, a diverging dimensionless truncation radius gives
the normalized truncated-Laplace second moment `2`. -/
theorem dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_product_atTop
    (κ γ L : ℕ → ℝ)
    (hκpos : ∀ᶠ n in atTop, 0 < κ n)
    (hγne : ∀ᶠ n in atTop, γ n ≠ 0)
    (hLpos : ∀ᶠ n in atTop, 0 < L n)
    (hprod : Tendsto (fun n => κ n * L n) atTop atTop)
    (hratio : Tendsto (fun n => κ n / γ n) atTop (𝓝 1)) :
    Tendsto
      (fun n => (γ n) ^ 2 *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (κ n) (L n)))
      atTop (𝓝 2) := by
  have hκγ : Tendsto (fun n => γ n / κ n) atTop (𝓝 1) := by
    have hinv := hratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hinv' : Tendsto
        (fun n => (κ n / γ n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using hinv
    apply hinv'.congr'
    filter_upwards [hκpos, hγne] with n hκ hγ
    field_simp [hκ.ne', hγ]
  have hκγsq : Tendsto (fun n => (γ n / κ n) ^ 2) atTop (𝓝 1) := by
    simpa using hκγ.pow 2
  have hzero : Tendsto
      (fun n => Real.exp (-(κ n * L n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hprod
  have hquad : Tendsto
      (fun n => Real.exp (-(κ n * L n)) *
        ((κ n * L n) ^ 2 + 2 * (κ n * L n) + 2))
      atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hprod
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hprod
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hprod
    have hsum := h2.add ((h1.const_mul 2).add (h0.const_mul 2))
    convert hsum using 1 <;> simp <;> ring_nf
  have hnum : Tendsto
      (fun n => 2 - Real.exp (-(κ n * L n)) *
        ((κ n * L n) ^ 2 + 2 * (κ n * L n) + 2))
      atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds.sub hquad)
  have hden : Tendsto
      (fun n => 1 - Real.exp (-(κ n * L n))) atTop (𝓝 1) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hzero)
  have hquot : Tendsto
      (fun n =>
        (2 - Real.exp (-(κ n * L n)) *
          ((κ n * L n) ^ 2 + 2 * (κ n * L n) + 2)) /
          (1 - Real.exp (-(κ n * L n))))
      atTop (𝓝 2) := by
    have h := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1
    · funext n
      rfl
    · norm_num
  have hlimit : Tendsto
      (fun n => (γ n / κ n) ^ 2 *
        ((2 - Real.exp (-(κ n * L n)) *
          ((κ n * L n) ^ 2 + 2 * (κ n * L n) + 2)) /
          (1 - Real.exp (-(κ n * L n)))))
      atTop (𝓝 2) := by
    simpa using hκγsq.mul hquot
  apply Filter.Tendsto.congr' ?_ hlimit
  filter_upwards [hκpos, hLpos] with n hκ hL
  rw [truncatedLaplaceLaw_integral_sq (κ n) (L n) hκ hL]
  have hκ0 : κ n ≠ 0 := hκ.ne'
  have hstrip : 1 - Real.exp (-(κ n * L n)) ≠ 0 := by
    have hκL : 0 < κ n * L n := mul_pos hκ hL
    have he : Real.exp (-(κ n * L n)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp [hκ0, hstrip]

/- The preceding endpoint moment theorem is an actual mechanism-risk limit
for a constant query.  Positivity is required at every index so the release
kernel itself can be formed; the normalization and radius hypotheses remain
eventual/asymptotic exactly as in the probability-layer result. -/
theorem dpTruncatedLaplace_constant_risk_scaled_tendsto_one_of_product_atTop
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) (κ γ L : ℕ → ℝ)
    (hκpos : ∀ n, 0 < κ n)
    (hγne : ∀ᶠ n in atTop, γ n ≠ 0)
    (hLpos : ∀ n, 0 < L n)
    (hprod : Tendsto (fun n => κ n * L n) atTop atTop)
    (hratio : Tendsto (fun n => κ n / γ n) atTop (𝓝 1)) :
    Tendsto
      (fun n => (γ n) ^ 2 *
        (mechanismRisk
          (truncatedLaplaceRelease (fun _ : Dataset X m => θ)
            measurable_const (κ n) (L n) (hκpos n) (hLpos n)) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal)
      atTop (𝓝 2) := by
  have hκpos' : ∀ᶠ n in atTop, 0 < κ n :=
    Filter.Eventually.of_forall hκpos
  have hLpos' : ∀ᶠ n in atTop, 0 < L n :=
    Filter.Eventually.of_forall hLpos
  have hmoment := dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_product_atTop
    κ γ L hκpos' hγne hLpos' hprod hratio
  apply hmoment.congr'
  filter_upwards [] with n
  rw [mechanismRisk_truncatedLaplaceRelease_constant_toReal_eq
    P θ (κ n) (L n) (hκpos n) (hLpos n)]

/- The product-at-infinity endpoint also has a moving-query risk form.  This
   separates the analytic noise limit from the canonical budget formula: the
   caller supplies only the finite normalized query contribution, while the
   positive decay/radius and the two dimensionless limits are explicit. -/
theorem dpTruncatedLaplaceRelease_scaledRisk_tendsto_of_query_sequence_term_of_product_atTop
    (P : ℕ → Measure (Dataset X m)) [∀ n, IsProbabilityMeasure (P n)]
    (q : ℕ → Dataset X m → ℝ) (hq : ∀ n, Measurable (q n))
    (θ κ γ L : ℕ → ℝ)
    (hκpos : ∀ n, 0 < κ n) (hLpos : ∀ n, 0 < L n)
    (hγne : ∀ᶠ n in atTop, γ n ≠ 0)
    (hprod : Tendsto (fun n => κ n * L n) atTop atTop)
    (hratio : Tendsto (fun n => κ n / γ n) atTop (𝓝 1))
    (hquery : ∀ n,
      (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n) ≠ ⊤)
    (hquery_term : Tendsto
      (fun n => (γ n) ^ 2 *
        (∫⁻ S, ENNReal.ofReal ((q n S - θ n) ^ 2) ∂P n).toReal)
      atTop (𝓝 0)) :
    Tendsto
      (fun n => (γ n) ^ 2 *
        (mechanismRisk
          (truncatedLaplaceRelease (q n) (hq n) (κ n) (L n)
            (hκpos n) (hLpos n)) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 2) := by
  have hnoise := dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_product_atTop
    κ γ L (Filter.Eventually.of_forall hκpos) hγne
      (Filter.Eventually.of_forall hLpos) hprod hratio
  exact mechanismRisk_truncatedLaplaceRelease_scaledRisk_tendsto_of_query_term
    P q hq θ κ L (fun n => (γ n) ^ 2) 2 hκpos hLpos
      hquery hquery_term hnoise

/-! ### Concrete pure-DP calibration input -/

/-- The preceding product-at-infinity result applies to the canonical
truncated-Laplace radius as soon as the exponential-to-δ ratio diverges.
This is the exact budget-side hypothesis needed at the `κ = 1` endpoint;
it does not silently replace that hypothesis by the stronger pointwise
condition `δ = 0`. -/
theorem dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_budget
    (ε δ : ℕ → ℝ)
    (hεpos : ∀ᶠ n in atTop, 0 < ε n)
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (hAδ : Tendsto
      (fun n => (Real.exp (ε n) - 1) / δ n) atTop atTop)
    (hratio : Tendsto
      (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 1)) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n))))
      atTop (𝓝 2) := by
  have hargAt : Tendsto
      (fun n => 1 + (Real.exp (ε n) - 1) / (2 * δ n)) atTop atTop := by
    have hhalf : Tendsto
        (fun n => ((Real.exp (ε n) - 1) / δ n) * (1 / 2 : ℝ))
        atTop atTop := hAδ.atTop_mul_const (by norm_num)
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hsum := hhalf.atTop_add hone
    apply hsum.congr'
    filter_upwards [hδpos] with n hδn
    field_simp [hδn.ne']
    ring
  have hprod : Tendsto
      (fun n => ε n * dpTruncatedLaplaceRadius (ε n) (δ n))
      atTop atTop := by
    have hlog := Real.tendsto_log_atTop.comp hargAt
    apply hlog.congr'
    filter_upwards [hεpos] with n hεn
    exact (dpTruncatedLaplaceRadius_mul_rate hεn.ne').symm
  have hLpos : ∀ᶠ n in atTop,
      0 < dpTruncatedLaplaceRadius (ε n) (δ n) := by
    filter_upwards [hεpos, hδpos] with n hεn hδn
    have hexp : 1 < Real.exp (ε n) := by
      simpa using Real.exp_lt_exp.mpr hεn
    have hfrac : 0 < (Real.exp (ε n) - 1) / (2 * δ n) := by
      positivity
    have hlogpos : 0 < Real.log
        (1 + (Real.exp (ε n) - 1) / (2 * δ n)) :=
      Real.log_pos (by linarith)
    exact div_pos hlogpos hεn
  exact dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_product_atTop
    ε (fun n => dpGamma (ε n) (δ n))
    (fun n => dpTruncatedLaplaceRadius (ε n) (δ n))
    hεpos ((hεpos.and hδpos).mono fun n h => by
      rcases h with ⟨hn, hδn⟩
      have hpos : 0 < dpGamma (ε n) (δ n) := by
        unfold dpGamma
        have hexp : 1 < Real.exp (ε n) := by
          simpa using Real.exp_lt_exp.mpr hn
        linarith
      exact hpos.ne') hLpos hprod hratio

/- The same pure-DP endpoint is an actual risk limit for the calibrated
release.  Pointwise positivity is stated explicitly because the mechanism
must be constructed at every sequence index; the asymptotic hypothesis is
only the budget-side divergence needed for the endpoint. -/
theorem dpTruncatedLaplace_constant_risk_scaled_tendsto_one_of_budget
    (P : Measure (Dataset X m)) [IsProbabilityMeasure P]
    (θ : ℝ) (ε δ : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n)
    (hδpos : ∀ n, 0 < δ n)
    (hAδ : Tendsto
      (fun n => (Real.exp (ε n) - 1) / δ n) atTop atTop)
    (hratio : Tendsto
      (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 1)) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (mechanismRisk
          (truncatedLaplaceRelease (fun _ : Dataset X m => θ)
            measurable_const (ε n)
            (dpTruncatedLaplaceRadius (ε n) (δ n))
            (hεpos n)
            (dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n))) P
          (fun z : ℝ => ENNReal.ofReal ((z - θ) ^ 2))).toReal)
      atTop (𝓝 2) := by
  have hLpos : ∀ n, 0 < dpTruncatedLaplaceRadius (ε n) (δ n) := by
    intro n
    have hδn : 0 < δ n := hδpos n
    have hexp : 1 < Real.exp (ε n) := by
      simpa using Real.exp_lt_exp.mpr (hεpos n)
    have hfrac : 0 < (Real.exp (ε n) - 1) / (2 * δ n) := by
      positivity
    have hlogpos : 0 < Real.log
        (1 + (Real.exp (ε n) - 1) / (2 * δ n)) :=
      Real.log_pos (by linarith)
    exact div_pos hlogpos (hεpos n)
  have hmoment := dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_budget
    ε δ (Filter.Eventually.of_forall hεpos)
      (Filter.Eventually.of_forall hδpos) hAδ hratio
  apply hmoment.congr'
  filter_upwards [] with n
  rw [mechanismRisk_truncatedLaplaceRelease_constant_toReal_eq
    P θ (ε n) (dpTruncatedLaplaceRadius (ε n) (δ n))
    (hεpos n) (hLpos n)]

/- The pure-DP endpoint also admits moving queries and moving sample laws.
   The query contribution is kept as an explicit normalized hypothesis, while
   the budget-side divergence is discharged by the preceding noise theorem. -/
theorem dpTruncatedLaplaceRelease_scaledRisk_tendsto_of_query_sequence_term_of_budget
    (P : ℕ → Measure (Dataset X m)) [∀ n, IsProbabilityMeasure (P n)]
    (q : ℕ → Dataset X m → ℝ) (hq : ∀ n, Measurable (q n))
    (θ ε δ : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hAδ : Tendsto
      (fun n => (Real.exp (ε n) - 1) / δ n) atTop atTop)
    (hratio : Tendsto
      (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 1))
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
            (dpTruncatedLaplaceRadius (ε n) (δ n)) (hεpos n)
            (dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n))) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 2) := by
  have hLpos : ∀ n, 0 < dpTruncatedLaplaceRadius (ε n) (δ n) := by
    intro n
    exact dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n)
  have hnoise := dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_budget
    ε δ (Filter.Eventually.of_forall hεpos)
      (Filter.Eventually.of_forall hδpos) hAδ hratio
  exact mechanismRisk_truncatedLaplaceRelease_scaledRisk_tendsto_of_query_term
    P q hq θ ε (fun n => dpTruncatedLaplaceRadius (ε n) (δ n))
      (fun n => (dpGamma (ε n) (δ n)) ^ 2) 2
      hεpos hLpos hquery hquery_term hnoise

/- Dependent-sample-size form of the pure-DP moving-query endpoint. -/
theorem dpTruncatedLaplaceRelease_dep_scaledRisk_tendsto_of_query_sequence_term_of_budget
    {X : Type*} [MeasurableSpace X]
    (P : ∀ n : ℕ, Measure (Dataset X n))
    [hP : ∀ n, IsProbabilityMeasure (P n)]
    (q : ∀ n : ℕ, Dataset X n → ℝ)
    (hq : ∀ n, Measurable (q n))
    (θ ε δ : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n) (hδpos : ∀ n, 0 < δ n)
    (hAδ : Tendsto
      (fun n => (Real.exp (ε n) - 1) / δ n) atTop atTop)
    (hratio : Tendsto
      (fun n => ε n / dpGamma (ε n) (δ n)) atTop (𝓝 1))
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
            (dpTruncatedLaplaceRadius (ε n) (δ n)) (hεpos n)
            (dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n))) (P n)
          (fun z : ℝ => ENNReal.ofReal ((z - θ n) ^ 2))).toReal)
      atTop (𝓝 2) := by
  have hLpos : ∀ n, 0 < dpTruncatedLaplaceRadius (ε n) (δ n) := by
    intro n
    exact dpTruncatedLaplaceRadius_pos (hεpos n) (hδpos n)
  have hnoise := dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_budget
    ε δ (Filter.Eventually.of_forall hεpos)
      (Filter.Eventually.of_forall hδpos) hAδ hratio
  exact mechanismRisk_truncatedLaplaceRelease_dep_scaledRisk_tendsto_of_query_term
    P q hq θ ε (fun n => dpTruncatedLaplaceRadius (ε n) (δ n))
      (fun n => (dpGamma (ε n) (δ n)) ^ 2) 2
      hεpos hLpos hquery hquery_term hnoise

/-- A pure limiting budget share supplies both analytic endpoint conditions;
no separate divergent budget-ratio or normalized-rate hypothesis is needed. -/
theorem dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_share
    (ε δ : ℕ → ℝ)
    (hεpos : ∀ᶠ n in atTop, 0 < ε n)
    (hδpos : ∀ᶠ n in atTop, 0 < δ n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 1)) :
    Tendsto
      (fun n => (dpGamma (ε n) (δ n)) ^ 2 *
        (∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw (ε n)
          (dpTruncatedLaplaceRadius (ε n) (δ n)))) atTop (𝓝 2) := by
  obtain ⟨hrate, hprod, _⟩ := dpTruncatedLaplace_normalized_parameters_tendsto_one
    ε δ hεpos hδpos hε0 hshare
  apply dpTruncatedLaplace_scaled_secondMoment_tendsto_one_of_product_atTop
    ε (fun n => dpGamma (ε n) (δ n))
    (fun n => dpTruncatedLaplaceRadius (ε n) (δ n)) hεpos _ _ hprod hrate
  · filter_upwards [hεpos, hδpos] with n hnε hnδ
    intro hz
    have h := (dpGamma_zero_iff hnε.le hnδ.le).mp hz
    exact hnε.ne' h.1
  · filter_upwards [hεpos, hδpos] with n hnε hnδ
    exact dpTruncatedLaplaceRadius_pos hnε hnδ

end FormalDP
