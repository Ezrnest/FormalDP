import FormalDP.Analysis.Asymptotics
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import FormalDP.Papers.PreciseEfficiency.Setup.Priors

/-!
# Papers / PreciseEfficiency / Setup / Scales

Budget identities and variance limits relate the normalizations across privacy regimes.
-/

noncomputable section
open Filter
open scoped Topology NNReal
namespace FormalDP

/-- Local normalization in the privacy-dominated regime. -/
def privacyLocalRate (n : ℕ) (ρ : ℝ) : ℝ := (n : ℝ) * Real.sqrt ρ

theorem privacyLocalRate_nonneg (n : ℕ) (ρ : ℝ) : 0 ≤ privacyLocalRate n ρ :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- Divergence of the local rate itself forces budgets to be positive eventually. -/
theorem privacyBudget_eventually_positive (ρ : ℕ → ℝ)
    (ht : Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop) :
    ∀ᶠ n in atTop, 0 < ρ n := by
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  have hs : 0 < Real.sqrt (ρ n) := by
    have hnn := Nat.cast_nonneg (α := ℝ) n
    have hs0 := Real.sqrt_nonneg (ρ n)
    unfold privacyLocalRate at hn
    nlinarith
  exact Real.sqrt_pos.mp hs

/-- Nonnegative representation of the same rate for the actual prior constructors. -/
def privacyPriorRate (n : ℕ) (ρ : ℝ) : ℝ≥0 := ⟨privacyLocalRate n ρ, privacyLocalRate_nonneg n ρ⟩

end FormalDP
end

section

/-! Exact budget identities and common variance limits shared across regimes. -/
noncomputable section
open Filter
open scoped Topology
namespace FormalDP
/-- The sampling share is exactly λ/(1+λ), with λ=nρ, including n=0. -/
theorem samplingShare_budget_eq (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    samplingShare (n : ℝ) ((n : ℝ) ^ 2 * ρ) = (n : ℝ) * ρ / (1 + (n : ℝ) * ρ) := by
  by_cases hn : n = 0
  · simp [hn, samplingShare]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd : 0 < 1 + (n : ℝ) * ρ := by positivity
  have hd' : 0 < (n : ℝ) + (n : ℝ) ^ 2 * ρ := by positivity
  unfold samplingShare
  field_simp

/-- The manuscript's n²ρ divergence makes the common variance scale vanish. -/
theorem commonVarianceScale_tendsto_zero_of_budget (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n)) ^ 2)) atTop (𝓝 0) := by
  have he (n : ℕ) : ((n : ℝ) * Real.sqrt (ρ n)) ^ 2 = (n : ℝ) ^ 2 * ρ n := by
    rw [mul_pow, Real.sq_sqrt (hρ n)]
  simp only [commonVarianceScale, he]
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 * ρ n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hbudget
  simpa only [add_zero] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add ht

/-- The common information normalization equals n times the sampling share. -/
theorem commonInformationScale_eq_samplingShare_mul {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    (commonVarianceScale n T)⁻¹ = samplingShare n T * n := by
  have hs := commonVarianceScale_pos hn hT
  apply (inv_eq_iff_eq_inv).mpr
  unfold commonVarianceScale samplingShare
  field_simp
  ring
/-- A limiting interior sampling share determines the finite positive budget ratio. -/
theorem budgetRatio_tendsto_of_share (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {β : ℝ} (hβ : β < 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n))
      atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 (β / (1 - β))) := by
  have h := hshare.div (tendsto_const_nhds.sub hshare) (sub_pos.mpr hβ).ne'
  apply h.congr
  intro n
  have hd : 0 < 1 + (n : ℝ) * ρ n := by have := hρ n; positivity
  change ((n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) /
    (1 - (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) = _
  field_simp
  ring
/-- Common-scale windows contain the corresponding sampling-scale ball. -/
theorem one_le_sqrt_sampling_mul_commonScale {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    1 ≤ Real.sqrt n * Real.sqrt (commonVarianceScale n T) := by
  have hs := commonVarianceScale_pos hn hT
  have he : (Real.sqrt n * Real.sqrt (commonVarianceScale n T))^2 = 1 + n / T := by
    rw [mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hs.le, commonVarianceScale,
      mul_add, mul_inv_cancel₀ hn.ne']
    rfl
  have hz : 0 ≤ Real.sqrt n * Real.sqrt (commonVarianceScale n T) := by positivity
  have hd : 0 ≤ n / T := by positivity
  nlinarith

/-- Sampling dominance nρ→∞ implies limiting share one. -/
theorem samplingShare_tendsto_one_of_budgetRatio (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 1) := by
  have hsum : Tendsto (fun n : ℕ => 1 + (n : ℝ) * ρ n) atTop atTop :=
    tendsto_const_nhds.add_atTop h
  have hi := tendsto_inv_atTop_zero.comp hsum
  have ht : Tendsto (fun n : ℕ => 1 - (1 + (n : ℝ) * ρ n)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hi
  apply ht.congr
  intro n
  have hd : 1 + (n : ℝ) * ρ n ≠ 0 := ne_of_gt (by have := hρ n; positivity)
  field_simp
  ring

end FormalDP
end

end

section

/-! Exact and limiting scales for the normalized actual Gaussian release. -/
noncomputable section
open Filter
open scoped Topology NNReal
namespace FormalDP
/-- Original normalization gives exactly the sampling and privacy variance shares. -/
theorem normalizedRelease_scale_identities (n : ℕ) (hn : 0 < n)
    (ρ : ℝ) (hρ : 0 < ρ) :
    (n : ℝ) * ((Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ)))⁻¹ / (n : ℝ))^2 =
      (n : ℝ) * ρ / (1 + (n : ℝ) * ρ) ∧
    ((Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ)))⁻¹)^2 *
      ((Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt ρ)^2)) : ℝ≥0) : ℝ) =
      (1 - (n : ℝ) * ρ / (1 + (n : ℝ) * ρ)) / 2 := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := commonVarianceScale_pos hnpos (by positivity : 0 < (n : ℝ)^2 * ρ)
  rw [div_pow, inv_pow, Real.sq_sqrt hs.le,
    Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt hρ.le]
  constructor <;> unfold commonVarianceScale <;> field_simp <;> ring

/-- All limiting resource conditions needed by the release CLT follow from the
original positive budgets and sampling-share convergence. -/
theorem normalizedRelease_scale_limits (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    {β : ℝ} (hβ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => (Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))⁻¹ /
      (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ((Real.sqrt
      (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))⁻¹ / (n : ℝ))^2) atTop (𝓝 β) ∧
    Tendsto (fun n : ℕ => ((Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))⁻¹)^2 *
      ((Real.toNNReal (1 / (2 * ((n : ℝ) * Real.sqrt (ρ n))^2)) : ℝ≥0) : ℝ))
      atTop (𝓝 ((1 - β) / 2)) := by
  let c := fun n : ℕ => (Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)))⁻¹ / (n : ℝ)
  have he := (eventually_gt_atTop (0 : ℕ)).mono fun n hn => normalizedRelease_scale_identities n hn (ρ n) (hρ n)
  have ha : Tendsto (fun n : ℕ => (n : ℝ) * c n ^ 2) atTop (𝓝 β) :=
    hβ.congr' (he.mono fun n hn => hn.1.symm)
  have hv := ((tendsto_const_nhds.sub hβ).div_const 2).congr' (he.mono fun n hn => hn.2.symm)
  refine ⟨?_, ha, hv⟩
  have hs : Tendsto (fun n => c n ^ 2) atTop (𝓝 0) := by
    have hh := ha.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hcpos (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hh := hs.sqrt
  simpa only [Real.sqrt_zero, Real.sqrt_sq (hcpos _)] using hh
end FormalDP
end

end

section

/-! Preservation of the unified variance and share under negligible resource removal.
Manuscript: resource split in `lem:unified-compact-upper`. -/
noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-- Exact variance-ratio formula in terms of retained sample and budget fractions. -/
theorem commonScale_retained_fraction_eq {n m ρ η : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hρ : 0 < ρ) (hη : 0 < η) :
    commonVarianceScale m (m^2 * η) / commonVarianceScale n (n^2 * ρ) =
      (n * ρ / (1 + n * ρ)) / (m / n) +
      (1 - n * ρ / (1 + n * ρ)) / ((m / n)^2 * (η / ρ)) := by
  have hd : 1 + n * ρ ≠ 0 := ne_of_gt (by positivity)
  have hs := commonVarianceScale_pos hn (show 0 < n^2 * ρ by positivity)
  unfold commonVarianceScale
  field_simp
  ring

/-- Exact sampling-share formula in terms of the retained product fraction. -/
theorem samplingShare_retained_fraction_eq {n m ρ η : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hρ : 0 < ρ) (hη : 0 < η) :
    m * η / (1 + m * η) =
      ((m / n) * (η / ρ) * (n * ρ / (1 + n * ρ))) /
      (1 - n * ρ / (1 + n * ρ) +
        (m / n) * (η / ρ) * (n * ρ / (1 + n * ρ))) := by
  have hd : 1 + n * ρ ≠ 0 := ne_of_gt (by positivity)
  have hd2 : 1 + m * η ≠ 0 := ne_of_gt (by positivity)
  have he : 1 - n * ρ / (1 + n * ρ) +
      (m / n) * (η / ρ) * (n * ρ / (1 + n * ρ)) =
      (1 + m * η) / (1 + n * ρ) := by field_simp; ring
  rw [he]
  field_simp

/-- Retaining asymptotically all samples and privacy budget preserves both the
unified scale and limiting share, including the sampling endpoint. -/
theorem retained_resources_preserve_scale_and_share
    (N M ρ η : ℕ → ℝ)
    (hN : ∀ᶠ k in atTop, 0 < N k) (hM : ∀ᶠ k in atTop, 0 < M k)
    (hρ : ∀ᶠ k in atTop, 0 < ρ k) (hη : ∀ᶠ k in atTop, 0 < η k)
    (hm : Tendsto (fun k => M k / N k) atTop (𝓝 1))
    (hb : Tendsto (fun k => η k / ρ k) atTop (𝓝 1))
    {β : ℝ} (hs : Tendsto (fun k => N k * ρ k / (1 + N k * ρ k)) atTop (𝓝 β)) :
    Tendsto (fun k => commonVarianceScale (M k) ((M k)^2 * η k) /
      commonVarianceScale (N k) ((N k)^2 * ρ k)) atTop (𝓝 1) ∧
    Tendsto (fun k => M k * η k / (1 + M k * η k)) atTop (𝓝 β) := by
  have hc : Tendsto (fun k => (M k / N k)^2 * (η k / ρ k)) atTop (𝓝 1) := by
    simpa using (hm.pow 2).mul hb
  have hfirst := (hs.div hm one_ne_zero).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).div hc one_ne_zero)
  have hprod : Tendsto (fun k => (M k / N k) * (η k / ρ k)) atTop (𝓝 1) := by
    simpa using hm.mul hb
  have hnum : Tendsto (fun k => (M k / N k) * (η k / ρ k) *
      (N k * ρ k / (1 + N k * ρ k))) atTop (𝓝 β) := by simpa using hprod.mul hs
  have hden : Tendsto (fun k => 1 - N k * ρ k / (1 + N k * ρ k) +
      (M k / N k) * (η k / ρ k) * (N k * ρ k / (1 + N k * ρ k)))
      atTop (𝓝 1) := by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hs).add hnum
  constructor
  · have h : Tendsto (fun k => (N k * ρ k / (1 + N k * ρ k)) / (M k / N k) +
        (1 - N k * ρ k / (1 + N k * ρ k)) / ((M k / N k)^2 * (η k / ρ k)))
        atTop (𝓝 1) := by
      have hv : β / 1 + (1 - β) / 1 = 1 := by ring
      simpa only [Pi.div_apply, hv] using hfirst
    apply h.congr'
    filter_upwards [hN, hM, hρ, hη] with k hn hm hr he
    exact (commonScale_retained_fraction_eq hn hm hr he).symm
  · have h : Tendsto (fun k => ((M k / N k) * (η k / ρ k) *
        (N k * ρ k / (1 + N k * ρ k))) /
        (1 - N k * ρ k / (1 + N k * ρ k) +
          (M k / N k) * (η k / ρ k) * (N k * ρ k / (1 + N k * ρ k))))
        atTop (𝓝 β) := by
      convert hnum.div hden one_ne_zero using 1
      · funext k; rfl
      · simp
    apply h.congr'
    filter_upwards [hN, hM, hρ, hη] with k hn hm hr he
    exact (samplingShare_retained_fraction_eq hn hm hr he).symm

/-- Negligible first-stage fractions leave a valid second-stage experiment with
diverging sample size and effective privacy resource, preserving the full
unified variance and share. Natural subtraction is handled on its actual domain. -/
theorem negligible_split_preserves_second_stage
    (m : ℕ → ℕ) (ρ η : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    {β : ℝ} (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n))
      atTop (𝓝 β)) :
    (∀ᶠ n in atTop, m n < n ∧ 0 < ρ n - η n * ρ n) ∧
    Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (ρ n - η n * ρ n) / ρ n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ)^2 * (ρ n - η n * ρ n)) atTop atTop ∧
    Tendsto (fun n : ℕ =>
      commonVarianceScale ((n - m n : ℕ) : ℝ)
        (((n - m n : ℕ) : ℝ)^2 * (ρ n - η n * ρ n)) /
      commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ) * (ρ n - η n * ρ n) /
      (1 + ((n - m n : ℕ) : ℝ) * (ρ n - η n * ρ n))) atTop (𝓝 β) := by
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hvalid : ∀ᶠ n in atTop, m n < n ∧ 0 < ρ n - η n * ρ n := by
    filter_upwards [hn, hm.eventually (gt_mem_nhds zero_lt_one),
      hη.eventually (gt_mem_nhds zero_lt_one)] with n hn hm hη
    have hmn : (m n : ℝ) < (n : ℝ) := by
      simpa using (div_lt_iff₀ hn).mp hm
    refine ⟨by exact_mod_cast hmn, ?_⟩
    have hh := mul_lt_mul_of_pos_right hη (hρ n)
    linarith
  have hmr : Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => 1 - (m n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm
    apply hh.congr'
    filter_upwards [hvalid, hn] with n hv hn
    rw [Nat.cast_sub hv.1.le]
    field_simp
  have hrr : Tendsto (fun n => (ρ n - η n * ρ n) / ρ n) atTop (𝓝 1) := by
    have hh : Tendsto (fun n => 1 - η n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hη
    apply hh.congr
    intro n
    have hr := (hρ n).ne'
    field_simp
  have hmpos : ∀ᶠ n in atTop, 0 < ((n - m n : ℕ) : ℝ) := hvalid.mono fun n hv => by
    exact_mod_cast Nat.sub_pos_of_lt hv.1
  have hmgrow : Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ)) atTop atTop := by
    have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos zero_lt_one hmr
    apply hh.congr'
    filter_upwards [hn] with n hn
    change (n : ℝ) * (((n - m n : ℕ) : ℝ) / (n : ℝ)) = _
    field_simp
  have hrat : Tendsto (fun n : ℕ =>
      (((n - m n : ℕ) : ℝ) / (n : ℝ))^2 * ((ρ n - η n * ρ n) / ρ n)) atTop (𝓝 1) := by
    simpa using (hmr.pow 2).mul hrr
  have hbgrow : Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ)^2 * (ρ n - η n * ρ n)) atTop atTop := by
    have hh := hbudget.atTop_mul_pos zero_lt_one hrat
    apply hh.congr'
    filter_upwards [hn] with n hn
    have hr := (hρ n).ne'
    change ((n : ℝ)^2 * ρ n) *
      ((((n - m n : ℕ) : ℝ) / (n : ℝ))^2 * ((ρ n - η n * ρ n) / ρ n)) = _
    field_simp
  have hp := retained_resources_preserve_scale_and_share (fun n : ℕ => (n : ℝ))
    (fun n : ℕ => ((n - m n : ℕ) : ℝ)) ρ (fun n => ρ n - η n * ρ n)
    hn hmpos (Eventually.of_forall hρ) (hvalid.mono fun _ h => h.2) hmr hrr hshare
  exact ⟨hvalid, hmr, hrr, hmgrow, hbgrow, hp⟩

end FormalDP
end

end

section

/-! The quarter-power preliminary allocation in `lem:unified-compact-upper`. -/
noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-- Every positive power dominates the logarithm along a diverging scale. -/
theorem rpow_div_log_tendsto_atTop (q : ℕ → ℝ) (hq : Tendsto q atTop atTop)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (q n)^r / Real.log (q n)) atTop atTop := by
  have hz := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp hq
  have hp : ∀ᶠ n in atTop, 0 < Real.log (q n) / (q n)^r := by
    filter_upwards [hq.eventually_gt_atTop 1] with n hn
    exact div_pos (Real.log_pos hn) (Real.rpow_pos_of_pos (by linarith) _)
  have hw : Tendsto (fun n => Real.log (q n) / (q n)^r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hp⟩
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hw

/-- Integer rounding keeps at least half a diverging real allocation. -/
theorem half_le_nat_floor_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hh := Nat.lt_floor_add_one x
  linarith

/-- Deterministic power bounds for the manuscript's allocation. -/
theorem quarter_allocation_bounds {q N B : ℝ} (hq : 0 < q)
    (hN : q ≤ N) (hB : q ≤ B) :
    q ^ (3/4 : ℝ) ≤ q ^ (-1/4 : ℝ) * N ∧
    q ^ (1/4 : ℝ) ≤ (q ^ (-1/4 : ℝ))^3 * B := by
  have he1 : q ^ (-1/4 : ℝ) * q = q ^ (3/4 : ℝ) := by
    calc
      _ = q ^ (-1/4 : ℝ) * q^ (1 : ℝ) := by norm_num
      _ = q ^ ((-1/4 : ℝ) + 1) := (Real.rpow_add hq _ _).symm
      _ = _ := by norm_num
  have he3 : (q ^ (-1/4 : ℝ))^3 * q = q ^ (1/4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    calc
      _ = q ^ ((-1/4 : ℝ) * 3) * q ^ (1 : ℝ) := by norm_num
      _ = q ^ ((-1/4 : ℝ) * 3 + 1) := (Real.rpow_add hq _ _).symm
      _ = _ := by norm_num
  constructor
  · rw [← he1]
    exact mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hq.le _)
  · rw [← he3]
    exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- Floor allocation consumes a vanishing sample fraction whenever its real
fraction is nonnegative and vanishes. -/
theorem floor_fraction_tendsto_zero (η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 ≤ η n) :
    Tendsto (fun n : ℕ => (⌊η n * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hη
  filter_upwards [hpos, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with n hη hn
  apply (div_le_iff₀ hn).mpr
  exact Nat.floor_le (mul_nonneg hη hn.le)

/-- The manuscript's floor/quarter-power split gives super-logarithmic first
stage resources while consuming a vanishing sample fraction. -/
theorem quarter_allocation_resources (q ρ : ℕ → ℝ) (hq : Tendsto q atTop atTop)
    (hρ : ∀ n, 0 < ρ n)
    (hcap : ∀ᶠ n : ℕ in atTop, q n ≤ (n : ℝ) ∧ q n ≤ (n : ℝ)^2 * ρ n) :
    Tendsto (fun n => (q n)^(-1/4 : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (⌊(q n)^(-1/4 : ℝ) * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (⌊(q n)^(-1/4 : ℝ) * (n : ℝ)⌋₊ : ℝ) /
      Real.log (Real.sqrt (q n))) atTop atTop ∧
    Tendsto (fun n : ℕ => (⌊(q n)^(-1/4 : ℝ) * (n : ℝ)⌋₊ : ℝ)^2 *
      ((q n)^(-1/4 : ℝ) * ρ n) / Real.log (Real.sqrt (q n))) atTop atTop := by
  let η := fun n => (q n)^(-1/4 : ℝ)
  let m := fun n : ℕ => ⌊η n * (n : ℝ)⌋₊
  have heta : Tendsto η atTop (𝓝 0) := by
    simpa only [η, Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (show 0 < (1/4 : ℝ) by norm_num)).comp hq
  have hpos : ∀ᶠ n in atTop, 0 < q n := hq.eventually_gt_atTop 0
  have hg : Tendsto (fun n => (q n)^(3/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (3/4 : ℝ) by norm_num)).comp hq
  have hbds : ∀ᶠ n in atTop,
      (q n)^(3/4 : ℝ) / 2 ≤ (m n : ℝ) ∧
      (q n)^(1/4 : ℝ) / 4 ≤ (m n : ℝ)^2 * (η n * ρ n) := by
    filter_upwards [hpos, hcap, hg.eventually_ge_atTop 2] with n hq hc hg
    obtain ⟨hN, hB⟩ := quarter_allocation_bounds hq hc.1 hc.2
    have heta : 0 < η n := Real.rpow_pos_of_pos hq _
    have hhalf : η n * (n : ℝ) / 2 ≤ (m n : ℝ) := half_le_nat_floor_of_two_le (hg.trans hN)
    have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq : (η n * (n : ℝ) / 2)^2 ≤ (m n : ℝ)^2 := by
      nlinarith [mul_nonneg heta.le hnn]
    have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg heta.le (hρ n).le)
    change (q n)^(3/4 : ℝ) ≤ η n * (n : ℝ) at hN
    constructor
    · linarith
    · change (q n)^(1/4 : ℝ) ≤ (η n)^3 * ((n : ℝ)^2 * ρ n) at hB
      nlinarith
  have hlog : ∀ᶠ n in atTop, 0 < Real.log (q n) :=
    (Real.tendsto_log_atTop.comp hq).eventually_gt_atTop 0
  refine ⟨heta, floor_fraction_tendsto_zero η heta (hpos.mono fun n h => (Real.rpow_pos_of_pos h _).le), ?_, ?_⟩
  · apply tendsto_atTop_mono' atTop _ (rpow_div_log_tendsto_atTop q hq (show 0 < (3/4 : ℝ) by norm_num))
    filter_upwards [hbds, hpos, hlog] with n hb hq hl
    rw [Real.log_sqrt hq.le]
    apply (div_le_div_iff₀ hl (half_pos hl)).mpr
    change (q n)^(3/4 : ℝ) * (Real.log (q n) / 2) ≤ (m n : ℝ) * Real.log (q n)
    nlinarith [mul_nonneg (show 0 ≤ (m n : ℝ) - (q n)^(3/4 : ℝ) / 2 by linarith) hl.le]
  · have hh := (rpow_div_log_tendsto_atTop q hq (show 0 < (1/4 : ℝ) by norm_num)).const_mul_atTop
      (show 0 < (1/2 : ℝ) by norm_num)
    apply tendsto_atTop_mono' atTop _ hh
    filter_upwards [hbds, hpos, hlog] with n hb hq hl
    rw [Real.log_sqrt hq.le]
    change (1/2 : ℝ) * ((q n)^(1/4 : ℝ) / Real.log (q n)) ≤ _
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hl (half_pos hl)).mpr
    change (1/2 : ℝ) * (q n)^(1/4 : ℝ) * (Real.log (q n) / 2) ≤
      (m n : ℝ)^2 * (η n * ρ n) * Real.log (q n)
    nlinarith [mul_nonneg (show 0 ≤ (m n : ℝ)^2 * (η n * ρ n) - (q n)^(1/4 : ℝ) / 4 by linarith) hl.le]

/-- The actual common information scale diverges and is bounded by both
available sample size and effective privacy resource. -/
theorem common_information_resource_bounds (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    Tendsto (fun n : ℕ => (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) atTop atTop ∧
    (∀ᶠ n : ℕ in atTop,
      (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹ ≤ (n : ℝ) ∧
      (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹ ≤ (n : ℝ)^2 * ρ n) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with n hn
    exact commonVarianceScale_pos hn (mul_pos (sq_pos_of_pos hn) (hρ n))
  have hz : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) atTop (𝓝 0) := by
    have hh := commonVarianceScale_tendsto_zero_of_budget ρ (fun n => (hρ n).le) hb
    apply hh.congr
    intro n
    rw [mul_pow, Real.sq_sqrt (hρ n).le]
  have hw : Tendsto (fun n : ℕ => commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hpos⟩
  refine ⟨tendsto_inv_nhdsGT_zero.comp hw, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with n hn
  have hbpos : 0 < (n : ℝ)^2 * ρ n := mul_pos (sq_pos_of_pos hn) (hρ n)
  have hd : 0 < (n : ℝ) + (n : ℝ)^2 * ρ n := add_pos hn hbpos
  have he : (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹ =
      (n : ℝ) * ((n : ℝ)^2 * ρ n) / ((n : ℝ) + (n : ℝ)^2 * ρ n) := by
    have hr := (hρ n).ne'
    unfold commonVarianceScale
    field_simp
    ring
  rw [he]
  constructor <;> apply (div_le_iff₀ hd).mpr <;> nlinarith [sq_nonneg ((n : ℝ)^2 * ρ n)]

/-- The original common-scale quarter split satisfies both localization growth
conditions and both negligible-fraction conditions, for every budget regime. -/
theorem common_scale_quarter_allocation (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop) :
    let q := fun n : ℕ => (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹
    let η := fun n => (q n)^(-1/4 : ℝ)
    let m := fun n : ℕ => ⌊η n * (n : ℝ)⌋₊
    Tendsto η atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (m n : ℝ) / Real.log (Real.sqrt (q n))) atTop atTop ∧
    Tendsto (fun n : ℕ => (m n : ℝ)^2 * (η n * ρ n) / Real.log (Real.sqrt (q n))) atTop atTop := by
  obtain ⟨hq, hcap⟩ := common_information_resource_bounds ρ hρ hb
  exact quarter_allocation_resources _ ρ hq hρ hcap

/-- The explicit quarter-power allocation leaves a second stage with the same
unified scale and limiting share, and with diverging effective resources. -/
theorem common_scale_quarter_second_stage (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    {β : ℝ} (hs : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    let q := fun n : ℕ => (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹
    let η := fun n => (q n)^(-1/4 : ℝ)
    let m := fun n : ℕ => ⌊η n * (n : ℝ)⌋₊
    (∀ᶠ n in atTop, m n < n ∧ 0 < ρ n - η n * ρ n) ∧
    Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (ρ n - η n * ρ n) / ρ n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ)^2 * (ρ n - η n * ρ n)) atTop atTop ∧
    Tendsto (fun n : ℕ =>
      commonVarianceScale ((n - m n : ℕ) : ℝ)
        (((n - m n : ℕ) : ℝ)^2 * (ρ n - η n * ρ n)) /
      commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n - m n : ℕ) : ℝ) * (ρ n - η n * ρ n) /
      (1 + ((n - m n : ℕ) : ℝ) * (ρ n - η n * ρ n))) atTop (𝓝 β) := by
  obtain ⟨hη, hm, _, _⟩ := common_scale_quarter_allocation ρ hρ hb
  exact negligible_split_preserves_second_stage _ ρ _ hρ hm hη hb hs

end FormalDP
end

end

section

/-! The finite positive transition regime: derived local-rate divergence,
vanishing budgets, limiting sampling share, and exact n-risk normalization. -/
noncomputable section
open Filter
open scoped Topology
namespace FormalDP

/-- The manuscript's finite transition hypothesis supplies all required rate and
sampling-share limits. No separate local-rate divergence is assumed. -/
theorem finiteTransition_scales (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    {lam β : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam))
    (he : β = lam / (1 + lam)) :
    Tendsto (fun n => privacyLocalRate n (ρ n)) atTop atTop ∧
    Tendsto ρ atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => samplingShare (n : ℝ)
      (((n : ℝ) * Real.sqrt (ρ n))^2)) atTop (𝓝 β) := by
  have hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop := by
    convert (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hlam hnρ using 1
    ext n
    ring
  refine ⟨?_, ?_, ?_⟩
  · apply (Real.tendsto_sqrt_atTop.comp hbudget).congr
    intro n
    have hs : privacyLocalRate n (ρ n)^2 = (n : ℝ)^2 * ρ n := by
      rw [privacyLocalRate, mul_pow, Real.sq_sqrt (hρ n)]
    change Real.sqrt ((n : ℝ)^2 * ρ n) = _
    rw [← hs, Real.sqrt_sq (privacyLocalRate_nonneg _ _)]
  · have hlim := hnρ.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · have hb := hnρ.div (hnρ.const_add 1) (by positivity : (1 : ℝ) + lam ≠ 0)
    rw [← he] at hb
    apply hb.congr
    intro n
    rw [mul_pow, Real.sq_sqrt (hρ n), samplingShare_budget_eq _ (hρ n)]
    rfl

/-- Exact conversion of the common information scale to n normalization. -/
theorem transition_commonScale_conversion {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    (n : ℝ) = (1 + ((n : ℝ) * ρ)⁻¹) *
      (commonVarianceScale (n : ℝ) (privacyLocalRate n ρ ^ 2))⁻¹ := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < privacyLocalRate n ρ := by unfold privacyLocalRate; positivity
  have hs := commonVarianceScale_pos hnp (sq_pos_of_pos ht)
  apply (eq_div_iff hs.ne').mpr
  unfold commonVarianceScale privacyLocalRate
  rw [mul_pow, Real.sq_sqrt hρ.le]
  field_simp

/-- The exact n-to-common-scale conversion factor converges to 1/β. -/
theorem transition_commonScale_factor_tendsto (ρ : ℕ → ℝ)
    {lam β : ℝ} (hlam : 0 < lam)
    (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop (𝓝 lam))
    (he : β = lam / (1 + lam)) :
    Tendsto (fun n : ℕ => 1 + ((n : ℝ) * ρ n)⁻¹) atTop (𝓝 β⁻¹) := by
  have h := (hnρ.inv₀ hlam.ne').const_add 1
  have hid : 1 + lam⁻¹ = β⁻¹ := by
    rw [he]
    field_simp
    ring
  rwa [hid] at h
/-- Changing from common-scale windows to τ-windows never decreases the
radius in local coordinates at positive sample size and budget. -/
theorem one_le_privacyRate_mul_commonScale_sqrt {n : ℕ} (hn : 0 < n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    1 ≤ privacyLocalRate n ρ *
      Real.sqrt (commonVarianceScale (n : ℝ) (privacyLocalRate n ρ^2)) := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < privacyLocalRate n ρ := by unfold privacyLocalRate; positivity
  have hs := commonVarianceScale_pos hnp (sq_pos_of_pos ht)
  have he : (privacyLocalRate n ρ *
      Real.sqrt (commonVarianceScale (n : ℝ) (privacyLocalRate n ρ^2)))^2 =
      privacyLocalRate n ρ^2 / n + 1 := by
    rw [mul_pow, Real.sq_sqrt hs.le, commonVarianceScale, mul_add,
      mul_inv_cancel₀ (pow_ne_zero 2 ht.ne')]
    rfl
  have hd : 0 ≤ privacyLocalRate n ρ^2 / n := by positivity
  have hz : 0 ≤ privacyLocalRate n ρ *
      Real.sqrt (commonVarianceScale (n : ℝ) (privacyLocalRate n ρ^2)) := by positivity
  nlinarith
end FormalDP
end

end

section

/-! Exact conversion between affine windows and local-coordinate radii. -/
noncomputable section
open Filter
open scoped NNReal Topology
namespace FormalDP
variable {p : ℕ}

/-- Multiplying the radius by τσ expresses an affine σ-window in τ coordinates.
The parameter set is exactly preserved, not just included in a comparison ball. -/
theorem localParameterWindow_rescale (θ₀ : E p) (R τ σ : ℝ≥0)
    (hτ : τ ≠ 0) (hσ : σ ≠ 0) :
    localParameterWindow θ₀ (R * τ * σ) τ =
      {θ | ∃ u : E p, ‖u‖ ≤ (R : ℝ) ∧ θ = θ₀ + (σ : ℝ) • u} := by
  have he : localParameterWindow θ₀ (R * τ * σ) τ =
      localParameterWindow θ₀ R σ⁻¹ := by
    ext θ
    rw [localParameterWindow_iff θ₀ _ τ hτ θ,
      localParameterWindow_iff θ₀ R σ⁻¹ (inv_ne_zero hσ) θ]
    simp only [NNReal.coe_mul, NNReal.coe_inv, div_inv_eq_mul]
    have ht : (τ : ℝ) ≠ 0 := by exact_mod_cast hτ
    field_simp
  rw [he]
  simp only [localParameterWindow, NNReal.coe_inv, inv_inv]
/-- Any admissible common-scale radius has an exactly equivalent admissible
τ-scale radius. The construction works for every diverging local rate. -/
theorem exists_localWindow_rescaling {p : ℕ} (θ₀ : E p)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n)
    (hR : Filter.Tendsto (fun n => (R n : ℝ)) Filter.atTop Filter.atTop)
    (hτ : Filter.Tendsto (fun n => privacyLocalRate n (ρ n)) Filter.atTop Filter.atTop)
    (hradius : Filter.Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) Filter.atTop (nhds 0)) :
    ∃ R' : ℕ → ℝ≥0,
      Filter.Tendsto (fun n => (R' n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => (R' n : ℝ) / privacyLocalRate n (ρ n)) Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, localParameterWindow θ₀ (R' n) (privacyPriorRate n (ρ n)) =
        {θ | ∃ u : E p, ‖u‖ ≤ (R n : ℝ) ∧ θ = θ₀ +
          Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)) • u} := by
  have hpos := privacyBudget_eventually_positive ρ hτ
  let σ : ℕ → ℝ≥0 := fun n => ⟨Real.sqrt
    (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n)), Real.sqrt_nonneg _⟩
  let R' := fun n => R n * privacyPriorRate n (ρ n) * σ n
  have hsquare (n : ℕ) : privacyLocalRate n (ρ n)^2 = (n : ℝ)^2 * ρ n := by
    rw [privacyLocalRate, mul_pow, Real.sq_sqrt (hρ n)]
  have hτpos : ∀ᶠ n in atTop, 0 < privacyLocalRate n (ρ n) := hτ.eventually_gt_atTop 0
  have hR' : Tendsto (fun n => (R' n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hR
    filter_upwards [hpos, eventually_gt_atTop (0 : ℕ)] with n hρn hn
    have h := one_le_privacyRate_mul_commonScale_sqrt hn hρn
    rw [hsquare] at h
    change (R n : ℝ) ≤ (R n : ℝ) * privacyLocalRate n (ρ n) * (σ n : ℝ)
    have hr := (R n).coe_nonneg
    change 1 ≤ privacyLocalRate n (ρ n) * (σ n : ℝ) at h
    nlinarith
  have hlocal : Tendsto (fun n : ℕ => (R' n : ℝ) / privacyLocalRate n (ρ n))
      atTop (𝓝 0) := by
    apply hradius.congr'
    filter_upwards [hτpos] with n hn
    change (R n : ℝ) * (σ n : ℝ) =
      (R n : ℝ) * privacyLocalRate n (ρ n) * (σ n : ℝ) / privacyLocalRate n (ρ n)
    field_simp
  refine ⟨R', hR', hlocal, ?_⟩
  filter_upwards [hτpos, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hτne : privacyPriorRate n (ρ n) ≠ 0 := by
    have hc : (privacyPriorRate n (ρ n) : ℝ) ≠ 0 := hn.ne'
    exact_mod_cast hc
  have hσne : σ n ≠ 0 := by
    have hnp : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hs := commonVarianceScale_pos hnp (sq_pos_of_pos hn)
    rw [hsquare] at hs
    have hsp : 0 < (σ n : ℝ) := Real.sqrt_pos.mpr hs
    exact_mod_cast hsp.ne'
  rw [localParameterWindow_rescale θ₀ (R n)
    (privacyPriorRate n (ρ n)) (σ n) hτne hσne]
  rfl
end FormalDP
end

end

noncomputable section
open Filter
open scoped Topology NNReal
namespace FormalDP
variable {p : ℕ}

/-- Affine local windows shrink in the actual parameter domain when R_n σ_n→0. -/
theorem affineParameterWindows_shrink {U : Set (E p)} (θ₀ : U)
    (R σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n)
    (hradius : Tendsto (fun n => R n * σ n) atTop (𝓝 0)) :
    ∀ V ∈ 𝓝 θ₀, ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ {t : U | ∃ u : E p, ‖u‖ ≤ R n ∧ t.val = θ₀.val + σ n • u}, t ∈ V := by
  intro V hV
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [hradius.eventually_lt_const hε] with n hn
  rintro t ⟨u, hu, he⟩
  apply hb
  change dist t.val θ₀.val < ε
  rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hσ n)]
  exact (mul_le_mul_of_nonneg_left hu (hσ n)).trans_lt (by simpa [mul_comm] using hn)

/-- The whole ambient affine window is eventually inside an open model domain.
Thus restricting parameters to the domain does not discard asymptotic alternatives. -/
theorem affineParameterWindows_eventually_subset {U : Set (E p)} (hU : IsOpen U)
    (θ₀ : E p) (hθ₀ : θ₀ ∈ U) (R σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n)
    (hradius : Tendsto (fun n => R n * σ n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ u : E p, ‖u‖ ≤ R n → θ₀ + σ n • u ∈ U := by
  filter_upwards [affineWindow_eventually_subset θ₀ R σ hσ hradius (hU.mem_nhds hθ₀)] with n hn
  intro u hu
  exact hn ⟨u, hu, rfl⟩

/-- The two normalizations differ by exactly 1+nρ at positive sample size and budget. -/
theorem privacy_commonScale_conversion {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    privacyLocalRate n ρ ^ 2 = (1 + (n : ℝ) * ρ) *
      (commonVarianceScale (n : ℝ) (privacyLocalRate n ρ ^ 2))⁻¹ := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < privacyLocalRate n ρ := by unfold privacyLocalRate; positivity
  have hs := commonVarianceScale_pos hnp (sq_pos_of_pos ht)
  apply (eq_div_iff hs.ne').mpr
  unfold commonVarianceScale privacyLocalRate
  rw [mul_pow, Real.sq_sqrt hρ.le]
  field_simp
  ring

end FormalDP
end
