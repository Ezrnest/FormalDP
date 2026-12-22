import FormalDP.Papers.PreciseEfficiency.Setup.DPScales
import FormalDP.Privacy.FiniteProfile
import FormalDP.Privacy.RecordContraction

/-!
# Papers / PreciseEfficiency / Setup / DPFiniteProfile

The finite local-profile quantities written in the DP paper are the
record-contraction quantities after the one-record TV distance is scaled by
the accumulated budget `n * γ`.  This module records that algebraic
identification separately from the probabilistic contraction argument.
-/

noncomputable section
open Filter
open scoped Topology ENNReal
namespace FormalDP

def dpFiniteProfileFactor (n : ℕ) (ε δ d : ℝ) : ℝ :=
  finiteProfileFactor n (dpKappa ε δ) d

def dpFiniteProfileDefect (n : ℕ) (ε δ d : ℝ) : ℝ :=
  finiteProfileDefect n (dpKappa ε δ) d

theorem recordContractionFactor_eq_dpFiniteProfileFactor
    {n : ℕ} {ε δ d : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hγ : dpGamma ε δ ≠ 0) :
    recordContractionFactor ε (d / dpTau n ε δ) ^ n =
      ENNReal.ofReal (dpFiniteProfileFactor n ε δ d) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hkg := dpKappa_mul_gamma_of_ne_zero hγ
  rw [recordContractionFactor, dpFiniteProfileFactor, finiteProfileFactor, dpTau]
  have hbase : 1 + (Real.exp ε - 1) * (d / ((n : ℝ) * dpGamma ε δ)) =
      1 + dpKappa ε δ * d / (n : ℝ) := by
    rw [← hkg]
    field_simp [hγ, hn']
  have hbase_nonneg : 0 ≤ 1 + (Real.exp ε - 1) *
      (d / ((n : ℝ) * dpGamma ε δ)) := by
    rw [hbase]
    have hk : 0 ≤ dpKappa ε δ := dpKappa_nonneg_of_ne_zero hε hδ hγ
    have hnnonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    positivity
  rw [← ENNReal.ofReal_pow hbase_nonneg]
  rw [hbase]

@[simp] theorem dpFiniteProfileDefect_zero_share
    {n : ℕ} {ε δ d : ℝ} (hκ : dpKappa ε δ = 0) :
    dpFiniteProfileDefect n ε δ d = d := by
  simp [dpFiniteProfileDefect, hκ, finiteProfileDefect]

theorem dpFiniteProfileDefect_eq_of_share_ne_zero
    {n : ℕ} {ε δ d : ℝ} (hκ : dpKappa ε δ ≠ 0) :
    dpFiniteProfileDefect n ε δ d =
      (1 - dpKappa ε δ) / dpKappa ε δ *
        (dpFiniteProfileFactor n ε δ d - 1) := by
  exact finiteProfileDefect_eq_of_ne_zero hκ

theorem recordContractionDefect_eq_dpFiniteProfileDefect
    {n : ℕ} {ε δ d : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hγ : dpGamma ε δ ≠ 0) :
    recordContractionDefect ε δ (d / dpTau n ε δ) n =
      ENNReal.ofReal (dpFiniteProfileDefect n ε δ d) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hτ : 0 < dpTau n ε δ := dpTau_pos_of_pos hn hε hδ hγ
  have htd : 0 ≤ d / dpTau n ε δ := div_nonneg hd hτ.le
  have hkg := dpKappa_mul_gamma_of_ne_zero hγ
  have hbase : 1 + (Real.exp ε - 1) * (d / ((n : ℝ) * dpGamma ε δ)) =
      1 + dpKappa ε δ * d / (n : ℝ) := by
    rw [← hkg]
    field_simp [hγ, hn']
  rw [recordContractionDefect_eq_ofReal n hε hδ htd]
  rw [show dpTau n ε δ = (n : ℝ) * dpGamma ε δ by rfl]
  simp_rw [hbase]
  by_cases hκ : dpKappa ε δ = 0
  · have hε0 := (dpKappa_eq_zero_iff_epsilon_eq_zero hε hδ hγ).mp hκ
    subst ε
    simp [dpFiniteProfileDefect, hκ, dpGamma, dpKappa, dpTau, hγ, hn']
    congr 1
    have hδne : δ ≠ 0 := by
      simpa [dpGamma] using hγ
    field_simp [hδne]
  · rw [show dpFiniteProfileDefect n ε δ d =
      (1 - dpKappa ε δ) / dpKappa ε δ *
        (dpFiniteProfileFactor n ε δ d - 1) by
      exact dpFiniteProfileDefect_eq_of_share_ne_zero hκ]
    simp only [dpFiniteProfileFactor, finiteProfileFactor]
    have hepos : 0 < ε := by
      by_contra h
      have : ε = 0 := le_antisymm (le_of_not_gt h) hε
      subst ε
      apply hκ
      simp [dpKappa, hγ]
    have hratio : (1 - dpKappa ε δ) / dpKappa ε δ =
        δ / (Real.exp ε - 1) := by
      rw [dpKappa]
      simp only [hγ, ↓reduceIte]
      field_simp [hγ, ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hepos))]
      ring_nf
      simp [dpGamma]
      ring
    rw [hratio]
    have ha : Real.exp ε - 1 ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hepos))
    have hsum := recordContraction_sum_eq_quotient
      (Real.exp ε - 1) (d / ((n : ℝ) * dpGamma ε δ)) n ha
    rw [hbase] at hsum
    congr 1
    calc
      δ * (d / ((n : ℝ) * dpGamma ε δ)) *
          ∑ j ∈ Finset.range n, (1 + dpKappa ε δ * d / (n : ℝ)) ^ j =
          δ * (((1 + dpKappa ε δ * d / (n : ℝ)) ^ n - 1) /
            (Real.exp ε - 1)) := by
        rw [mul_assoc, hsum]
    _ = (δ / (Real.exp ε - 1)) *
          ((1 + dpKappa ε δ * d / (n : ℝ)) ^ n - 1) := by ring

/-- `lem:record-tv-contraction`, subsequent unnumbered integral display:
the finite budget defect retains the zero-share endpoint. -/
theorem dpFiniteProfileDefect_eq_integral {n : ℕ} (hn : 0 < n) (ε δ d : ℝ) :
    dpFiniteProfileDefect n ε δ d = (1 - dpKappa ε δ) *
      ∫ s in (0 : ℝ)..d, (1 + dpKappa ε δ * s / (n : ℝ)) ^ (n - 1) :=
  finiteProfileDefect_eq_integral hn (dpKappa ε δ) d

/-- The exact record-contraction additive coefficient in the manuscript's
integral form. Positive total budget makes the local distance meaningful;
zero epsilon and pure DP are both allowed. -/
theorem recordContractionDefect_eq_integral
    {n : ℕ} {ε δ d : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hγ : dpGamma ε δ ≠ 0) :
    recordContractionDefect ε δ (d / dpTau n ε δ) n =
      ENNReal.ofReal ((1 - dpKappa ε δ) *
        ∫ s in (0 : ℝ)..d, (1 + dpKappa ε δ * s / (n : ℝ)) ^ (n - 1)) := by
  rw [recordContractionDefect_eq_dpFiniteProfileDefect hn hε hδ hd hγ,
    dpFiniteProfileDefect_eq_integral hn]

/-! Sequence-level bridges used when the DP budget and the normalized input
distance vary with the sample size. -/

theorem dpFiniteProfileBound_tendsto_of_eventually_ne_zero
    {ε δ d : ℕ → ℝ} {κ₀ d₀ : ℝ} (hκ₀ : κ₀ ≠ 0)
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ₀))
    (hd : Tendsto d atTop (𝓝 d₀))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0) :
    Tendsto (fun n => dpFiniteProfileFactor n (ε n) (δ n) (d n) - 1 +
      dpFiniteProfileDefect n (ε n) (δ n) (d n)) atTop
      (𝓝 (Real.exp (κ₀ * d₀) - 1 +
        (1 - κ₀) / κ₀ * (Real.exp (κ₀ * d₀) - 1))) := by
  simpa [dpFiniteProfileFactor, dpFiniteProfileDefect, finiteProfileBound] using
    (finiteProfileBound_tendsto_of_eventually_ne_zero hκ₀ hκ hd hκne)

theorem dpFiniteProfileBound_tendsto_of_zero_share
    {ε δ d : ℕ → ℝ} {d₀ : ℝ}
    (hκ : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) = 0)
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => dpFiniteProfileFactor n (ε n) (δ n) (d n) - 1 +
      dpFiniteProfileDefect n (ε n) (δ n) (d n)) atTop (𝓝 d₀) := by
  have hbase := finiteProfileBound_tendsto_of_zero_share hd
  apply hbase.congr'
  filter_upwards [hκ] with n hn
  simp [dpFiniteProfileFactor, dpFiniteProfileDefect, finiteProfileBound, hn]

/-! The pure-DP endpoint of the positive-share finite-profile bound.  This is
the `κ₀ = 1` specialization of the general limit above, recorded separately
because the Laplace endpoint uses the simplified expression directly. -/
theorem dpFiniteProfileBound_tendsto_of_share_one
    {ε δ d : ℕ → ℝ} {d₀ : ℝ}
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 (1 : ℝ)))
    (hκne : ∀ᶠ n in atTop, dpKappa (ε n) (δ n) ≠ 0)
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => dpFiniteProfileFactor n (ε n) (δ n) (d n) - 1 +
      dpFiniteProfileDefect n (ε n) (δ n) (d n)) atTop
      (𝓝 (Real.exp d₀ - 1)) := by
  have h := dpFiniteProfileBound_tendsto_of_eventually_ne_zero
    (κ₀ := (1 : ℝ)) (d₀ := d₀) one_ne_zero hκ hd hκne
  simpa using h

end FormalDP
