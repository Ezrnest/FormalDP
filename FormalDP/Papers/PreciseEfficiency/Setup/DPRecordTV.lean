import FormalDP.Papers.PreciseEfficiency.Setup.DPFiniteProfile
import FormalDP.PrivateStatistics.ApproximateDPTV

/-!
# Papers / PreciseEfficiency / Setup / DPRecordTV

This file connects the shared record-level DP contraction theorem to the
finite-profile notation used in the paper.  The probabilistic argument stays
in `PrivateStatistics`; only the paper's scaled coordinates are introduced
here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {n : ℕ}

private theorem dpFiniteProfileFactor_nonneg
    {n : ℕ} {ε δ d : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hγ : dpGamma ε δ ≠ 0) :
    0 ≤ dpFiniteProfileFactor n ε δ d := by
  unfold dpFiniteProfileFactor finiteProfileFactor
  have hk : 0 ≤ dpKappa ε δ := dpKappa_nonneg_of_ne_zero hε hδ hγ
  have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  have hbase : 0 ≤ 1 + dpKappa ε δ * d / (n : ℝ) := by
    positivity
  exact pow_nonneg hbase n

private theorem dpFiniteProfileFactor_ge_one
    {n : ℕ} {ε δ d : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hγ : dpGamma ε δ ≠ 0) :
    1 ≤ dpFiniteProfileFactor n ε δ d := by
  unfold dpFiniteProfileFactor finiteProfileFactor
  have hk : 0 ≤ dpKappa ε δ := dpKappa_nonneg_of_ne_zero hε hδ hγ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbase : 1 ≤ 1 + dpKappa ε δ * d / (n : ℝ) := by
    have hfrac : 0 ≤ dpKappa ε δ * d / (n : ℝ) := by positivity
    linarith
  simpa using (pow_le_pow_left₀ (by norm_num) hbase n)

private theorem dpFiniteProfileDefect_nonneg
    {n : ℕ} {ε δ d : ℝ} (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hγ : dpGamma ε δ ≠ 0) :
    0 ≤ dpFiniteProfileDefect n ε δ d := by
  unfold dpFiniteProfileDefect finiteProfileDefect
  by_cases hκ : dpKappa ε δ = 0
  · simp [hκ, hd]
  · have hk : 0 ≤ dpKappa ε δ := dpKappa_nonneg_of_ne_zero hε hδ hγ
    have hk1 : dpKappa ε δ ≤ 1 := dpKappa_le_one_of_ne_zero hε hδ hγ
    have hfactor := dpFiniteProfileFactor_ge_one hn hε hδ hd hγ
    simpa [hκ, dpFiniteProfileFactor] using
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hk1) hk)
        (sub_nonneg.mpr hfactor))

/-- The exact record-level TV bound written with the finite local-profile
factor and defect from the DP manuscript.  The scaling hypothesis is the
one-record TV normalization `t = d / (n γ)` used in the paper. -/
theorem probabilityTV_mixedIID_record_contraction_dpFiniteProfile
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ d : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hn : 0 < n) (hd : 0 ≤ d) (hγ : dpGamma ε δ ≠ 0)
    (hTV : (probabilityTV P Q).toReal = d / dpTau n ε δ) :
    probabilityTV
      (M.kernel ∘ₘ mixedIIDLaw P Q n n)
      (M.kernel ∘ₘ mixedIIDLaw P Q 0 n) ≤
      ENNReal.ofReal
        (dpFiniteProfileFactor n ε δ d - 1 + dpFiniteProfileDefect n ε δ d) := by
  have hfactor := recordContractionFactor_eq_dpFiniteProfileFactor
    hn hε hδ hd hγ
  have hdefect := recordContractionDefect_eq_dpFiniteProfileDefect
    hn hε hδ hd hγ
  have hraw := probabilityTV_mixedIID_record_contraction
    (P := P) (Q := Q) (M := M) hM hε hδ
  rw [hTV, hfactor, hdefect] at hraw
  have hfactor_nonneg := dpFiniteProfileFactor_nonneg hn hε hδ hd hγ
  have hdefect_nonneg := dpFiniteProfileDefect_nonneg hn hε hδ hd hγ
  simpa [ENNReal.toReal_ofReal hfactor_nonneg,
    ENNReal.toReal_ofReal hdefect_nonneg] using hraw

/-! Event-wise version for passing the finite bound through weak limits. -/

theorem mixedIID_record_event_le_dpFiniteProfile
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ d : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hn : 0 < n) (hd : 0 ≤ d) (hγ : dpGamma ε δ ≠ 0)
    (hTV : (probabilityTV P Q).toReal = d / dpTau n ε δ)
    (A : Set Z) (hA : MeasurableSet A) :
    (M.kernel ∘ₘ mixedIIDLaw P Q n n) A ≤
      ENNReal.ofReal (dpFiniteProfileFactor n ε δ d) *
          (M.kernel ∘ₘ mixedIIDLaw P Q 0 n) A +
        ENNReal.ofReal (dpFiniteProfileDefect n ε δ d) := by
  have hfactor := recordContractionFactor_eq_dpFiniteProfileFactor
    hn hε hδ hd hγ
  have hdefect := recordContractionDefect_eq_dpFiniteProfileDefect
    hn hε hδ hd hγ
  have hraw := mixedIID_record_event_le
    (P := P) (Q := Q) (M := M) hM hε hδ A hA
  rw [hTV, hfactor, hdefect] at hraw
  simpa using hraw

/-! The finite local-profile lemma in the supplement is a pair of ordered
inequalities.  The one-sided result above is convenient for direct limit
arguments; this conjunction packages the reverse orientation as well, while
keeping the finite coefficient and defect visible. -/

theorem mixedIID_record_event_le_dpFiniteProfile_both
    (P Q : Measure X) (M : Mechanism X Z n)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ d : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hn : 0 < n) (hd : 0 ≤ d) (hγ : dpGamma ε δ ≠ 0)
    (hTV : (probabilityTV P Q).toReal = d / dpTau n ε δ)
    (A : Set Z) (hA : MeasurableSet A) :
    ((M.kernel ∘ₘ mixedIIDLaw P Q n n) A ≤
        ENNReal.ofReal (dpFiniteProfileFactor n ε δ d) *
            (M.kernel ∘ₘ mixedIIDLaw P Q 0 n) A +
          ENNReal.ofReal (dpFiniteProfileDefect n ε δ d)) ∧
      ((M.kernel ∘ₘ mixedIIDLaw P Q 0 n) A ≤
        ENNReal.ofReal (dpFiniteProfileFactor n ε δ d) *
            (M.kernel ∘ₘ mixedIIDLaw P Q n n) A +
          ENNReal.ofReal (dpFiniteProfileDefect n ε δ d)) := by
  constructor
  · exact mixedIID_record_event_le_dpFiniteProfile P Q M hM hε hδ hn hd hγ hTV A hA
  · have hswap := mixedIID_record_event_le_dpFiniteProfile
      Q P M hM hε hδ hn hd hγ (by simpa [probabilityTV_symm] using hTV) A hA
    simpa [mixedIIDLaw] using hswap

end FormalDP
