import FormalDP.Statistics.Models.PoissonMean

/-!
# Explicit integer phases of Poisson clipping

The unnumbered integer-phase formulas following `eq:trans-poisson-tail-balance`
use actual Poisson probabilities. The strict lower CDF represents `F_{j-1}`
also at `j = 0`, where it is zero.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace FormalDP

def poissonCDF (r : ℝ≥0) (j : ℕ) : ℝ := (poissonMeasure r).real (Iic j)
def poissonBeforeCDF (r : ℝ≥0) (j : ℕ) : ℝ := (poissonMeasure r).real (Iio j)
def poissonSurvival (r : ℝ≥0) (j : ℕ) : ℝ := (poissonMeasure r).real (Ici j)

theorem poissonBeforeCDF_zero (r : ℝ≥0) : poissonBeforeCDF r 0 = 0 := by
  simp [poissonBeforeCDF]

theorem poissonBeforeCDF_succ (r : ℝ≥0) (j : ℕ) :
    poissonBeforeCDF r (j+1) = poissonCDF r j := by
  unfold poissonBeforeCDF poissonCDF
  congr 1
  ext n
  simp only [mem_Iio, mem_Iic]
  omega

/-- Exact lower stop-loss on its integer phase, including the lower boundary. -/
theorem poissonLowerTail_integerPhase (r : ℝ≥0) (j : ℕ) {a : ℝ}
    (ha : a ∈ Ico (j : ℝ) (j+1)) :
    poissonLowerTail r a = a*poissonCDF r j-(r : ℝ)*poissonBeforeCDF r j := by
  rcases ha with ⟨hal, hau⟩
  let f : ℕ → ℝ := (Iic j).indicator (fun _ => 1)
  have hf : Integrable f (poissonMeasure r) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n => by
      simp only [f, Set.indicator, mem_Iic]; split_ifs <;> norm_num)
  have hs : Integrable (fun n => f (n+1)) (poissonMeasure r) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n => by
      simp only [f, Set.indicator, mem_Iic]; split_ifs <;> norm_num)
  have he (n : ℕ) : max (a-(n : ℝ)) 0 = a*f n-(n : ℝ)*f n := by
    by_cases hn : n ≤ j
    · have hn' : (n : ℝ) ≤ j := by exact_mod_cast hn
      simp [f, hn, max_eq_left (by linarith : 0 ≤ a-(n : ℝ))]
    · have hn' : (j : ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
      simp [f, hn, max_eq_right (by linarith : a-(n : ℝ) ≤ 0)]
  rw [poissonLowerTail_eq_integral]
  simp_rw [he]
  rw [integral_sub (hf.const_mul a) (poisson_integrable_mul_of_shift r hs),
    integral_const_mul, poisson_integral_mul r hs]
  have hs' : (fun n => f (n+1)) = (Iio j).indicator (fun _ => (1 : ℝ)) := by
    funext n
    have h : n+1 ≤ j ↔ n < j := by omega
    simp [f, Set.indicator, h]
  rw [hs']
  simp [f, integral_indicator_const, poissonCDF, poissonBeforeCDF]

/-- Exact upper stop-loss on its integer phase, including the lower boundary. -/
theorem poissonUpperTail_integerPhase (r : ℝ≥0) (k : ℕ) {b : ℝ}
    (hb : b ∈ Ico (k : ℝ) (k+1)) :
    poissonUpperTail r b = (r : ℝ)*poissonSurvival r k-b*poissonSurvival r (k+1) := by
  rcases hb with ⟨hbl, hbu⟩
  let f : ℕ → ℝ := (Ici (k+1)).indicator (fun _ => 1)
  have hf : Integrable f (poissonMeasure r) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n => by
      simp only [f, Set.indicator, mem_Ici]; split_ifs <;> norm_num)
  have hs : Integrable (fun n => f (n+1)) (poissonMeasure r) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n => by
      simp only [f, Set.indicator, mem_Ici]; split_ifs <;> norm_num)
  have he (n : ℕ) : max ((n : ℝ)-b) 0 = (n : ℝ)*f n-b*f n := by
    by_cases hn : k+1 ≤ n
    · have hn' : (k : ℝ)+1 ≤ n := by exact_mod_cast hn
      simp [f, hn, max_eq_left (by linarith : 0 ≤ (n : ℝ)-b)]
    · have hn' : (n : ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
      simp [f, hn, max_eq_right (by linarith : (n : ℝ)-b ≤ 0)]
  change (∫ n : ℕ, max ((n : ℝ)-b) 0 ∂poissonMeasure r) = _
  simp_rw [he]
  rw [integral_sub (poisson_integrable_mul_of_shift r hs) (hf.const_mul b),
    integral_const_mul, poisson_integral_mul r hs]
  have hs' : (fun n => f (n+1)) = (Ici k).indicator (fun _ => (1 : ℝ)) := by
    funext n
    simp [f, Set.indicator]
  rw [hs']
  simp [f, integral_indicator_const, poissonSurvival]

theorem poissonCDF_split (r : ℝ≥0) (j : ℕ) :
    poissonCDF r j = poissonBeforeCDF r j+(poissonMeasure r).real {j} := by
  have he : (Iic j : Set ℕ) = Iio j ∪ {j} := by ext n; simp
  unfold poissonCDF poissonBeforeCDF
  rw [he, measureReal_union]
  · exact disjoint_left.mpr (fun n hn hj => (by simp only [mem_singleton_iff] at hj; simp only [mem_Iio] at hn; omega))
  · exact measurableSet_singleton _

theorem poissonSurvival_split (r : ℝ≥0) (k : ℕ) :
    poissonSurvival r k = poissonSurvival r (k+1)+(poissonMeasure r).real {k} := by
  have he : (Ici k : Set ℕ) = Ici (k+1) ∪ {k} := by ext n; simp; omega
  unfold poissonSurvival
  rw [he, measureReal_union]
  · exact disjoint_left.mpr (fun n hn hk => (by simp only [mem_singleton_iff] at hk; simp only [mem_Ici] at hn; omega))
  · exact measurableSet_singleton _

theorem poissonCDF_pos (r : ℝ≥0) (j : ℕ) : 0 < poissonCDF r j := by
  have hp : 0 < (poissonMeasure r).real {0} := by
    rw [poissonMeasure_real_singleton]; positivity
  exact hp.trans_le (measureReal_mono (singleton_subset_iff.mpr (Nat.zero_le j)))

theorem poissonSurvival_pos {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    0 < poissonSurvival r k :=
  (poissonMeasure_real_singleton_pos k hr).trans_le
    (measureReal_mono (singleton_subset_iff.mpr (by simp)))

/-- The explicit rational common tail mass on integer phase `(j,k)`. -/
def poissonClippingPhaseQ (r : ℝ≥0) (j k : ℕ) (lam : ℝ) : ℝ :=
  (r : ℝ)*(poissonCDF r j*(poissonMeasure r).real {k}+
    (poissonMeasure r).real {j}*poissonSurvival r (k+1)) /
    (poissonCDF r j+poissonSurvival r (k+1)+2*lam*poissonCDF r j*poissonSurvival r (k+1))

/-- The actual balanced thresholds have the manuscript's three phase formulas. -/
theorem poissonClipping_integerPhase {r : ℝ≥0} (hr : 0 < r) (j k : ℕ)
    {a b q lam : ℝ} (hlam : 0 ≤ lam)
    (ha : a ∈ Ico (j : ℝ) (j+1)) (hb : b ∈ Ico (k : ℝ) (k+1))
    (hL : poissonLowerTail r a = q) (hU : poissonUpperTail r b = q)
    (hw : b-a = 2*lam*q) :
    q = poissonClippingPhaseQ r j k lam ∧
      a = (q+(r : ℝ)*poissonBeforeCDF r j)/poissonCDF r j ∧
      b = ((r : ℝ)*poissonSurvival r k-q)/poissonSurvival r (k+1) := by
  rw [poissonLowerTail_integerPhase r j ha] at hL
  rw [poissonUpperTail_integerPhase r k hb] at hU
  have hF := poissonCDF_pos r j
  have hS := poissonSurvival_pos hr (k+1)
  have ha' : a = (q+(r : ℝ)*poissonBeforeCDF r j)/poissonCDF r j := by
    apply (eq_div_iff hF.ne').mpr
    linarith
  have hb' : b = ((r : ℝ)*poissonSurvival r k-q)/poissonSurvival r (k+1) := by
    apply (eq_div_iff hS.ne').mpr
    linarith
  refine ⟨?_, ha', hb'⟩
  have hden : 0 < poissonCDF r j+poissonSurvival r (k+1)+
      2*lam*poissonCDF r j*poissonSurvival r (k+1) := by positivity
  unfold poissonClippingPhaseQ
  apply (eq_div_iff hden.ne').mpr
  have hF' := poissonCDF_split r j
  have hS' := poissonSurvival_split r k
  nlinarith [hL, hU, hw, hF', hS', mul_nonneg hF.le hS.le,
    congrArg (fun x : ℝ => x*poissonCDF r j*poissonSurvival r (k+1)) hw,
    congrArg (fun x : ℝ => x*poissonSurvival r (k+1)) hL,
    congrArg (fun x : ℝ => x*poissonCDF r j) hU,
    congrArg (fun x : ℝ => (r : ℝ)*x*poissonSurvival r (k+1)) hF',
    congrArg (fun x : ℝ => (r : ℝ)*x*poissonCDF r j) hS']

private theorem clippedIncrement_phase {a b : ℝ} {j k : ℕ}
    (ha : a ∈ Ico (j : ℝ) (j+1)) (hb : b ∈ Ico (k : ℝ) (k+1))
    (hjk : j < k) (n : ℕ) :
    poissonClippedCount a b (n+1)-poissonClippedCount a b n =
      ({j} : Set ℕ).indicator (fun _ => (j : ℝ)+1-a) n +
      (Ioo j k).indicator (fun _ => (1 : ℝ)) n +
      ({k} : Set ℕ).indicator (fun _ => b-(k : ℝ)) n := by
  rcases ha with ⟨hal, hau⟩
  rcases hb with ⟨hbl, hbu⟩
  have hjk' : (j : ℝ)+1 ≤ k := by exact_mod_cast hjk
  by_cases hnj : n = j
  · subst n
    simp only [Set.indicator_of_mem (mem_singleton j),
      Set.indicator_of_notMem (by simp : j ∉ Ioo j k),
      Set.indicator_of_notMem (by simp [hjk.ne] : j ∉ ({k} : Set ℕ)), add_zero]
    simp only [poissonClippedCount, Nat.cast_add, Nat.cast_one, min_def, max_def]
    split_ifs <;> linarith
  by_cases hnk : n = k
  · subst n
    simp only [Set.indicator_of_notMem (by simp [hjk.ne'] : k ∉ ({j} : Set ℕ)),
      Set.indicator_of_notMem (by simp : k ∉ Ioo j k),
      Set.indicator_of_mem (mem_singleton k), zero_add]
    simp only [poissonClippedCount, Nat.cast_add, Nat.cast_one, min_def, max_def]
    split_ifs <;> linarith
  by_cases hmid : n ∈ Ioo j k
  · have hlow : (j : ℝ)+1 ≤ n := by exact_mod_cast hmid.1
    have hupp : (n : ℝ)+1 ≤ k := by exact_mod_cast hmid.2
    simp only [Set.indicator_of_notMem (by simpa using hnj : n ∉ ({j} : Set ℕ)),
      Set.indicator_of_notMem (by simpa using hnk : n ∉ ({k} : Set ℕ)),
      Set.indicator_of_mem hmid, zero_add, add_zero]
    simp only [poissonClippedCount, Nat.cast_add, Nat.cast_one, min_def, max_def]
    split_ifs <;> linarith
  · simp only [Set.indicator_of_notMem (by simpa using hnj : n ∉ ({j} : Set ℕ)),
      Set.indicator_of_notMem (by simpa using hnk : n ∉ ({k} : Set ℕ)),
      Set.indicator_of_notMem hmid, zero_add]
    have hh : n < j ∨ k < n := by simp only [mem_Ioo] at hmid; omega
    rcases hh with hh | hh
    · have hn' : (n : ℝ)+1 ≤ j := by exact_mod_cast hh
      simp only [poissonClippedCount, Nat.cast_add, Nat.cast_one, min_def, max_def]
      split_ifs <;> linarith
    · have hn' : (k : ℝ)+1 ≤ n := by exact_mod_cast hh
      simp only [poissonClippedCount, Nat.cast_add, Nat.cast_one, min_def, max_def]
      split_ifs <;> linarith

/-- The manuscript's finite-sum formula for the actual Poisson increment. -/
theorem poissonClippedCount_increment_integerPhase (r : ℝ≥0) {a b : ℝ} {j k : ℕ}
    (ha : a ∈ Ico (j : ℝ) (j+1)) (hb : b ∈ Ico (k : ℝ) (k+1)) (hjk : j < k) :
    (∫ n, poissonClippedCount a b (n+1)-poissonClippedCount a b n ∂poissonMeasure r) =
      ((j : ℝ)+1-a)*(poissonMeasure r).real {j} +
      (∑ n ∈ Finset.Ioo j k, (poissonMeasure r).real {n}) +
      (b-(k : ℝ))*(poissonMeasure r).real {k} := by
  simp_rw [clippedIncrement_phase ha hb hjk]
  have h1 : Integrable (({j} : Set ℕ).indicator (fun _ => (j : ℝ)+1-a)) (poissonMeasure r) :=
    (integrable_const _).indicator (measurableSet_singleton j)
  have h2 : Integrable ((Ioo j k).indicator (fun _ => (1 : ℝ))) (poissonMeasure r) :=
    (integrable_const _).indicator measurableSet_Ioo
  have h3 : Integrable (({k} : Set ℕ).indicator (fun _ => b-(k : ℝ))) (poissonMeasure r) :=
    (integrable_const _).indicator (measurableSet_singleton k)
  have hs := integral_add (h1.add h2) h3
  have hs' := integral_add h1 h2
  simp only [Pi.add_apply] at hs hs'
  rw [hs, hs',
    integral_indicator_const _ (measurableSet_singleton j),
    integral_indicator_const _ measurableSet_Ioo,
    integral_indicator_const _ (measurableSet_singleton k)]
  simp only [smul_eq_mul, mul_one]
  have he : (poissonMeasure r).real (Ioo j k) =
      ∑ n ∈ Finset.Ioo j k, (poissonMeasure r).real {n} := by
    have hh := setIntegral_finset (μ := poissonMeasure r) (f := fun _ => (1 : ℝ))
      (Finset.Ioo j k) (integrable_const 1).integrableOn
    simpa [integral_const, smul_eq_mul] using hh
  rw [he]
  ring

/-- When both thresholds lie in the same integer cell there is one atom. -/
theorem poissonClippedCount_increment_samePhase (r : ℝ≥0) {a b : ℝ} (hab : a ≤ b)
    {j : ℕ} (ha : a ∈ Ico (j : ℝ) (j+1)) (hb : b ∈ Ico (j : ℝ) (j+1)) :
    (∫ n, poissonClippedCount a b (n+1)-poissonClippedCount a b n ∂poissonMeasure r) =
      (b-a)*(poissonMeasure r).real {j} := by
  have he (n : ℕ) : poissonClippedCount a b (n+1)-poissonClippedCount a b n =
      ({j} : Set ℕ).indicator (fun _ => b-a) n := by
    rcases ha with ⟨hal, hau⟩
    rcases hb with ⟨hbl, hbu⟩
    by_cases hn : n = j
    · subst n
      rw [Set.indicator_of_mem (mem_singleton j)]
      simp only [poissonClippedCount, Nat.cast_add, Nat.cast_one, min_def, max_def]
      split_ifs <;> linarith
    · rw [Set.indicator_of_notMem (by simpa using hn : n ∉ ({j} : Set ℕ))]
      have hh : n < j ∨ j < n := by omega
      rcases hh with hh | hh
      · have hn' : (n : ℝ)+1 ≤ j := by exact_mod_cast hh
        simp only [poissonClippedCount, Nat.cast_add, Nat.cast_one, min_def, max_def]
        split_ifs <;> linarith
      · have hn' : (j : ℝ)+1 ≤ n := by exact_mod_cast hh
        simp only [poissonClippedCount, Nat.cast_add, Nat.cast_one, min_def, max_def]
        split_ifs <;> linarith
  simp_rw [he]
  rw [integral_indicator_const _ (measurableSet_singleton j)]
  simp [smul_eq_mul, mul_comm]

/-- Half-open phase conventions determine the integer labels uniquely. -/
theorem poissonClipping_phase_unique {a b : ℝ} {j k j' k' : ℕ}
    (ha : a ∈ Ico (j : ℝ) (j+1)) (hb : b ∈ Ico (k : ℝ) (k+1))
    (ha' : a ∈ Ico (j' : ℝ) (j'+1)) (hb' : b ∈ Ico (k' : ℝ) (k'+1)) :
    j = j' ∧ k = k' := by
  have hj : ⌊a⌋₊ = j := (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans ha.1)).mpr ha
  have hj' : ⌊a⌋₊ = j' := (Nat.floor_eq_iff ((Nat.cast_nonneg j').trans ha'.1)).mpr ha'
  have hk : ⌊b⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hb.1)).mpr hb
  have hk' : ⌊b⌋₊ = k' := (Nat.floor_eq_iff ((Nat.cast_nonneg k').trans hb'.1)).mpr hb'
  exact ⟨hj.symm.trans hj', hk.symm.trans hk'⟩

end FormalDP
