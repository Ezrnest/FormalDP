import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMean
import FormalDP.Statistics.Models.Categorical.Regularity

/-!
# Actual finite-budget Bernoulli mean

The binary Bernoulli experiment is represented by the closed two-category
simplex.  This file records the risk of the unprojected empirical-mean release
uniformly over the manuscript's shrinking parameter windows.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace BigOperators

namespace FormalDP

/-- The two-category indicator, read in the single nonbaseline coordinate. -/
def bernoulliMeanDiameter : DiameterLE
    (fun a : Option (Fin 1) =>
      (ContinuousLinearMap.id ℝ (E 1)) (categoricalIndicatorVector a)) 1 := by
  have hn : (none : Option (Fin 1)) ≠ some 0 := by intro h; cases h
  intro a b
  cases a with
  | none =>
    cases b with
    | none => simp
    | some i =>
      fin_cases i
      norm_num [EuclideanSpace.norm_eq, categoricalIndicatorVector, categoricalIndicator, hn]
  | some i =>
    fin_cases i
    cases b with
    | none => norm_num [EuclideanSpace.norm_eq, categoricalIndicatorVector, categoricalIndicator, hn]
    | some j => fin_cases j; simp

/-- The actual scalar Bernoulli mean statistic on the two-category sample space. -/
abbrev bernoulliMeanStatistic : UnitDiameterStatistic (Option (Fin 1)) (E 1) :=
  categoricalLinearStatistic (ContinuousLinearMap.id ℝ (E 1)) bernoulliMeanDiameter

/-- A Bernoulli parameter window in the closed simplex coordinates. -/
def bernoulliMeanWindow (p₀ r : ℝ) : Set (ClosedCategoricalParameter 1) :=
  {q | |q.val 0 - p₀| ≤ r}

/-- The actual covariance trace of the unprojected Bernoulli mean statistic. -/
theorem bernoulliMeanStatistic_trace (q : ClosedCategoricalParameter 1) :
    Matrix.trace (statisticCovarianceMatrix bernoulliMeanStatistic
      (closedCategoricalLaw q)) = q.val 0 * (1 - q.val 0) := by
  have hc := closedCategoricalLinearStatistic_covariance
    (ContinuousLinearMap.id ℝ (E 1)) bernoulliMeanDiameter q
  have hid : rectangularOperatorMatrix (ContinuousLinearMap.id ℝ (E 1)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    change LinearMap.toMatrix _ _ LinearMap.id = _
    exact LinearMap.toMatrix_id _
  rw [hc, hid]
  simp [categoricalCovariance, Matrix.trace, Matrix.diag,
    Matrix.vecMulVec_apply]
  ring

/-- The actual mean of the Bernoulli statistic is its probability coordinate. -/
theorem bernoulliMeanStatistic_mean (q : ClosedCategoricalParameter 1) :
    (∫ x, bernoulliMeanStatistic.toFun x ∂closedCategoricalLaw q) = q.val := by
  exact closedCategoricalLinearStatistic_mean
    (ContinuousLinearMap.id ℝ (E 1)) bernoulliMeanDiameter q

/-- Finite-sample uniform risk bound on a Bernoulli parameter window. -/
theorem dpFiniteBudgetBernoulliMean_iSup_squaredRisk_le
    (p₀ r : ℝ) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ bernoulliMeanWindow p₀ r},
      mechanismRisk
        (dpFiniteBudgetMeanMechanism bernoulliMeanStatistic n ε δ hε hδ)
        (iidLaw (closedCategoricalLaw q.val) n)
        (fun z => ENNReal.ofReal
          (‖z - ∫ x, bernoulliMeanStatistic.toFun x
            ∂closedCategoricalLaw q.val‖ ^ 2)) ≤
      ENNReal.ofReal
        ((p₀ * (1 - p₀) + r) / (n : ℝ) +
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
            (dpTau n ε δ) ^ 2) := by
  refine iSup_le ?_
  intro q
  rw [dpFiniteBudgetMeanMechanism_squaredRisk bernoulliMeanStatistic
    (closedCategoricalLaw q.val) hn hε hδ hγ]
  apply ENNReal.ofReal_le_ofReal
  have hq0 : 0 ≤ q.val.val 0 := q.val.property.1 0
  have hq1 : q.val.val 0 ≤ 1 := by
    have hsum := q.val.property.2
    simpa using hsum
  have hdist : |q.val.val 0 - p₀| ≤ r := q.property
  have hfactor : |1 - q.val.val 0 - p₀| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [hq1, hp₀.2]
    · linarith [hq0, hp₀.1]
  have hvar : q.val.val 0 * (1 - q.val.val 0) ≤ p₀ * (1 - p₀) + r := by
    have hid : q.val.val 0 * (1 - q.val.val 0) - p₀ * (1 - p₀) =
        (q.val.val 0 - p₀) * (1 - q.val.val 0 - p₀) := by ring
    calc
      q.val.val 0 * (1 - q.val.val 0) =
          p₀ * (1 - p₀) + (q.val.val 0 - p₀) * (1 - q.val.val 0 - p₀) := by
            linarith [hid]
      _ ≤
          p₀ * (1 - p₀) + |q.val.val 0 - p₀| * |1 - q.val.val 0 - p₀| := by
            have hprod : (q.val.val 0 - p₀) * (1 - q.val.val 0 - p₀) ≤
                |q.val.val 0 - p₀| * |1 - q.val.val 0 - p₀| := by
              calc
                _ ≤ |(q.val.val 0 - p₀) * (1 - q.val.val 0 - p₀)| := le_abs_self _
                _ = |q.val.val 0 - p₀| * |1 - q.val.val 0 - p₀| := by
                  rw [abs_mul]
            linarith
      _ ≤ p₀ * (1 - p₀) + r * 1 := by
        linarith [mul_le_mul hdist hfactor (abs_nonneg _) hr]
      _ = p₀ * (1 - p₀) + r := by ring
  have hsample :
      Matrix.trace (statisticCovarianceMatrix bernoulliMeanStatistic
        (closedCategoricalLaw q.val)) / (n : ℝ) ≤
        (p₀ * (1 - p₀) + r) / (n : ℝ) := by
    rw [bernoulliMeanStatistic_trace]
    exact div_le_div_of_nonneg_right hvar (by positivity)
  have hnoise : 0 ≤
      (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
        (dpTau n ε δ) ^ 2 :=
    div_nonneg (FiniteDimensionalCenteredNoise.secondMoment_nonneg _) (sq_nonneg _)
  exact add_le_add hsample (le_refl _)

/-- Projection onto `[0,1]` preserves the same uniform Bernoulli upper bound. -/
theorem dpFiniteBudgetBernoulliMeanProjected_iSup_squaredRisk_le
    (p₀ r : ℝ) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ bernoulliMeanWindow p₀ r},
      mechanismRisk
        (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
          (by norm_num) n ε δ hε hδ)
        (iidLaw (closedCategoricalLaw q.val) n)
        (fun z => ENNReal.ofReal
          (‖z - ∫ x, bernoulliMeanStatistic.toFun x
            ∂closedCategoricalLaw q.val‖ ^ 2)) ≤
      ENNReal.ofReal
        ((p₀ * (1 - p₀) + r) / (n : ℝ) +
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
            (dpTau n ε δ) ^ 2) := by
  refine iSup_le ?_
  intro q
  have hmean :
      (∫ x, bernoulliMeanStatistic.toFun x
        ∂closedCategoricalLaw q.val) 0 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [bernoulliMeanStatistic_mean]
    exact ⟨q.val.property.1 0, by simpa using q.val.property.2⟩
  have hproj := dpFiniteBudgetProjectedMeanMechanism_squaredRisk_le
    bernoulliMeanStatistic (closedCategoricalLaw q.val) 0 1 (by norm_num) hmean
      hn hε hδ hγ
  have hunproj := dpFiniteBudgetMeanMechanism_squaredRisk bernoulliMeanStatistic
    (closedCategoricalLaw q.val) hn hε hδ hγ
  calc
    _ ≤ ENNReal.ofReal
        (Matrix.trace (statisticCovarianceMatrix bernoulliMeanStatistic
          (closedCategoricalLaw q.val)) / (n : ℝ) +
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
            (dpTau n ε δ) ^ 2) := hproj
    _ = mechanismRisk
        (dpFiniteBudgetMeanMechanism bernoulliMeanStatistic n ε δ hε hδ)
        (iidLaw (closedCategoricalLaw q.val) n)
        (fun z => ENNReal.ofReal
          (‖z - ∫ x, bernoulliMeanStatistic.toFun x
            ∂closedCategoricalLaw q.val‖ ^ 2)) := hunproj.symm
    _ ≤ ⨆ q : {q : ClosedCategoricalParameter 1 //
        q ∈ bernoulliMeanWindow p₀ r},
        mechanismRisk
          (dpFiniteBudgetMeanMechanism bernoulliMeanStatistic n ε δ hε hδ)
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2)) := le_iSup (fun q :
                {q : ClosedCategoricalParameter 1 // q ∈ bernoulliMeanWindow p₀ r} =>
        mechanismRisk
          (dpFiniteBudgetMeanMechanism bernoulliMeanStatistic n ε δ hε hδ)
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2))) q
    _ ≤ _ := dpFiniteBudgetBernoulliMean_iSup_squaredRisk_le p₀ r hp₀ hr
      hn hε hδ hγ

/-- Common-scale form of the projected finite-sample Bernoulli bound. -/
theorem dpFiniteBudgetBernoulliMeanProjected_normalized_bound
    (p₀ r : ℝ) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) *
      (⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ bernoulliMeanWindow p₀ r},
        mechanismRisk
          (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
            (by norm_num) n ε δ hε hδ)
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2))) ≤
      ENNReal.ofReal
        (dpSamplingShare n ε δ * (p₀ * (1 - p₀) + r) +
          ((dpSigmaSq n ε δ)⁻¹ / (dpTau n ε δ) ^ 2) *
            (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment) := by
  have hb := mul_le_mul_right
    (dpFiniteBudgetBernoulliMeanProjected_iSup_squaredRisk_le p₀ r hp₀ hr
      hn hε hδ hγ)
    (ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹))
  apply hb.trans_eq
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr
    (dpSigmaSq_pos_of_pos hn hε hδ hγ).le)]
  congr 1
  unfold dpSamplingShare
  ring

/-- The normalized Bernoulli risk bound with the common manuscript scale. -/
theorem dpFiniteBudgetBernoulliMean_normalized_bound
    (p₀ r : ℝ) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) *
      (⨆ q : {q : ClosedCategoricalParameter 1 // q ∈ bernoulliMeanWindow p₀ r},
        mechanismRisk
          (dpFiniteBudgetMeanMechanism bernoulliMeanStatistic n ε δ hε hδ)
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2))) ≤
      ENNReal.ofReal
        (dpSamplingShare n ε δ * (p₀ * (1 - p₀) + r) +
          ((dpSigmaSq n ε δ)⁻¹ / (dpTau n ε δ) ^ 2) *
            (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment) := by
  have hb := mul_le_mul_right
    (dpFiniteBudgetBernoulliMean_iSup_squaredRisk_le p₀ r hp₀ hr hn hε hδ hγ)
    (ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹))
  apply hb.trans_eq
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr
    (dpSigmaSq_pos_of_pos hn hε hδ hγ).le)]
  congr 1
  unfold dpSamplingShare
  ring

/-! ### Uniform shrinking-window limits -/

/-- The unprojected Bernoulli mean release has the manuscript's uniform
finite-transition upper constant on every shrinking common-scale window.
The supremum is over the complete closed Bernoulli parameter class restricted
to the displayed window. -/
theorem dpFiniteBudgetBernoulliMean_normalized_limsup_le
    (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ → ℝ)
    (ε δ : ℕ → ℝ) {κ l : ℝ}
    (hR : ∀ n, 0 ≤ R n)
    (hphysical : Tendsto
      (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    atTop.limsup (fun n => ENNReal.ofReal
      ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ q : {q : ClosedCategoricalParameter 1 //
          q ∈ bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
        mechanismRisk
          (dpFiniteBudgetMeanMechanism bernoulliMeanStatistic n
            (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2)))) ≤
      ENNReal.ofReal
        ((l * (p₀ * (1 - p₀)) + scalarProfileMoment κ) / (1 + l)) := by
  have hs := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hl
  have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ hγ hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  have hpvar : 0 ≤ p₀ * (1 - p₀) :=
    mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le)
  have hradius : Tendsto
      (fun n => p₀ * (1 - p₀) +
        R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 (p₀ * (1 - p₀))) := by
    simpa using (tendsto_const_nhds.add hphysical)
  have hmain := (hs.mul hradius).add (hw.mul hN)
  have htarget :
      l / (1 + l) * (p₀ * (1 - p₀)) +
          1 / (1 + l) * scalarProfileMoment κ =
        (l * (p₀ * (1 - p₀)) + scalarProfileMoment κ) / (1 + l) := by
    ring
  rw [htarget] at hmain
  have hcont := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmain
  rw [← hcont.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  exact dpFiniteBudgetBernoulliMean_normalized_bound p₀
    (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
    ⟨hp₀.1.le, hp₀.2.le⟩
    (mul_nonneg (hR n) (Real.sqrt_nonneg _)) hn (hε n) (hδ n) hgn

/-- Sampling-dominated version of the same uniform unprojected upper bound. -/
theorem dpFiniteBudgetBernoulliMean_normalized_limsup_le_sampling
    (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ → ℝ)
    (ε δ : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n)
    (hphysical : Tendsto
      (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    atTop.limsup (fun n => ENNReal.ofReal
      ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ q : {q : ClosedCategoricalParameter 1 //
          q ∈ bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
        mechanismRisk
          (dpFiniteBudgetMeanMechanism bernoulliMeanStatistic n
            (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2)))) ≤
      ENNReal.ofReal (p₀ * (1 - p₀)) := by
  have hgp : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) :=
    hγ.mono (fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn)
  have hs := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hgp hl
  have hw := dpNoiseWeight_tendsto_zero_of_lambda_atTop ε δ hε hδ hgp hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  have hpvar : 0 ≤ p₀ * (1 - p₀) :=
    mul_nonneg hp₀.1.le (sub_nonneg.mpr hp₀.2.le)
  have hradius : Tendsto
      (fun n => p₀ * (1 - p₀) +
        R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 (p₀ * (1 - p₀))) := by
    simpa using (tendsto_const_nhds.add hphysical)
  have hmain := (hs.mul hradius).add (hw.mul hN)
  simp only [one_mul, zero_mul, add_zero] at hmain
  have hcont := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmain
  rw [← hcont.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  exact dpFiniteBudgetBernoulliMean_normalized_bound p₀
    (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
    ⟨hp₀.1.le, hp₀.2.le⟩
    (mul_nonneg (hR n) (Real.sqrt_nonneg _)) hn (hε n) (hδ n) hgn

/-- The projected Bernoulli release has the same finite-transition uniform
upper constant; this is the direct attainment corollary used by the paper. -/
theorem dpFiniteBudgetBernoulliMeanProjected_normalized_limsup_le
    (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ → ℝ)
    (ε δ : ℕ → ℝ) {κ l : ℝ}
    (hR : ∀ n, 0 ≤ R n)
    (hphysical : Tendsto
      (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    atTop.limsup (fun n => ENNReal.ofReal
      ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ q : {q : ClosedCategoricalParameter 1 //
          q ∈ bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
        mechanismRisk
          (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
            (by norm_num) n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2)))) ≤
      ENNReal.ofReal
        ((l * (p₀ * (1 - p₀)) + scalarProfileMoment κ) / (1 + l)) := by
  have hs := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hl
  have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ hγ hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  have hradius : Tendsto
      (fun n => p₀ * (1 - p₀) +
        R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 (p₀ * (1 - p₀))) := by
    simpa using (tendsto_const_nhds.add hphysical)
  have hmain := (hs.mul hradius).add (hw.mul hN)
  have htarget :
      l / (1 + l) * (p₀ * (1 - p₀)) +
          1 / (1 + l) * scalarProfileMoment κ =
        (l * (p₀ * (1 - p₀)) + scalarProfileMoment κ) / (1 + l) := by
    ring
  rw [htarget] at hmain
  have hcont := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmain
  rw [← hcont.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  exact dpFiniteBudgetBernoulliMeanProjected_normalized_bound p₀
    (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
    ⟨hp₀.1.le, hp₀.2.le⟩
    (mul_nonneg (hR n) (Real.sqrt_nonneg _)) hn (hε n) (hδ n) hgn

/-- Sampling-dominated projected Bernoulli attainment upper bound. -/
theorem dpFiniteBudgetBernoulliMeanProjected_normalized_limsup_le_sampling
    (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ → ℝ)
    (ε δ : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n)
    (hphysical : Tendsto
      (fun n => R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 0))
    {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    atTop.limsup (fun n => ENNReal.ofReal
      ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ q : {q : ClosedCategoricalParameter 1 //
          q ∈ bernoulliMeanWindow p₀
            (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))},
        mechanismRisk
          (dpFiniteBudgetProjectedMeanMechanism bernoulliMeanStatistic 0 1
            (by norm_num) n (ε n) (δ n) (hε n) (hδ n))
          (iidLaw (closedCategoricalLaw q.val) n)
          (fun z => ENNReal.ofReal
            (‖z - ∫ x, bernoulliMeanStatistic.toFun x
              ∂closedCategoricalLaw q.val‖ ^ 2)))) ≤
      ENNReal.ofReal (p₀ * (1 - p₀)) := by
  have hgp : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) :=
    hγ.mono (fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn)
  have hs := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hgp hl
  have hw := dpNoiseWeight_tendsto_zero_of_lambda_atTop ε δ hε hδ hgp hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  have hradius : Tendsto
      (fun n => p₀ * (1 - p₀) +
        R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
      atTop (𝓝 (p₀ * (1 - p₀))) := by
    simpa using (tendsto_const_nhds.add hphysical)
  have hmain := (hs.mul hradius).add (hw.mul hN)
  simp only [one_mul, zero_mul, add_zero] at hmain
  have hcont := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmain
  rw [← hcont.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  exact dpFiniteBudgetBernoulliMeanProjected_normalized_bound p₀
    (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))
    ⟨hp₀.1.le, hp₀.2.le⟩
    (mul_nonneg (hR n) (Real.sqrt_nonneg _)) hn (hε n) (hδ n) hgn

end FormalDP
