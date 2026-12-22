import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMean
import FormalDP.Statistics.Models.BoundedMean

/-!
# Actual projected means on the unit interval

The estimator is fixed before choosing a population law. Its finite-sample
and asymptotic upper bounds are uniform over all unit-interval laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace BigOperators
namespace FormalDP

/-- The normalized one-dimensional unit-interval statistic. -/
abbrev boundedMeanStatistic1 : UnitDiameterStatistic (MeanBox 1 0 1) (E 1) :=
  boundedMeanStatistic 1 0 1 (by norm_num)

/-- Every unit-interval population mean lies in the projection interval. -/
theorem boundedMeanUnitStatistic_mean_mem_Icc (P : BoundedMeanLaw 1 0 1) :
    ((∫ x, boundedMeanStatistic1.toFun x ∂(P : Measure (MeanBox 1 0 1))) 0) ∈
      Set.Icc (0 : ℝ) 1 := by
  have hf : MemLp (fun x : MeanBox 1 0 1 => x.val 0) 2
      (P : Measure (MeanBox 1 0 1)) := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      (boundedMean_memLp P (by norm_num) 2).inner_const
        (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hi : Integrable (fun x : MeanBox 1 0 1 => x.val 0)
      (P : Measure (MeanBox 1 0 1)) := hf.integrable (by norm_num)
  have h0 : 0 ≤ ∫ x : MeanBox 1 0 1, x.val 0 ∂(P : Measure _) :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall (fun x => (x.property 0).1))
  have h1 : (∫ x : MeanBox 1 0 1, x.val 0 ∂(P : Measure _)) ≤ 1 := by
    have hh := integral_mono_ae hi (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall (fun x => (x.property 0).2))
    simpa using hh
  have hv : Integrable (fun x : MeanBox 1 0 1 => x.val)
      (P : Measure (MeanBox 1 0 1)) :=
    (boundedMean_memLp P (by norm_num) 2).integrable (by norm_num)
  have hcoord : (∫ x : MeanBox 1 0 1, x.val ∂(P : Measure _)) 0 =
      ∫ x : MeanBox 1 0 1, x.val 0 ∂(P : Measure _) := by
    have hh := integral_inner (𝕜 := ℝ) hv
      (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    convert hh.symm using 1
    · rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
    · congr 1
      funext x
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  rw [show (∫ x, boundedMeanStatistic1.toFun x ∂(P : Measure _)) =
      ∫ x : MeanBox 1 0 1, x.val ∂(P : Measure _) by
        simp [boundedMeanStatistic1, boundedMeanStatistic, meanBoxScale]]
  simpa [hcoord] using ⟨h0, h1⟩

/-- The actual projected unit-interval release is a single mechanism independent
of the unknown population law and satisfies every supplied finite budget. -/
theorem dpFiniteBudgetBoundedMeanProjected_isApproxDP
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP
      (dpFiniteBudgetProjectedMeanMechanism boundedMeanStatistic1 0 1 (by norm_num)
        n ε δ hε hδ) ε δ := by
  exact dpFiniteBudgetProjectedMeanMechanism_isApproxDP
    boundedMeanStatistic1 0 1 (by norm_num) n hε hδ

/-- Uniform finite-sample risk for the projected unit-interval release. -/
theorem dpFiniteBudgetBoundedMeanProjected_squaredRisk_le
    (P : BoundedMeanLaw 1 0 1) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk
      (dpFiniteBudgetProjectedMeanMechanism boundedMeanStatistic1 0 1 (by norm_num)
        n ε δ hε hδ)
      (iidLaw (P : Measure (MeanBox 1 0 1)) n)
      (fun z => ENNReal.ofReal
        (‖z - ∫ x, boundedMeanStatistic1.toFun x
          ∂(P : Measure (MeanBox 1 0 1))‖ ^ 2)) ≤
      ENNReal.ofReal
        (1 / (4 * (n : ℝ)) +
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
            (dpTau n ε δ) ^ 2) := by
  have hmean := boundedMeanUnitStatistic_mean_mem_Icc P
  have hraw := dpFiniteBudgetProjectedMeanMechanism_squaredRisk_le
    boundedMeanStatistic1 (P : Measure (MeanBox 1 0 1)) 0 1 (by norm_num) hmean
      hn hε hδ hγ
  have htrace : Matrix.trace (statisticCovarianceMatrix boundedMeanStatistic1
      (P : Measure (MeanBox 1 0 1))) ≤ (1 : ℝ) / 4 := by
    rw [boundedMeanStatistic_trace P (by norm_num)]
    have hs := boundedMean_sampling_le P
    simpa [meanBoxScale] using hs
  apply hraw.trans
  apply ENNReal.ofReal_le_ofReal
  have hsample : Matrix.trace (statisticCovarianceMatrix boundedMeanStatistic1
      (P : Measure (MeanBox 1 0 1))) / (n : ℝ) ≤ 1 / (4 * (n : ℝ)) := by
    calc
      _ ≤ ((1 : ℝ) / 4) / (n : ℝ) :=
        div_le_div_of_nonneg_right htrace (by positivity)
      _ = 1 / (4 * (n : ℝ)) := by ring
  exact add_le_add_left hsample _

/-! The preceding certificate is uniform over the whole unit-interval law
class, expressed directly as an ENNReal supremum. -/
theorem dpFiniteBudgetBoundedMeanProjected_iSup_squaredRisk_le
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ⨆ P : BoundedMeanLaw 1 0 1,
      mechanismRisk
        (dpFiniteBudgetProjectedMeanMechanism boundedMeanStatistic1 0 1
          (by norm_num) n ε δ hε hδ)
        (iidLaw (P : Measure (MeanBox 1 0 1)) n)
        (fun z => ENNReal.ofReal
          (‖z - ∫ x, boundedMeanStatistic1.toFun x
            ∂(P : Measure (MeanBox 1 0 1))‖ ^ 2)) ≤
      ENNReal.ofReal
        (1 / (4 * (n : ℝ)) +
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
            (dpTau n ε δ) ^ 2) := by
  refine iSup_le ?_
  intro P
  exact dpFiniteBudgetBoundedMeanProjected_squaredRisk_le P hn hε hδ hγ

private theorem boundedMean_normalized_bound
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) *
      (⨆ P : BoundedMeanLaw 1 0 1, mechanismRisk
        (dpFiniteBudgetProjectedMeanMechanism boundedMeanStatistic1 0 1 (by norm_num)
          n ε δ hε hδ) (iidLaw (P : Measure (MeanBox 1 0 1)) n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, boundedMeanStatistic1.toFun x ∂(P : Measure _)‖ ^ 2))) ≤
      ENNReal.ofReal (dpSamplingShare n ε δ / 4 +
        ((dpSigmaSq n ε δ)⁻¹ / (dpTau n ε δ) ^ 2) *
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment) := by
  have hb := mul_le_mul_right (dpFiniteBudgetBoundedMeanProjected_iSup_squaredRisk_le hn hε hδ hγ)
    (ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹))
  apply hb.trans_eq
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (dpSigmaSq_pos_of_pos hn hε hδ hγ).le)]
  congr 1
  unfold dpSamplingShare
  ring

/-- A single actual projected estimator achieves the uniform all-law upper
constant at every finite transition scale. This is an upper bound, not a
matching minimax lower bound. -/
theorem dpFiniteBudgetBoundedMeanProjected_normalized_limsup_le
    (ε δ : ℕ → ℝ) {κ l : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 l)) :
    atTop.limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ P : BoundedMeanLaw 1 0 1, mechanismRisk
        (dpFiniteBudgetProjectedMeanMechanism boundedMeanStatistic1 0 1 (by norm_num)
          n (ε n) (δ n) (hε n) (hδ n)) (iidLaw (P : Measure (MeanBox 1 0 1)) n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, boundedMeanStatistic1.toFun x ∂(P : Measure _)‖ ^ 2)))) ≤
      ENNReal.ofReal ((l / 4 + scalarProfileMoment κ) / (1 + l)) := by
  have hs := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hl
  have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ hγ hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto ε δ hε hδ hγ hε0 hshare hκ hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  have ht := (hs.div_const 4).add (hw.mul hN)
  have he : l / (1 + l) / 4 + 1 / (1 + l) * scalarProfileMoment κ =
      (l / 4 + scalarProfileMoment κ) / (1 + l) := by ring
  rw [he] at ht
  have hext := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [← hext.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  exact boundedMean_normalized_bound hn (hε n) (hδ n) hgn

/-- At the sampling endpoint the same uniform upper bound is one quarter. -/
theorem dpFiniteBudgetBoundedMeanProjected_normalized_limsup_le_sampling
    (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hl : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    atTop.limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ P : BoundedMeanLaw 1 0 1, mechanismRisk
        (dpFiniteBudgetProjectedMeanMechanism boundedMeanStatistic1 0 1 (by norm_num)
          n (ε n) (δ n) (hε n) (hδ n)) (iidLaw (P : Measure (MeanBox 1 0 1)) n)
        (fun z => ENNReal.ofReal (‖z - ∫ x, boundedMeanStatistic1.toFun x ∂(P : Measure _)‖ ^ 2)))) ≤
      ENNReal.ofReal (1 / 4 : ℝ) := by
  have hgp := hγ.mono (fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn)
  have hs := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hgp hl
  have hw := dpNoiseWeight_tendsto_zero_of_lambda_atTop ε δ hε hδ hgp hl
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto ε δ hε hδ hγ hε0 hshare hκ hκ1
  have ht := (hs.div_const 4).add (hw.mul hN)
  simp only [zero_mul, add_zero] at ht
  have hext := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [← hext.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  exact boundedMean_normalized_bound hn (hε n) (hδ n) hgn

end FormalDP
