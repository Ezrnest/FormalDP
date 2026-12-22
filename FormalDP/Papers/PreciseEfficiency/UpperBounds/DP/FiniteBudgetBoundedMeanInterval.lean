import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetMean
import FormalDP.Statistics.Models.BoundedMean

/-!
# Actual projected bounded means on a general interval

The estimator is fixed before choosing a population law.  It is obtained by
projecting the normalized one-dimensional mean and then undoing the interval
normalization.  Its finite-sample certificate is uniform over all laws on the
interval.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace BigOperators
namespace FormalDP

/-- Every population mean on `[l,r]` belongs to that interval. -/
theorem boundedMeanInterval_mean_mem_Icc {l r : ℝ} (hlr : l < r)
    (P : BoundedMeanLaw 1 l r) :
    ((∫ x : MeanBox 1 l r, x.val ∂(P : Measure (MeanBox 1 l r))) 0) ∈
      Set.Icc l r := by
  have hf : MemLp (fun x : MeanBox 1 l r => x.val 0) 2
      (P : Measure (MeanBox 1 l r)) := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      (boundedMean_memLp P hlr 2).inner_const
        (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hi : Integrable (fun x : MeanBox 1 l r => x.val 0)
      (P : Measure (MeanBox 1 l r)) := hf.integrable (by norm_num)
  have hlo : l ≤ ∫ x : MeanBox 1 l r, x.val 0 ∂(P : Measure _) := by
    have hh := integral_mono_ae (integrable_const l) hi
      (Filter.Eventually.of_forall (fun x => (x.property 0).1))
    simpa using hh
  have hhi : (∫ x : MeanBox 1 l r, x.val 0 ∂(P : Measure _)) ≤ r := by
    have hh := integral_mono_ae hi (integrable_const r)
      (Filter.Eventually.of_forall (fun x => (x.property 0).2))
    simpa using hh
  have hv : Integrable (fun x : MeanBox 1 l r => x.val)
      (P : Measure (MeanBox 1 l r)) :=
    (boundedMean_memLp P hlr 2).integrable (by norm_num)
  have hcoord : (∫ x : MeanBox 1 l r, x.val ∂(P : Measure _)) 0 =
      ∫ x : MeanBox 1 l r, x.val 0 ∂(P : Measure _) := by
    have hh := integral_inner (𝕜 := ℝ) hv
      (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    convert hh.symm using 1
    · rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
    · congr 1
      funext x
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  simpa [hcoord] using ⟨hlo, hhi⟩

/-- The normalized interval statistic has its actual mean in the projection
interval used by the finite-budget release. -/
theorem boundedMeanIntervalStatistic_mean_mem_Icc {l r : ℝ} (hlr : l < r)
    (P : BoundedMeanLaw 1 l r) :
    ((∫ x : MeanBox 1 l r,
        (boundedMeanStatistic 1 l r hlr).toFun x ∂(P : Measure _)) 0) ∈
      Set.Icc (l / (r - l)) (r / (r - l)) := by
  have hd : 0 < r - l := sub_pos.mpr hlr
  have hraw := boundedMeanInterval_mean_mem_Icc hlr P
  have hs : (∫ x : MeanBox 1 l r,
      (boundedMeanStatistic 1 l r hlr).toFun x ∂(P : Measure _)) =
      (r - l)⁻¹ • (∫ x : MeanBox 1 l r, x.val ∂(P : Measure _)) := by
    rw [boundedMeanStatistic_mean P hlr]
    simp [meanBoxScale, boundedMean]
  rw [hs]
  change l / (r - l) ≤ (r - l)⁻¹ *
      ((∫ x : MeanBox 1 l r, x.val ∂(P : Measure _)) 0) ∧
    (r - l)⁻¹ * ((∫ x : MeanBox 1 l r, x.val ∂(P : Measure _)) 0) ≤
      r / (r - l)
  constructor
  · calc
      l / (r - l) = (r - l)⁻¹ * l := by ring
      _ ≤ (r - l)⁻¹ *
          ((∫ x : MeanBox 1 l r, x.val ∂(P : Measure _)) 0) :=
        mul_le_mul_of_nonneg_left hraw.1 (inv_nonneg.mpr hd.le)
  · calc
      (r - l)⁻¹ * ((∫ x : MeanBox 1 l r, x.val ∂(P : Measure _)) 0) ≤
          (r - l)⁻¹ * r :=
        mul_le_mul_of_nonneg_left hraw.2 (inv_nonneg.mpr hd.le)
      _ = r / (r - l) := by ring

/-- The normalized scalar projection interval is ordered whenever `l < r`. -/
theorem boundedMeanInterval_projection_le {l r : ℝ} (hlr : l < r) :
    l / (r - l) ≤ r / (r - l) := by
  exact div_le_div_of_nonneg_right hlr.le (sub_pos.mpr hlr).le

/-- Actual bounded-mean release on `[l,r]`: normalize by the interval width,
project, and undo the normalization. -/
def dpFiniteBudgetBoundedMeanIntervalProjectedMechanism
    (l r : ℝ) (hlr : l < r) (n : ℕ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Mechanism (MeanBox 1 l r) (E 1) n :=
  (dpFiniteBudgetProjectedMeanMechanism
      (boundedMeanStatistic 1 l r hlr) (l / (r - l)) (r / (r - l))
      (boundedMeanInterval_projection_le hlr) n ε δ hε hδ).postprocess
    (fun z : E 1 => (r - l) • z) (by fun_prop)

/-- The interval mechanism preserves every supplied finite `(ε,δ)` budget. -/
theorem dpFiniteBudgetBoundedMeanIntervalProjected_isApproxDP
    (l r : ℝ) (hlr : l < r) (n : ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP
      (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
      ε δ := by
  unfold dpFiniteBudgetBoundedMeanIntervalProjectedMechanism
  exact IsApproxDP.postprocess _
    (dpFiniteBudgetProjectedMeanMechanism_isApproxDP
      (boundedMeanStatistic 1 l r hlr) (l / (r - l)) (r / (r - l))
      (boundedMeanInterval_projection_le hlr) n hε hδ) _ _

end FormalDP

namespace FormalDP

/-- The interval normalization and its inverse recover the actual population
mean exactly. -/
theorem boundedMeanIntervalStatistic_mean_smul {l r : ℝ} (hlr : l < r)
    (P : BoundedMeanLaw 1 l r) :
    (r - l) •
        (∫ x : MeanBox 1 l r,
          (boundedMeanStatistic 1 l r hlr).toFun x ∂(P : Measure _)) =
      boundedMean P := by
  rw [boundedMeanStatistic_mean P hlr]
  simp [boundedMean, meanBoxScale, smul_smul, (sub_pos.mpr hlr).ne']

/-- Uniform finite-sample squared-risk bound for the actual interval release.
The factor `(r-l)^2` is the undoing of the interval normalization. -/
theorem dpFiniteBudgetBoundedMeanIntervalProjected_squaredRisk_le
    (l r : ℝ) (hlr : l < r) (P : BoundedMeanLaw 1 l r)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : dpGamma ε δ ≠ 0) :
    mechanismRisk
      (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
      (iidLaw (P : Measure (MeanBox 1 l r)) n)
      (fun z => ENNReal.ofReal (‖z - boundedMean P‖ ^ 2)) ≤
      ENNReal.ofReal
        ((r - l)^2 *
          (1 / (4 * (n : ℝ)) +
            (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
              (dpTau n ε δ) ^ 2)) := by
  have hd : 0 < r - l := sub_pos.mpr hlr
  have hmean := boundedMeanIntervalStatistic_mean_mem_Icc hlr P
  have hraw := dpFiniteBudgetProjectedMeanMechanism_squaredRisk_le
    (boundedMeanStatistic 1 l r hlr) (P : Measure (MeanBox 1 l r))
      (l / (r - l)) (r / (r - l)) (boundedMeanInterval_projection_le hlr)
      hmean hn hε hδ hγ
  have htrace : Matrix.trace (statisticCovarianceMatrix
      (boundedMeanStatistic 1 l r hlr) (P : Measure (MeanBox 1 l r))) ≤
      (1 : ℝ) / 4 := by
    rw [boundedMeanStatistic_trace P hlr]
    have hs := boundedMean_sampling_le P
    have hscale : 0 ≤ (meanBoxScale 1 l r)⁻¹ ^ 2 := sq_nonneg _
    have hs' : (∑ i : Fin 1, variance (fun x : MeanBox 1 l r => x.val i)
        (P : Measure (MeanBox 1 l r))) ≤ (1 : ℝ) * (r - l)^2 / 4 := by
      simpa using hs
    calc
      (meanBoxScale 1 l r)⁻¹ ^ 2 *
          ∑ i : Fin 1, variance (fun x : MeanBox 1 l r => x.val i)
            (P : Measure (MeanBox 1 l r)) ≤
          (meanBoxScale 1 l r)⁻¹ ^ 2 *
            ((1 : ℝ) * (r - l)^2 / 4) :=
        mul_le_mul_of_nonneg_left hs' hscale
      _ = (1 : ℝ) / 4 := by
        simp [meanBoxScale]
        field_simp [ne_of_gt hd]
  have hbase :
      mechanismRisk
        (dpFiniteBudgetProjectedMeanMechanism
          (boundedMeanStatistic 1 l r hlr) (l / (r - l)) (r / (r - l))
          (boundedMeanInterval_projection_le hlr) n ε δ hε hδ)
        (iidLaw (P : Measure (MeanBox 1 l r)) n)
        (fun z => ENNReal.ofReal
          (‖z - (∫ x : MeanBox 1 l r, (boundedMeanStatistic 1 l r hlr).toFun x
            ∂(P : Measure _))‖ ^ 2)) ≤
      ENNReal.ofReal
        (1 / (4 * (n : ℝ)) +
          (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
            (dpTau n ε δ) ^ 2) := by
    apply hraw.trans
    apply ENNReal.ofReal_le_ofReal
    have hsample : Matrix.trace (statisticCovarianceMatrix
        (boundedMeanStatistic 1 l r hlr) (P : Measure (MeanBox 1 l r))) /
          (n : ℝ) ≤ 1 / (4 * (n : ℝ)) := by
      calc
        _ ≤ ((1 : ℝ) / 4) / (n : ℝ) :=
          div_le_div_of_nonneg_right htrace (by positivity)
        _ = 1 / (4 * (n : ℝ)) := by ring
    exact add_le_add_left hsample _
  have hmean_map := boundedMeanIntervalStatistic_mean_smul hlr P
  have hfun :
      (fun z : E 1 => ENNReal.ofReal
        (‖(r - l) • z - boundedMean P‖ ^ 2)) =
      (fun z : E 1 => ENNReal.ofReal ((r - l)^2) *
        ENNReal.ofReal
          (‖z - (∫ x : MeanBox 1 l r, (boundedMeanStatistic 1 l r hlr).toFun x
            ∂(P : Measure _))‖ ^ 2)) := by
    funext z
    rw [← hmean_map, ← smul_sub, norm_smul, Real.norm_of_nonneg hd.le]
    rw [← ENNReal.ofReal_mul (sq_nonneg (r - l))]
    congr 1
    ring
  rw [dpFiniteBudgetBoundedMeanIntervalProjectedMechanism,
    mechanismRisk_postprocess _ _ (by fun_prop) _ _ (by fun_prop)]
  change mechanismRisk
      (dpFiniteBudgetProjectedMeanMechanism
        (boundedMeanStatistic 1 l r hlr) (l / (r - l)) (r / (r - l))
        (boundedMeanInterval_projection_le hlr) n ε δ hε hδ)
      (iidLaw (P : Measure (MeanBox 1 l r)) n)
      (fun z : E 1 => ENNReal.ofReal (‖(r - l) • z - boundedMean P‖ ^ 2)) ≤ _
  rw [hfun, mechanismRisk_const_mul _ _ _ (by fun_prop)]
  calc
    ENNReal.ofReal ((r - l)^2) *
        mechanismRisk
          (dpFiniteBudgetProjectedMeanMechanism
            (boundedMeanStatistic 1 l r hlr) (l / (r - l)) (r / (r - l))
            (boundedMeanInterval_projection_le hlr) n ε δ hε hδ)
          (iidLaw (P : Measure (MeanBox 1 l r)) n)
          (fun z => ENNReal.ofReal
            (‖z - (∫ x : MeanBox 1 l r, (boundedMeanStatistic 1 l r hlr).toFun x
              ∂(P : Measure _))‖ ^ 2)) ≤
      ENNReal.ofReal ((r - l)^2) *
        ENNReal.ofReal
          (1 / (4 * (n : ℝ)) +
            (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
              (dpTau n ε δ) ^ 2) :=
      mul_le_mul_right hbase _
    _ = ENNReal.ofReal
        ((r - l)^2 *
          (1 / (4 * (n : ℝ)) +
            (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
              (dpTau n ε δ) ^ 2)) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg (r - l))]

/-- The same finite-sample certificate as an all-law extended supremum. -/
theorem dpFiniteBudgetBoundedMeanIntervalProjected_iSup_squaredRisk_le
    (l r : ℝ) (hlr : l < r) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ⨆ P : BoundedMeanLaw 1 l r,
      mechanismRisk
        (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
        (iidLaw (P : Measure (MeanBox 1 l r)) n)
        (fun z => ENNReal.ofReal (‖z - boundedMean P‖ ^ 2)) ≤
      ENNReal.ofReal
        ((r - l)^2 *
          (1 / (4 * (n : ℝ)) +
            (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment /
              (dpTau n ε δ) ^ 2)) := by
  refine iSup_le ?_
  intro P
  exact dpFiniteBudgetBoundedMeanIntervalProjected_squaredRisk_le
    l r hlr P hn hε hδ hγ

end FormalDP

namespace FormalDP

private theorem boundedMeanInterval_normalized_bound
    (l r : ℝ) (hlr : l < r) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hγ : dpGamma ε δ ≠ 0) :
    ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹) *
      (⨆ P : BoundedMeanLaw 1 l r,
        mechanismRisk
          (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
          (iidLaw (P : Measure (MeanBox 1 l r)) n)
          (fun z => ENNReal.ofReal (‖z - boundedMean P‖ ^ 2))) ≤
      ENNReal.ofReal ((r - l)^2 *
        (dpSamplingShare n ε δ / 4 +
          ((dpSigmaSq n ε δ)⁻¹ / (dpTau n ε δ) ^ 2) *
            (dpFiniteBudgetNormalizedNoise ε δ hε hδ).secondMoment)) := by
  have hb := mul_le_mul_right
    (dpFiniteBudgetBoundedMeanIntervalProjected_iSup_squaredRisk_le
      l r hlr hn hε hδ hγ)
    (ENNReal.ofReal ((dpSigmaSq n ε δ)⁻¹))
  apply hb.trans_eq
  rw [← ENNReal.ofReal_mul
    (inv_nonneg.mpr (dpSigmaSq_pos_of_pos hn hε hδ hγ).le)]
  congr 1
  unfold dpSamplingShare
  ring

/-- Along a finite transition scale, the actual interval estimator has a
uniform normalized upper limit with the expected interval-width factor. -/
theorem dpFiniteBudgetBoundedMeanIntervalProjected_normalized_limsup_le
    (l r : ℝ) (hlr : l < r) (ε δ : ℕ → ℝ) {κ ell : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hell : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 ell)) :
    atTop.limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ P : BoundedMeanLaw 1 l r,
        mechanismRisk
          (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n (ε n) (δ n)
            (hε n) (hδ n))
          (iidLaw (P : Measure (MeanBox 1 l r)) n)
          (fun z => ENNReal.ofReal (‖z - boundedMean P‖ ^ 2)))) ≤
      ENNReal.ofReal ((r - l)^2 *
        ((ell / 4 + scalarProfileMoment κ) / (1 + ell))) := by
  have hs := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hell
  have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ hγ hell
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  rw [dpTruncatedLaplaceLimitNoise_secondMoment_eq_scalarProfileMoment] at hN
  have ht0 := (hs.div_const 4).add (hw.mul hN)
  have ht := ht0.const_mul ((r - l)^2)
  have he : (r - l)^2 *
      (ell / (1 + ell) / 4 + 1 / (1 + ell) * scalarProfileMoment κ) =
      (r - l)^2 * ((ell / 4 + scalarProfileMoment κ) / (1 + ell)) := by
    ring
  rw [he] at ht
  have hext := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [← hext.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  exact boundedMeanInterval_normalized_bound l r hlr hn (hε n) (hδ n) hgn

/-- At the sampling endpoint the normalized interval upper limit is the
interval-width square divided by four. -/
theorem dpFiniteBudgetBoundedMeanIntervalProjected_normalized_limsup_le_sampling
    (l r : ℝ) (hlr : l < r) (ε δ : ℕ → ℝ) {κ : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hell : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    atTop.limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      (⨆ P : BoundedMeanLaw 1 l r,
        mechanismRisk
          (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n (ε n) (δ n)
            (hε n) (hδ n))
          (iidLaw (P : Measure (MeanBox 1 l r)) n)
          (fun z => ENNReal.ofReal (‖z - boundedMean P‖ ^ 2)))) ≤
      ENNReal.ofReal ((r - l)^2 / 4) := by
  have hgp := hγ.mono (fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn)
  have hs := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hgp hell
  have hw := dpNoiseWeight_tendsto_zero_of_lambda_atTop ε δ hε hδ hgp hell
  have hN := dpFiniteBudgetNormalizedNoise_secondMoment_tendsto
    ε δ hε hδ hγ hε0 hshare hκ hκ1
  have ht0 := (hs.div_const 4).add (hw.mul hN)
  simp only [one_div, zero_mul, add_zero] at ht0
  have ht0' := ht0.const_mul ((r - l)^2)
  have ht : Tendsto (fun n => (r - l)^2 *
      (dpSamplingShare n (ε n) (δ n) / 4 +
        (dpSigmaSq n (ε n) (δ n))⁻¹ / (dpTau n (ε n) (δ n))^2 *
          (dpFiniteBudgetNormalizedNoise (ε n) (δ n) (hε n) (hδ n)).secondMoment))
      atTop (𝓝 ((r - l)^2 / 4)) := by
    convert ht0' using 1
    all_goals ring_nf
  have hext := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [← hext.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  exact boundedMeanInterval_normalized_bound l r hlr hn (hε n) (hδ n) hgn

end FormalDP
