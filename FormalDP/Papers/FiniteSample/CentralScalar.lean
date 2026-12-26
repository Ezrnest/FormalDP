import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.PrivateStatistics.Risk.ApproximateDPTwoBranch
import FormalDP.PrivateStatistics.Risk.TVModulus
import FormalDP.Privacy.ApproximateDPGroup
import FormalDP.Statistics.Decision.Risk
import FormalDP.Statistics.Experiments.BernoulliComparison
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance

/-!
# Central bounded scalar means

We study finite-sample global risk. The parameter class
uses a product of possibly different bounded record laws with a common mean.
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace FormalDP

/-- The observation domain for record replacement. -/
abbrev CentralScalarRecord := Icc (-1 : ℝ) 1

/-- Product sampling with possibly different marginals and a common bounded mean. -/
structure CentralScalarPopulation (n : ℕ) (h : ℝ) where
  mean : ℝ
  mean_mem : mean ∈ Icc (-h) h
  marginal : Fin n → ProbabilityMeasure CentralScalarRecord
  integral_eq_mean : ∀ i, (∫ x, x.val ∂(marginal i : Measure CentralScalarRecord)) = mean

namespace CentralScalarPopulation

/-- The population's actual product sampling law. -/
def sampleLaw {n : ℕ} {h : ℝ} (P : CentralScalarPopulation n h) :
    Measure (Dataset CentralScalarRecord n) :=
  Measure.pi fun i => P.marginal i

instance {n : ℕ} {h : ℝ} (P : CentralScalarPopulation n h) : IsProbabilityMeasure P.sampleLaw := by
  unfold sampleLaw
  infer_instance

end CentralScalarPopulation

variable {n : ℕ} {h ε δ : ℝ}

private def scalarLoss (a z : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((z - a) ^ 2)

private theorem scalarLoss_measurable (a : ℝ) : Measurable (scalarLoss a) := by
  unfold scalarLoss
  fun_prop

/-- Worst-case squared risk for a possibly randomized real-valued estimator. -/
def centralScalarWorstRisk (M : Mechanism CentralScalarRecord ℝ n) (h : ℝ) : ℝ≥0∞ :=
  ⨆ P : CentralScalarPopulation n h, mechanismRisk M P.sampleLaw (scalarLoss P.mean)

/-- The infimum over all private estimator kernels on the full record domain. -/
def centralScalarMinimaxRisk (n : ℕ) (h ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ M : {M : Mechanism CentralScalarRecord ℝ n // IsApproxDP M ε δ}, centralScalarWorstRisk M.val h

/-- The risk scale, with an infinite reciprocal at zero total budget. -/
def centralScalarRate (n : ℕ) (h ε δ : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (h ^ 2))
    ((n : ℝ≥0∞)⁻¹ + (ENNReal.ofReal ((n : ℝ) * (ε + δ)))⁻¹ ^ 2)

private def scalarSampleMean (S : Dataset CentralScalarRecord n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (S i).val

private theorem scalarSampleMean_measurable : Measurable (scalarSampleMean (n := n)) := by
  unfold scalarSampleMean
  fun_prop

private theorem scalarSampleMean_sensitivity {S T : Dataset CentralScalarRecord n}
    (hST : Adjacent S T) : |scalarSampleMean S - scalarSampleMean T| ≤ 2 / (n : ℝ) := by
  obtain ⟨i, _, hrest⟩ := hST
  have hsum : (∑ j, (S j).val) - (∑ j, (T j).val) = (S i).val - (T i).val := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
    rw [hrest j hji, sub_self]
  unfold scalarSampleMean
  rw [← mul_sub, hsum, abs_mul, abs_of_nonneg (by positivity)]
  rw [div_eq_mul_inv, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact abs_le.mpr ⟨by linarith [(S i).property.1, (T i).property.2],
    by linarith [(S i).property.2, (T i).property.1]⟩

private theorem scalarRecord_memLp (P : ProbabilityMeasure CentralScalarRecord) :
    MemLp (fun x : CentralScalarRecord => x.val) 2 (P : Measure CentralScalarRecord) := by
  apply MemLp.of_bound measurable_subtypeVal.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr x.property

private theorem scalarSampleMean_expectation (P : CentralScalarPopulation n h) (hn : 0 < n) :
    (∫ S, scalarSampleMean S ∂P.sampleLaw) = P.mean := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have heval (i : Fin n) : MeasurePreserving (fun S : Dataset CentralScalarRecord n => S i)
      P.sampleLaw (P.marginal i : Measure CentralScalarRecord) :=
    measurePreserving_eval (fun j : Fin n => (P.marginal j : Measure CentralScalarRecord)) i
  unfold scalarSampleMean
  have hcoord (i : Fin n) :
      (∫ S : Dataset CentralScalarRecord n, (S i).val ∂P.sampleLaw) = P.mean := by
    have hmap := (heval i).map_eq
    rw [← P.integral_eq_mean i, ← hmap]
    exact (integral_map (heval i).measurable.aemeasurable
      measurable_subtypeVal.aestronglyMeasurable).symm
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [hcoord]
    simp [hN]
  · intro i _
    exact ((scalarRecord_memLp (P.marginal i)).comp_measurePreserving (heval i)).integrable (by norm_num)

private theorem scalarSampleMean_sampling (P : CentralScalarPopulation n h) (hn : 0 < n) :
    (∫⁻ S, scalarLoss P.mean (scalarSampleMean S) ∂P.sampleLaw) ≤ (n : ℝ≥0∞)⁻¹ := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hnonneg : ∀ S : Dataset CentralScalarRecord n, 0 ≤ (scalarSampleMean S - P.mean) ^ 2 :=
    fun _ => sq_nonneg _
  have hvar : variance (scalarSampleMean (n := n)) P.sampleLaw ≤ (n : ℝ)⁻¹ := by
    unfold scalarSampleMean
    rw [variance_const_mul]
    have hsum := variance_sum_pi (μ := fun i : Fin n => (P.marginal i : Measure CentralScalarRecord))
      (X := fun _ (x : CentralScalarRecord) => x.val) (fun i => scalarRecord_memLp (P.marginal i))
    have hfun : (fun S : Dataset CentralScalarRecord n => ∑ i, (S i).val) =
        (∑ i, fun S : Dataset CentralScalarRecord n => (S i).val) := by
      funext S
      simp only [Finset.sum_apply]
    rw [hfun]
    change ((n : ℝ)⁻¹) ^ 2 * variance _ (Measure.pi fun i => (P.marginal i : Measure CentralScalarRecord)) ≤ _
    rw [hsum]
    have hv (i : Fin n) : variance (fun x : CentralScalarRecord => x.val)
        (P.marginal i : Measure CentralScalarRecord) ≤ 1 := by
      simpa using variance_le_sq_of_bounded (μ := (P.marginal i : Measure CentralScalarRecord))
        (Filter.Eventually.of_forall fun x : CentralScalarRecord => x.property)
        (measurable_subtypeVal : Measurable (fun x : CentralScalarRecord => x.val)).aemeasurable
    calc
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _ : Fin n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hv i) (sq_nonneg _)
      _ = (n : ℝ)⁻¹ := by simp; field_simp
  have hint : Integrable (fun S => (scalarSampleMean S - P.mean) ^ 2) P.sampleLaw := by
    have hs (i : Fin n) : MemLp (fun S : Dataset CentralScalarRecord n => (S i).val) 2
        P.sampleLaw :=
      (scalarRecord_memLp (P.marginal i)).comp_measurePreserving
        (measurePreserving_eval (fun j : Fin n => (P.marginal j : Measure CentralScalarRecord)) i)
    have hmean : MemLp (scalarSampleMean (n := n)) 2 P.sampleLaw := by
      change MemLp (fun S : Dataset CentralScalarRecord n => (n : ℝ)⁻¹ * ∑ i, (S i).val) 2 P.sampleLaw
      simpa only [Finset.sum_apply] using
          (memLp_finsetSum' Finset.univ (fun i _ => hs i)).const_mul ((n : ℝ)⁻¹)
    exact (hmean.sub (memLp_const _)).integrable_sq
  unfold scalarLoss
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg),
    ← scalarSampleMean_expectation P hn,
    ← variance_eq_integral scalarSampleMean_measurable.aemeasurable]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  simpa only [ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hvar

private def signRecord (b : Bool) : CentralScalarRecord :=
  if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

private def signLaw (t : ℝ) (ht : |t| ≤ 1) : Measure CentralScalarRecord :=
  bernoulliMeasure (signRecord true) (signRecord false) (bernoulliSignParameter t ht)

private instance signLaw_isProbability (t : ℝ) (ht : |t| ≤ 1) :
    IsProbabilityMeasure (signLaw t ht) := by
  unfold signLaw
  infer_instance

private theorem bernoulliSignLaw_map (t : ℝ) (ht : |t| ≤ 1) :
    (bernoulliSignLaw t ht).map signRecord = signLaw t ht :=
  map_bernoulliMeasure' _ _ (measurable_of_finite _) _

private def signPopulation (t : ℝ) (ht : |t| ≤ 1) (hth : |t| ≤ h) :
    CentralScalarPopulation n h where
  mean := t
  mean_mem := abs_le.mp hth
  marginal := fun _ => ⟨signLaw t ht, inferInstance⟩
  integral_eq_mean := fun _ => by
    change (∫ x : CentralScalarRecord, x.val ∂signLaw t ht) = t
    rw [signLaw, integral_bernoulliMeasure]
    change ((1 + t) / 2) * 1 + (1 - (1 + t) / 2) * (-1) = t
    ring

private theorem signLaw_probabilityTV_le (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    probabilityTV (signLaw t (by rwa [abs_of_nonneg ht]))
      (signLaw (-t) (by rwa [abs_neg, abs_of_nonneg ht])) ≤ ENNReal.ofReal t := by
  unfold probabilityTV
  refine iSup_le fun A => iSup_le fun hA => ?_
  unfold signLaw
  by_cases hpos : signRecord true ∈ A <;> by_cases hneg : signRecord false ∈ A
  · rw [bernoulliMeasure_real_apply_of_mem_of_mem _ hA hpos hneg,
      bernoulliMeasure_real_apply_of_mem_of_mem _ hA hpos hneg]
    simp
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ hA hpos hneg,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ hA hpos hneg]
    change ENNReal.ofReal |(1 + t) / 2 - (1 + -t) / 2| ≤ ENNReal.ofReal t
    rw [show (1 + t) / 2 - (1 + -t) / 2 = t by ring, abs_of_nonneg ht]
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ hA hpos hneg,
      bernoulliMeasure_real_apply_of_notMem_of_mem _ hA hpos hneg]
    change ENNReal.ofReal |(1 - (1 + t) / 2) - (1 - (1 + -t) / 2)| ≤ ENNReal.ofReal t
    rw [show (1 - (1 + t) / 2) - (1 - (1 + -t) / 2) = -t by ring, abs_neg, abs_of_nonneg ht]
  · rw [bernoulliMeasure_real_apply_of_notMem_of_notMem _ hA hpos hneg,
      bernoulliMeasure_real_apply_of_notMem_of_notMem _ hA hpos hneg]
    simp

private theorem signLaw_samplingTV_le (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (n : ℕ) :
    probabilityTV (iidLaw (signLaw t (by rw [abs_of_nonneg ht]; linarith)) n)
      (iidLaw (signLaw (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith)) n) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * (2 * t)) := by
  have hp : |t| ≤ 1 := by rw [abs_of_nonneg ht]; linarith
  have hq : |-t| ≤ 1 := by rwa [abs_neg]
  have hbool := bernoulliSignLaw_iidTV_le t ht ht1 n
  have hm : Measurable (fun S : Dataset Bool n => fun i => signRecord (S i)) := by
    exact Measurable.of_eval (fun i => (measurable_of_finite signRecord).comp (measurable_pi_apply i))
  letI : IsProbabilityMeasure ((iidLaw (bernoulliSignLaw t hp) n).map
    (fun S : Dataset Bool n => fun i => signRecord (S i))) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((iidLaw (bernoulliSignLaw (-t) hq) n).map
    (fun S : Dataset Bool n => fun i => signRecord (S i))) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hmap (u : ℝ) (hu : |u| ≤ 1) :
      (iidLaw (bernoulliSignLaw u hu) n).map (fun S : Dataset Bool n => fun i => signRecord (S i)) =
        iidLaw (signLaw u hu) n := by
    rw [iidLaw_map _ _ _ (measurable_of_finite signRecord), bernoulliSignLaw_map]
  rw [probabilityTV_congr_measure (hmap t hp).symm (hmap (-t) hq).symm]
  exact (probabilityTV_map_le _ _ _ hm).trans hbool

private def zeroScalarRelease (n : ℕ) : Mechanism CentralScalarRecord ℝ n :=
  Mechanism.deterministic (fun _ => 0) measurable_const

private def privateScalarMeanRelease (n : ℕ) (ε δ : ℝ) : Mechanism CentralScalarRecord ℝ n :=
  twoBranchApproxDPRelease scalarSampleMean scalarSampleMean_measurable (2 / (n : ℝ)) ε δ

private def scalarReleaseBound (n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ + 32 * (ENNReal.ofReal ((n : ℝ) * (ε + δ)))⁻¹ ^ 2

/-- Release the better of the noisy mean and the zero estimate using only public inputs. -/
def centralScalarRelease (n : ℕ) (h ε δ : ℝ) : Mechanism CentralScalarRecord ℝ n :=
  if 0 < ε + δ ∧ scalarReleaseBound n ε δ < ENNReal.ofReal (h ^ 2) then
    privateScalarMeanRelease n ε δ
  else zeroScalarRelease n

/-- The actual selected release is private on the full bounded record domain. -/
theorem centralScalarRelease_isApproxDP (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (centralScalarRelease n h ε δ) ε δ := by
  unfold centralScalarRelease
  split_ifs with hb
  · exact isApproxDP_twoBranchApproxDPRelease _ _ (by positivity) hε hδ hb.1
      (fun _ _ ha => scalarSampleMean_sensitivity ha)
  · exact isApproxDP_constant 0 ε δ hε hδ

private theorem zeroScalarRelease_worstRisk_le (hh : 0 ≤ h) :
    centralScalarWorstRisk (zeroScalarRelease n) h ≤ ENNReal.ofReal (h ^ 2) := by
  apply iSup_le
  intro P
  rw [zeroScalarRelease, mechanismRisk_deterministic]
  · simp only [lintegral_const, measure_univ, mul_one]
    apply ENNReal.ofReal_le_ofReal
    have hm := (sq_le_sq₀ (abs_nonneg P.mean) hh).mpr (abs_le.mpr P.mean_mem)
    simpa only [scalarLoss, zero_sub, neg_sq, sq_abs] using hm
  · exact scalarLoss_measurable _

private theorem privateScalarMeanRelease_worstRisk_le (hn : 0 < n)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hbudget : 0 < ε + δ) :
    centralScalarWorstRisk (privateScalarMeanRelease n ε δ) h ≤ scalarReleaseBound n ε δ := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hprod : 0 < (n : ℝ) * (ε + δ) := mul_pos hN hbudget
  apply iSup_le
  intro P
  have hrelease := mechanismRisk_twoBranchApproxDPRelease_le (Δ := 2 / (n : ℝ))
    P.sampleLaw scalarSampleMean scalarSampleMean_measurable P.mean hε hδ hbudget
  have hnoise : ENNReal.ofReal (8 * (2 / (n : ℝ)) ^ 2 / (ε + δ) ^ 2) =
      32 * (ENNReal.ofReal ((n : ℝ) * (ε + δ)))⁻¹ ^ 2 := by
    rw [← ENNReal.ofReal_inv_of_pos hprod,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hprod.le)]
    rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (32 : ℝ))]
    congr 1
    field_simp
    ring
  change mechanismRisk (privateScalarMeanRelease n ε δ) P.sampleLaw (scalarLoss P.mean) ≤ _
  exact hrelease.trans (add_le_add (scalarSampleMean_sampling P hn) (le_of_eq hnoise))

/-- The selected actual estimator attains the stated rate up to a universal factor. -/
theorem centralScalarRelease_worstRisk_le (hn : 0 < n) (hh : 0 ≤ h)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    centralScalarWorstRisk (centralScalarRelease n h ε δ) h ≤ 32 * centralScalarRate n h ε δ := by
  let H := ENNReal.ofReal (h ^ 2)
  let A := (n : ℝ≥0∞)⁻¹
  let B := (ENNReal.ofReal ((n : ℝ) * (ε + δ)))⁻¹ ^ 2
  have hscale : min H (A + 32 * B) ≤ 32 * min H (A + B) := by
    rw [← min_mul_mul_left, mul_add]
    exact min_le_min (by simpa [mul_comm] using mul_le_mul_right (show (1 : ℝ≥0∞) ≤ 32 by norm_num) H)
      (add_le_add_left (by simpa [mul_comm] using mul_le_mul_right (show (1 : ℝ≥0∞) ≤ 32 by norm_num) A) _)
  refine le_trans ?_ hscale
  unfold centralScalarRelease
  split_ifs with hc
  · exact le_min ((privateScalarMeanRelease_worstRisk_le hn hε hδ hc.1).trans hc.2.le)
      (privateScalarMeanRelease_worstRisk_le hn hε hδ hc.1)
  · have hhB : H ≤ A + 32 * B := by
      by_cases hb : 0 < ε + δ
      · exact le_of_not_gt (fun hb' => hc ⟨hb, hb'⟩)
      · have hb0 : ε + δ = 0 := le_antisymm (le_of_not_gt hb) (add_nonneg hε hδ)
        simp [B, hb0]
    exact le_min (zeroScalarRelease_worstRisk_le hh) ((zeroScalarRelease_worstRisk_le hh).trans hhB)

private theorem zeroBudget_output_eq (M : Mechanism CentralScalarRecord ℝ n)
    (hM : IsApproxDP M 0 0) (S T : Dataset CentralScalarRecord n) : M.kernel S = M.kernel T := by
  apply Measure.ext
  intro A hA
  apply le_antisymm
  · simpa [approxDPDefect] using hM.dataset_chain_bound_zero_epsilon M le_rfl S T A hA
  · simpa [approxDPDefect] using hM.dataset_chain_bound_zero_epsilon M le_rfl T S A hA

/-- At zero budgets the minimax squared error is exactly the radius squared. -/
theorem centralScalarMinimaxRisk_zero (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    centralScalarMinimaxRisk n h 0 0 = ENNReal.ofReal (h ^ 2) := by
  apply le_antisymm
  · exact iInf_le_of_le ⟨zeroScalarRelease n, isApproxDP_constant 0 0 0 le_rfl le_rfl⟩
      (zeroScalarRelease_worstRisk_le hh)
  · refine le_iInf fun M => ?_
    let P : CentralScalarPopulation n h := signPopulation h (by rwa [abs_of_nonneg hh]) (by rw [abs_of_nonneg hh])
    let Q : CentralScalarPopulation n h := signPopulation (-h) (by rwa [abs_neg, abs_of_nonneg hh])
      (by rw [abs_neg, abs_of_nonneg hh])
    let S : Dataset CentralScalarRecord n := fun _ => signRecord true
    let μ := M.val.kernel S
    have hP : mechanismRisk M.val P.sampleLaw (scalarLoss h) = ∫⁻ z, scalarLoss h z ∂μ := by
      unfold mechanismRisk
      simp_rw [zeroBudget_output_eq M.val M.prop _ S, lintegral_const, measure_univ, mul_one, μ]
    have hQ : mechanismRisk M.val Q.sampleLaw (scalarLoss (-h)) = ∫⁻ z, scalarLoss (-h) z ∂μ := by
      unfold mechanismRisk
      simp_rw [zeroBudget_output_eq M.val M.prop _ S, lintegral_const, measure_univ, mul_one, μ]
    apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
    calc
      2 * ENNReal.ofReal (h ^ 2) = ∫⁻ _ : ℝ, 2 * ENNReal.ofReal (h ^ 2) ∂μ := by
        simp only [μ, lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ z, scalarLoss h z + scalarLoss (-h) z ∂μ := by
        apply lintegral_mono
        intro z
        change 2 * ENNReal.ofReal (h ^ 2) ≤
          ENNReal.ofReal ((z - h) ^ 2) + ENNReal.ofReal ((z - -h) ^ 2)
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg z])
      _ = _ := lintegral_add_left (scalarLoss_measurable _) _
      _ ≤ 2 * centralScalarWorstRisk M.val h := by
        rw [← hP, ← hQ, two_mul]
        exact add_le_add
          (le_iSup (fun R : CentralScalarPopulation n h => mechanismRisk M.val R.sampleLaw (scalarLoss R.mean)) P)
          (le_iSup (fun R : CentralScalarPopulation n h => mechanismRisk M.val R.sampleLaw (scalarLoss R.mean)) Q)

private theorem ofReal_half : ENNReal.ofReal (1 / 2) = 1 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
  norm_num

private theorem ofReal_quarter : ENNReal.ofReal (1 / 4) = 1 / 4 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (4 : ℝ))]
  norm_num

private theorem signPair_risk_lower (M : Mechanism CentralScalarRecord ℝ n)
    (t : ℝ) (ht : 0 ≤ t) (hth : t ≤ h) (ht1 : t ≤ 1)
    (hTV : probabilityTV (iidOutputLaw M (signLaw t (by rwa [abs_of_nonneg ht])))
      (iidOutputLaw M (signLaw (-t) (by rwa [abs_neg, abs_of_nonneg ht]))) ≤ 1 / 4) :
    ENNReal.ofReal (t ^ 2 / 4) ≤ centralScalarWorstRisk M h := by
  let P : CentralScalarPopulation n h := signPopulation t (by rwa [abs_of_nonneg ht]) (by rwa [abs_of_nonneg ht])
  let Q : CentralScalarPopulation n h := signPopulation (-t) (by rwa [abs_neg, abs_of_nonneg ht])
    (by rwa [abs_neg, abs_of_nonneg ht])
  have hpair := metricSquaredLoss_pair_lower_of_probabilityTV_le _ _ t (-t) hTV
  have hdist : dist t (-t) ^ 2 / 4 = t ^ 2 := by
    rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (add_nonneg ht ht)]
    ring
  rw [hdist, ← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _),
    ← mechanismRisk_iidOutputLaw _ _ _ (measurable_metricSquaredLoss _)] at hpair
  have hloss (u : ℝ) : metricSquaredLoss u = scalarLoss u := by
    funext z
    simp only [metricSquaredLoss, scalarLoss, Real.dist_eq, sq_abs]
  simp_rw [hloss] at hpair
  have hin : ENNReal.ofReal (t ^ 2) * (1 - 1 / 4) ≤
      mechanismRisk M P.sampleLaw (scalarLoss P.mean) + mechanismRisk M Q.sampleLaw (scalarLoss Q.mean) := hpair
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
  calc
    2 * ENNReal.ofReal (t ^ 2 / 4) = (1 / 2) * ENNReal.ofReal (t ^ 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show 2 * (t ^ 2 / 4) = (1 / 2) * t ^ 2 by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ofReal_half]
      norm_num
    _ ≤ ENNReal.ofReal (t ^ 2) * (1 - 1 / 4) := by
      rw [mul_comm]
      apply mul_le_mul_right
      refine ENNReal.le_sub_of_add_le_left (by norm_num) ?_
      rw [← ofReal_quarter, ← ofReal_half,
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ _ := hin
    _ ≤ 2 * centralScalarWorstRisk M h := by
      rw [two_mul]
      exact add_le_add
        (le_iSup (fun R : CentralScalarPopulation n h => mechanismRisk M R.sampleLaw (scalarLoss R.mean)) P)
        (le_iSup (fun R : CentralScalarPopulation n h => mechanismRisk M R.sampleLaw (scalarLoss R.mean)) Q)

private theorem eighthRadius_sq (h B : ℝ) (hh : 0 ≤ h) (hB : 0 ≤ B) :
    ENNReal.ofReal ((min h B / 8) ^ 2 / 4) =
      ENNReal.ofReal (1 / 256) * min (ENNReal.ofReal (h ^ 2)) (ENNReal.ofReal (B ^ 2)) := by
  have hs : min h B ^ 2 = min (h ^ 2) (B ^ 2) := by
    rcases le_total h B with hb | hb
    · rw [min_eq_left hb, min_eq_left ((sq_le_sq₀ hh hB).mpr hb)]
    · rw [min_eq_right hb, min_eq_right ((sq_le_sq₀ hB hh).mpr hb)]
  rw [show (min h B / 8) ^ 2 / 4 = (1 / 256) * min h B ^ 2 by ring, hs,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 256),
    ENNReal.ofReal_min]

private theorem centralScalarWorstRisk_sampling_lower
    (M : Mechanism CentralScalarRecord ℝ n) (hn : 0 < n) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    ENNReal.ofReal (1 / 256) * min (ENNReal.ofReal (h ^ 2)) (n : ℝ≥0∞)⁻¹ ≤ centralScalarWorstRisk M h := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  let B := (Real.sqrt (n : ℝ))⁻¹
  let t := min h B / 8
  have ht : 0 ≤ t := div_nonneg (le_min hh (inv_nonneg.mpr (Real.sqrt_nonneg _))) (by norm_num)
  have hth : t ≤ h := by dsimp [t]; linarith [min_le_left h B]
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith [min_le_left h B]
  have hsrc := signLaw_samplingTV_le t ht ht1 n
  have hbound : Real.sqrt (n : ℝ) * (2 * t) ≤ 1 / 4 := by
    have htB : t ≤ B / 8 := div_le_div_of_nonneg_right (min_le_right h B) (by norm_num)
    have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htB (by norm_num : (0 : ℝ) ≤ 2))
      (Real.sqrt_nonneg (n : ℝ))
    have hcalc : Real.sqrt (n : ℝ) * (2 * (B / 8)) = 1 / 4 := by
      dsimp [B]
      field_simp [Real.sqrt_ne_zero'.2 hN]
      ring
    exact hs.trans_eq hcalc
  have hOut := (probabilityTV_bind_le (iidLaw (signLaw t (by rw [abs_of_nonneg ht]; linarith)) n)
    (iidLaw (signLaw (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith)) n) M.kernel).trans hsrc
  have htv : probabilityTV (iidOutputLaw M (signLaw t (by rw [abs_of_nonneg ht]; linarith)))
      (iidOutputLaw M (signLaw (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith))) ≤ 1 / 4 := by
    exact hOut.trans ((ENNReal.ofReal_le_ofReal hbound).trans_eq ofReal_quarter)
  have hlower := signPair_risk_lower M t ht hth (by linarith) htv
  have hB : ENNReal.ofReal (B ^ 2) = (n : ℝ≥0∞)⁻¹ := by
    rw [show B ^ 2 = (n : ℝ)⁻¹ by dsimp [B]; rw [inv_pow, Real.sq_sqrt hN.le],
      ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]
  change ENNReal.ofReal ((min h B / 8) ^ 2 / 4) ≤ _ at hlower
  rwa [eighthRadius_sq h B hh (inv_nonneg.mpr (Real.sqrt_nonneg _)), hB] at hlower

private theorem centralScalarWorstRisk_privacy_lower
    (M : Mechanism CentralScalarRecord ℝ n) (hM : IsApproxDP M ε δ)
    (hn : 0 < n) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (hbudget : 0 < ε + δ) :
    ENNReal.ofReal (1 / 256) * min (ENNReal.ofReal (h ^ 2))
      ((ENNReal.ofReal ((n : ℝ) * (ε + δ)))⁻¹ ^ 2) ≤ centralScalarWorstRisk M h := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  let b := (n : ℝ) * (ε + δ)
  let B := b⁻¹
  let t := min h B / 8
  have hb : 0 < b := mul_pos hN hbudget
  have ht : 0 ≤ t := div_nonneg (le_min hh (inv_nonneg.mpr hb.le)) (by norm_num)
  have hth : t ≤ h := by dsimp [t]; linarith [min_le_left h B]
  have ht1 : t ≤ 1 := hth.trans hh1
  let P := signLaw t (by rwa [abs_of_nonneg ht])
  let Q := signLaw (-t) (by rwa [abs_neg, abs_of_nonneg ht])
  haveI : IsProbabilityMeasure P := signLaw_isProbability _ _
  haveI : IsProbabilityMeasure Q := signLaw_isProbability _ _
  have hT := probabilityTV_iidLaw_bind_approxDP_le P Q M hM hε hδ
  have honerecord : probabilityTV P Q ≤ ENNReal.ofReal t := signLaw_probabilityTV_le t ht ht1
  have hv : Real.exp ε - 1 ≤ 2 * ε := by
    have he : Real.exp ((1 - ε) • (0 : ℝ) + ε • (1 : ℝ)) ≤
        (1 - ε) • Real.exp 0 + ε • Real.exp 1 :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr hε1) hε (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at he
    nlinarith [mul_nonneg hε (sub_nonneg.mpr Real.exp_one_lt_three.le)]
  have hv₀ : 0 ≤ Real.exp ε - 1 + δ := by linarith [Real.one_le_exp_iff.mpr hε]
  have hbound : (n : ℝ) * (Real.exp ε - 1 + δ) * t ≤ 1 / 4 := by
    have htb : t ≤ B / 8 := div_le_div_of_nonneg_right (min_le_right h B) (by norm_num)
    have hcoeff : (n : ℝ) * (Real.exp ε - 1 + δ) ≤ 2 * b := by
      dsimp [b]
      nlinarith [mul_le_mul_of_nonneg_left (show Real.exp ε - 1 + δ ≤ 2 * (ε + δ) by linarith) hN.le]
    calc
      _ ≤ (2 * b) * t := mul_le_mul_of_nonneg_right hcoeff ht
      _ ≤ (2 * b) * (B / 8) := mul_le_mul_of_nonneg_left htb (by positivity)
      _ = 1 / 4 := by
        dsimp [B]
        field_simp
        ring
  have htv : probabilityTV (iidOutputLaw M P) (iidOutputLaw M Q) ≤ 1 / 4 := by
    refine hT.trans (le_trans (mul_le_mul_right honerecord _) ?_)
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hN.le,
      ← ENNReal.ofReal_mul (mul_nonneg hN.le hv₀)]
    exact (ENNReal.ofReal_le_ofReal hbound).trans_eq ofReal_quarter
  have hlower := signPair_risk_lower M t ht hth ht1 htv
  change ENNReal.ofReal ((min h B / 8) ^ 2 / 4) ≤ _ at hlower
  rwa [eighthRadius_sq h B hh (inv_nonneg.mpr hb.le),
    ENNReal.ofReal_pow (inv_nonneg.mpr hb.le), ENNReal.ofReal_inv_of_pos hb] at hlower

private theorem combineScalarLower {H A B R : ℝ≥0∞}
    (hsampling : ENNReal.ofReal (1 / 256) * min H A ≤ R)
    (hprivacy : ENNReal.ofReal (1 / 256) * min H B ≤ R) :
    ENNReal.ofReal (1 / 512) * min H (A + B) ≤ R := by
  have hsum : min H (A + B) ≤ min H A + min H B := by
    by_cases ha : H ≤ A
    · rw [min_eq_left ha]
      exact (min_le_left _ _).trans le_self_add
    by_cases hb : H ≤ B
    · rw [min_eq_left hb]
      exact (min_le_left _ _).trans le_add_self
    rw [min_eq_right (le_of_not_ge ha), min_eq_right (le_of_not_ge hb)]
    exact min_le_right _ _
  have hfactor : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 512) = ENNReal.ofReal (1 / 256) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  calc
    2 * (ENNReal.ofReal (1 / 512) * min H (A + B)) =
        ENNReal.ofReal (1 / 256) * min H (A + B) := by rw [← mul_assoc, hfactor]
    _ ≤ ENNReal.ofReal (1 / 256) * (min H A + min H B) := mul_le_mul_right hsum _
    _ ≤ 2 * R := by rw [mul_add, two_mul]; exact add_le_add hsampling hprivacy

/-- The finite-sample minimax rate, with arbitrary
independent common-mean marginals and whole-record replacement on `[-1,1]`. -/
theorem centralScalarMinimaxRisk_rate (hn : 0 < n) (hh : 0 < h) (hh1 : h ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (_hδ1 : δ ≤ 1 / 2) :
    ENNReal.ofReal (1 / 512) * centralScalarRate n h ε δ ≤ centralScalarMinimaxRisk n h ε δ ∧
      centralScalarMinimaxRisk n h ε δ ≤ 32 * centralScalarRate n h ε δ := by
  constructor
  · by_cases hb : 0 < ε + δ
    · refine le_iInf fun M => ?_
      exact combineScalarLower (centralScalarWorstRisk_sampling_lower M.val hn hh.le hh1)
        (centralScalarWorstRisk_privacy_lower M.val M.prop hn hh.le hh1 hε hε1 hδ hb)
    · have hz : ε = 0 ∧ δ = 0 := ⟨by linarith [le_of_not_gt hb], by linarith [le_of_not_gt hb]⟩
      rw [hz.1, hz.2, centralScalarMinimaxRisk_zero hh.le hh1]
      have hc : ENNReal.ofReal (1 / 512) ≤ 1 := by norm_num
      exact (mul_le_mul (a := ENNReal.ofReal (1 / 512)) hc (min_le_left _ _) bot_le bot_le).trans_eq (one_mul _)
  · exact iInf_le_of_le ⟨centralScalarRelease n h ε δ, centralScalarRelease_isApproxDP hε hδ⟩
      (centralScalarRelease_worstRisk_le hn hh.le hε hδ)

end FormalDP
