import FormalDP.Papers.PreciseEfficiency.Applications.BernoulliDP
import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.FiniteBudgetBoundedMeanInterval

/-!
# Global approximate-DP efficiency for an interval-supported mean

`thm:bounded-mean-global-efficiency`. Endpoint-supported laws give the
matching Bernoulli lower bound, while the same actual projected noisy mean
has uniform risk over every law on the interval.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace BigOperators
namespace FormalDP

/-- The full interval-law minimax problem under the original global DP class. -/
def boundedMeanDPMinimaxRisk (l r : ℝ) (n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  approxDPMinimaxRisk (fun P : BoundedMeanLaw 1 l r => (P : Measure (MeanBox 1 l r)))
    boundedMean n ε δ (ContinuousLinearMap.id ℝ (E 1)) Set.univ

/-- Worst-case risk of the already constructed projected interval estimator,
with the supremum over population laws inside each sample-size risk. -/
def boundedMeanDPProjectedWorstRisk (l r : ℝ) (hlr : l < r) (n : ℕ) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : ℝ≥0∞ :=
  ⨆ P : BoundedMeanLaw 1 l r,
    mechanismRisk
      (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
      (iidLaw (P : Measure (MeanBox 1 l r)) n)
      (fun z => ENNReal.ofReal (‖z - boundedMean P‖ ^ 2))

private def intervalProbabilityReadout (l r : ℝ) (z : E 1) : E 1 :=
  (r - l)⁻¹ • (z - WithLp.toLp 2 (fun _ => l))

private theorem intervalProbabilityReadout_loss {l r : ℝ} (hlr : l < r)
    (q : ClosedCategoricalParameter 1) (z : E 1) :
    ENNReal.ofReal ((r - l)^2) *
        quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) q.val (intervalProbabilityReadout l r z) =
      quadraticLoss (ContinuousLinearMap.id ℝ (E 1))
        (boundedMean (boundedMeanEndpointLaw 1 l r hlr.le q)) z := by
  rw [boundedMeanEndpointLaw_mean]
  simp only [quadraticLoss, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq]
  rw [← ENNReal.ofReal_mul (sq_nonneg (r - l))]
  apply congrArg ENNReal.ofReal
  simp [intervalProbabilityReadout]
  field_simp [(sub_pos.mpr hlr).ne']
  ring

/-- Every interval estimator induces a Bernoulli estimator by endpoint input
embedding and affine output readout. Both privacy budgets are preserved. -/
theorem boundedMeanDP_bernoulli_minimax_le
    (l r : ℝ) (hlr : l < r) (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ENNReal.ofReal ((r - l)^2) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n ε δ
        (ContinuousLinearMap.id ℝ (E 1)) Set.univ ≤ boundedMeanDPMinimaxRisk l r n ε δ := by
  apply approxDPMinimaxRisk_embedding_le _ closedCategoricalLaw boundedMean Subtype.val
    (boundedMeanEndpointLaw 1 l r hlr.le) (meanBoxEndpoint 1 l r hlr.le) (measurable_of_finite _)
    (fun _ => rfl) (intervalProbabilityReadout l r) (by unfold intervalProbabilityReadout; fun_prop)
    _ _ Set.univ Set.univ (fun _ _ => Set.mem_univ _) _ _ n hε hδ
  intro q _ z
  exact (intervalProbabilityReadout_loss hlr q z).le

/-- The same explicitly private interval estimator bounds the full minimax
value, including indices with a zero budget. -/
theorem boundedMeanDP_minimax_le_projected
    (l r : ℝ) (hlr : l < r) (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    boundedMeanDPMinimaxRisk l r n ε δ ≤ boundedMeanDPProjectedWorstRisk l r hlr n ε δ hε hδ := by
  apply (approxDPMinimaxRisk_le _ boundedMean
    (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
    (dpFiniteBudgetBoundedMeanIntervalProjected_isApproxDP l r hlr n hε hδ)
    (ContinuousLinearMap.id ℝ (E 1)) Set.univ).trans
  rw [worstCaseQuadraticRisk]
  apply iSup_le
  intro P
  have hLoss (t : E 1) : quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) t =
      (fun z => ENNReal.ofReal (‖z - t‖ ^ 2)) := by
    funext z
    simp only [quadraticLoss, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact (show iidQuadraticRisk _ _ _ _ _ ≤ _ from by
    simpa only [iidQuadraticRisk, quadraticRisk, boundedMeanDPProjectedWorstRisk, hLoss] using
      (le_iSup (fun P : BoundedMeanLaw 1 l r =>
        mechanismRisk
          (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
          (iidLaw (P : Measure (MeanBox 1 l r)) n)
          (fun z => ENNReal.ofReal (‖z - boundedMean P‖ ^ 2))) P.val))

private theorem endpoint_lower_transfer
    (l r : ℝ) (R ε δ : ℕ → ℝ) (risk : ℕ → ℝ≥0∞)
    (hbound : ∀ n, ENNReal.ofReal ((r-l)^2) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1)) Set.univ ≤ risk n)
    (a : ℝ≥0∞) (ha : a ≤ liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (bernoulliMeanWindow (1/2) (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n))))) atTop) :
    ENNReal.ofReal ((r-l)^2) * a ≤ liminf (fun n =>
      ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        risk n) atTop := by
  have hm := ENNReal.le_liminf_mul
    (u := fun _ : ℕ => ENNReal.ofReal ((r-l)^2))
    (v := fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n (ε n) (δ n)
        (ContinuousLinearMap.id ℝ (E 1))
        (bernoulliMeanWindow (1/2) (R n * Real.sqrt (dpSigmaSq n (ε n) (δ n)))))
    (f := atTop)
  rw [liminf_const] at hm
  refine ((mul_le_mul_right ha _).trans hm).trans ?_
  apply liminf_le_liminf (Eventually.of_forall fun n => ?_)
  change ENNReal.ofReal ((r-l)^2) * (_ * _) ≤ _ * _
  rw [← mul_assoc, mul_comm (ENNReal.ofReal ((r-l)^2)), mul_assoc]
  apply mul_le_mul_right
  exact (mul_le_mul_right (approxDPMinimaxRisk_mono_set closedCategoricalLaw Subtype.val
    n (ε n) (δ n) (ContinuousLinearMap.id ℝ (E 1)) (Set.subset_univ _)) _).trans
      (hbound n)

/-- The endpoint Bernoulli submodel gives the sharp global lower bound in
both the privacy and transition regimes. No finite-risk assumption is used. -/
theorem boundedMeanDP_finite_minimax_lower
    (l r : ℝ) (hlr : l < r) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ ell : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hell : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 ell)) :
    ENNReal.ofReal ((r-l)^2 * ((ell/4 + scalarProfileMoment κ)/(1+ell))) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        boundedMeanDPMinimaxRisk l r n (ε n) (δ n)) atTop := by
  have h := endpoint_lower_transfer l r (fun n => (n : ℝ)) ε δ
    (fun n => boundedMeanDPMinimaxRisk l r n (ε n) (δ n))
    (fun n => boundedMeanDP_bernoulli_minimax_le l r hlr n (hε n) (hδ n)) _
    (bernoulliDP_finite_approxDP_minimax_lower (1/2) (by constructor <;> norm_num)
      (fun n => (n : ℝ)) ε δ (fun n => Nat.cast_nonneg n)
      tendsto_natCast_atTop_atTop hε hδ hτ hk hell)
  norm_num only [show (1/2 : ℝ)*(1-1/2) = 1/4 by norm_num] at h
  simpa only [← ENNReal.ofReal_mul (sq_nonneg (r-l)), mul_one_div] using h

/-- Sampling alone supplies the global interval-width squared over four
lower bound, with the original approximate-DP estimator class. -/
theorem boundedMeanDP_sampling_minimax_lower
    (l r : ℝ) (hlr : l < r) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n))
    (hell : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop atTop) :
    ENNReal.ofReal ((r-l)^2 / 4) ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        boundedMeanDPMinimaxRisk l r n (ε n) (δ n)) atTop := by
  have h := endpoint_lower_transfer l r (fun n => (n : ℝ)) ε δ
    (fun n => boundedMeanDPMinimaxRisk l r n (ε n) (δ n))
    (fun n => boundedMeanDP_bernoulli_minimax_le l r hlr n (hε n) (hδ n)) _
    (bernoulliDP_sampling_approxDP_minimax_lower (1/2) (by constructor <;> norm_num)
      (fun n => (n : ℝ)) ε δ (fun n => Nat.cast_nonneg n)
      tendsto_natCast_atTop_atTop hε hδ hγ hell)
  norm_num only [show (1/2 : ℝ)*(1-1/2) = 1/4 by norm_num] at h
  simpa only [← ENNReal.ofReal_mul (sq_nonneg (r-l)), mul_one_div] using h

/-- The bounded-mean constant, including the genuine infinite-λ endpoint. -/
def boundedMeanDPEfficiencyConstant (l r κ : ℝ) (lam : ℝ≥0∞) : ℝ≥0∞ :=
  if lam = ⊤ then ENNReal.ofReal ((r-l)^2/4)
  else ENNReal.ofReal ((r-l)^2 * ((lam.toReal/4 + scalarProfileMoment κ)/(1+lam.toReal)))

/-- `thm:bounded-mean-global-efficiency` and `eq:bounded-mean-global-minimax-risk`:
the full interval-law minimax risk and the same actual projected noisy mean
converge to the sharp constant in all regimes. Suprema are taken over all
population laws before the sample-size limit; zero-budget prefixes are retained. -/
theorem boundedMeanDP_global_efficiency
    (l r : ℝ) (hlr : l < r) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      boundedMeanDPMinimaxRisk l r n (ε n) (δ n)) atTop
      (𝓝 (boundedMeanDPEfficiencyConstant l r κ lam)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      boundedMeanDPProjectedWorstRisk l r hlr n (ε n) (δ n) (hε n) (hδ n)) atTop
      (𝓝 (boundedMeanDPEfficiencyConstant l r κ lam)) := by
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have he0 := ((dpGamma_tendsto_zero_iff_of_nonneg ε δ hε hδ).mp hγ0).1
  have hk0 : 0 ≤ κ := ge_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hk1 : κ ≤ 1 := le_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hb : boundedMeanDPEfficiencyConstant l r κ lam ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        boundedMeanDPMinimaxRisk l r n (ε n) (δ n)) atTop ∧
      limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        boundedMeanDPProjectedWorstRisk l r hlr n (ε n) (δ n) (hε n) (hδ n)) atTop ≤
          boundedMeanDPEfficiencyConstant l r κ lam := by
    by_cases ht : lam = ⊤
    · subst lam
      have hell := ENNReal.tendsto_ofReal_nhds_top.mp hlam
      exact ⟨boundedMeanDP_sampling_minimax_lower l r hlr ε δ hε hδ
          (hγ.mono fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn) hell,
        dpFiniteBudgetBoundedMeanIntervalProjected_normalized_limsup_le_sampling
          l r hlr ε δ hε hδ hγ he0 hk hk0 hk1 hell⟩
    · have hell : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam.toReal) := by
        simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)] using
          (ENNReal.tendsto_toReal ht).comp hlam
      simp only [boundedMeanDPEfficiencyConstant, ite_eq_right ht]
      exact ⟨boundedMeanDP_finite_minimax_lower l r hlr ε δ hε hδ hτ hk hell,
        dpFiniteBudgetBoundedMeanIntervalProjected_normalized_limsup_le
          l r hlr ε δ hε hδ hγ he0 hk hk0 hk1 hell⟩
  have hmono := Eventually.of_forall (f := atTop) (fun n => mul_le_mul_right
    (boundedMeanDP_minimax_le_projected l r hlr n (hε n) (hδ n))
    (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹)))
  exact ⟨tendsto_of_le_liminf_of_limsup_le hb.1
      ((limsup_le_limsup hmono).trans hb.2) (by isBoundedDefault) (by isBoundedDefault),
    tendsto_of_le_liminf_of_limsup_le (hb.1.trans (liminf_le_liminf hmono)) hb.2
      (by isBoundedDefault) (by isBoundedDefault)⟩

/-- The sharp constant is finite and strictly positive for a nondegenerate
interval, including both privacy-share endpoints and λ = ∞. -/
theorem boundedMeanDPEfficiencyConstant_pos
    (l r : ℝ) (hlr : l < r) {κ : ℝ} (hk0 : 0 ≤ κ) (hk1 : κ ≤ 1) (lam : ℝ≥0∞) :
    0 < boundedMeanDPEfficiencyConstant l r κ lam := by
  have hD : 0 < (r-l)^2 := sq_pos_of_pos (sub_pos.mpr hlr)
  unfold boundedMeanDPEfficiencyConstant
  split_ifs
  · exact ENNReal.ofReal_pos.mpr (div_pos hD (by norm_num))
  · apply ENNReal.ofReal_pos.mpr
    exact mul_pos hD (div_pos
      (add_pos_of_nonneg_of_pos (div_nonneg ENNReal.toReal_nonneg (by norm_num))
        (scalarProfileMoment_pos hk0 hk1)) (by positivity))

@[simp] theorem boundedMeanDPEfficiencyConstant_ne_top (l r κ : ℝ) (lam : ℝ≥0∞) :
    boundedMeanDPEfficiencyConstant l r κ lam ≠ ⊤ := by
  unfold boundedMeanDPEfficiencyConstant
  split_ifs <;> exact ENNReal.ofReal_ne_top

/-- The unnormalized benchmark in the text has the same normalized limit. -/
theorem boundedMeanDP_benchmark_tendsto
    (l r κ : ℝ) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ : ∀ᶠ n in atTop, dpGamma (ε n) (δ n) ≠ 0)
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      ENNReal.ofReal ((r-l)^2 * (1/(4*(n : ℝ)) + scalarProfileMoment κ /
        (dpTau n (ε n) (δ n))^2))) atTop
      (𝓝 (boundedMeanDPEfficiencyConstant l r κ lam)) := by
  have hlim : Tendsto (fun n => ENNReal.ofReal ((r-l)^2 *
      (dpSamplingShare n (ε n) (δ n)/4 +
        ((dpSigmaSq n (ε n) (δ n))⁻¹ / (dpTau n (ε n) (δ n))^2) *
          scalarProfileMoment κ))) atTop (𝓝 (boundedMeanDPEfficiencyConstant l r κ lam)) := by
    by_cases ht : lam = ⊤
    · subst lam
      have hell := ENNReal.tendsto_ofReal_nhds_top.mp hlam
      have hgp := hγ.mono fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn
      have hs := dpSamplingShare_tendsto_one_of_lambda_atTop ε δ hε hδ hgp hell
      have hw := dpNoiseWeight_tendsto_zero_of_lambda_atTop ε δ hε hδ hgp hell
      have h := ((hs.div_const 4).add (hw.mul_const (scalarProfileMoment κ))).const_mul ((r-l)^2)
      simpa [boundedMeanDPEfficiencyConstant, div_eq_mul_inv, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    · have hell : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam.toReal) := by
        simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)] using
          (ENNReal.tendsto_toReal ht).comp hlam
      have hs := dpSamplingShare_tendsto_of_lambda ε δ hε hδ hγ hell
      have hw := dpNoiseWeight_tendsto_of_lambda ε δ hε hδ hγ hell
      have h := ((hs.div_const 4).add (hw.mul_const (scalarProfileMoment κ))).const_mul ((r-l)^2)
      have he : (r-l)^2 * (lam.toReal/(1+lam.toReal)/4 +
          1/(1+lam.toReal)*scalarProfileMoment κ) =
          (r-l)^2 * ((lam.toReal/4 + scalarProfileMoment κ)/(1+lam.toReal)) := by ring
      rw [he] at h
      simpa only [boundedMeanDPEfficiencyConstant, ite_eq_right ht, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  apply hlim.congr'
  filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn).le)]
  congr 1
  unfold dpSamplingShare
  ring

/-- Both the global minimax risk and the same projected estimator are
asymptotic to `(r-l)^2 (1/(4n) + vκ/τₙ²)`, in the exact ratio sense. -/
theorem boundedMeanDP_global_risk_asymptotic
    (l r : ℝ) (hlr : l < r) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    let b := fun n : ℕ => ENNReal.ofReal ((r-l)^2 *
      (1/(4*(n : ℝ)) + scalarProfileMoment κ / (dpTau n (ε n) (δ n))^2))
    Tendsto (fun n => boundedMeanDPMinimaxRisk l r n (ε n) (δ n) / b n)
      atTop (𝓝 1) ∧
    Tendsto (fun n => boundedMeanDPProjectedWorstRisk l r hlr n (ε n) (δ n)
      (hε n) (hδ n) / b n) atTop (𝓝 1) := by
  dsimp only
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hk0 : 0 ≤ κ := ge_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hk1 : κ ≤ 1 := le_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hC0 := (boundedMeanDPEfficiencyConstant_pos l r hlr hk0 hk1 lam).ne'
  have hCT := boundedMeanDPEfficiencyConstant_ne_top l r κ lam
  have hb := boundedMeanDP_benchmark_tendsto l r κ ε δ hε hδ hγ lam hlam
  have he := boundedMeanDP_global_efficiency l r hlr ε δ hε hδ hγ0 hτ hk lam hlam
  have hr (a : ℕ → ℝ≥0∞)
      (ha : Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) * a n)
        atTop (𝓝 (boundedMeanDPEfficiencyConstant l r κ lam))) :
      Tendsto (fun n => a n / ENNReal.ofReal ((r-l)^2 *
        (1/(4*(n : ℝ)) + scalarProfileMoment κ / (dpTau n (ε n) (δ n))^2)))
        atTop (𝓝 1) := by
    have hd := ENNReal.Tendsto.div ha (Or.inl hC0) hb (Or.inl hCT)
    rw [ENNReal.div_self hC0 hCT] at hd
    apply hd.congr'
    filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
    have hs0 : ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn))).ne'
    exact ENNReal.mul_div_mul_left _ _ hs0 ENNReal.ofReal_ne_top
  exact ⟨hr _ he.1, hr _ he.2⟩

/-! The bounded-function extension uses a map into the interval subtype.
A real-valued function with pointwise bounds is exactly such a map. -/

/-- The actual expectation of the bounded function, in the scalar E 1 coordinates. -/
def boundedFunctionMean {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (g : X → MeanBox 1 l r) (P : ProbabilityMeasure X) : E 1 :=
  ∫ x, (g x).val ∂(P : Measure X)

/-- All probability laws on the original observation space are competitors. -/
def boundedFunctionDPMinimaxRisk {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (g : X → MeanBox 1 l r) (n : ℕ) (ε δ : ℝ) : ℝ≥0∞ :=
  approxDPMinimaxRisk (fun P : ProbabilityMeasure X => (P : Measure X))
    (boundedFunctionMean g) n ε δ (ContinuousLinearMap.id ℝ (E 1)) Set.univ

/-- Apply the same projected mean to the transformed records. -/
def boundedFunctionDPMechanism {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (hlr : l < r) (g : X → MeanBox 1 l r) (hg : Measurable g)
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : EstimatorKernel X n 1 :=
  (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ).mapRecords g hg

/-- The supremum is over all original population laws at each sample size. -/
def boundedFunctionDPWorstRisk {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (hlr : l < r) (g : X → MeanBox 1 l r) (hg : Measurable g)
    (n : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : ℝ≥0∞ :=
  worstCaseQuadraticRisk (fun P : ProbabilityMeasure X => (P : Measure X))
    (boundedFunctionMean g) (boundedFunctionDPMechanism hlr g hg n ε δ hε hδ)
    (ContinuousLinearMap.id ℝ (E 1)) Set.univ

theorem boundedFunctionDPMechanism_isApproxDP
    {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (hlr : l < r) (g : X → MeanBox 1 l r) (hg : Measurable g)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP (boundedFunctionDPMechanism hlr g hg n ε δ hε hδ) ε δ :=
  Mechanism.mapRecords_isApproxDP _ g hg hε hδ
    (dpFiniteBudgetBoundedMeanIntervalProjected_isApproxDP l r hlr n hε hδ)

private def boundedFunctionLaw {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (g : X → MeanBox 1 l r) (hg : Measurable g) (P : ProbabilityMeasure X) :
    BoundedMeanLaw 1 l r :=
  ⟨(P : Measure X).map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance⟩

private theorem boundedFunctionLaw_mean
    {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (g : X → MeanBox 1 l r) (hg : Measurable g) (P : ProbabilityMeasure X) :
    boundedMean (boundedFunctionLaw g hg P) = boundedFunctionMean g P := by
  exact integral_map hg.aemeasurable measurable_subtypeVal.stronglyMeasurable.aestronglyMeasurable

/-- Input preprocessing preserves privacy and transfers the complete risk
upper bound without a restriction on the population law on X. -/
theorem boundedFunctionDP_risk_sandwich
    {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (hlr : l < r) (g : X → MeanBox 1 l r) (hg : Measurable g)
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    boundedFunctionDPMinimaxRisk g n ε δ ≤ boundedFunctionDPWorstRisk hlr g hg n ε δ hε hδ ∧
    boundedFunctionDPWorstRisk hlr g hg n ε δ hε hδ ≤
      boundedMeanDPProjectedWorstRisk l r hlr n ε δ hε hδ := by
  constructor
  · exact approxDPMinimaxRisk_le _ (boundedFunctionMean g) _
      (boundedFunctionDPMechanism_isApproxDP hlr g hg n hε hδ) _ _
  · unfold boundedFunctionDPWorstRisk worstCaseQuadraticRisk
    apply iSup_le
    intro P
    let Q := boundedFunctionLaw g hg P.val
    have hm : boundedMean Q = boundedFunctionMean g P.val := boundedFunctionLaw_mean g hg P.val
    have h := quadraticRisk_mapRecords_postprocess_le
      (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
      (P.val : Measure X) g hg id measurable_id
      (ContinuousLinearMap.id ℝ (E 1)) (ContinuousLinearMap.id ℝ (E 1))
      (boundedFunctionMean g P.val) (boundedMean Q) 1 (by intro z; simp [hm])
    simp only [one_mul, quadraticRisk, estimatorKernel_identity_risk] at h
    apply h.trans
    have hLoss : quadraticLoss (ContinuousLinearMap.id ℝ (E 1)) (boundedMean Q) =
        (fun z => ENNReal.ofReal (‖z - boundedMean Q‖^2)) := by
      funext z
      simp [quadraticLoss]
    rw [hLoss]
    convert (le_iSup (fun Q : BoundedMeanLaw 1 l r =>
        mechanismRisk (dpFiniteBudgetBoundedMeanIntervalProjectedMechanism l r hlr n ε δ hε hδ)
          (iidLaw (Q : Measure (MeanBox 1 l r)) n)
          (fun z => ENNReal.ofReal (‖z - boundedMean Q‖^2))) Q) using 1 <;> rfl

/-- Attainment of both endpoints supplies an exact Bernoulli submodel on the
original record space. No inverse of g, or selection over its full range, is needed. -/
theorem boundedFunctionDP_bernoulli_minimax_le
    {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (hlr : l < r) (g : X → MeanBox 1 l r) (hg : Measurable g)
    (xl xr : X) (hgl : g xl = meanBoxEndpoint 1 l r hlr.le none)
    (hgr : g xr = meanBoxEndpoint 1 l r hlr.le (some 0))
    (n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ENNReal.ofReal ((r-l)^2) *
      approxDPMinimaxRisk closedCategoricalLaw Subtype.val n ε δ
        (ContinuousLinearMap.id ℝ (E 1)) Set.univ ≤ boundedFunctionDPMinimaxRisk g n ε δ := by
  let f : Option (Fin 1) → X := fun a => a.elim xl (fun _ => xr)
  have hf : Measurable f := measurable_of_finite _
  let e : ClosedCategoricalParameter 1 → ProbabilityMeasure X := fun q =>
    ⟨(closedCategoricalLaw q).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩
  have hmap (q : ClosedCategoricalParameter 1) :
      boundedFunctionLaw g hg (e q) = boundedMeanEndpointLaw 1 l r hlr.le q := by
    apply Subtype.ext
    change ((closedCategoricalLaw q).map f).map g =
      (closedCategoricalLaw q).map (meanBoxEndpoint 1 l r hlr.le)
    rw [Measure.map_map hg hf]
    congr 1
    funext a
    cases a with
    | none => exact hgl
    | some i => simpa [f, Fin.fin_one_eq_zero i] using hgr
  apply approxDPMinimaxRisk_embedding_le _ closedCategoricalLaw
    (boundedFunctionMean g) Subtype.val e f hf (fun _ => rfl)
    (intervalProbabilityReadout l r) (by unfold intervalProbabilityReadout; fun_prop)
    _ _ Set.univ Set.univ (fun _ _ => Set.mem_univ _) _ _ n hε hδ
  intro q _ z
  rw [← boundedFunctionLaw_mean g hg (e q), hmap]
  exact (intervalProbabilityReadout_loss hlr q z).le

/-- The bounded-function extension of `thm:bounded-mean-global-efficiency`:
for any measurable interval-valued g attaining both endpoints, its expectation
has the same sharp global constant, attained by the transformed projected mean. -/
theorem boundedFunctionDP_global_efficiency
    {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (hlr : l < r) (g : X → MeanBox 1 l r) (hg : Measurable g)
    (xl xr : X) (hgl : g xl = meanBoxEndpoint 1 l r hlr.le none)
    (hgr : g xr = meanBoxEndpoint 1 l r hlr.le (some 0))
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      boundedFunctionDPMinimaxRisk g n (ε n) (δ n)) atTop
      (𝓝 (boundedMeanDPEfficiencyConstant l r κ lam)) ∧
    Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      boundedFunctionDPWorstRisk hlr g hg n (ε n) (δ n) (hε n) (hδ n)) atTop
      (𝓝 (boundedMeanDPEfficiencyConstant l r κ lam)) := by
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hbound := fun n => boundedFunctionDP_bernoulli_minimax_le hlr g hg xl xr hgl hgr n (hε n) (hδ n)
  have hlo : boundedMeanDPEfficiencyConstant l r κ lam ≤
      liminf (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
        boundedFunctionDPMinimaxRisk g n (ε n) (δ n)) atTop := by
    by_cases ht : lam = ⊤
    · subst lam
      have h := endpoint_lower_transfer l r (fun n => (n : ℝ)) ε δ _ hbound _
        (bernoulliDP_sampling_approxDP_minimax_lower (1/2) (by constructor <;> norm_num)
          (fun n => (n : ℝ)) ε δ (fun n => Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
          hε hδ (hγ.mono fun n hn => dpGamma_pos_of_ne_zero (hε n) (hδ n) hn)
          (ENNReal.tendsto_ofReal_nhds_top.mp hlam))
      norm_num only [show (1/2 : ℝ)*(1-1/2) = 1/4 by norm_num] at h
      simpa only [boundedMeanDPEfficiencyConstant, ite_eq_left rfl, ite_true,
        ← ENNReal.ofReal_mul (sq_nonneg (r-l)), mul_one_div] using h
    · have hell : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam.toReal) := by
        simpa only [Function.comp_def, ENNReal.toReal_ofReal (dpLambda_nonneg _ _ _)] using
          (ENNReal.tendsto_toReal ht).comp hlam
      have h := endpoint_lower_transfer l r (fun n => (n : ℝ)) ε δ _ hbound _
        (bernoulliDP_finite_approxDP_minimax_lower (1/2) (by constructor <;> norm_num)
          (fun n => (n : ℝ)) ε δ (fun n => Nat.cast_nonneg n) tendsto_natCast_atTop_atTop
          hε hδ hτ hk hell)
      norm_num only [show (1/2 : ℝ)*(1-1/2) = 1/4 by norm_num] at h
      simpa only [boundedMeanDPEfficiencyConstant, ite_eq_right ht,
        ← ENNReal.ofReal_mul (sq_nonneg (r-l)), mul_one_div] using h
  have he := boundedMeanDP_global_efficiency l r hlr ε δ hε hδ hγ0 hτ hk lam hlam
  have hmono := fun n => boundedFunctionDP_risk_sandwich hlr g hg n (hε n) (hδ n)
  have hupper : limsup (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) *
      boundedFunctionDPWorstRisk hlr g hg n (ε n) (δ n) (hε n) (hδ n)) atTop ≤
      boundedMeanDPEfficiencyConstant l r κ lam := by
    rw [← he.2.limsup_eq]
    apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
    exact Eventually.of_forall (fun n => mul_le_mul_right (hmono n).2 _)
  have hm := Eventually.of_forall (f := atTop) (fun n => mul_le_mul_right (hmono n).1
    (ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹)))
  exact ⟨tendsto_of_le_liminf_of_limsup_le hlo ((limsup_le_limsup hm).trans hupper)
      (by isBoundedDefault) (by isBoundedDefault),
    tendsto_of_le_liminf_of_limsup_le (hlo.trans (liminf_le_liminf hm)) hupper
      (by isBoundedDefault) (by isBoundedDefault)⟩

/-- The bounded-function minimax and actual transformed estimator risks have
the same unnormalized asymptotic equivalence as the interval mean. -/
theorem boundedFunctionDP_global_risk_asymptotic
    {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (hlr : l < r) (g : X → MeanBox 1 l r) (hg : Measurable g)
    (xl xr : X) (hgl : g xl = meanBoxEndpoint 1 l r hlr.le none)
    (hgr : g xr = meanBoxEndpoint 1 l r hlr.le (some 0)) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ} (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (lam : ℝ≥0∞)
    (hlam : Tendsto (fun n => ENNReal.ofReal (dpLambda n (ε n) (δ n))) atTop (𝓝 lam)) :
    let b := fun n : ℕ => ENNReal.ofReal ((r-l)^2 *
      (1/(4*(n : ℝ)) + scalarProfileMoment κ / (dpTau n (ε n) (δ n))^2))
    Tendsto (fun n => boundedFunctionDPMinimaxRisk g n (ε n) (δ n) / b n)
      atTop (𝓝 1) ∧
    Tendsto (fun n => boundedFunctionDPWorstRisk hlr g hg n (ε n) (δ n)
      (hε n) (hδ n) / b n) atTop (𝓝 1) := by
  dsimp only
  have hγ := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hk0 : 0 ≤ κ := ge_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hk1 : κ ≤ 1 := le_of_tendsto hk (hγ.mono fun n hn =>
    dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hC0 := (boundedMeanDPEfficiencyConstant_pos l r hlr hk0 hk1 lam).ne'
  have hCT := boundedMeanDPEfficiencyConstant_ne_top l r κ lam
  have hb := boundedMeanDP_benchmark_tendsto l r κ ε δ hε hδ hγ lam hlam
  have he := boundedFunctionDP_global_efficiency hlr g hg xl xr hgl hgr ε δ hε hδ hγ0 hτ hk lam hlam
  have hr (a : ℕ → ℝ≥0∞)
      (ha : Tendsto (fun n => ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) * a n)
        atTop (𝓝 (boundedMeanDPEfficiencyConstant l r κ lam))) :
      Tendsto (fun n => a n / ENNReal.ofReal ((r-l)^2 *
        (1/(4*(n : ℝ)) + scalarProfileMoment κ / (dpTau n (ε n) (δ n))^2)))
        atTop (𝓝 1) := by
    have hd := ENNReal.Tendsto.div ha (Or.inl hC0) hb (Or.inl hCT)
    rw [ENNReal.div_self hC0 hCT] at hd
    apply hd.congr'
    filter_upwards [hγ, eventually_gt_atTop (0 : ℕ)] with n hgn hn
    have hs0 : ENNReal.ofReal ((dpSigmaSq n (ε n) (δ n))⁻¹) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hgn))).ne'
    exact ENNReal.mul_div_mul_left _ _ hs0 ENNReal.ofReal_ne_top
  exact ⟨hr _ he.1, hr _ he.2⟩

/-- E 1 is only a scalar coordinate convention: the target is precisely the
ordinary integral of the real-valued bounded function. -/
theorem boundedFunctionMean_eq_scalar_integral
    {X : Type*} [MeasurableSpace X] {l r : ℝ}
    (g : X → MeanBox 1 l r) (P : ProbabilityMeasure X) :
    boundedFunctionMean g P =
      WithLp.toLp 2 (fun _ : Fin 1 => ∫ x, (g x).val 0 ∂(P : Measure X)) := by
  have he : (fun x => (g x).val) =
      (fun x => (g x).val 0 • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))) := by
    funext x
    ext i
    simp [Fin.fin_one_eq_zero i]
  unfold boundedFunctionMean
  rw [he, integral_smul_const]
  ext i
  simp

end FormalDP
