import FormalDP.Papers.PreciseEfficiency.Setup.DPCountStateLimit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import FormalDP.Probability.KernelWeakConvergence

/-!
# Count states with moving centers and sample blocks

The probabilistic ingredients for `lem:compact-uniform-count-state`
concern the actual
multinomial experiment. They do not assert privacy or risk attainment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace FormalDP
variable {d : ℕ}

/-- The center, categorical law and row size may all vary. Only the actual
mean shift is supplied; boundedness and covariance convergence come from the
categorical model. This includes the zero limiting covariance. -/
theorem countStateLaw_tendsto_of_moving_center_and_rowSize
    (q r : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    {v : ℝ} (hv : 0 ≤ v)
    (hvar : Tendsto (fun n => (m n : ℝ) * c n ^ 2) atTop (𝓝 v))
    (b : E d)
    (hb : Tendsto (fun n => (c n * (m n : ℝ)) • ((q n).val - (r n).val))
      atTop (𝓝 b)) :
    Tendsto (fun n => countStateLaw (q n) (r n) (c n) (m n)) atTop
      (𝓝 (countStateLimitLaw (categoricalCountCovarianceFactor q₀) v 1 b)) := by
  have hclt := categoricalIIDSumLaw_tendsto_gaussian_of_rowSize q q₀ hq m hm c hc hv hvar
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hbase := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hclt t
  have hphase := ((Complex.continuous_exp.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto _).comp (hb.inner (tendsto_const_nhds (x := t)))).mul_const
      Complex.I))
  have hprod := hbase.mul hphase
  have hmap : Measure.map (Real.sqrt v • categoricalCountCovarianceFactor q₀)
      (stdGaussian (E d)) = Measure.map
      (fun z => Real.sqrt v • categoricalCountCovarianceFactor q₀ z) (stdGaussian (E d)) := rfl
  simp only [charFun_countStateLaw_shift, countStateLaw_self]
  simpa only [Function.comp_def, countStateLimitLaw, one_smul,
    translatedCategoricalGaussianLaw_coe, charFun_map_const_add,
    ProbabilityMeasure.coe_mk, hmap] using hprod

/-- Continuity of the Gaussian count state follows from its covariance
quadratic form. No continuity of the chosen covariance factor is assumed. -/
theorem countStateLimitLaw_tendsto_of_parameter_and_mean
    (q : ℕ → CategoricalParameter d) (q₀ : CategoricalParameter d)
    (hq : Tendsto q atTop (𝓝 q₀)) (b : ℕ → E d) (b₀ : E d)
    (hb : Tendsto b atTop (𝓝 b₀)) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun n => countStateLimitLaw (categoricalCountCovarianceFactor (q n)) v 1 (b n))
      atTop (𝓝 (countStateLimitLaw (categoricalCountCovarianceFactor q₀) v 1 b₀)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp only [charFun_countStateLimitLaw _ hv, one_smul,
    categoricalCountCovarianceFactor_spec]
  have hcov := categoricalCountCovarianceOperator_quadratic_tendsto_of_parameter_tendsto
    q q₀ hq t
  exact ((Complex.continuous_exp.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto _).comp hcov).const_mul (-(v : ℂ)) |>.div_const 2)).mul
    ((Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (hb.inner (tendsto_const_nhds (x := t)))).mul_const
        Complex.I))

/-- Weak continuity of the centered Gaussian family, including variance zero.
The covariance factor itself is neither assumed nor proved continuous. -/
theorem countStateGaussianLaw_continuous {v : ℝ} (hv : 0 ≤ v) :
    Continuous (fun q : CategoricalParameter d =>
      countStateLimitLaw (categoricalCountCovarianceFactor q) v 1 0) := by
  apply continuous_iff_seqContinuous.mpr
  intro q q₀ hq
  exact countStateLimitLaw_tendsto_of_parameter_and_mean q q₀ hq
    (fun _ => 0) 0 tendsto_const_nhds hv

/-- Measurable Gaussian noise indexed by the pilot's probability vector.
This is the actual noise kernel needed for covariance completion. -/
def countStateGaussianKernel (v : ℝ) (hv : 0 ≤ v) :
    Kernel (CategoricalParameter d) (CountChannelCentered (Option (Fin d))) :=
  (continuousProbabilityKernel
    (fun q => countStateLimitLaw (categoricalCountCovarianceFactor q) v 1 0)
    (countStateGaussianLaw_continuous hv)).map countStateCenteredEmbedding

instance countStateGaussianKernel_isMarkov (v : ℝ) (hv : 0 ≤ v) :
    IsMarkovKernel (countStateGaussianKernel (d := d) v hv) := by
  unfold countStateGaussianKernel
  exact Kernel.IsMarkovKernel.map _ countStateCenteredEmbedding_measurable

@[simp] theorem countStateGaussianKernel_apply (v : ℝ) (hv : 0 ≤ v)
    (q : CategoricalParameter d) :
    countStateGaussianKernel v hv q =
      ((countStateLimitLaw (categoricalCountCovarianceFactor q) v 1 0).map
        countStateCenteredEmbedding_measurable.aemeasurable : Measure _) := by
  rw [countStateGaussianKernel, Kernel.map_apply _ countStateCenteredEmbedding_measurable]
  rfl

/-- Uniformity over both the parameter set and the entire unit test class.
The mean expansion and convergence of the categorical parameters are explicit
inputs here; smooth finite-alphabet models supply them below. -/
theorem countStateLaw_uniform_of_parameter_and_shift
    {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {S : Set α} (hS : IsCompact S)
    (q : ℕ → α → CategoricalParameter d) (r : α → CategoricalParameter d)
    (hr : ContinuousOn r S) (hq : TendstoUniformlyOn q r atTop S)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    {v : ℝ} (hv : 0 ≤ v)
    (hvar : Tendsto (fun n => (m n : ℝ) * c n ^ 2) atTop (𝓝 v))
    (b : α → E d) (hb : ContinuousOn b S)
    (hshift : TendstoUniformlyOn
      (fun n x => (c n * (m n : ℝ)) • ((q n x).val - (r x).val)) b atTop S) :
    TendstoUniformlyOn (fun n x => boundedLipschitzDist
      (countStateLaw (q n x) (r x) (c n) (m n))
      (countStateLimitLaw (categoricalCountCovarianceFactor (r x)) v 1 (b x)))
      (fun _ => 0) atTop S := by
  apply tendstoUniformlyOn_zero_of_compact_subsequences hS
  intro u hu x x₀ hx₀ hx hxlim
  have hxwithin : Tendsto x atTop (𝓝[S] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall hx⟩
  have hqu := (hq.seq_tendstoUniformlyOn u hu.tendsto_atTop).tendsto_comp
    (hr x₀ hx₀) hxwithin
  have hbu := (hshift.seq_tendstoUniformlyOn u hu.tendsto_atTop).tendsto_comp
    (hb x₀ hx₀) hxwithin
  have hactual := countStateLaw_tendsto_of_moving_center_and_rowSize
    (fun n => q (u n) (x n)) (fun n => r (x n)) (r x₀) hqu
    (m ∘ u) (hm.comp hu.tendsto_atTop) (c ∘ u) (hc.comp hu.tendsto_atTop)
    hv (hvar.comp hu.tendsto_atTop) (b x₀) hbu
  have htarget := countStateLimitLaw_tendsto_of_parameter_and_mean
    (fun n => r (x n)) (r x₀) ((hr x₀ hx₀).tendsto.comp hxwithin)
    (fun n => b (x n)) (b x₀) ((hb x₀ hx₀).tendsto.comp hxwithin) hv
  exact boundedLipschitzDist_tendsto_zero_of_common_limit _ _ _ hactual htarget

/-- Compact uniform multinomial limit for a smooth probability map, with
arbitrary block and normalization sequences. Only C¹ regularity is used;
embedding, inverse Lipschitz and full rank are unnecessary for this limit.
This is the statistical part of `lem:compact-uniform-count-state`. -/
theorem countStateLaw_uniform_map_of_contDiffOn
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (g : E d → Y) (hg : Continuous g)
    {p : ℕ} (q : E p → CategoricalParameter d)
    {U K H : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hH : IsCompact H)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (c s : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    {v L : ℝ} (hv : 0 ≤ v)
    (hvar : Tendsto (fun n => (m n : ℝ) * c n ^ 2) atTop (𝓝 v))
    (hmean : Tendsto (fun n => (c n * (m n : ℝ)) * s n) atTop (𝓝 L)) :
    TendstoUniformlyOn (fun n (th : E p × E p) => boundedLipschitzDist
      ((countStateLaw (q (th.1 + s n • th.2)) (q th.1) (c n) (m n)).map hg.measurable.aemeasurable)
      ((countStateLimitLaw (categoricalCountCovarianceFactor (q th.1)) v L
        (fderiv ℝ (fun t => (q t).val) th.1 th.2)).map hg.measurable.aemeasurable))
      (fun _ => 0) atTop (K ×ˢ H) := by
  apply tendstoUniformlyOn_zero_of_compact_subsequences (hK.prod hH)
  intro u hu x x₀ hx₀ hx hxlim
  have hxlimPair := hxlim
  rw [nhds_prod_eq] at hxlim
  have hxU : x₀.1 ∈ U := hKU hx₀.1
  have hqc : ContDiffAt ℝ 1 (fun t => (q t).val) x₀.1 :=
    hq.contDiffAt (hU.mem_nhds hxU)
  have hqcont : ContinuousAt q x₀.1 := tendsto_subtype_rng.mpr hqc.continuousAt
  have harg : Tendsto (fun n => (x n).1 + s (u n) • (x n).2) atTop (𝓝 x₀.1) := by
    simpa using hxlim.fst.add ((hs.comp hu.tendsto_atTop).smul hxlim.snd)
  have hstrict := hqc.hasStrictFDerivAt' (hqc.differentiableAt (by norm_num)).hasFDerivAt
    (by norm_num)
  have hshift := strictFDerivAt_scaled_moving_increment_tendsto hstrict
    (fun n => (x n).1) (fun n => (x n).2) x₀.2 hxlim.fst hxlim.snd
    (s ∘ u) (fun n => c (u n) * (m (u n) : ℝ)) (hs.comp hu.tendsto_atTop)
    (hmean.comp hu.tendsto_atTop)
  have hactual := countStateLaw_tendsto_of_moving_center_and_rowSize
    (fun n => q ((x n).1 + s (u n) • (x n).2)) (fun n => q (x n).1)
    (q x₀.1) (hqcont.tendsto.comp harg) (m ∘ u) (hm.comp hu.tendsto_atTop)
    (c ∘ u) (hc.comp hu.tendsto_atTop) hv (hvar.comp hu.tendsto_atTop)
    (L • fderiv ℝ (fun t => (q t).val) x₀.1 x₀.2) hshift
  have hD : ContinuousAt (fderiv ℝ (fun t => (q t).val)) x₀.1 :=
    (hq.continuousOn_fderiv_of_isOpen hU (by norm_num)).continuousAt (hU.mem_nhds hxU)
  have happ : ContinuousAt
      (fun th : E p × E p => fderiv ℝ (fun t => (q t).val) th.1 th.2) x₀ :=
    (hD.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
  have htarget := countStateLimitLaw_tendsto_of_parameter_and_mean
    (fun n => q (x n).1) (q x₀.1) (hqcont.tendsto.comp hxlim.fst)
    (fun n => L • fderiv ℝ (fun t => (q t).val) (x n).1 (x n).2)
    (L • fderiv ℝ (fun t => (q t).val) x₀.1 x₀.2)
    ((happ.tendsto.comp hxlimPair).const_smul L) hv
  simpa only [countStateLimitLaw, one_smul, Function.comp_def] using
    boundedLipschitzDist_tendsto_zero_of_common_limit _ _ _
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hactual hg)
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htarget hg)

/-- The free-coordinate version of the compact smooth multinomial limit. -/
theorem countStateLaw_uniform_of_contDiffOn
    {p : ℕ} (q : E p → CategoricalParameter d)
    {U K H : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hH : IsCompact H)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (c s : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    {v L : ℝ} (hv : 0 ≤ v)
    (hvar : Tendsto (fun n => (m n : ℝ) * c n ^ 2) atTop (𝓝 v))
    (hmean : Tendsto (fun n => (c n * (m n : ℝ)) * s n) atTop (𝓝 L)) :
    TendstoUniformlyOn (fun n (th : E p × E p) => boundedLipschitzDist
      (countStateLaw (q (th.1 + s n • th.2)) (q th.1) (c n) (m n))
      (countStateLimitLaw (categoricalCountCovarianceFactor (q th.1)) v L
        (fderiv ℝ (fun t => (q t).val) th.1 th.2))) (fun _ => 0) atTop (K ×ˢ H) := by
  have hid (P : ProbabilityMeasure (E d)) : P.map measurable_id.aemeasurable = P := by
    apply Subtype.ext
    exact Measure.map_id
  simpa only [hid] using countStateLaw_uniform_map_of_contDiffOn id continuous_id
    q hU hq hK hKU hH m hm c s hc hs hv hvar hmean

/-- `lem:compact-uniform-count-state` in free categorical coordinates, with
the original budget sequences. The block has a positive limiting sample
fraction; finite zero-budget prefixes and κ = 0/1 remain admissible. -/
theorem dpCompact_countState_uniform
    {p : ℕ} (q : E p → CategoricalParameter d)
    {U K H : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hH : IsCompact H)
    (m : ℕ → ℕ) {a κ lam : ℝ} (ha : 0 < a)
    (hm : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    TendstoUniformlyOn (fun n (th : E p × E p) => boundedLipschitzDist
      (countStateLaw (q (th.1 + Real.sqrt (dpSigmaSq (m n) (ε n) (δ n)) • th.2))
        (q th.1) (dpCalibratedEta κ (ε n) (δ n)) (m n))
      (countStateLimitLaw (categoricalCountCovarianceFactor (q th.1)) (a * lam)
        (Real.sqrt (1 + a * lam)) (fderiv ℝ (fun t => (q t).val) th.1 th.2)))
      (fun _ => 0) atTop (K ×ˢ H) := by
  obtain ⟨hmnat, hc, hs, hvar, hmean⟩ :=
    dpCalibratedEta_block_scale_limits m ha hm ε δ hκ hκ1 hε hδ hτ hshare hlambda
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  exact countStateLaw_uniform_of_contDiffOn q hU hq hK hKU hH m hmnat _ _ hc hs
    (mul_nonneg ha.le hlam) hvar hmean

/-- The same uniform limit on the manuscript's zero-sum half-L¹ count space.
The data law is the actual multinomial experiment, including its baseline
coordinate; the Gaussian is transported by the same fixed linear embedding. -/
theorem dpCompact_countChannelState_uniform
    {p : ℕ} (q : E p → CategoricalParameter d)
    {U K H : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hH : IsCompact H)
    (m : ℕ → ℕ) {a κ lam : ℝ} (ha : 0 < a)
    (hm : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    TendstoUniformlyOn (fun n (th : E p × E p) => boundedLipschitzDist
      (countChannelStateLaw
        ⟨categoricalLaw (q (th.1 + Real.sqrt (dpSigmaSq (m n) (ε n) (δ n)) • th.2)), inferInstance⟩
        (fun _ => dpCalibratedEta κ (ε n) (δ n))
        (categoricalWeight (q th.1).val) (categoricalWeight_sum (q th.1).val) (m n))
      ((countStateLimitLaw (categoricalCountCovarianceFactor (q th.1)) (a * lam)
        (Real.sqrt (1 + a * lam)) (fderiv ℝ (fun t => (q t).val) th.1 th.2)).map
          countStateCenteredEmbedding_measurable.aemeasurable))
      (fun _ => 0) atTop (K ×ˢ H) := by
  obtain ⟨hmnat, hc, hs, hvar, hmean⟩ :=
    dpCalibratedEta_block_scale_limits m ha hm ε δ hκ hκ1 hε hδ hτ hshare hlambda
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have ht := countStateLaw_uniform_map_of_contDiffOn countStateCenteredEmbedding
    countStateCenteredEmbedding_lipschitz.continuous q hU hq hK hKU hH m hmnat _ _ hc hs
    (mul_nonneg ha.le hlam) hvar hmean
  simpa only [countChannelStateLaw_eq_countStateLaw_map] using ht

/-! ## Independent covariance completion for sample splitting -/

/-- The actual count state plus independent Gaussian noise with the missing
block covariance. The noise uses the chart center, not the unknown parameter. -/
def countStateCompletedLaw (qData qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) (a lam : ℝ) : ProbabilityMeasure (E d) :=
  additiveOutputProbabilityMeasure (countStateLaw qData qCenter c n)
    (countStateLimitLaw (categoricalCountCovarianceFactor qCenter) ((1 - a) * lam) 1 0)

/-- The zero-transition endpoint requires no added noise. -/
@[simp] theorem countStateCompletedLaw_zero (qData qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) (a : ℝ) :
    countStateCompletedLaw qData qCenter c n a 0 = countStateLaw qData qCenter c n := by
  have hzero : (0 : ℝ) • categoricalCountCovarianceFactor qCenter =
      (0 : E d →L[ℝ] E d) := by
    apply ContinuousLinearMap.ext
    intro x
    change (0 : ℝ) • categoricalCountCovarianceFactor qCenter x = 0
    exact zero_smul ℝ _
  simp only [countStateCompletedLaw, countStateLimitLaw, mul_zero, Real.sqrt_zero,
    hzero, smul_zero, translatedCategoricalGaussianLaw_zero,
    additiveOutputProbabilityMeasure_dirac_zero]

/-- At full sample fraction the completion noise is also exactly zero. -/
@[simp] theorem countStateCompletedLaw_one (qData qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) (lam : ℝ) :
    countStateCompletedLaw qData qCenter c n 1 lam = countStateLaw qData qCenter c n := by
  have hzero : (0 : ℝ) • categoricalCountCovarianceFactor qCenter =
      (0 : E d →L[ℝ] E d) := by
    apply ContinuousLinearMap.ext
    intro x
    change (0 : ℝ) • categoricalCountCovarianceFactor qCenter x = 0
    exact zero_smul ℝ _
  simp only [countStateCompletedLaw, countStateLimitLaw, sub_self, zero_mul, Real.sqrt_zero,
    hzero, smul_zero, translatedCategoricalGaussianLaw_zero,
    additiveOutputProbabilityMeasure_dirac_zero]

/-- The full-coordinate completed law is the original multinomial count law
plus an independent Gaussian perturbation in the same zero-sum half-L¹ space. -/
theorem countStateCompletedLaw_map_eq (qData qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) (a lam : ℝ) :
    (countStateCompletedLaw qData qCenter c n a lam).map
      countStateCenteredEmbedding_measurable.aemeasurable =
    additiveOutputProbabilityMeasure
      (countChannelStateLaw ⟨categoricalLaw qData, inferInstance⟩ (fun _ => c)
        (categoricalWeight qCenter.val) (categoricalWeight_sum qCenter.val) n)
      ((countStateLimitLaw (categoricalCountCovarianceFactor qCenter) ((1 - a) * lam) 1 0).map
        countStateCenteredEmbedding_measurable.aemeasurable) := by
  rw [countStateCompletedLaw, countChannelStateLaw_eq_countStateLaw_map]
  exact additiveOutputProbabilityMeasure_map _ _ countStateCenteredEmbedding
    countStateCenteredEmbedding_lipschitz.continuous countStateCenteredEmbedding_add

/-- Gaussian completion of an arbitrary actual cell law. The positive center
need not describe the true cell probabilities away from a selected chart. -/
def countChannelCompletedLaw {d : ℕ}
    (P : ProbabilityMeasure (Option (Fin d))) (qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) (a lam : ℝ) : ProbabilityMeasure (CountChannelCentered (Option (Fin d))) :=
  additiveOutputProbabilityMeasure
    (countChannelStateLaw P (fun _ => c) (categoricalWeight qCenter.val)
      (categoricalWeight_sum qCenter.val) n)
    ((countStateLimitLaw (categoricalCountCovarianceFactor qCenter) ((1 - a) * lam) 1 0).map
      countStateCenteredEmbedding_measurable.aemeasurable)

/-- On a valid categorical chart this is exactly the previously constructed
completed count law, with no change to its covariance or normalization. -/
theorem countChannelCompletedLaw_categorical {d : ℕ}
    (qData qCenter : CategoricalParameter d) (c : ℝ) (n : ℕ) (a lam : ℝ) :
    countChannelCompletedLaw ⟨categoricalLaw qData, inferInstance⟩ qCenter c n a lam =
      (countStateCompletedLaw qData qCenter c n a lam).map
        countStateCenteredEmbedding_measurable.aemeasurable :=
  (countStateCompletedLaw_map_eq qData qCenter c n a lam).symm

/-- Gaussian covariance completion is exact, also for singular covariance. -/
theorem countStateLimitLaw_add_completion (A : E d →L[ℝ] E d)
    {a lam : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hlam : 0 ≤ lam) (L : ℝ) (h : E d) :
    additiveOutputProbabilityMeasure (countStateLimitLaw A (a * lam) L h)
      (countStateLimitLaw A ((1 - a) * lam) 1 0) = countStateLimitLaw A lam L h := by
  have he : a * lam + (1 - a) * lam = lam := by ring
  simpa only [countStateLimitLaw, one_smul, smul_zero, add_zero, he] using
    translatedCategoricalGaussianLaw_add A (mul_nonneg ha hlam)
      (mul_nonneg (sub_nonneg.mpr ha1) hlam) (L • h) 0

/-- Adding the missing independent covariance does not enlarge the state
approximation error, even though the noise law varies with the chart center. -/
theorem countStateCompletedLaw_dist_le (qData qCenter : CategoricalParameter d)
    (c : ℝ) (n : ℕ) {a lam : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hlam : 0 ≤ lam)
    (L : ℝ) (h : E d) :
    boundedLipschitzDist (countStateCompletedLaw qData qCenter c n a lam)
      (countStateLimitLaw (categoricalCountCovarianceFactor qCenter) lam L h) ≤
    boundedLipschitzDist (countStateLaw qData qCenter c n)
      (countStateLimitLaw (categoricalCountCovarianceFactor qCenter) (a * lam) L h) := by
  rw [countStateCompletedLaw, ← countStateLimitLaw_add_completion _ ha ha1 hlam L h]
  exact boundedLipschitzDist_additive_le _ _ _

/-- The completed Gaussian input is exactly the original chart input at
`h / b_a`, as in `eq:compact-gaussian-completion`. -/
theorem countStateLimitLaw_completed_mean {p : ℕ} (A : E d →L[ℝ] E d)
    (B : E p →L[ℝ] E d) {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (h : E p) :
    countStateLimitLaw A lam (Real.sqrt (1 + a * lam)) (B h) =
      countStateLimitLaw A lam (Real.sqrt (1 + lam))
        (B ((dpBlockOutputScale a lam)⁻¹ • h)) := by
  simp only [countStateLimitLaw, map_smul, smul_smul, dpBlockOutputScale_mean ha hlam]

/-- Multiplying the chart output by `b_a` restores every linear target. -/
theorem dpBlockOutputScale_target {p r : ℕ} (J : E p →L[ℝ] E r)
    {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (h : E p) :
    dpBlockOutputScale a lam • J ((dpBlockOutputScale a lam)⁻¹ • h) = J h := by
  rw [map_smul, smul_smul, mul_inv_cancel₀ (dpBlockOutputScale_pos ha hlam).ne', one_smul]

/-- Uniform covariance completion for the actual calibrated multinomial
block under the original budget sequences. No Gaussian limit is supplied. -/
theorem dpCompact_countState_completed_uniform
    {p : ℕ} (q : E p → CategoricalParameter d)
    {U K H : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hH : IsCompact H)
    (m : ℕ → ℕ) {a κ lam : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hm : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    TendstoUniformlyOn (fun n (th : E p × E p) => boundedLipschitzDist
      (countStateCompletedLaw
        (q (th.1 + Real.sqrt (dpSigmaSq (m n) (ε n) (δ n)) • th.2))
        (q th.1) (dpCalibratedEta κ (ε n) (δ n)) (m n) a lam)
      (countStateLimitLaw (categoricalCountCovarianceFactor (q th.1)) lam
        (Real.sqrt (1 + a * lam)) (fderiv ℝ (fun t => (q t).val) th.1 th.2)))
      (fun _ => 0) atTop (K ×ˢ H) := by
  have hlam : 0 ≤ lam := ge_of_tendsto hlambda
    (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have ht := dpCompact_countState_uniform q hU hq hK hKU hH m ha hm ε δ
    hκ hκ1 hε hδ hτ hshare hlambda
  have hc := boundedLipschitzDist_additive_tendstoUniformlyOn _ _
    (fun _ (th : E p × E p) => countStateLimitLaw
      (categoricalCountCovarianceFactor (q th.1)) ((1 - a) * lam) 1 0) ht
  simpa only [countStateCompletedLaw, countStateLimitLaw_add_completion _ ha.le ha1 hlam] using hc

/-- The same completed state on the full zero-sum half-L¹ count space.
The same embedding acts on the independent sum and the Gaussian target;
its Lipschitz constant is used only to transport convergence. -/
theorem dpCompact_countChannelState_completed_uniform
    {p : ℕ} (q : E p → CategoricalParameter d)
    {U K H : Set (E p)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 1 (fun t => (q t).val) U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hH : IsCompact H)
    (m : ℕ → ℕ) {a κ lam : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hm : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 a))
    (ε δ : ℕ → ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (hshare : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (hlambda : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    TendstoUniformlyOn (fun n (th : E p × E p) => boundedLipschitzDist
      ((countStateCompletedLaw
        (q (th.1 + Real.sqrt (dpSigmaSq (m n) (ε n) (δ n)) • th.2))
        (q th.1) (dpCalibratedEta κ (ε n) (δ n)) (m n) a lam).map
          countStateCenteredEmbedding_measurable.aemeasurable)
      ((countStateLimitLaw (categoricalCountCovarianceFactor (q th.1)) lam
        (Real.sqrt (1 + a * lam)) (fderiv ℝ (fun t => (q t).val) th.1 th.2)).map
          countStateCenteredEmbedding_measurable.aemeasurable))
      (fun _ => 0) atTop (K ×ˢ H) := by
  exact boundedLipschitzDist_map_tendstoUniformlyOn _ _ countStateCenteredEmbedding
    countStateCenteredEmbedding_lipschitz
    (dpCompact_countState_completed_uniform q hU hq hK hKU hH m ha ha1 hm ε δ
      hκ hκ1 hε hδ hτ hshare hlambda)

/-- The manuscript's finite-configuration Gaussian input on the original
zero-sum half-L¹ count space. -/
def dpCompactCountInput {T : Type*} {d p : ℕ}
    (q : T → CategoricalParameter d) (B : T → E p →L[ℝ] E d)
    (lam : ℝ) (t : T) (h : E p) :
    ProbabilityMeasure (CountChannelCentered (Option (Fin d))) :=
  (countStateLimitLaw (categoricalCountCovarianceFactor (q t)) lam
    (Real.sqrt (1 + lam)) (B t h)).map countStateCenteredEmbedding_measurable.aemeasurable

/-- Local count-state continuity uses the actual covariance and does not
require a globally continuous categorical chart. -/
theorem dpCompactCountInput_continuousAt {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] {d p : ℕ}
    (q : T → CategoricalParameter d) (B : T → E p →L[ℝ] E d) {t : T}
    (hq : ContinuousAt q t) (hB : ContinuousAt B t) {lam : ℝ} (hlam : 0 ≤ lam) (h : E p) :
    ContinuousAt (Function.uncurry (dpCompactCountInput q B lam)) (t, h) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro a ha
  have hqt := hq.tendsto.comp (continuous_fst.tendsto (t, h) |>.comp ha)
  have hbt := hB.tendsto.comp (continuous_fst.tendsto (t, h) |>.comp ha)
  have hht := continuous_snd.tendsto (t, h) |>.comp ha
  have happ : Continuous (fun z : (E p →L[ℝ] E d) × E p => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmean := (happ.continuousAt.tendsto.comp (hbt.prodMk_nhds hht)).const_smul (Real.sqrt (1 + lam))
  have hi := countStateLimitLaw_tendsto_of_parameter_and_mean
    (fun n => q (a n).1) (q t) hqt
    (fun n => Real.sqrt (1 + lam) • B (a n).1 (a n).2)
    (Real.sqrt (1 + lam) • B t h) hmean hlam
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hi
    countStateCenteredEmbedding_lipschitz.continuous
  simpa only [Function.comp_def, Function.uncurry, dpCompactCountInput,
    countStateLimitLaw, one_smul] using hm

/-- Gaussian input continuity is derived from the actual covariance. No
continuous choice of its square-root factor is needed. -/
theorem dpCompactCountInput_continuous {T : Type*}
    [TopologicalSpace T] [FirstCountableTopology T] {d p : ℕ}
    (q : T → CategoricalParameter d) (hq : Continuous q)
    (B : T → E p →L[ℝ] E d) (hB : Continuous B)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (Function.uncurry (dpCompactCountInput q B lam)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a x hx
  have hmean : Continuous (fun th : T × E p => Real.sqrt (1 + lam) • B th.1 th.2) :=
    continuous_const.smul ((hB.comp continuous_fst).clm_apply continuous_snd)
  have hi := countStateLimitLaw_tendsto_of_parameter_and_mean
    (fun n => q (a n).1) (q x.1) (((hq.comp continuous_fst).tendsto x).comp hx)
    (fun n => Real.sqrt (1 + lam) • B (a n).1 (a n).2)
    (Real.sqrt (1 + lam) • B x.1 x.2) ((hmean.tendsto x).comp hx) hlam
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hi
    countStateCenteredEmbedding_lipschitz.continuous
  simpa only [Function.comp_def, Function.uncurry, dpCompactCountInput,
    countStateLimitLaw, one_smul] using hm

/-- `eq:multinomial-state-limit` uniformly over every compact window for a
probability map differentiable only at the center. The bounded-Lipschitz
distance also controls the entire unit test class. Covariance, mean shift,
and the full zero-sum half-L¹ embedding come from the actual categorical
model; singular covariance, λ = 0 and zero-budget prefixes are retained. -/
theorem countChannelStateLaw_uniform_of_differentiable_model
    {p d : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    {H : Set (E p)} (hH : IsCompact H)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam)) :
    TendstoUniformlyOn (fun n h => boundedLipschitzDist
      (countChannelStateLaw
        ⟨categoricalLaw (q (θ₀ + Real.sqrt (dpSigmaSq n (ε n) (δ n)) • h)), inferInstance⟩
        (fun n => dpGamma (ε n) (δ n))
        (categoricalWeight (q θ₀).val) (categoricalWeight_sum (q θ₀).val) n)
      ((countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
        lam (Real.sqrt (1 + lam)) (B h)).map countStateCenteredEmbedding_measurable.aemeasurable))
      (fun _ => 0) atTop H := by
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let γ := fun n => dpGamma (ε n) (δ n)
  let V := fun n h => (σ n)⁻¹ • ((q (θ₀ + σ n • h)).val - (q θ₀).val)
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hγ : Tendsto γ atTop (𝓝 0) :=
    countState_tendsto_zero_of_nat_mul_sq_tendsto γ (fun n => dpGamma_nonneg (hε n) (hδ n)) hlam
  have hlam0 : 0 ≤ lam := ge_of_tendsto hlam (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ] with n hn hγn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn)
  have hV : TendstoUniformlyOn V B atTop H :=
    HasFDerivAt.normalized_affineWindow_tendstoUniformlyOn hq σ (fun _ => Real.sqrt_nonneg _)
      hσpos hσ hH.isBounded.exists_norm_le
  have hscale := dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlam
  have hfree : TendstoUniformlyOn (fun n h => boundedLipschitzDist
      (countStateLaw (q (θ₀ + σ n • h)) (q θ₀) (γ n) n)
      (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀)) lam (Real.sqrt (1 + lam)) (B h)))
      (fun _ => 0) atTop H := by
    apply tendstoUniformlyOn_zero_of_compact_subsequences hH
    intro u hu x x₀ hx₀ hx hxlim
    have hxwithin : Tendsto x atTop (𝓝[H] x₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall hx⟩
    have hmoving := (hV.seq_tendstoUniformlyOn u hu.tendsto_atTop).tendsto_comp
      B.continuous.continuousWithinAt hxwithin
    have hparam : Tendsto (fun n => q (θ₀ + σ (u n) • x n)) atTop (𝓝 (q θ₀)) := by
      apply tendsto_subtype_rng.mpr
      apply hq.continuousAt.tendsto.comp
      simpa only [zero_smul, add_zero, Function.comp_def] using
        tendsto_const_nhds.add ((hσ.comp hu.tendsto_atTop).smul hxlim)
    have hshift : Tendsto (fun n => (γ (u n) * (u n : ℝ)) •
        ((q (θ₀ + σ (u n) • x n)).val - (q θ₀).val)) atTop
        (𝓝 (Real.sqrt (1 + lam) • B x₀)) := by
      apply ((hscale.comp hu.tendsto_atTop).smul hmoving).congr'
      filter_upwards [hu.tendsto_atTop.eventually hσpos] with n hn
      change 0 < σ (u n) at hn
      change (dpTau (u n) (ε (u n)) (δ (u n)) * σ (u n)) • V (u n) (x n) = _
      simp only [V, smul_smul, dpTau, γ]
      congr 1
      field_simp
    have hactual := countStateLaw_tendsto_of_moving_center_and_rowSize
      (fun n => q (θ₀ + σ (u n) • x n)) (fun _ => q θ₀) (q θ₀) hparam
      u hu.tendsto_atTop (γ ∘ u) (hγ.comp hu.tendsto_atTop) hlam0
      (hlam.comp hu.tendsto_atTop) _ hshift
    have htarget := countStateLimitLaw_tendsto_of_parameter_and_mean
      (fun _ => q θ₀) (q θ₀) tendsto_const_nhds
      (fun n => Real.sqrt (1 + lam) • B (x n)) (Real.sqrt (1 + lam) • B x₀)
      ((B.continuous.tendsto x₀).comp hxlim |>.const_smul _) hlam0
    have hh := boundedLipschitzDist_tendsto_zero_of_common_limit _ _ _ hactual htarget
    simpa only [countStateLimitLaw, one_smul, Function.comp_def] using hh
  have hm := boundedLipschitzDist_map_tendstoUniformlyOn _ _ countStateCenteredEmbedding
    countStateCenteredEmbedding_lipschitz hfree
  simpa only [countChannelStateLaw_eq_countStateLaw_map] using hm

end FormalDP
