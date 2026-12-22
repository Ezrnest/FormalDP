import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.FiniteWindowCountTransfer
import FormalDP.PrivateStatistics.ApproximateDPTV
import FormalDP.Analysis.Asymptotics
import FormalDP.Papers.PreciseEfficiency.Setup.DPCompactCountState
/-!
# Uniform Gaussian mixtures for changing count kernels

The uniform assertions in `lem:finite-window-count-transfer`, specifically
`eq:multinomial-state-limit` and `eq:gaussian-kernel-output-mixture`, retain
only central differentiability. The state assertion is provided by
`Setup/DPCompactCountState.countChannelStateLaw_uniform_of_differentiable_model`.

For actual private outputs, record-level TV contraction gives an asymptotic
modulus in the local parameter. The central derivative controls the normalized
probability displacement uniformly. Sequential compactness upgrades the
common pointwise mixture limit to uniform bounded-continuous testing on each
compact parameter window. One subsequence and one profile kernel work for
all such windows and tests, including the one-point compactified action space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace FormalDP

/-- A finite categorical TV bound used only to transfer parameter errors;
the factor 2d is not a privacy calibration or a sharp constant. -/
private theorem categorical_probabilityTV_le_norm {d : ℕ} (q q' : CategoricalParameter d) :
    probabilityTV (categoricalLaw q) (categoricalLaw q') ≤
      ENNReal.ofReal ((2 * d : ℝ) * ‖q.val - q'.val‖) := by
  classical
  apply iSup_le
  intro A
  apply iSup_le
  intro hA
  let g : Option (Fin d) → ℂ := A.indicator (fun _ => 1)
  have hg : ∀ a b, ‖g a - g b‖ ≤ (1 : ℝ) := by
    intro a b
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [g, ha, hb]
  have he (r : CategoricalParameter d) : (∫ a, g a ∂categoricalLaw r) =
      ((categoricalLaw r).real A : ℂ) := by
    simp [g, integral_indicator hA, measureReal_def]
  have h := countState_categoricalLaw_integral_sub_le q q' g 1 hg
  rw [he q, he q', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_one] at h
  exact ENNReal.ofReal_le_ofReal (h.trans (countState_categoricalWeight_l1_le_norm _ _))

/-- An arbitrary original-budget private output has a bounded-test modulus
controlled by the actual category probabilities and accumulated scale nγ.
No continuity of the mechanism and no positive-budget prefix are required. -/
theorem categorical_private_output_integral_sub_le {Z : Type*}
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {d n : ℕ}
    (M : Mechanism (Option (Fin d)) Z n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (q q' : CategoricalParameter d) (F : Z →ᵇ ℝ) :
    |(∫ z, F z ∂(M.kernel ∘ₘ iidLaw (categoricalLaw q) n)) -
      (∫ z, F z ∂(M.kernel ∘ₘ iidLaw (categoricalLaw q') n))| ≤
      (4 * d : ℝ) * ‖F‖ * dpTau n ε δ * ‖q.val - q'.val‖ := by
  have ht := probabilityTV_mixedIID_telescope_le (categoricalLaw q) (categoricalLaw q')
    M hM hε hδ
  have hp : mixedIIDLaw (categoricalLaw q) (categoricalLaw q') n n =
      iidLaw (categoricalLaw q) n :=
    congrArg Measure.pi (funext fun j => by rw [if_pos j.isLt])
  have hq : mixedIIDLaw (categoricalLaw q) (categoricalLaw q') 0 n =
      iidLaw (categoricalLaw q') n :=
    congrArg Measure.pi (funext fun j => by rw [if_neg (Nat.not_lt_zero j.val)])
  have ht' : probabilityTV (M.kernel ∘ₘ iidLaw (categoricalLaw q) n)
      (M.kernel ∘ₘ iidLaw (categoricalLaw q') n) ≤
      ENNReal.ofReal (dpTau n ε δ * ((2 * d : ℝ) * ‖q.val - q'.val‖)) := by
    have hh := ht.trans (mul_le_mul_right (categorical_probabilityTV_le_norm q q') _)
    simp only [hp, hq] at hh
    have he : ENNReal.ofReal (dpTau n ε δ * ((2 * d : ℝ) * ‖q.val - q'.val‖)) =
        (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε - 1 + δ) *
          ENNReal.ofReal ((2 * d : ℝ) * ‖q.val - q'.val‖) := by
      rw [dpTau, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (dpGamma_nonneg hε hδ)),
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      rfl
    rwa [he]
  have htR := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht'
  have hτ0 : 0 ≤ dpTau n ε δ := mul_nonneg (Nat.cast_nonneg n) (dpGamma_nonneg hε hδ)
  rw [ENNReal.toReal_ofReal (mul_nonneg hτ0 (by positivity))] at htR
  have h1 := integral_sub_le_probabilityTV_of_bounds
    (M.kernel ∘ₘ iidLaw (categoricalLaw q) n) (M.kernel ∘ₘ iidLaw (categoricalLaw q') n)
    F F.continuous.measurable (-‖F‖) ‖F‖
    (fun z => (abs_le.mp (F.norm_coe_le_norm z)).1)
    (fun z => (abs_le.mp (F.norm_coe_le_norm z)).2)
  have h2 := integral_sub_le_probabilityTV_of_bounds
    (M.kernel ∘ₘ iidLaw (categoricalLaw q') n) (M.kernel ∘ₘ iidLaw (categoricalLaw q) n)
    F F.continuous.measurable (-‖F‖) ‖F‖
    (fun z => (abs_le.mp (F.norm_coe_le_norm z)).1)
    (fun z => (abs_le.mp (F.norm_coe_le_norm z)).2)
  rw [probabilityTV_symm] at h2
  have hm := mul_le_mul_of_nonneg_left htR (by positivity : 0 ≤ 2 * ‖F‖)
  apply abs_le.mpr
  constructor <;> nlinarith

/-- `eq:gaussian-kernel-output-mixture` uniformly on compact parameter
windows. The same extracted subsequence and kernel precede every window and
test; the categorical map only needs its derivative at the center. -/
theorem exists_countChannel_model_iid_output_uniform_profile_subseq
    {Y Z : Type*} [MeasurableSpace Y]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    {p d : ℕ} (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, Mechanism (Option (Fin d)) Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → Z) (hf : ∀ n, Measurable (f n))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) Z,
        ∀ H : Set (E p), IsCompact H → ∀ F : Z →ᵇ ℝ,
          TendstoUniformlyOn
            (fun n h => ∫ z, F z ∂(((M (v (u n))).postprocess
              (f (v (u n))) (hf (v (u n)))).kernel ∘ₘ
              iidLaw (categoricalLaw (q (θ₀ +
                Real.sqrt (dpSigmaSq (v (u n)) (ε (v (u n))) (δ (v (u n)))) • h))) (v (u n))))
            (fun h => ∫ z, F z ∂(kernelOutputProbabilityMeasure K.kernel
              ((countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
                lam (Real.sqrt (1 + lam)) (B h)).map
                  countStateCenteredEmbedding_measurable.aemeasurable) : Measure Z)) atTop H := by
  obtain ⟨u, hu, K, hK⟩ := exists_countChannel_model_iid_output_profile_subseq
    q θ₀ B hq ε δ hε hδ hτ hlam hk M hM f hf v hv
  refine ⟨u, hu, K, ?_⟩
  intro H hH F
  let w := v ∘ u
  have hw : StrictMono w := hv.comp hu
  let σ := fun n => Real.sqrt (dpSigmaSq n (ε n) (δ n))
  let V := fun n h => (σ n)⁻¹ • ((q (θ₀ + σ n • h)).val - (q θ₀).val)
  let Q := fun h => (countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
    lam (Real.sqrt (1 + lam)) (B h)).map countStateCenteredEmbedding_measurable.aemeasurable
  let out := fun n h => ∫ z, F z ∂(((M (w n)).postprocess (f (w n)) (hf (w n))).kernel ∘ₘ
    iidLaw (categoricalLaw (q (θ₀ + σ (w n) • h))) (w n))
  let target := fun h => ∫ z, F z ∂(kernelOutputProbabilityMeasure K.kernel (Q h) : Measure Z)
  have hγne := dpGamma_eventually_ne_zero_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  have hκ : 0 ≤ κ := ge_of_tendsto hk (hγne.mono fun n hn => dpKappa_nonneg_of_ne_zero (hε n) (hδ n) hn)
  have hκ1 : κ ≤ 1 := le_of_tendsto hk (hγne.mono fun n hn => dpKappa_le_one_of_ne_zero (hε n) (hδ n) hn)
  have hlam0 : 0 ≤ lam := ge_of_tendsto hlam (Eventually.of_forall fun n => dpLambda_nonneg n (ε n) (δ n))
  have hσ : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (dpSigmaSq_tendsto_zero_of_tau_atTop ε δ hτ)
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hγne] with n hn hγn
    exact Real.sqrt_pos.mpr (dpSigmaSq_pos_of_pos hn (hε n) (hδ n) hγn)
  have hV : TendstoUniformlyOn V B atTop H :=
    HasFDerivAt.normalized_affineWindow_tendstoUniformlyOn hq σ (fun _ => Real.sqrt_nonneg _) hσpos hσ
      hH.isBounded.exists_norm_le
  have hscale := dpTau_mul_sqrt_dpSigmaSq_tendsto_of_lambda ε δ hε hδ hτ hlam
  have hpoint (h : E p) : Tendsto (fun n => out n h) atTop (𝓝 (target h)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hK h) F
  have hzero : TendstoUniformlyOn (fun n h => out n h - target h) (fun _ => 0) atTop H := by
    apply tendstoUniformlyOn_zero_of_compact_subsequences hH
    intro r hr x x₀ hx₀ hx hxlim
    have hxwithin : Tendsto x atTop (𝓝[H] x₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxlim, Eventually.of_forall hx⟩
    have hmoving := (hV.seq_tendstoUniformlyOn (w ∘ r) (hw.comp hr).tendsto_atTop).tendsto_comp
      B.continuous.continuousWithinAt hxwithin
    have hfixed := (hV.tendsto_at hx₀).comp (hw.comp hr).tendsto_atTop
    have hdiff : Tendsto (fun n => out (r n) (x n) - out (r n) x₀) atTop (𝓝 0) := by
      have hb : ∀ᶠ n in atTop, |out (r n) (x n) - out (r n) x₀| ≤
          ((4 * d : ℝ) * ‖F‖) * (dpTau (w (r n)) (ε (w (r n))) (δ (w (r n))) * σ (w (r n))) *
            ‖V (w (r n)) (x n) - V (w (r n)) x₀‖ := by
        filter_upwards [(hw.comp hr).tendsto_atTop.eventually hσpos] with n hn
        change 0 < σ (w (r n)) at hn
        have hb := categorical_private_output_integral_sub_le
          ((M (w (r n))).postprocess (f (w (r n))) (hf (w (r n))))
          ((hM (w (r n))).postprocess (M (w (r n))) (f (w (r n))) (hf (w (r n))))
          (hε (w (r n))) (hδ (w (r n)))
          (q (θ₀ + σ (w (r n)) • x n)) (q (θ₀ + σ (w (r n)) • x₀)) F
        have he : (q (θ₀ + σ (w (r n)) • x n)).val -
            (q (θ₀ + σ (w (r n)) • x₀)).val =
            σ (w (r n)) • (V (w (r n)) (x n) - V (w (r n)) x₀) := by
          simp only [V, smul_sub, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
          abel
        rw [he, norm_smul, Real.norm_of_nonneg hn.le] at hb
        simpa only [out, mul_assoc] using hb
      have hbound : Tendsto (fun n => ((4 * d : ℝ) * ‖F‖) *
          (dpTau (w (r n)) (ε (w (r n))) (δ (w (r n))) * σ (w (r n))) *
          ‖V (w (r n)) (x n) - V (w (r n)) x₀‖) atTop (𝓝 0) := by
        have hh := ((hscale.comp (hw.comp hr).tendsto_atTop).const_mul ((4 * d : ℝ) * ‖F‖)).mul
          (hmoving.sub hfixed).norm
        simpa only [Function.comp_def, σ, sub_self, norm_zero, mul_zero] using hh
      exact squeeze_zero_norm' hb hbound
    have hactual : Tendsto (fun n => out (r n) (x n)) atTop (𝓝 (target x₀)) := by
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff.add ((hpoint x₀).comp hr.tendsto_atTop)
    have hgauss := countStateLimitLaw_tendsto_of_parameter_and_mean
      (fun _ => q θ₀) (q θ₀) tendsto_const_nhds
      (fun n => Real.sqrt (1 + lam) • B (x n)) (Real.sqrt (1 + lam) • B x₀)
      ((B.continuous.tendsto x₀).comp hxlim |>.const_smul _) hlam0
    have hinput : Tendsto (fun n => Q (x n)) atTop (𝓝 (Q x₀)) := by
      have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hgauss
        countStateCenteredEmbedding_lipschitz.continuous
      simpa only [Q, countStateLimitLaw, one_smul] using hm
    have htarget : Tendsto (fun n => target (x n)) atTop (𝓝 (target x₀)) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        (profileKernelOutputProbabilityMeasure_tendsto K hκ hκ1 _ _ hinput) F
    simpa only [sub_self] using hactual.sub htarget
  change TendstoUniformlyOn out target atTop H
  rw [Metric.tendstoUniformlyOn_iff] at hzero ⊢
  intro e he
  filter_upwards [hzero e he] with n hn h hh
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_sub_comm] using hn h hh

/-- The uniform mixture limit for arbitrary Euclidean readouts after
one-point compactification. A compatible metric is constructed internally;
there is no additional metric or finite-risk assumption on the readouts. -/
theorem exists_countChannel_model_iid_output_onePoint_uniform_profile_subseq
    {Y : Type*} [MeasurableSpace Y] {p d a : ℕ}
    (q : E p → CategoricalParameter d) (θ₀ : E p) (B : E p →L[ℝ] E d)
    (hq : HasFDerivAt (fun θ => (q θ).val) B θ₀)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {lam κ : ℝ} (hlam : Tendsto (fun n => dpLambda n (ε n) (δ n)) atTop (𝓝 lam))
    (hk : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    (M : ∀ n, Mechanism (Option (Fin d)) Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → E a) (hf : ∀ n, Measurable (f n))
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ (CountChannelCentered (Option (Fin d))) (OnePoint (E a)),
        ∀ H : Set (E p), IsCompact H → ∀ F : OnePoint (E a) →ᵇ ℝ,
          TendstoUniformlyOn
            (fun n h => ∫ z, F (z : OnePoint (E a)) ∂(((M (v (u n))).postprocess
              (f (v (u n))) (hf (v (u n)))).kernel ∘ₘ
              iidLaw (categoricalLaw (q (θ₀ +
                Real.sqrt (dpSigmaSq (v (u n)) (ε (v (u n))) (δ (v (u n)))) • h))) (v (u n))))
            (fun h => ∫ z, F z ∂(kernelOutputProbabilityMeasure K.kernel
              ((countStateLimitLaw (categoricalCountCovarianceFactor (q θ₀))
                lam (Real.sqrt (1 + lam)) (B h)).map
                  countStateCenteredEmbedding_measurable.aemeasurable) : Measure (OnePoint (E a)))) atTop H := by
  let metric : MetricSpace (OnePoint (E a)) := TopologicalSpace.metrizableSpaceMetric _
  let htop : (inferInstance : TopologicalSpace (OnePoint (E a))) =
      @UniformSpace.toTopologicalSpace (OnePoint (E a))
        (@PseudoMetricSpace.toUniformSpace (OnePoint (E a)) metric.toPseudoMetricSpace) := rfl
  letI : MetricSpace (OnePoint (E a)) := metric.replaceTopology htop
  let g := fun n y => (f n y : OnePoint (E a))
  have hg : ∀ n, Measurable (g n) := fun n => OnePoint.continuous_coe.measurable.comp (hf n)
  obtain ⟨u, hu, K, hK⟩ := exists_countChannel_model_iid_output_uniform_profile_subseq
    q θ₀ B hq ε δ hε hδ hτ hlam hk M hM g hg v hv
  refine ⟨u, hu, K, ?_⟩
  intro H hH F
  apply (hK H hH F).congr
  filter_upwards [] with n h _
  let P := iidLaw (categoricalLaw (q (θ₀ +
    Real.sqrt (dpSigmaSq (v (u n)) (ε (v (u n))) (δ (v (u n)))) • h))) (v (u n))
  have he : ((M (v (u n))).postprocess (g (v (u n))) (hg (v (u n)))).kernel ∘ₘ P =
      Measure.map (fun z : E a => (z : OnePoint (E a)))
        (((M (v (u n))).postprocess (f (v (u n))) (hf (v (u n)))).kernel ∘ₘ P) := by
    rw [Measure.map_comp _ _ OnePoint.continuous_coe.measurable]
    congr 1
    funext S
    exact congrArg (fun L : Kernel (Dataset (Option (Fin d)) (v (u n))) (OnePoint (E a)) => L S)
      ((M (v (u n))).postprocess_comp (f (v (u n))) (hf (v (u n)))
        (fun z : E a => (z : OnePoint (E a))) OnePoint.continuous_coe.measurable).symm
  change (∫ z, F z ∂(((M (v (u n))).postprocess (g (v (u n))) (hg (v (u n)))).kernel ∘ₘ P)) = _
  rw [he, integral_map OnePoint.continuous_coe.measurable.aemeasurable F.continuous.aestronglyMeasurable]
end FormalDP
