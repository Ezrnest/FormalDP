import FormalDP.Papers.PreciseEfficiency.UpperBounds.DP.CompactCharts

/-!
# Conditional count releases for compact DP efficiency

The actual two-block construction in `thm:compact-finite-alphabet-efficiency`:
the pilot chooses a count center and a chart, independent Gaussian noise
completes the covariance, and an affine readout restores the target scale.
This module proves measurability, exact original-budget privacy, and the
conditional and full iid risk identities. Uniform risk bounds and the joint
slow block/window schedule are separate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FormalDP

variable {d m : ℕ} {κ : ℝ} {T ι : Type*}
  [MeasurableSpace T] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

omit [MeasurableSingletonClass ι] [Countable ι] in
/-- A finite measurable cover admits a measurable chart selection, with no
disjointness assumption on the covering sets. Empty parameter sets are allowed. -/
theorem dpCompact_exists_measurable_chart_selection [Fintype ι]
    (V : ι → Set T) (hV : ∀ i, MeasurableSet (V i))
    (hcover : ∀ t, ∃ i, t ∈ V i) :
    ∃ j : T → ι, Measurable j ∧ ∀ t, t ∈ V (j t) := by
  classical
  let e := Fintype.equivFin ι
  let P := fun t : T => fun n : ℕ => ∃ h : n < Fintype.card ι, t ∈ V (e.symm ⟨n, h⟩)
  have hp (t : T) : ∃ n, P t n := by
    obtain ⟨i, hi⟩ := hcover t
    exact ⟨(e i).val, (e i).isLt, by simpa using hi⟩
  have hm (n : ℕ) : MeasurableSet {t : T | P t n} := by
    by_cases hn : n < Fintype.card ι
    · simpa [P, hn] using hV (e.symm ⟨n, hn⟩)
    · simp [P, hn]
  let k := fun t : T => (⟨Nat.find (hp t), (Nat.find_spec (hp t)).choose⟩ : Fin (Fintype.card ι))
  have hk : Measurable k := by
    apply measurable_to_countable'
    intro i
    have hh := (measurable_find hp hm) (measurableSet_singleton i.val)
    simpa only [k, preimage, mem_singleton_iff, Fin.ext_iff] using hh
  refine ⟨fun t => e.symm (k t), (measurable_of_countable _).comp hk, ?_⟩
  intro t
  exact (Nat.find_spec (hp t)).choose_spec

/-- Countably many chart kernels form a jointly measurable family. -/
def dpCompactChartKernel
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m)) :
    Kernel (ι × CountChannelCentered (Option (Fin d))) (E m) where
  toFun x := (L x.1).kernel x.2
  measurable' := measurable_from_prod_countable_right (fun i => (L i).kernel.measurable)

instance dpCompactChartKernel_isMarkov
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m)) :
    IsMarkovKernel (dpCompactChartKernel L) where
  isProbabilityMeasure x := (L x.1).markov.isProbabilityMeasure x.2

/-- Joint measurability in the data and the privately chosen center. -/
theorem dpCompactCountQuery_measurable (q : T → CategoricalParameter d)
    (hq : Measurable q) (η : ℝ) (n : ℕ) :
    Measurable (fun st : Dataset (Option (Fin d)) n × T =>
      countStateCenteredEmbedding (countStateVector (q st.2) η n st.1)) := by
  apply countStateCenteredEmbedding_measurable.comp
  unfold countStateVector
  exact measurable_const.smul
    (((measurable_of_countable categoricalCountVector).comp measurable_fst).sub
      (measurable_const.smul (measurable_subtype_coe.comp (hq.comp measurable_snd))))

/-- Conditional on the pilot, add independent noise to the calibrated count
input and apply its selected profile kernel. The center and the noise law may
both depend on the pilot, and the chart sets may overlap. -/
def dpCompactCountRelease (q : T → CategoricalParameter d) (_hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (_hj : Measurable j)
    (G : Kernel T (CountChannelCentered (Option (Fin d))))
    (η : ℝ) (n : ℕ) : Kernel (Dataset (Option (Fin d)) n × T) (E m) :=
  dpCompactChartKernel L ∘ₖ
    ((Kernel.id ×ₖ G.comap Prod.snd measurable_snd).map
      (fun x => (j x.1.2,
        countStateCenteredEmbedding (countStateVector (q x.1.2) η n x.1.1) + x.2)))

instance dpCompactCountRelease_isMarkov
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j)
    (G : Kernel T (CountChannelCentered (Option (Fin d)))) [IsMarkovKernel G]
    (η : ℝ) (n : ℕ) : IsMarkovKernel (dpCompactCountRelease q hq L j hj G η n) := by
  unfold dpCompactCountRelease
  have hm : Measurable (fun x : (Dataset (Option (Fin d)) n × T) ×
      CountChannelCentered (Option (Fin d)) =>
      (j x.1.2, countStateCenteredEmbedding (countStateVector (q x.1.2) η n x.1.1) + x.2)) :=
    (hj.comp measurable_fst.snd).prodMk
      (((dpCompactCountQuery_measurable q hq η n).comp measurable_fst).add measurable_snd)
  haveI := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ G.comap Prod.snd measurable_snd) hm
  infer_instance

theorem dpCompactCountRelease_apply
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j)
    (G : Kernel T (CountChannelCentered (Option (Fin d)))) [IsMarkovKernel G]
    (η : ℝ) (n : ℕ) (S : Dataset (Option (Fin d)) n) (t : T)
    {B : Set (E m)} (hB : MeasurableSet B) :
    dpCompactCountRelease q hq L j hj G η n (S, t) B =
      ∫⁻ v, (L (j t)).kernel
        (countStateCenteredEmbedding (countStateVector (q t) η n S) + v) B ∂G t := by
  let f := fun x : (Dataset (Option (Fin d)) n × T) ×
      CountChannelCentered (Option (Fin d)) =>
      (j x.1.2, countStateCenteredEmbedding (countStateVector (q x.1.2) η n x.1.1) + x.2)
  have hf : Measurable f := (hj.comp measurable_fst.snd).prodMk
    (((dpCompactCountQuery_measurable q hq η n).comp measurable_fst).add measurable_snd)
  rw [dpCompactCountRelease, Kernel.comp_apply' _ _ _ hB,
    Kernel.map_apply _ hf, lintegral_map (dpCompactChartKernel L |>.measurable_coe hB) hf,
    Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply]
  have hh : Measurable (fun x => dpCompactChartKernel L (f x) B) :=
    ((dpCompactChartKernel L).measurable_coe hB).comp hf
  rw [lintegral_prod _ hh.aemeasurable]
  rw [lintegral_dirac' _ (by fun_prop)]
  rfl

/-- Any pilot-dependent common noise preserves the conditional count
release's calibrated privacy. In particular it applies to Gaussian completion. -/
theorem dpCompactCountRelease_isApproxDP
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j)
    (G : Kernel T (CountChannelCentered (Option (Fin d)))) [IsMarkovKernel G]
    {ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (n : ℕ) (t : T) :
    IsApproxDP (mechanismAtHistory
      (dpCompactCountRelease q hq L j hj G (dpCalibratedEta κ ε δ) n) t) ε δ := by
  intro S S' hSS B hB
  change dpCompactCountRelease q hq L j hj G (dpCalibratedEta κ ε δ) n (S, t) B ≤
    approxDPFactor ε * dpCompactCountRelease q hq L j hj G
      (dpCalibratedEta κ ε δ) n (S', t) B + approxDPDefect δ
  rw [dpCompactCountRelease_apply _ _ _ _ _ _ _ _ _ _ hB,
    dpCompactCountRelease_apply _ _ _ _ _ _ _ _ _ _ hB]
  have hf : Measurable (fun v => (L (j t)).kernel
      (countStateCenteredEmbedding (countStateVector (q t) (dpCalibratedEta κ ε δ) n S') + v) B) :=
    ((L (j t)).kernel.measurable_coe hB).comp (measurable_const.add measurable_id)
  calc
    _ ≤ ∫⁻ v, approxDPFactor ε * (L (j t)).kernel
        (countStateCenteredEmbedding (countStateVector (q t) (dpCalibratedEta κ ε δ) n S') + v) B +
          approxDPDefect δ ∂G t := by
      apply lintegral_mono
      intro v
      have hp := isApproxDP_countChannelRelease (L (j t))
        (fun S => countStateCenteredEmbedding (countStateVector (q t) (dpCalibratedEta κ ε δ) n S) + v)
        (measurable_of_countable _) hκ hκ1 hε hδ (fun S S' hSS => by
          rw [dist_add_right, countStateCenteredEmbedding_adjacent_dist _ _ hSS,
            abs_of_nonneg (dpCalibratedEta_nonneg hκ hε hδ hκ1)])
      exact hp S S' hSS B hB
    _ = _ := by
      rw [lintegral_add_left (hf.const_mul _), lintegral_const_mul _ hf, lintegral_const]
      simp

/-- Gaussian-completed actual count release for any fixed block fraction. -/
def dpCompactGaussianCountRelease
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j)
    (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ) :=
  dpCompactCountRelease q hq L j hj ((countStateGaussianKernel v hv).comap q hq) η n

instance dpCompactGaussianCountRelease_isMarkov
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j)
    (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ) :
    IsMarkovKernel (dpCompactGaussianCountRelease q hq L j hj v hv η n) := by
  unfold dpCompactGaussianCountRelease
  infer_instance

theorem dpCompactGaussianCountRelease_apply
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j)
    (v : ℝ) (hv : 0 ≤ v) (η : ℝ) (n : ℕ)
    (S : Dataset (Option (Fin d)) n) (t : T) {B : Set (E m)} (hB : MeasurableSet B) :
    dpCompactGaussianCountRelease q hq L j hj v hv η n (S, t) B =
      ∫⁻ z, (L (j t)).kernel
        (countStateCenteredEmbedding (countStateVector (q t) η n S) + z) B
        ∂((countStateLimitLaw (categoricalCountCovarianceFactor (q t)) v 1 0).map
          countStateCenteredEmbedding_measurable.aemeasurable : Measure _) := by
  rw [dpCompactGaussianCountRelease, dpCompactCountRelease_apply _ _ _ _ _ _ _ _ _ _ hB,
    Kernel.comap_apply, countStateGaussianKernel_apply]

/-- The exact iid output law does not require positive true cell masses.
This is needed for histories outside the localization event. -/
theorem dpCompactGaussianCountRelease_iidLaw_of_probability
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j) (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam)
    (η : ℝ) (n : ℕ) (r : ProbabilityMeasure (Option (Fin d))) (t : T) :
    (iidLaw (r : Measure _) n).bind
        (mechanismAtHistory (dpCompactGaussianCountRelease q hq L j hj
          ((1 - a) * lam) hv η n) t).kernel =
      (countChannelCompletedLaw r (q t) η n a lam : Measure _).bind (L (j t)).kernel := by
  let N : ProbabilityMeasure (CountChannelCentered (Option (Fin d))) :=
    (countStateLimitLaw (categoricalCountCovarianceFactor (q t)) ((1 - a) * lam) 1 0).map
      countStateCenteredEmbedding_measurable.aemeasurable
  let P := countChannelStateLaw r (fun _ => η) (categoricalWeight (q t).val)
    (categoricalWeight_sum (q t).val) n
  apply Measure.ext
  intro B hB
  rw [Measure.bind_apply hB (mechanismAtHistory _ t).kernel.aemeasurable,
    Measure.bind_apply hB (L (j t)).kernel.aemeasurable]
  have hh : Measurable (fun xy : CountChannelCentered (Option (Fin d)) ×
      CountChannelCentered (Option (Fin d)) => (L (j t)).kernel (xy.1 + xy.2) B) :=
    ((L (j t)).kernel.measurable_coe hB).comp (measurable_fst.add measurable_snd)
  change _ = ∫⁻ x, (L (j t)).kernel x B ∂(additiveOutputProbabilityMeasure P N : Measure _)
  rw [additiveOutputProbabilityMeasure_coe,
    lintegral_map ((L (j t)).kernel.measurable_coe hB) (by fun_prop)]
  change _ = ∫⁻ xy, (L (j t)).kernel (xy.1 + xy.2) B ∂(P : Measure _).prod N
  rw [lintegral_prod _ hh.aemeasurable]
  have hinner : Measurable (fun x => ∫⁻ y, (L (j t)).kernel (x + y) B ∂N) :=
    hh.lintegral_prod_right
  dsimp only [P]
  rw [countChannelStateLaw_eq_iidMap]
  change (∫⁻ S, dpCompactGaussianCountRelease q hq L j hj
      ((1 - a) * lam) hv η n (S, t) B ∂iidLaw (r : Measure _) n) =
    ∫⁻ x, (∫⁻ y, (L (j t)).kernel (x + y) B ∂N)
      ∂(iidLaw (r : Measure _) n).map
        (fun S => countStateCenteredEmbedding (countStateVector (q t) η n S))
  rw [lintegral_map hinner (show Measurable (fun S : Dataset (Option (Fin d)) n =>
    countStateCenteredEmbedding (countStateVector (q t) η n S)) from
    countStateCenteredEmbedding_measurable.comp (measurable_of_countable _))]
  apply lintegral_congr
  intro S
  exact dpCompactGaussianCountRelease_apply q hq L j hj _ hv η n S t hB

/-- The conditional release uses exactly the completed count state whose
uniform limit was proved in `DPCompactCountState`. This identity is for the
same actual kernel as the privacy certificate and for every finite sample. -/
theorem dpCompactGaussianCountRelease_iidLaw
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j) (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam)
    (η : ℝ) (n : ℕ) (r : CategoricalParameter d) (t : T) :
    (iidLaw (categoricalLaw r) n).bind
        (mechanismAtHistory (dpCompactGaussianCountRelease q hq L j hj
          ((1 - a) * lam) hv η n) t).kernel =
      (((countStateCompletedLaw r (q t) η n a lam).map
        countStateCenteredEmbedding_measurable.aemeasurable : ProbabilityMeasure _)
          : Measure _).bind (L (j t)).kernel := by
  have h := dpCompactGaussianCountRelease_iidLaw_of_probability q hq L j hj a lam hv η n
    ⟨categoricalLaw r, inferInstance⟩ t
  rw [countChannelCompletedLaw_categorical] at h
  exact h

/-- Exact risk identity for arbitrary measurable nonnegative loss, retaining
infinite risks. No asymptotic assumption or moment bound is used. -/
theorem dpCompactGaussianCountRelease_mechanismRisk
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j) (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam)
    (η : ℝ) (n : ℕ) (r : CategoricalParameter d) (t : T)
    (loss : E m → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (mechanismAtHistory (dpCompactGaussianCountRelease q hq L j hj
        ((1 - a) * lam) hv η n) t) (iidLaw (categoricalLaw r) n) loss =
      profileRisk (L (j t)) ((countStateCompletedLaw r (q t) η n a lam).map
        countStateCenteredEmbedding_measurable.aemeasurable) loss := by
  rw [profileRisk_eq_bind _ _ _ hloss,
    ← dpCompactGaussianCountRelease_iidLaw q hq L j hj a lam hv η n r t,
    Measure.lintegral_bind (mechanismAtHistory _ t).kernel.aemeasurable hloss.aemeasurable]
  rfl

/-- The manuscript estimator retains the pilot only internally and returns
the target center plus the scaled conditional release. -/
def dpCompactTwoStageEstimator {n₁ n₂ : ℕ}
    (M : Mechanism (Option (Fin d)) T n₁)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j) (v : ℝ) (hv : 0 ≤ v)
    (η c : ℝ) (ψ : T → E m) (hψ : Measurable ψ) :
    Mechanism (Option (Fin d)) (E m) (n₁ + n₂) :=
  (adaptiveBlockMechanism M
    (dpCompactGaussianCountRelease q hq L j hj v hv η n₂)).postprocess
      (fun z => ψ z.1 + c • z.2) ((hψ.comp measurable_fst).add (measurable_const.smul measurable_snd))

theorem dpCompactTwoStageEstimator_isApproxDP {n₁ n₂ : ℕ}
    (M : Mechanism (Option (Fin d)) T n₁)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j) (v : ℝ) (hv : 0 ≤ v)
    (c : ℝ) (ψ : T → E m) (hψ : Measurable ψ)
    {ε δ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP (dpCompactTwoStageEstimator (n₂ := n₂) M q hq L j hj v hv
      (dpCalibratedEta κ ε δ) c ψ hψ) ε δ := by
  unfold dpCompactTwoStageEstimator
  apply IsApproxDP.postprocess
  apply isApproxDP_adaptiveBlockMechanism_sameBudget _ _ hM
  intro t
  exact dpCompactCountRelease_isApproxDP q hq L j hj _ hκ hκ1 hε hδ n₂ t

/-- Exact full-sample risk of the same private estimator, integrating its
completed-state profile risk over the actual pilot law. No conditional law or
sample-block independence is supplied as a hypothesis. -/
theorem dpCompactTwoStageEstimator_mechanismRisk {n₁ n₂ : ℕ}
    (M : Mechanism (Option (Fin d)) T n₁)
    (q : T → CategoricalParameter d) (hq : Measurable q)
    (L : ι → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : T → ι) (hj : Measurable j) (a lam : ℝ) (hv : 0 ≤ (1 - a) * lam)
    (η c : ℝ) (ψ : T → E m) (hψ : Measurable ψ) (r : CategoricalParameter d)
    (loss : E m → ℝ≥0∞) (hloss : Measurable loss) :
    mechanismRisk (dpCompactTwoStageEstimator (n₂ := n₂) M q hq L j hj
      ((1 - a) * lam) hv η c ψ hψ) (iidLaw (categoricalLaw r) (n₁ + n₂)) loss =
      ∫⁻ t, profileRisk (L (j t)) ((countStateCompletedLaw r (q t) η n₂ a lam).map
        countStateCenteredEmbedding_measurable.aemeasurable)
        (fun z => loss (ψ t + c • z)) ∂iidOutputLaw M (categoricalLaw r) := by
  have hread : Measurable (fun z : T × E m => ψ z.1 + c • z.2) :=
    (hψ.comp measurable_fst).add (measurable_const.smul measurable_snd)
  have he (N : Mechanism (Option (Fin d)) (E m) (n₁ + n₂)) :
      mechanismRisk N (iidLaw (categoricalLaw r) (n₁ + n₂)) loss =
        ∫⁻ y, loss y ∂iidOutputLaw N (categoricalLaw r) := by
    rw [iidOutputLaw, Measure.lintegral_bind N.kernel.aemeasurable hloss.aemeasurable]
    rfl
  have hpair : Measurable (fun z : T × E m => loss (ψ z.1 + c • z.2)) :=
    hloss.comp hread
  rw [he, dpCompactTwoStageEstimator, iidOutputLaw_postprocess_lintegral _ _ _ hread _ hloss,
    adaptiveBlockMechanism_iid_lintegral _ _ _ _ hpair]
  apply lintegral_congr
  intro t
  have ht : Measurable (fun z => loss (ψ t + c • z)) :=
    hloss.comp (measurable_const.add (measurable_const.smul measurable_id))
  rw [iidOutputLaw, Measure.lintegral_bind (mechanismAtHistory _ t).kernel.aemeasurable ht.aemeasurable]
  exact dpCompactGaussianCountRelease_mechanismRisk q hq L j hj a lam hv η n₂ r t _ ht

/-- An exact finite-chart realization of `eq:compact-finite-estimator`.
The finite family and measurable selector precede all sample sizes, and the
same pilot, radius, completion variance and original calibration appear in
the actual two-stage mechanism. This records construction, not a risk bound. -/
def DPCompactFiniteConstruction
    (q : E p → CategoricalParameter d) (ψ : E p → E m) (W : E m →L[ℝ] E m)
    (κ lam a R : ℝ) {K : Set (E p)} (u b : ℕ → ℕ) (ε δ : ℕ → ℝ)
    (pilot : (n : ℕ) → Mechanism (Option (Fin d)) K (u n))
    (Est : (n : ℕ) → Mechanism (Option (Fin d)) (E m) (u n + b n)) : Prop :=
  ∃ (s : Finset K) (L : s → ProfileKernel κ (CountChannelCentered (Option (Fin d))) (E m))
    (j : K → s) (hj : Measurable j) (c : ℝ), 0 < c ∧
    ∃ (hq : Measurable (fun t : K => q t.val)) (hψ : Measurable (fun t : K => ψ t.val))
      (hv : 0 ≤ (1 - a) * lam), ∀ n,
      Est n = dpCompactTwoStageEstimator (n₂ := b n) (pilot n) (fun t => q t.val) hq
        (fun i => dpCompactProjectedKernel (L i) W (c * (1 + R))) j hj ((1 - a) * lam) hv
        (dpCalibratedEta κ (ε n) (δ n))
        (Real.sqrt (dpSigmaSq (b n) (ε n) (δ n)) * dpBlockOutputScale a lam)
        (fun t => ψ t.val) hψ


end FormalDP
