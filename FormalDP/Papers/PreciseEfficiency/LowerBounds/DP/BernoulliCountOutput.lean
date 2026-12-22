import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.BernoulliCountLimit
import FormalDP.Papers.PreciseEfficiency.LowerBounds.DP.BernoulliCount
import FormalDP.PrivateStatistics.DPConditionalCount
import FormalDP.Probability.KernelWeakConvergence

/-!
# Actual Bernoulli output limits

Count-law limits and common conditional fibers are assembled into the
compactified output of the original mechanism. Budget-level existence
results discharge the two convergence inputs separately.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace FormalDP

/-! Assembly lemma for the *actual* Bernoulli iid output law.  The two
convergence inputs are deliberately explicit: `hinput` is the scaled count
CLT and `hfiber` is the canonical all-real fiber limit.  The count-lattice
geometry and the D = 1 TV estimate are discharged here. -/

theorem tendsto_actual_bernoulli_count_output_onePoint_of_embedded_lattice
    {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (M : ∀ n : ℕ, Mechanism Bool Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → (Fin d → ℝ)) (hf : ∀ n, Measurable (f n))
    (u : ℕ → ℕ) (hu : StrictMono u)
    (hγne : ∀ n, dpGamma (ε (u n)) (δ (u n)) ≠ 0)
    (p : ℕ → Set.Ioo (0 : ℝ) 1)
    (Q : ProbabilityMeasure ℝ)
    (hinput : Tendsto
      (fun n =>
        (ProbabilityMeasure.map
          (⟨iidCountLaw (dpBernoulliProbability (p (u n))) (u n), by
            infer_instance⟩ :
            ProbabilityMeasure (DatasetCountProfile Bool (u n)))
          ((measurable_of_countable
            (dpBernoulliScaledCount p₀.val
              (fun m => dpGamma (ε m) (δ m)) (u n))) :
            Measurable (dpBernoulliScaledCount p₀.val
              (fun m => dpGamma (ε m) (δ m)) (u n))).aemeasurable)) atTop (𝓝 Q))
    (L : Kernel ℝ (OnePoint (Fin d → ℝ))) [IsMarkovKernel L]
    (hfiber : ∀ x, Tendsto
      (fun n =>
        (onePointMap
          ⟨(M (u n)).countReadoutChannel (f (u n)) (hf (u n))
              (dpBernoulliCanonicalCount p₀
                (fun m => dpTau m (ε m) (δ m)) x (u n)), by
            infer_instance⟩)) atTop
      (𝓝 (⟨L x, inferInstance⟩ : ProbabilityMeasure
        (OnePoint (Fin d → ℝ))))) :
    Tendsto
      (fun n =>
        onePointMap
          ⟨((M (u n)).postprocess (f (u n)) (hf (u n))).kernel ∘ₘ
            iidLaw (dpBernoulliProbability (p (u n))) (u n), by
              infer_instance⟩)
      atTop (𝓝 (kernelOutputProbabilityMeasure L Q)) := by
  let e : ∀ n, DatasetCountProfile Bool (u n) → ℝ := fun n c =>
    dpBernoulliScaledCount p₀.val
      (fun m => dpGamma (ε m) (δ m)) (u n) c
  let K : ∀ n, Kernel (DatasetCountProfile Bool (u n))
      (OnePoint (Fin d → ℝ)) := fun n =>
    ((M (u n)).countReadoutChannel (f (u n)) (hf (u n))).map
      (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
  letI (n : ℕ) : IsMarkovKernel (K n) := by
    dsimp [K]
    exact Kernel.IsMarkovKernel.map _ OnePoint.continuous_coe.measurable
  let P : ∀ n, ProbabilityMeasure (DatasetCountProfile Bool (u n)) := fun n =>
    ⟨iidCountLaw (dpBernoulliProbability (p (u n))) (u n), by
      infer_instance⟩
  let a : ∀ n, ℝ → DatasetCountProfile Bool (u n) := fun n x =>
    dpBernoulliCanonicalCount p₀ (fun m => dpTau m (ε m) (δ m)) x (u n)
  have he : ∀ n, MeasurableEmbedding (e n) := by
    intro n
    dsimp [e]
    exact dpBernoulliScaledCount_measurableEmbedding p₀.val
      (dpGamma (ε (u n)) (δ (u n))) (hγne n) (u n)
  have hP : Tendsto
      (fun n => (P n).map (he n).measurable.aemeasurable) atTop (𝓝 Q) := by
    simpa [P, e, he] using hinput
  have ha : ∀ x, Tendsto (fun n => e n (a n x)) atTop (𝓝 x) := by
    intro x
    have hstate := dpBernoulliCanonicalCount_state_tendsto p₀ ε δ hε hδ
      hγ0 hτ x
    have hsub := hstate.comp hu.tendsto_atTop
    simpa [e, a, Function.comp_def] using hsub
  let m : MetricSpace (OnePoint (Fin d → ℝ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Fin d → ℝ))
  let htop : (inferInstance : TopologicalSpace (OnePoint (Fin d → ℝ))) =
      @UniformSpace.toTopologicalSpace (OnePoint (Fin d → ℝ))
        (@PseudoMetricSpace.toUniformSpace (OnePoint (Fin d → ℝ)) m.toPseudoMetricSpace) := by
    rfl
  letI : MetricSpace (OnePoint (Fin d → ℝ)) := m.replaceTopology htop
  have htv : ∀ n c c',
      (probabilityTV (K n c) (K n c')).toReal ≤
        dist (e n c) (e n c') := by
    intro n c c'
    let R := (M (u n)).countReadoutChannel (f (u n)) (hf (u n))
    letI : IsProbabilityMeasure (R c) := by infer_instance
    letI : IsProbabilityMeasure (R c') := by infer_instance
    letI : IsProbabilityMeasure ((R c).map
        (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))) :=
      Measure.isProbabilityMeasure_map OnePoint.continuous_coe.measurable.aemeasurable
    letI : IsProbabilityMeasure ((R c').map
        (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))) :=
      Measure.isProbabilityMeasure_map OnePoint.continuous_coe.measurable.aemeasurable
    have hmap : probabilityTV (K n c) (K n c') ≤
        probabilityTV (R c) (R c') := by
      have hmap' := probabilityTV_map_le (R c) (R c')
        (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ)))
        OnePoint.continuous_coe.measurable
      simpa only [K, Kernel.map_apply _ OnePoint.continuous_coe.measurable] using hmap'
    have hfinite : (probabilityTV (R c) (R c')) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (probabilityTV_le_one (R c) (R c'))
    have hreal : (probabilityTV (K n c) (K n c')).toReal ≤
        (probabilityTV (R c) (R c')).toReal :=
      ENNReal.toReal_mono hfinite hmap
    have hbase := (M (u n)).countReadoutChannel_probabilityTV_toReal_le_scaled_distance
      (p₀ := p₀.val) (f (u n)) (hf (u n)) (hM (u n)) (hε (u n)) (hδ (u n)) c c'
    have hbase' : (probabilityTV (R c) (R c')).toReal ≤
        |e n c - e n c'| := by
      convert hbase using 1;
        simp [e, dpGamma_eq, dpBernoulliScaledCount]
    calc
      (probabilityTV (K n c) (K n c')).toReal ≤
          (probabilityTV (R c) (R c')).toReal := hreal
      _ ≤ |e n c - e n c'| := hbase'
      _ = dist (e n c) (e n c') := by rw [Real.dist_eq]
  have hfiber' : ∀ x, Tendsto
      (fun n => (⟨K n (a n x), inferInstance⟩ :
        ProbabilityMeasure (OnePoint (Fin d → ℝ)))) atTop
        (@nhds (ProbabilityMeasure (OnePoint (Fin d → ℝ)))
          ProbabilityMeasure.instTopologicalSpace
          (⟨L x, inferInstance⟩ : ProbabilityMeasure
            (OnePoint (Fin d → ℝ)))) := by
    intro x
    have heq : ∀ n,
        (⟨K n (a n x), inferInstance⟩ : ProbabilityMeasure
          (OnePoint (Fin d → ℝ))) =
          onePointMap
            ⟨(M (u n)).countReadoutChannel (f (u n)) (hf (u n))
                (a n x), by infer_instance⟩ := by
      intro n
      apply Subtype.ext
      dsimp [K]
      have hf' : Measurable (fun z : Fin d → ℝ =>
          (z : OnePoint (Fin d → ℝ))) := OnePoint.continuous_coe.measurable
      rw [Kernel.map_apply _ hf']
      rfl
    exact (hfiber x).congr' (Eventually.of_forall (fun n => (heq n).symm))
  have hmix := kernelOutputProbabilityMeasure_tendsto_of_embedded_lattice
    e he K P Q hP L a ha 1 (by
      intro n c c'
      simpa using htv n c c') hfiber'
  have hactual : ∀ n,
      kernelOutputProbabilityMeasure (K n) (P n) =
        onePointMap
          ⟨((M (u n)).postprocess (f (u n)) (hf (u n))).kernel ∘ₘ
            iidLaw (dpBernoulliProbability (p (u n))) (u n), by
              infer_instance⟩ := by
    intro n
    apply Subtype.ext
    change ((M (u n)).countReadoutChannel (f (u n)) (hf (u n))).map
        (fun z : Fin d → ℝ => (z : OnePoint (Fin d → ℝ))) ∘ₘ
          iidCountLaw (dpBernoulliProbability (p (u n))) (u n) = _
    simpa [P, K, onePointMap] using
      compactified_countReadoutChannel_iidLaw (M := M (u n))
        (f := f (u n)) (hf := hf (u n))
        (dpBernoulliProbability (p (u n)))
  apply hmix.congr'
  exact Eventually.of_forall hactual

/-! Identity-readout specialization: this is the original mechanism output
law, rather than an arbitrary measurable postprocessing. -/

theorem tendsto_actual_bernoulli_iid_output_onePoint_of_embedded_lattice
    {d : ℕ} (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0))
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    (M : ∀ n : ℕ, Mechanism Bool (Fin d → ℝ) n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (u : ℕ → ℕ) (hu : StrictMono u)
    (hγne : ∀ n, dpGamma (ε (u n)) (δ (u n)) ≠ 0)
    (p : ℕ → Set.Ioo (0 : ℝ) 1)
    (Q : ProbabilityMeasure ℝ)
    (hinput : Tendsto
      (fun n =>
        (ProbabilityMeasure.map
          (⟨iidCountLaw (dpBernoulliProbability (p (u n))) (u n), by
            infer_instance⟩ :
            ProbabilityMeasure (DatasetCountProfile Bool (u n)))
          ((measurable_of_countable
            (dpBernoulliScaledCount p₀.val
              (fun m => dpGamma (ε m) (δ m)) (u n))) :
            Measurable (dpBernoulliScaledCount p₀.val
              (fun m => dpGamma (ε m) (δ m)) (u n))).aemeasurable))
      atTop (𝓝 Q))
    (L : Kernel ℝ (OnePoint (Fin d → ℝ))) [IsMarkovKernel L]
    (hfiber : ∀ x, Tendsto
      (fun n =>
        onePointMap
          ⟨(M (u n)).countReadoutChannel (fun z : Fin d → ℝ => z) measurable_id
              (dpBernoulliCanonicalCount p₀
                (fun m => dpTau m (ε m) (δ m)) x (u n)), by
            infer_instance⟩)
      atTop
      (@nhds (ProbabilityMeasure (OnePoint (Fin d → ℝ)))
        ProbabilityMeasure.instTopologicalSpace
        (⟨L x, inferInstance⟩ : ProbabilityMeasure
          (OnePoint (Fin d → ℝ))))) :
    Tendsto
      (fun n =>
        onePointMap
          ⟨(M (u n)).kernel ∘ₘ
            iidLaw (dpBernoulliProbability (p (u n))) (u n), by
              infer_instance⟩)
      atTop (𝓝 (kernelOutputProbabilityMeasure L Q)) := by
  simpa [Mechanism.postprocess_id] using
    (tendsto_actual_bernoulli_count_output_onePoint_of_embedded_lattice
      (p₀ := p₀) (ε := ε) (δ := δ) hε hδ hγ0 hτ M hM
      (f := fun _ => id) (hf := fun _ => measurable_id)
      u hu hγne p Q hinput L hfiber)


set_option maxHeartbeats 1200000 in
/-- Under the original DP budget limits, one preselected sample subsequence
admits a refinement and one common compactified profile kernel that work for
all convergent Bernoulli local-alternative sequences. -/
theorem exists_dpBernoulli_actual_iid_output_profile_subseq_of_preselected
    {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (p₀ : Set.Ioo (0 : ℝ) 1) (ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hτ : Tendsto (fun n => dpTau n (ε n) (δ n)) atTop atTop)
    {κ : ℝ}
    (hκ : Tendsto (fun n => dpKappa (ε n) (δ n)) atTop (𝓝 κ))
    {lambda_lim : ℝ}
    (hlambda : Tendsto (fun n : ℕ => dpLambda n (ε n) (δ n)) atTop
      (𝓝 lambda_lim))
    (v : ℕ → ℕ) (hv : StrictMono v)
    (M : ∀ n : ℕ, Mechanism Bool Y n)
    (hM : ∀ n, IsApproxDP (M n) (ε n) (δ n))
    (f : ℕ → Y → (Fin d → ℝ)) (hf : ∀ n, Measurable (f n)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∃ K : ProfileKernel κ ℝ (OnePoint (Fin d → ℝ)),
        ∀ (h : ℕ → ℝ) (h_lim : ℝ), Tendsto h atTop (𝓝 h_lim) →
          Tendsto
            (fun n => onePointMap
              ⟨((M (v (u n))).postprocess (f (v (u n))) (hf (v (u n)))).kernel ∘ₘ
                iidLaw (dpBernoulliProbability
                  (bernoulliLocalProbabilityTotal p₀ p₀.property
                    (fun k => Real.sqrt (dpSigmaSq k (ε k) (δ k))) h (v (u n))))
                  (v (u n)), by infer_instance⟩)
            atTop (𝓝 (kernelOutputProbabilityMeasure K.kernel
              (⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
                ⟨lambda_lim * (p₀.val * (1 - p₀.val)), by
                  exact mul_nonneg (dpLambda_tendsto_limit_nonneg ε δ hlambda)
                    (mul_nonneg p₀.property.1.le (sub_nonneg.mpr p₀.property.2.le))⟩,
                inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  have hlambda0 : 0 ≤ lambda_lim :=
    dpLambda_tendsto_limit_nonneg ε δ hlambda
  have hγ0 : Tendsto (fun n => dpGamma (ε n) (δ n)) atTop (𝓝 0) := by
    apply tendsto_nonneg_of_nat_mul_sq_tendsto_finite
      (fun n => dpGamma (ε n) (δ n))
      (fun n => dpGamma_nonneg (hε n) (hδ n))
    simpa [dpLambda] using hlambda
  have hγpos : ∀ᶠ n in atTop, 0 < dpGamma (ε n) (δ n) :=
    dpGamma_eventually_pos_of_dpTau_tendsto_atTop ε δ hε hδ hτ
  obtain ⟨u₀, hu₀, K, hK⟩ :=
    exists_bernoulli_conditional_profile_kernel_all_along
      p₀ ε δ hε hδ hγ0 hτ hκ
      (D := Set.range (fun q : ℚ => (q : ℝ)))
      (Set.countable_range (fun q : ℚ => (q : ℝ))) Rat.denseRange_cast
      M hM f hf v hv
  have hγvu₀ : ∀ᶠ n in atTop,
      0 < dpGamma (ε (v (u₀ n))) (δ (v (u₀ n))) :=
    (hv.comp hu₀).tendsto_atTop.eventually hγpos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hγvu₀
  let w : ℕ → ℕ := fun n => n + N
  have hw : StrictMono w := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [w]
    omega
  let u : ℕ → ℕ := u₀ ∘ w
  have hu : StrictMono u := hu₀.comp hw
  let s : ℕ → ℕ := v ∘ u
  have hs : StrictMono s := hv.comp hu
  have hγne : ∀ n, dpGamma (ε (s n)) (δ (s n)) ≠ 0 := by
    intro n
    apply ne_of_gt
    exact hN (n + N) (by omega)
  have hKshift : ∀ x : ℝ, Tendsto
      ((fun n => conditionalCountLaw M f hf
        (fun x => dpBernoulliCanonicalCount p₀
          (fun m => dpTau m (ε m) (δ m)) x) x n) ∘ s)
      atTop (𝓝 (⟨K.kernel x, inferInstance⟩ :
        ProbabilityMeasure (OnePoint (Fin d → ℝ)))) := by
    intro x
    have hshift := (hK x).comp hw.tendsto_atTop
    simpa [u, s, w, Function.comp_def] using hshift
  refine ⟨u, hu, K, ?_⟩
  intro h h_lim hh
  let p : ℕ → Set.Ioo (0 : ℝ) 1 := fun m =>
    bernoulliLocalProbabilityTotal p₀ p₀.property
      (fun k => Real.sqrt (dpSigmaSq k (ε k) (δ k))) h m
  let γ : ℕ → ℝ := fun m => dpGamma (ε m) (δ m)
  let Q : ProbabilityMeasure ℝ :=
    ⟨gaussianReal (Real.sqrt (1 + lambda_lim) * h_lim)
      ⟨lambda_lim * (p₀.val * (1 - p₀.val)), by
        exact mul_nonneg hlambda0
          (mul_nonneg p₀.property.1.le (sub_nonneg.mpr p₀.property.2.le))⟩,
      inferInstance⟩
  have hclt := dpBernoulliBoolScaledCountLaw_tendsto_gaussian
    p₀.val p₀.property h h_lim ε δ hh hε hδ hτ hlambda
  have hcltQ : Tendsto
      (fun n => bernoulliBoolScaledCountLaw p γ p₀.val n) atTop (𝓝 Q) := by
    simpa [p, γ, Q] using hclt
  let e : ∀ n, DatasetCountProfile Bool (s n) → ℝ := fun n c =>
    dpBernoulliScaledCount p₀.val γ (s n) c
  have he : ∀ n, MeasurableEmbedding (e n) := by
    intro n
    dsimp [e]
    exact dpBernoulliScaledCount_measurableEmbedding p₀.val
      (γ (s n)) (hγne n) (s n)
  have hinput : Tendsto
      (fun n =>
        (ProbabilityMeasure.map
          (⟨iidCountLaw (dpBernoulliProbability (p (s n))) (s n), by
            infer_instance⟩ : ProbabilityMeasure (DatasetCountProfile Bool (s n)))
          (he n).measurable.aemeasurable)) atTop (𝓝 Q) := by
    have hsub := hcltQ.comp hs.tendsto_atTop
    apply hsub.congr'
    filter_upwards [] with n
    apply Subtype.ext
    have heq := bernoulliBoolScaledCountLaw_eq_iidCountLaw_map_apply
      p γ p₀.val (s n)
    simpa [p, γ] using heq
  have hmix :=
    tendsto_actual_bernoulli_count_output_onePoint_of_embedded_lattice
      p₀ ε δ hε hδ hγ0 hτ M hM f hf s hs hγne p Q hinput
      K.kernel hKshift
  convert hmix using 1
  · funext n
    simp [p, s, Function.comp_def]
    rfl

end FormalDP
