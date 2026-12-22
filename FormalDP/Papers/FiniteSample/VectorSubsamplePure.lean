import FormalDP.Papers.FiniteSample.VectorUpper

/-! Uniform public subsampling followed by a conditionally pure-DP release.
The selected records and positions are available
to the second stage, and the pure guarantee is required for every fixed public input. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

def vectorUniformComplementIndices (k n : ℕ) (s : Fin (n.choose k)) :
    Fin (n - k) ↪ Fin n :=
  ((vectorSubsampleSubset k n s).valᶜ.orderEmbOfFin
    (by simp [Finset.card_compl, (Finset.mem_powersetCard.mp
      (vectorSubsampleSubset k n s).property).2])).toEmbedding

theorem vectorUniformComplementIndices_not_selected (k n : ℕ)
    (s : Fin (n.choose k)) (j : Fin (n - k)) :
    vectorUniformComplementIndices k n s j ∉ Set.range (vectorUniformSubsetIndices k n s) := by
  rintro ⟨i, hi⟩
  have hc : vectorUniformComplementIndices k n s j ∈ (vectorSubsampleSubset k n s).valᶜ :=
    Finset.orderEmbOfFin_mem _ _ _
  rw [← hi] at hc
  exact (Finset.mem_compl.mp hc) (Finset.orderEmbOfFin_mem _ _ _)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {k n : ℕ}

private abbrev SubsampleInput (X : Type*) (k n : ℕ) :=
  Fin (n.choose k) × Dataset X k × Dataset X (n - k)

private def selectSubsampleInput (s : Fin (n.choose k)) (S : Dataset X n) :
    SubsampleInput X k n :=
  (s, S ∘ vectorUniformSubsetIndices k n s, S ∘ vectorUniformComplementIndices k n s)

private theorem selectSubsampleInput_measurable :
    Measurable (fun a : Dataset X n × Fin (n.choose k) => selectSubsampleInput a.2 a.1) := by
  apply measurable_from_prod_countable_left
  intro s
  exact measurable_const.prodMk
    ((measurable_pi_lambda _ (fun i => measurable_pi_apply (vectorUniformSubsetIndices k n s i))).prodMk
      (measurable_pi_lambda _ (fun i => measurable_pi_apply (vectorUniformComplementIndices k n s i))))

/-- Conditional release given a seed, the selected records, and the remaining records.
The seed identifies the selected positions bijectively. -/
structure UniformSubsampleProcedure (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (k n : ℕ) where
  kernel : Kernel (Fin (n.choose k) × Dataset X k × Dataset X (n - k)) Y
  markov : IsMarkovKernel kernel

namespace UniformSubsampleProcedure

instance (Q : UniformSubsampleProcedure X Y k n) : IsMarkovKernel Q.kernel := Q.markov

/-- The mechanism on the remaining records at a fixed public input. -/
def privateMechanism (Q : UniformSubsampleProcedure X Y k n)
    (s : Fin (n.choose k)) (p : Dataset X k) : Mechanism X Y (n - k) where
  kernel := Q.kernel.comap (fun r => (s, p, r)) (by fun_prop)
  markov := inferInstance

/-- Pure DP for each possible public input. -/
def IsConditionallyPure (Q : UniformSubsampleProcedure X Y k n) (ε : ℝ) : Prop :=
  ∀ s p, IsApproxDP (Q.privateMechanism s p) ε 0

/-- Draw the uniform subset independently of the data and apply the conditional kernel. -/
def release (Q : UniformSubsampleProcedure X Y k n) (hk : k ≤ n) : Mechanism X Y n where
  kernel := averagedKernel
    (Q.kernel.comap (fun a => selectSubsampleInput a.2 a.1) selectSubsampleInput_measurable)
    (vectorUniformSubsetLaw hk)
  markov := inferInstance

private theorem release_event (Q : UniformSubsampleProcedure X Y k n) (hk : k ≤ n)
    (S : Dataset X n) {A : Set Y} (hA : MeasurableSet A) :
    (Q.release hk).kernel S A =
      ∫⁻ s, Q.kernel (selectSubsampleInput s S) A ∂vectorUniformSubsetLaw hk := by
  change averagedKernel _ _ S A = _
  rw [averagedKernel_apply, Measure.bind_apply hA (Kernel.aemeasurable _)]
  rfl

/-- A changed record is selected with probability exactly `k/n`. On the
complement the public input is fixed and the conditional pure bound applies. -/
theorem release_isApproxDP (Q : UniformSubsampleProcedure X Y k n) (hk : k ≤ n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : (k : ℝ) / n ≤ δ) (hQ : Q.IsConditionallyPure ε) :
    IsApproxDP (Q.release hk) ε δ := by
  classical
  intro S T hST A hA
  obtain ⟨i, _, hrest⟩ := hST
  let bad : Set (Fin (n.choose k)) := {s | i ∈ Set.range (vectorUniformSubsetIndices k n s)}
  have hbad : MeasurableSet bad := (Set.toFinite _).measurableSet
  let g (s : Fin (n.choose k)) := Q.kernel (selectSubsampleInput s T) A
  have hg : Measurable g := measurable_of_finite _
  have hpw (s : Fin (n.choose k)) :
      Q.kernel (selectSubsampleInput s S) A ≤
        approxDPFactor ε * g s + bad.indicator (fun _ => (1 : ℝ≥0∞)) s := by
    by_cases hs : s ∈ bad
    · rw [Set.indicator_of_mem hs]
      exact (prob_le_one (μ := Q.kernel (selectSubsampleInput s S))).trans
        (le_add_self (a := 1) (b := approxDPFactor ε * g s))
    · rw [Set.indicator_of_notMem hs, add_zero]
      have hpublic : S ∘ vectorUniformSubsetIndices k n s = T ∘ vectorUniformSubsetIndices k n s := by
        funext j
        exact hrest _ (fun h => hs ⟨j, h⟩)
      let J := vectorUniformComplementIndices k n s
      have hr : AtMostOneChange (S ∘ J) (T ∘ J) := by
        intro j l hj hl
        exact J.injective (by
          have heq (a : Fin (n - k)) (ha : (S ∘ J) a ≠ (T ∘ J) a) : J a = i := by
            by_contra h
            exact ha (hrest _ h)
          rw [heq j hj, heq l hl])
      have hc := (isApproxDP_iff_atMostOneChange (Q.privateMechanism s
        (T ∘ vectorUniformSubsetIndices k n s)) hε (show (0 : ℝ) ≤ 0 by norm_num)).mp
          (hQ s _) _ _ hr A hA
      simpa only [selectSubsampleInput, hpublic, privateMechanism, Kernel.comap_apply,
        approxDPDefect, ENNReal.ofReal_zero, add_zero, g] using hc
  rw [Q.release_event hk S hA, Q.release_event hk T hA]
  calc
    _ ≤ ∫⁻ s, approxDPFactor ε * g s + bad.indicator (fun _ => (1 : ℝ≥0∞)) s
          ∂vectorUniformSubsetLaw hk := lintegral_mono hpw
    _ = approxDPFactor ε * (∫⁻ s, g s ∂vectorUniformSubsetLaw hk) +
          vectorUniformSubsetLaw hk bad := by
      rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul _ hg, lintegral_indicator hbad,
        lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
    _ ≤ _ := by
      apply add_le_add_right
      rw [show vectorUniformSubsetLaw hk bad = (k : ℝ≥0∞) / n from
        vectorUniformSubsetLaw_measure_selected hk i]
      have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
      rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn]
      exact ENNReal.ofReal_le_ofReal hδ

/-- For the rounded-down sample size, the combined mechanism has the
specified `(ε, δ)` budget. -/
theorem release_floor_isApproxDP {δ ε : ℝ} (hn : 0 < n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (Q : UniformSubsampleProcedure X Y ⌊(n : ℝ) * δ⌋₊ n)
    (hQ : Q.IsConditionallyPure ε) :
    IsApproxDP (Q.release (by
      have hx : (n : ℝ) * δ ≤ n := mul_le_of_le_one_right (by positivity) hδ1
      exact_mod_cast (Nat.floor_le (mul_nonneg (by positivity) hδ)).trans hx)) ε δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply Q.release_isApproxDP _ hε _ hQ
  apply (div_le_iff₀ hnR).2
  simpa only [mul_comm] using Nat.floor_le (mul_nonneg hnR.le hδ)

/-- Keep the selected positions and their observed records with the output.
The seed is the index of the selected set in `vectorSubsampleSubset`. -/
def retainPublic (Q : UniformSubsampleProcedure X Y k n) :
    UniformSubsampleProcedure X ((Fin (n.choose k) × Dataset X k) × Y) k n where
  kernel := (Kernel.deterministic (fun a : SubsampleInput X k n => (a.1, a.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) ×ₖ Q.kernel
  markov := inferInstance

/-- Revealing the selected positions and values leaves the conditional pure
bound unchanged because those values are fixed in the comparison. -/
theorem retainPublic_isConditionallyPure (Q : UniformSubsampleProcedure X Y k n)
    {ε : ℝ} (hQ : Q.IsConditionallyPure ε) :
    Q.retainPublic.IsConditionallyPure ε := by
  intro s p
  let F : Y → (Fin (n.choose k) × Dataset X k) × Y := Prod.mk (s, p)
  have hF : Measurable F := by fun_prop
  have he : Q.retainPublic.privateMechanism s p = (Q.privateMechanism s p).postprocess F hF := by
    apply Mechanism.ext
    ext r A hA
    simp only [retainPublic, privateMechanism, Mechanism.postprocess, Kernel.comap_apply,
      Kernel.prod_apply' _ _ _ hA, Kernel.deterministic_apply, Kernel.map_apply' _ hF _ hA]
    exact lintegral_dirac' (s, p) (measurable_measure_prodMk_left hA)
  rw [he]
  exact (hQ s p).postprocess _ F hF

/-- The complete transcript, including the selected sample, satisfies the
advertised approximate-DP guarantee. -/
theorem retainPublic_release_isApproxDP (Q : UniformSubsampleProcedure X Y k n) (hk : k ≤ n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : (k : ℝ) / n ≤ δ) (hQ : Q.IsConditionallyPure ε) :
    IsApproxDP (Q.retainPublic.release hk) ε δ :=
  Q.retainPublic.release_isApproxDP hk hε hδ (Q.retainPublic_isConditionallyPure hQ)

/-- Replace the private records by a fixed database before applying the
conditional kernel, so that the resulting mechanism takes only the public sample. -/
def publicReference (Q : UniformSubsampleProcedure X Y k n) (hk : k ≤ n)
    (r : Dataset X (n - k)) : Mechanism X Y k where
  kernel := averagedKernel
    (Q.kernel.comap (fun a : Dataset X k × Fin (n.choose k) => (a.2, a.1, r)) (by fun_prop))
    (vectorUniformSubsetLaw hk)
  markov := inferInstance

private theorem publicReference_event (Q : UniformSubsampleProcedure X Y k n) (hk : k ≤ n)
    (r : Dataset X (n - k)) (p : Dataset X k) {A : Set Y} (hA : MeasurableSet A) :
    (Q.publicReference hk r).kernel p A =
      ∫⁻ s, Q.kernel (s, p, r) A ∂vectorUniformSubsetLaw hk := by
  change averagedKernel _ _ p A = _
  rw [averagedKernel_apply, Measure.bind_apply hA (Kernel.aemeasurable _)]
  rfl

private theorem privateMechanism_group_bound (Q : UniformSubsampleProcedure X Y k n)
    {ε : ℝ} (hε : 0 ≤ ε) (hQ : Q.IsConditionallyPure ε) (s : Fin (n.choose k))
    (p : Dataset X k) (r r₀ : Dataset X (n - k)) {A : Set Y} (hA : MeasurableSet A) :
    Q.kernel (s, p, r) A ≤ approxDPFactor ((n - k : ℕ) * ε) * Q.kernel (s, p, r₀) A := by
  have h := (hQ s p).dataset_chain_bound (Q.privateMechanism s p) hε le_rfl r r₀ A hA
  have hpow : approxDPFactor ε ^ (n - k) = approxDPFactor ((n - k : ℕ) * ε) := by
    unfold approxDPFactor
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
  simpa only [hpow, privateMechanism, Kernel.comap_apply, approxDPDefect, ENNReal.ofReal_zero,
    zero_mul, add_zero] using h

/-- Group privacy compares the actual output from all records to a randomized
function of the public sample alone, under the same iid law. -/
theorem release_iid_event_le_publicReference (Q : UniformSubsampleProcedure X Y k n)
    (hk : k ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (hQ : Q.IsConditionallyPure ε)
    (P : Measure X) [IsProbabilityMeasure P] (r₀ : Dataset X (n - k))
    {A : Set Y} (hA : MeasurableSet A) :
    ((Q.release hk).kernel ∘ₘ iidLaw P n) A ≤
      approxDPFactor ((n - k : ℕ) * ε) * ((Q.publicReference hk r₀).kernel ∘ₘ iidLaw P k) A := by
  let g (S : Dataset X n) (s : Fin (n.choose k)) :=
    Q.kernel (s, S ∘ vectorUniformSubsetIndices k n s, r₀) A
  have hg : Measurable (Function.uncurry g) := by
    refine (Q.kernel.measurable_coe hA).comp ?_
    exact (measurable_snd.prodMk
      ((measurable_fst.comp selectSubsampleInput_measurable.snd).prodMk measurable_const))
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp_rw [Q.release_event hk _ hA, Q.publicReference_event hk r₀ _ hA]
  calc
    _ ≤ ∫⁻ S, ∫⁻ s, approxDPFactor ((n - k : ℕ) * ε) * g S s ∂vectorUniformSubsetLaw hk
          ∂iidLaw P n := by
      refine lintegral_mono fun S => lintegral_mono fun s => ?_
      exact Q.privateMechanism_group_bound hε hQ s _ _ _ hA
    _ = approxDPFactor ((n - k : ℕ) * ε) *
          ∫⁻ S, ∫⁻ s, g S s ∂vectorUniformSubsetLaw hk ∂iidLaw P n := by
      simp_rw [lintegral_const_mul _ (measurable_of_finite (g _))]
      have hmg : Measurable (fun S => ∫⁻ s, g S s ∂vectorUniformSubsetLaw hk) :=
        hg.lintegral_prod_right'
      exact lintegral_const_mul _ hmg
    _ = _ := by
      congr 1
      rw [lintegral_lintegral_swap hg.aemeasurable,
        lintegral_lintegral_swap (f := fun p s => Q.kernel (s, p, r₀) A)
          ((Q.kernel.measurable_coe hA).comp (by fun_prop)).aemeasurable]
      apply lintegral_congr
      intro s
      rw [← iidLaw_vectorSubsampleIndices P (vectorUniformSubsetIndices k n s)]
      have hm : Measurable (fun p : Dataset X k => Q.kernel (s, p, r₀) A) :=
        (Q.kernel.measurable_coe hA).comp (by fun_prop)
      have hsel : Measurable (fun S : Dataset X n => S ∘ vectorUniformSubsetIndices k n s) :=
        measurable_pi_lambda _ (fun i => measurable_pi_apply (vectorUniformSubsetIndices k n s i))
      exact (lintegral_map hm hsel).symm

/-- Apply a measurable map to each record and postprocess the output, preserving
the chosen public positions and the public-then-private procedure class. -/
def transform {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    (Q : UniformSubsampleProcedure X Y k n)
    (u : X' → X) (hu : Measurable u) (v : Y → Y') (hv : Measurable v) :
    UniformSubsampleProcedure X' Y' k n where
  kernel := (Q.kernel.comap (fun a : SubsampleInput X' k n =>
    (a.1, u ∘ a.2.1, u ∘ a.2.2)) (by
      exact measurable_fst.prodMk
        ((measurable_pi_lambda _ (fun i => hu.comp ((measurable_pi_apply i).comp
          (measurable_fst.comp measurable_snd)))).prodMk
          (measurable_pi_lambda _ (fun i => hu.comp ((measurable_pi_apply i).comp
            (measurable_snd.comp measurable_snd))))))).map v
  markov := Kernel.IsMarkovKernel.map _ hv

/-- Conditioning on the transformed public records reduces to conditioning on
their fixed images in the original procedure. -/
theorem transform_isConditionallyPure {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    (Q : UniformSubsampleProcedure X Y k n)
    (u : X' → X) (hu : Measurable u) (v : Y → Y') (hv : Measurable v)
    {ε : ℝ} (hε : 0 ≤ ε) (hQ : Q.IsConditionallyPure ε) :
    (Q.transform u hu v hv).IsConditionallyPure ε := by
  intro s p
  have he : (Q.transform u hu v hv).privateMechanism s p =
      (((Q.privateMechanism s (u ∘ p)).mapRecords u hu).postprocess v hv) := by
    apply Mechanism.ext
    ext r A hA
    simp only [transform, privateMechanism, Mechanism.mapRecords, Mechanism.postprocess, Kernel.comap_apply,
      Kernel.map_apply' _ hv _ hA]
    rfl
  rw [he]
  exact ((Q.privateMechanism s (u ∘ p)).mapRecords_isApproxDP u hu hε le_rfl (hQ s _)).postprocess _ v hv

/-- Transforming the procedure amounts to transforming the input records and
its actual release with the same public selection. -/
theorem transform_release {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    (Q : UniformSubsampleProcedure X Y k n) (hk : k ≤ n)
    (u : X' → X) (hu : Measurable u) (v : Y → Y') (hv : Measurable v) :
    (Q.transform u hu v hv).release hk = ((Q.release hk).mapRecords u hu).postprocess v hv := by
  apply Mechanism.ext
  ext S A hA
  rw [release_event _ _ _ hA, Mechanism.postprocess_event _ _ hv _ hA]
  change _ = (Q.release hk).kernel (fun i => u (S i)) (v ⁻¹' A)
  rw [release_event _ _ _ (hv hA)]
  apply lintegral_congr
  intro s
  simp only [transform, Kernel.map_apply' _ hv _ hA, Kernel.comap_apply]
  rfl

/-- The procedure reporting just the selected empirical mean, with the empty
sample yielding zero. -/
def sampleMean {d : ℕ} (f : X → E d) (hf : Measurable f) :
    UniformSubsampleProcedure X (E d) k n where
  kernel := Kernel.deterministic (fun a => boundedVectorMean f k a.2.1)
    ((boundedVectorMean_measurable f hf k).comp (measurable_fst.comp measurable_snd))
  markov := inferInstance

private theorem sampleMean_release {d : ℕ} (hk : k ≤ n) (f : X → E d) (hf : Measurable f) :
    (sampleMean (k := k) (n := n) f hf).release hk = vectorUniformSubsampleRelease hk f hf := by
  apply Mechanism.ext
  change averagedKernel _ _ = averagedKernel _ _
  congr 1

/-- The sample-mean candidate is pure with every nonnegative budget when the
selected records and their positions are fixed. -/
theorem sampleMean_isConditionallyPure {d : ℕ} (f : X → E d) (hf : Measurable f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (sampleMean (k := k) (n := n) f hf).IsConditionallyPure ε := by
  intro s p
  have h :
      (sampleMean (k := k) (n := n) f hf).privateMechanism s p =
        Mechanism.deterministic (fun _ => boundedVectorMean f k p) measurable_const := by
    apply Mechanism.ext
    ext r B hB
    rfl
  rw [h]
  exact isApproxDP_constant _ ε 0 hε le_rfl

/-- The within-class upper bound for records of bounded Euclidean norm.
It holds for every selected sample size, including the empty sample. -/
theorem sampleMean_risk_le {d : ℕ} (hk : k ≤ n) (f : X → E d) (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (P : ProbabilityMeasure X) :
    mechanismRisk ((sampleMean (k := k) (n := n) f hf).release hk)
      (iidLaw (P : Measure X) n) (fun z => ENNReal.ofReal (‖z - ∫ x, f x ∂(P : Measure X)‖ ^ 2)) ≤
        ENNReal.ofReal (2 * B ^ 2 / (1 + (k : ℝ))) := by
  rw [sampleMean_release]
  apply (vectorUniformSubsampleRelease_risk_le hk f hf hB hfB (P : Measure X)).trans
  apply ENNReal.ofReal_le_ofReal
  by_cases hk0 : k = 0
  · subst k
    simp only [if_true, Nat.cast_zero, add_zero, div_one]
    nlinarith [sq_nonneg B]
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk0)
    have hp : (0 : ℝ) < k := zero_lt_one.trans_le h1
    rw [if_neg hk0, div_le_div_iff₀ hp (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr h1)]

end UniformSubsampleProcedure
end FormalDP
