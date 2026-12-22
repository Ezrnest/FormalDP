import FormalDP.Papers.FiniteSample.VectorMean
import FormalDP.Privacy.ApproximateDPReconstruction
import Mathlib.Probability.Independence.Integration

/-! Mean-preserving randomization from the bounded cube to the sign cube in §3. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

variable {d n : ℕ}

private def vectorCubeSignProbability (x : VectorCubeRecord d) (j : Fin d) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨(1 + x.val j) / 2, by
    have h := abs_le.mp (x.property j)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩

private theorem vectorCubeSignProbability_measurable (j : Fin d) :
    Measurable (fun x : VectorCubeRecord d => vectorCubeSignProbability x j) := by
  apply Measurable.subtype_mk
  exact (measurable_const.add ((EuclideanSpace.proj j).continuous.measurable.comp
    measurable_subtype_coe)).div_const 2

/-- Independently round each coordinate to a sign with the same mean. -/
def vectorCubeRoundingKernel (d : ℕ) : Kernel (VectorCubeRecord d) (VectorSignRecord d) where
  toFun x := Measure.pi (fun j => bernoulliMeasure true false (vectorCubeSignProbability x j))
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro A _
    let s : Finset (VectorSignRecord d) := Finset.univ.filter (· ∈ A)
    have hs : (↑s : Set (VectorSignRecord d)) = A := by ext y; simp [s]
    simp only [← hs, ← sum_measure_singleton, Measure.pi_singleton]
    apply Finset.measurable_sum s
    intro y _
    apply Finset.measurable_prod Finset.univ
    intro j _
    simp only [bernoulliMeasure_apply _ (measurableSet_singleton _)]
    have h := measurable_subtype_coe.comp (vectorCubeSignProbability_measurable j)
    cases y j
    · simp only [Set.mem_singleton_iff, if_true]
      have hm := ENNReal.measurable_ofReal.comp (measurable_const (a := (1 : ℝ)).sub h)
      convert hm using 1
      ext x
      simp [unitInterval.toNNReal, unitInterval.symm, ENNReal.ofReal,
        Real.toNNReal_of_nonneg (sub_nonneg.mpr (vectorCubeSignProbability x j).property.2)]
      rfl
    · simp only [Bool.false_eq_true, Set.mem_singleton_iff, if_false, if_true]
      have hm := ENNReal.measurable_ofReal.comp h
      convert hm using 1
      ext x
      simp [unitInterval.toNNReal, ENNReal.ofReal,
        Real.toNNReal_of_nonneg (vectorCubeSignProbability x j).property.1]
      rfl

instance (d : ℕ) : IsMarkovKernel (vectorCubeRoundingKernel d) :=
  ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩

private def vectorCubeDatasetRoundingKernel (d n : ℕ) :
    Kernel (Dataset (VectorCubeRecord d) n) (Dataset (VectorSignRecord d) n) where
  toFun S := Measure.pi (fun i => vectorCubeRoundingKernel d (S i))
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro A _
    let s : Finset (Dataset (VectorSignRecord d) n) := Finset.univ.filter (· ∈ A)
    have hs : (↑s : Set (Dataset (VectorSignRecord d) n)) = A := by ext y; simp [s]
    simp only [← hs, ← sum_measure_singleton, Measure.pi_singleton]
    exact Finset.measurable_sum s (fun y _ => Finset.measurable_prod Finset.univ
      (fun i _ => ((vectorCubeRoundingKernel d).measurable_coe (measurableSet_singleton (y i))).comp
        (measurable_pi_apply i)))

instance (d n : ℕ) : IsMarkovKernel (vectorCubeDatasetRoundingKernel d n) :=
  ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩

/-- Release the output of the sign-domain mechanism on the independently rounded sample. -/
def vectorCubeRoundedMechanism (M : Mechanism (VectorSignRecord d) (E d) n) :
    Mechanism (VectorCubeRecord d) (E d) n where
  kernel := M.kernel ∘ₖ vectorCubeDatasetRoundingKernel d n
  markov := inferInstance

/-- The same recordwise randomization preserves both privacy parameters. -/
theorem vectorCubeRoundedMechanism_isApproxDP (M : Mechanism (VectorSignRecord d) (E d) n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ) :
    IsApproxDP (vectorCubeRoundedMechanism M) ε δ := by
  intro S T hST B hB
  obtain ⟨j, _, hsame⟩ := hST
  let Q (c : Fin n × Bool) := vectorCubeRoundingKernel d (if c.2 then T c.1 else S c.1)
  haveI (c : Fin n × Bool) : IsProbabilityMeasure (Q c) := by dsimp [Q]; infer_instance
  let c : Dataset (Fin n × Bool) n := fun i => (i, false)
  let t : Dataset (Fin n × Bool) n := fun i => (i, decide (i = j))
  have hct : Adjacent c t := ⟨j, by simp [c, t], fun i hi => by simp [c, t, hi]⟩
  have h := isApproxDP_categoricalMechanism M Q hM hε hδ c t hct B hB
  rw [categoricalMechanism_apply_event M Q c hB, categoricalMechanism_apply_event M Q t hB] at h
  have hc : (fun i => Q (c i)) = fun i => vectorCubeRoundingKernel d (S i) := by
    funext i
    simp [Q, c]
  have ht : (fun i => Q (t i)) = fun i => vectorCubeRoundingKernel d (T i) := by
    funext i
    by_cases hi : i = j
    · simp [Q, t, hi]
    · simp [Q, t, hi, hsame i hi]
  rw [hc, ht] at h
  simpa only [vectorCubeRoundedMechanism, Kernel.comp_apply' _ _ _ hB,
    vectorCubeDatasetRoundingKernel, Kernel.coe_mk] using h

private theorem vectorCubeDatasetRoundingKernel_iid (P : Measure (VectorCubeRecord d))
    [IsProbabilityMeasure P] :
    vectorCubeDatasetRoundingKernel d n ∘ₘ iidLaw P n =
      iidLaw (vectorCubeRoundingKernel d ∘ₘ P) n := by
  apply Measure.ext_of_singleton
  intro B
  rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)]
  let f (i : Fin n) (x : VectorCubeRecord d) := vectorCubeRoundingKernel d x {B i}
  have hf (i : Fin n) : Measurable (f i) :=
    (vectorCubeRoundingKernel d).measurable_coe (measurableSet_singleton _)
  change (∫⁻ S, (Measure.pi (fun i => vectorCubeRoundingKernel d (S i))) {B} ∂Measure.pi (fun _ => P)) =
    Measure.pi (fun _ => vectorCubeRoundingKernel d ∘ₘ P) {B}
  simp only [Measure.pi_singleton]
  calc
    _ = ∏ i : Fin n, ∫⁻ S : Dataset (VectorCubeRecord d) n, f i (S i) ∂Measure.pi (fun _ => P) :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ (iIndepFun_pi (fun i => (hf i).aemeasurable))
        (fun i => (hf i).comp (measurable_pi_apply i))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [(measurePreserving_eval (fun _ : Fin n => P) i).lintegral_comp (hf i),
        Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)]

private theorem vectorCubeRounding_mean (P : Measure (VectorCubeRecord d)) [IsProbabilityMeasure P] :
    (∫ z, vectorSignRecordValue z ∂(vectorCubeRoundingKernel d ∘ₘ P)) =
      ∫ x, x.val ∂P := by
  have hB : Integrable (fun x : VectorCubeRecord d => x.val) P :=
    Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable (Real.sqrt d)
      (Filter.Eventually.of_forall vectorCubeRecord_norm_le)
  have hQ : Integrable (vectorSignRecordValue (d := d)) (vectorCubeRoundingKernel d ∘ₘ P) :=
    Integrable.of_finite
  apply PiLp.ext
  intro j
  change (EuclideanSpace.proj j) _ = (EuclideanSpace.proj j) _
  rw [← (EuclideanSpace.proj j).integral_comp_comm hQ, ← (EuclideanSpace.proj j).integral_comp_comm hB]
  let K := vectorCubeRoundingKernel d
  let s (b : Bool) : ℝ := if b then 1 else -1
  let e : VectorSignRecord d → Bool := fun z => z j
  have he : Measurable e := measurable_pi_apply j
  change (∫ z, s (e z) ∂(K ∘ₘ P)) = ∫ x : VectorCubeRecord d, x.val j ∂P
  let k := K.map e
  have hk (x : VectorCubeRecord d) :
      k x = bernoulliMeasure true false (vectorCubeSignProbability x j) := by
    change (K.map e) x = _
    rw [Kernel.map_apply _ he]
    exact (measurePreserving_eval (fun i =>
      bernoulliMeasure true false (vectorCubeSignProbability x i)) j).map_eq
  have hk' (x : VectorCubeRecord d) :
      (K x).map e = k x := by
    exact (Kernel.map_apply K he x).symm
  have hmix : (K ∘ₘ P).map e = k ∘ₘ P := by
    ext B hB
    rw [Measure.map_apply he hB, Measure.bind_apply (he hB) (Kernel.aemeasurable _),
      Measure.bind_apply hB (Kernel.aemeasurable _)]
    apply lintegral_congr
    intro x
    rw [← hk', Measure.map_apply he hB]
  rw [← integral_map he.aemeasurable (measurable_of_finite s).aestronglyMeasurable, hmix]
  have hI : Integrable (fun p : VectorCubeRecord d × Bool => s p.2) (P ⊗ₘ k) :=
    Integrable.of_bound ((measurable_of_finite s).comp measurable_snd).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (by intro p; cases p.2 <;> norm_num [s]))
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
    (measurable_of_finite s).aestronglyMeasurable, Measure.integral_compProd hI]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  change (∫ b, s b ∂k x) = x.val j
  rw [hk, integral_bernoulliMeasure]
  simp [s, vectorCubeSignProbability]
  ring

/-- The two iid minimax experiments on the sign cube and bounded cube agree
at every nonnegative budget, including simultaneous zero budgets. -/
theorem vectorSignMinimaxRisk_eq_cube (d n : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    vectorSignMinimaxRisk d n ε δ = vectorCubeMinimaxRisk d n ε δ := by
  refine le_antisymm (vectorSignMinimaxRisk_le_cube d n hε hδ) ?_
  unfold vectorSignMinimaxRisk vectorMeanMinimaxRisk approxDPMinimaxRisk
  apply le_iInf
  intro K
  apply vectorMeanMinimaxRisk_le_release _ (vectorCubeRoundedMechanism K.val)
    (vectorCubeRoundedMechanism_isApproxDP K.val hε hδ K.property)
  intro P
  let Q : ProbabilityMeasure (VectorSignRecord d) :=
    ⟨vectorCubeRoundingKernel d ∘ₘ (P : Measure (VectorCubeRecord d)), inferInstance⟩
  have htarget := vectorCubeRounding_mean (P : Measure (VectorCubeRecord d))
  have houtput : iidOutputLaw (vectorCubeRoundedMechanism K.val) (P : Measure (VectorCubeRecord d)) =
      iidOutputLaw K.val (Q : Measure (VectorSignRecord d)) := by
    change (K.val.kernel ∘ₖ vectorCubeDatasetRoundingKernel d n) ∘ₘ iidLaw (P : Measure _) n =
      K.val.kernel ∘ₘ iidLaw (Q : Measure _) n
    rw [← Measure.comp_assoc, vectorCubeDatasetRoundingKernel_iid]
    rfl
  let q : Set.univ (α := ProbabilityMeasure (VectorSignRecord d)) := ⟨Q, Set.mem_univ _⟩
  have hq := le_iSup (fun x : Set.univ (α := ProbabilityMeasure (VectorSignRecord d)) =>
    iidQuadraticRisk (fun P : ProbabilityMeasure (VectorSignRecord d) => (P : Measure _))
      (fun P => ∫ y, vectorSignRecordValue y ∂(P : Measure _)) K.val
      (ContinuousLinearMap.id ℝ (E d)) x.val) q
  refine le_trans ?_ hq
  let a := ∫ z, vectorSignRecordValue z ∂(Q : Measure (VectorSignRecord d))
  change _ ≤ mechanismRisk K.val (iidLaw (Q : Measure (VectorSignRecord d)) n)
    (quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a)
  rw [show quadraticLoss (ContinuousLinearMap.id ℝ (E d)) a =
      (fun z => ENNReal.ofReal (‖z - a‖ ^ 2)) by
    funext z
    simp [quadraticLoss]]
  change a = _ at htarget
  rw [mechanismRisk_iidOutputLaw _ _ _ (by fun_prop),
    mechanismRisk_iidOutputLaw _ _ _ (by fun_prop), houtput, htarget]

end FormalDP
