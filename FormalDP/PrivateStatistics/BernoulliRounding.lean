import FormalDP.PrivateStatistics.ShiftedBinomialAffinity
import FormalDP.Privacy.ApproximateDPReconstruction
import Mathlib.Probability.Independence.Integration

/-! Independent Bernoulli rounding of private records. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Classical
open scoped ENNReal

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

private theorem measurable_bernoulliMeasure_event (B : Set Bool) :
    Measurable (fun p : Icc (0:ℝ) 1 => bernoulliMeasure true false p B) := by
  simp only [bernoulliMeasure_apply _ (Set.to_countable B).measurableSet]
  split_ifs <;> fun_prop

/-- Each reported bit is drawn independently with its record's specified
success probability. -/
def bernoulliRoundingKernel (n : ℕ) (p : X → Icc (0:ℝ) 1) (hp : Measurable p) :
    Kernel (Dataset X n) (Dataset Bool n) where
  toFun S := Measure.pi (fun i => bernoulliMeasure true false (p (S i)))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A _
    let s : Finset (Dataset Bool n) := Finset.univ.filter (fun y => y ∈ A)
    have hs : (s : Set (Dataset Bool n)) = A := by ext y; simp [s]
    simp only [← hs, ← sum_measure_singleton, Measure.pi_singleton]
    exact Finset.measurable_sum s (fun y _ => Finset.measurable_prod Finset.univ
      (fun i _ => (measurable_bernoulliMeasure_event {y i}).comp (hp.comp (measurable_pi_apply i))))

instance (p : X → Icc (0:ℝ) 1) (hp : Measurable p) :
    IsMarkovKernel (bernoulliRoundingKernel n p hp) :=
  ⟨fun _ => Measure.pi.instIsProbabilityMeasure _⟩

/-- Preprocess a raw record by Bernoulli rounding before applying a mechanism
on binary databases. -/
def bernoulliRoundedMechanism {Y : Type*} [MeasurableSpace Y] (M : Mechanism Bool Y n)
    (p : X → Icc (0:ℝ) 1) (hp : Measurable p) : Mechanism X Y n where
  kernel := M.kernel ∘ₖ bernoulliRoundingKernel n p hp
  markov := inferInstance

/-- Independent recordwise rounding preserves all nonnegative approximate
privacy budgets. -/
theorem bernoulliRoundedMechanism_isApproxDP {Y : Type*} [MeasurableSpace Y] (M : Mechanism Bool Y n)
    (p : X → Icc (0:ℝ) 1) (hp : Measurable p) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : IsApproxDP M ε δ) :
    IsApproxDP (bernoulliRoundedMechanism M p hp) ε δ := by
  intro S T hST A hA
  obtain ⟨j, hj, hsame⟩ := hST
  let Q (c : Fin n × Bool) := bernoulliMeasure true false (p (if c.2 then T c.1 else S c.1))
  haveI (c : Fin n × Bool) : IsProbabilityMeasure (Q c) := by dsimp [Q]; infer_instance
  let c : Dataset (Fin n × Bool) n := fun i => (i, false)
  let d : Dataset (Fin n × Bool) n := fun i => (i, decide (i=j))
  have hcd : Adjacent c d := ⟨j, by simp [c,d], fun i hi => by simp [c,d,hi]⟩
  have h := isApproxDP_categoricalMechanism M Q hM hε hδ c d hcd A hA
  rw [categoricalMechanism_apply_event M Q c hA, categoricalMechanism_apply_event M Q d hA] at h
  have hc : (fun i => Q (c i)) = fun i => bernoulliMeasure true false (p (S i)) := by
    funext i
    simp [Q,c]
  have hd : (fun i => Q (d i)) = fun i => bernoulliMeasure true false (p (T i)) := by
    funext i
    by_cases hi : i=j
    · simp [Q,d,hi]
    · simp [Q,d,hi,hsame i hi]
  rw [hc,hd] at h
  simpa only [bernoulliRoundedMechanism, Kernel.comp_apply' _ _ _ hA, bernoulliRoundingKernel, Kernel.coe_mk] using h

private theorem bernoulliMeasure_singleton_eq_ofReal (p : Icc (0:ℝ) 1) (b : Bool) :
    bernoulliMeasure true false p {b} = ENNReal.ofReal (if b then p.val else 1-p.val) := by
  cases b <;> simp [bernoulliMeasure_apply _ (measurableSet_singleton _), ENNReal.ofReal,
    Real.toNNReal_of_nonneg, p.property.1, sub_nonneg.mpr p.property.2] <;> rfl

private theorem integral_rounding_singleton (P : Measure X) [IsProbabilityMeasure P]
    (p : X → Icc (0:ℝ) 1) (hp : Measurable p) (q : Icc (0:ℝ) 1)
    (hmean : ∫ x, (p x).val ∂P = q.val) (b : Bool) :
    (∫⁻ x, bernoulliMeasure true false (p x) {b} ∂P) = bernoulliMeasure true false q {b} := by
  have hme : Measurable (fun x => (p x).val) := measurable_subtype_coe.comp hp
  have hi : Integrable (fun x => (p x).val) P :=
    (Integrable.of_bound hme.aestronglyMeasurable 1
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (p x).property.1]; exact (p x).property.2)))
  simp_rw [bernoulliMeasure_singleton_eq_ofReal]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    change (∫⁻ x, ENNReal.ofReal (((fun _ : X => (1:ℝ)) - (fun x => (p x).val)) x) ∂P) = _
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const _).sub hi)
      (ae_of_all _ (fun x => sub_nonneg.mpr (p x).property.2)), Pi.sub_def, integral_sub (integrable_const _) hi,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hmean]
  · simp only [if_true]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => (p x).property.1)), hmean]

/-- Independent, potentially nonidentically distributed raw records become
an exact iid Bernoulli experiment if all rounded means equal `q`. -/
theorem bernoulliRoundingKernel_product_bind (P : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] (p : X → Icc (0:ℝ) 1) (hp : Measurable p)
    (q : Icc (0:ℝ) 1) (hmean : ∀ i, ∫ x, (p x).val ∂(P i) = q.val) :
    (Measure.pi P).bind (bernoulliRoundingKernel n p hp) = bernoulliSampleLaw n q := by
  apply Measure.ext_of_singleton
  intro B
  rw [Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)]
  let f (i : Fin n) (x : X) := bernoulliMeasure true false (p x) {B i}
  have hf (i : Fin n) : Measurable (f i) := (measurable_bernoulliMeasure_event _).comp hp
  change (∫⁻ S, Measure.pi (fun i => bernoulliMeasure true false (p (S i))) {B} ∂Measure.pi P) = _
  simp only [Measure.pi_singleton, bernoulliSampleLaw, iidLaw]
  calc
    _ = ∏ i : Fin n, ∫⁻ S : Dataset X n, f i (S i) ∂(Measure.pi P) :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ (iIndepFun_pi (fun i => (hf i).aemeasurable))
        (fun i => (hf i).comp (measurable_pi_apply i))
    _ = ∏ i : Fin n, ∫⁻ x, f i x ∂(P i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (measurePreserving_eval P i).lintegral_comp (hf i)
    _ = _ := Finset.prod_congr rfl (fun i _ => integral_rounding_singleton (P i) p hp q (hmean i) (B i))

/-- The Bernoulli rounding plus calibrated shifted-count release has exact
one-site record privacy at the requested additive budget. -/
theorem roundedShiftedBinomialMechanism_isApproxDP (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (p : X → Icc (0:ℝ) 1) (hp : Measurable p) :
    IsApproxDP (bernoulliRoundedMechanism
      (shiftedBinaryCountRelease n (shiftedBinomialCeilWidth δ) (shiftedBinomialCeilWidth_pos hδ)) p hp) 0 δ := by
  have h := bernoulliRoundedMechanism_isApproxDP _ p hp (show 0 ≤ (0:ℝ) by norm_num)
    (show 0 ≤ 1/(shiftedBinomialCeilWidth δ:ℝ) by positivity)
    (shiftedBinaryCountRelease_isApproxDP n (shiftedBinomialCeilWidth δ) (shiftedBinomialCeilWidth_pos hδ))
  exact isApproxDP_mono _ h le_rfl (shiftedBinomialCeilWidth_privacy hδ)

/-- The actual rounded mechanism produces exactly the shifted-binomial law
at the shared rounded mean even for inhomogeneous raw records. -/
theorem roundedShiftedBinomialMechanism_product_law (n L : ℕ) (hL : 0 < L)
    (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (p : X → Icc (0:ℝ) 1) (hp : Measurable p)
    (q : Icc (0:ℝ) 1) (hmean : ∀ i, ∫ x, (p x).val ∂(P i) = q.val) :
    (Measure.pi P).bind (bernoulliRoundedMechanism (shiftedBinaryCountRelease n L hL) p hp).kernel =
      shiftedBinomialLaw n L hL q := by
  change ((shiftedBinaryCountRelease n L hL).kernel ∘ₖ bernoulliRoundingKernel n p hp) ∘ₘ
    Measure.pi P = _
  rw [← Measure.comp_assoc, bernoulliRoundingKernel_product_bind P p hp q hmean]
  rfl

/-- Probability of a positive rounded bit for a record in `[-1,1]`. -/
def boundedMeanRoundingProbability (x : Icc (-1:ℝ) 1) : Icc (0:ℝ) 1 :=
  ⟨1/2+x.val/4, by linarith only [x.property.1], by linarith only [x.property.2]⟩

theorem boundedMeanRoundingProbability_measurable : Measurable boundedMeanRoundingProbability := by
  apply Measurable.subtype_mk
  exact measurable_const.add (measurable_subtype_coe.div_const _)

theorem boundedMeanRoundingProbability_mean (P : Measure (Icc (-1:ℝ) 1)) [IsProbabilityMeasure P] :
    (∫ x, (boundedMeanRoundingProbability x).val ∂P) =
      1/2+(∫ x, x.val ∂P)/4 := by
  have hIntegrable : Integrable (fun x : Icc (-1:ℝ) 1 => x.val) P :=
    Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1 (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact x.property))
  change (∫ x : Icc (-1:ℝ) 1, 1/2+x.val/4 ∂P) = _
  rw [integral_add (integrable_const _) (hIntegrable.div_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_div (μ := P) 4 (fun x => x.val)]

/-- Extra rounding of a diagnostic bit keeps its success probability in the
interior uniformly over all prevalence parameters. -/
def prevalenceRoundingProbability (b : Bool) : Icc (0:ℝ) 1 :=
  ⟨1/4+(if b then 1/2 else 0), by cases b <;> norm_num, by cases b <;> norm_num⟩

theorem prevalenceRoundingProbability_measurable : Measurable prevalenceRoundingProbability :=
  measurable_of_countable _

theorem prevalenceRoundingProbability_mean (p : Icc (0:ℝ) 1) :
    (∫ b : Bool, (prevalenceRoundingProbability b).val ∂bernoulliMeasure true false p) =
      1/4+p.val/2 := by
  rw [integral_bernoulliMeasure]
  simp only [prevalenceRoundingProbability, if_true, Bool.false_eq_true, if_false, smul_eq_mul]
  ring

end FormalDP
end
