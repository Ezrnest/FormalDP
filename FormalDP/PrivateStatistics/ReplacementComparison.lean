import FormalDP.Probability.IID
import FormalDP.Probability.Kernels
import FormalDP.Privacy.RecordContraction

/-! One-record replacement decouples the old record from the updated sample. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace FormalDP

/-- Refreshing an independent coordinate from its own marginal preserves
the product law and decouples the old coordinate. -/
theorem piLaw_replace_measurePreserving {X : Type*} [MeasurableSpace X]
    {n : ℕ} (P : Fin n → Measure X) [∀ j, IsProbabilityMeasure (P j)] (i : Fin n) :
    MeasurePreserving (fun z : Dataset X n × X => (z.1 i, Function.update z.1 i z.2))
      ((Measure.pi P).prod (P i)) ((P i).prod (Measure.pi P)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let V := Measure.pi (fun j : Fin n => P (i.succAbove j))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
    have he : MeasurePreserving e (Measure.pi P) ((P i).prod V) :=
      measurePreserving_piFinSuccAbove P i
    have h₁ := he.prod (MeasurePreserving.id (P i))
    have h₂ := measurePreserving_prodAssoc (P i) V (P i)
    have h₃ := (MeasurePreserving.id (P i)).prod
      (Measure.measurePreserving_swap (μ := V) (ν := P i))
    have h₄ := (MeasurePreserving.id (P i)).prod (he.symm e)
    have h := h₄.comp (h₃.comp (h₂.comp h₁))
    convert h using 1
    funext z
    change (z.1 i, Function.update z.1 i z.2) =
      ((e z.1).1, e.symm (z.2, (e z.1).2))
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]


/-- For an iid sample and an independent identically distributed fresh
record, the removed record is independent of the new sample, which is iid
with the same law. -/
theorem iidLaw_replace_measurePreserving {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun z : Dataset X n × X => (z.1 i, Function.update z.1 i z.2))
      ((iidLaw P n).prod P) (P.prod (iidLaw P n)) :=
  piLaw_replace_measurePreserving (fun _ : Fin n => P) i


section FreshKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

private theorem datasetUpdate_measurable (i : Fin n) :
    Measurable (fun z : Dataset X n × X => Function.update z.1 i z.2) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · subst j
    simpa using (measurable_snd : Measurable (fun z : Dataset X n × X => z.2))
  · have hm : Measurable (fun z : Dataset X n × X => z.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    simpa only [Function.update_of_ne h] using hm

/-- Conditionally replace one record by an independent fresh one from P and
apply the original estimator. The replaced value is integrated out. -/
def iidFreshReplacementKernel (M : Mechanism X Y n) (P : Measure X) (i : Fin n) :
    Kernel (Dataset X n) Y :=
  averagedKernel (M.kernel.comap (fun z : Dataset X n × X => Function.update z.1 i z.2)
    (datasetUpdate_measurable i)) P

instance iidFreshReplacementKernel_markov (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) :
    IsMarkovKernel (iidFreshReplacementKernel M P i) := by
  unfold iidFreshReplacementKernel
  infer_instance

/-- Output event probabilities for actual independent replacement. -/
theorem iidFreshReplacementKernel_event (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) (S : Dataset X n) (A : Set Y) (hA : MeasurableSet A) :
    iidFreshReplacementKernel M P i S A = ∫⁻ x, M.kernel (Function.update S i x) A ∂P := by
  rw [iidFreshReplacementKernel, averagedKernel_apply, Measure.bind_apply hA (Kernel.aemeasurable _)]
  rfl

/-- Refreshing one independent record from its own marginal decouples
the old record from the output and preserves the output distribution. -/
theorem piFreshReplacementKernel_removed_prod (M : Mechanism X Y n)
    (P : Fin n → Measure X) [∀ j, IsProbabilityMeasure (P j)] (i : Fin n) :
    ((Measure.pi P) ⊗ₘ iidFreshReplacementKernel M (P i) i).map
      (fun z : Dataset X n × Y => (z.1 i, z.2)) = (P i).prod (M.kernel ∘ₘ Measure.pi P) := by
  ext A hA
  let f : Dataset X n × Y → X × Y := fun z => (z.1 i, z.2)
  have hf : Measurable f := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  let g : X × Dataset X n → ℝ≥0∞ := fun z => M.kernel z.2 ((Prod.mk z.1) ⁻¹' A)
  have hg : Measurable g := by
    let L : Kernel (X × Dataset X n) Y := M.kernel.comap Prod.snd measurable_snd
    let t : (X × Dataset X n) × Y → X × Y := fun z => (z.1.1, z.2)
    have ht : Measurable t := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact Kernel.measurable_kernel_prodMk_left (κ := L) (ht hA)
  let r : Dataset X n × X → X × Dataset X n := fun z => (z.1 i, Function.update z.1 i z.2)
  have hr : MeasurePreserving r ((Measure.pi P).prod (P i)) ((P i).prod (Measure.pi P)) :=
    piLaw_replace_measurePreserving P i
  change (((Measure.pi P) ⊗ₘ iidFreshReplacementKernel M (P i) i).map f) A = _
  rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA)]
  have hsec (S : Dataset X n) : (Prod.mk S) ⁻¹' (f ⁻¹' A) = (Prod.mk (S i)) ⁻¹' A := rfl
  simp_rw [hsec, iidFreshReplacementKernel_event M (P i) i _ _ (measurable_prodMk_left hA)]
  change (∫⁻ S, ∫⁻ x, g (r (S, x)) ∂P i ∂Measure.pi P) = (P i).prod (M.kernel ∘ₘ Measure.pi P) A
  have hrg : Measurable (fun z : Dataset X n × X => g (r z)) := hg.comp hr.measurable
  rw [← lintegral_prod (fun z : Dataset X n × X => g (r z)) hrg.aemeasurable,
    ← lintegral_map hg hr.measurable, hr.map_eq,
    lintegral_prod _ hg.aemeasurable, Measure.prod_apply hA]
  apply lintegral_congr
  intro x
  rw [Measure.bind_apply (measurable_prodMk_left hA) (Kernel.aemeasurable _)]

/-- Under independent replacement, the removed record and the private output
are independent, and the output has the original iid law. -/
theorem iidFreshReplacementKernel_removed_prod (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) :
    ((iidLaw P n) ⊗ₘ iidFreshReplacementKernel M P i).map
      (fun z : Dataset X n × Y => (z.1 i, z.2)) = P.prod (M.kernel ∘ₘ iidLaw P n) :=
  piFreshReplacementKernel_removed_prod M (fun _ : Fin n => P) i

/-- The original and replaced laws satisfy both conditional privacy
comparisons with the same one-record budget. -/
theorem iidFreshReplacementKernel_conditional_privacy (M : Mechanism X Y n) (P : Measure X)
    [IsProbabilityMeasure P] (i : Fin n) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : IsApproxDP M ε δ) (S : Dataset X n)
    (A : Set Y) (hA : MeasurableSet A) :
    M.kernel S A ≤ approxDPFactor ε * iidFreshReplacementKernel M P i S A + approxDPDefect δ ∧
      iidFreshReplacementKernel M P i S A ≤ approxDPFactor ε * M.kernel S A + approxDPDefect δ := by
  have hDP := (isApproxDP_iff_atMostOneChange M hε hδ).1 hM
  have hOne (x : X) : AtMostOneChange S (Function.update S i x) := by
    intro j k hj hk
    have hj' : j = i := by
      by_contra h
      exact hj (Function.update_of_ne h x S).symm
    have hk' : k = i := by
      by_contra h
      exact hk (Function.update_of_ne h x S).symm
    exact hj'.trans hk'.symm
  have hRev (x : X) : AtMostOneChange (Function.update S i x) S :=
    fun j k hj hk => hOne x j k (Ne.symm hj) (Ne.symm hk)
  have hE : Measurable (fun x => M.kernel (Function.update S i x) A) :=
    (M.kernel.measurable_coe hA).comp ((datasetUpdate_measurable i).comp measurable_prodMk_left)
  rw [iidFreshReplacementKernel_event M P i S A hA]
  constructor
  · have h := lintegral_mono (μ := P) (fun x =>
      hDP S (Function.update S i x) (hOne x) A hA)
    rw [lintegral_add_left (measurable_const.fun_mul hE), lintegral_const_mul _ hE] at h
    simpa [lintegral_const, measure_univ] using h
  · have h := lintegral_mono (μ := P) (fun x =>
      hDP (Function.update S i x) S (hRev x) A hA)
    simpa [lintegral_const, measure_univ] using h

end FreshKernel


section ParameterizedReplacement

variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T] {n : ℕ}

/-- The fresh-record law may vary measurably with a latent parameter. -/
def iidFreshReplacementOnParameter (M : Mechanism X Y n) (P : Kernel T X) (i : Fin n) :
    Kernel (T × Dataset X n) Y :=
  let π := P.comap Prod.fst measurable_fst
  let O : Kernel ((T × Dataset X n) × X) Y :=
    M.kernel.comap (fun z : (T × Dataset X n) × X => Function.update z.1.2 i z.2)
    ((datasetUpdate_measurable i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  (π ⊗ₖ O).map Prod.snd

instance iidFreshReplacementOnParameter_markov (M : Mechanism X Y n) (P : Kernel T X)
    [IsMarkovKernel P] (i : Fin n) : IsMarkovKernel (iidFreshReplacementOnParameter M P i) := by
  unfold iidFreshReplacementOnParameter
  exact Kernel.IsMarkovKernel.map _ measurable_snd

/-- Fixing the parameter recovers the independent replacement kernel. -/
theorem iidFreshReplacementOnParameter_apply (M : Mechanism X Y n) (P : Kernel T X)
    [IsMarkovKernel P] (i : Fin n) (t : T) (S : Dataset X n) :
    iidFreshReplacementOnParameter M P i (t, S) = iidFreshReplacementKernel M (P t) i S := by
  let π : Kernel (T × Dataset X n) X := P.comap Prod.fst measurable_fst
  let O : Kernel ((T × Dataset X n) × X) Y :=
    M.kernel.comap (fun z : (T × Dataset X n) × X => Function.update z.1.2 i z.2)
    ((datasetUpdate_measurable i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  ext A hA
  change ((π ⊗ₖ O).map Prod.snd) (t, S) A = _
  rw [Kernel.map_apply' _ measurable_snd _ hA, Kernel.compProd_apply (measurable_snd hA),
    iidFreshReplacementKernel_event M (P t) i S A hA]
  rfl

end ParameterizedReplacement

/-- After refreshing an independent latent coordinate, the retained old
coordinate is independent of the other latent variables and the new output.
Their joint law is unchanged after discarding the refreshed coordinate. -/
theorem latentRefresh_joint_output {B T Y : Type*}
    [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace Y]
    (μ : Measure B) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (K : Kernel (B × T) Y) [IsMarkovKernel K] :
    ((μ.prod ν) ⊗ₘ (averagedKernel K ν).comap Prod.fst measurable_fst).map
        (fun z : (B × T) × Y => ((z.1.1, z.2), z.1.2)) =
      (μ ⊗ₘ averagedKernel K ν).prod ν := by
  let L := averagedKernel K ν
  let e := fun z : (B × T) × Y => ((z.1.1, z.2), z.1.2)
  have he : Measurable e := by dsimp [e]; fun_prop
  ext A hA
  let f : (B × Y) × T → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA (μ := ((μ.prod ν) ⊗ₘ
    L.comap Prod.fst measurable_fst).map e),
    ← lintegral_indicator_one hA (μ := (μ ⊗ₘ L).prod ν)]
  change (∫⁻ w, f w ∂(((μ.prod ν) ⊗ₘ L.comap Prod.fst measurable_fst).map e)) = _
  rw [lintegral_map hf he]
  change (∫⁻ w, (f ∘ e) w ∂((μ.prod ν) ⊗ₘ L.comap Prod.fst measurable_fst)) =
    ∫⁻ w, f w ∂((μ ⊗ₘ L).prod ν)
  rw [Measure.lintegral_compProd (hf.comp he), lintegral_prod_symm _ hf.aemeasurable]
  let K' : Kernel (B × T) Y := L.comap Prod.fst measurable_fst
  have hg : Measurable (fun w : B × T => ∫⁻ y, f ((w.1, y), w.2) ∂L w.1) :=
    (hf.comp he).lintegral_kernel_prod_right' (κ := K')
  change (∫⁻ w : B × T, (∫⁻ y, f ((w.1, y), w.2) ∂L w.1) ∂(μ.prod ν)) = _
  rw [lintegral_prod_symm _ hg.aemeasurable]
  apply lintegral_congr
  intro t
  exact (Measure.lintegral_compProd
    (hf.comp (measurable_id.prodMk measurable_const) : Measurable (fun z : B × Y => f (z, t)))).symm

/-- The fresh-output joint marginal equals the original joint marginal
with the latent coordinate removed. This retains the auxiliary variable
alongside the output. -/
theorem latentRefresh_output_marginal {B T Y : Type*}
    [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace Y]
    (μ : Measure B) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (K : Kernel (B × T) Y) [IsMarkovKernel K] :
    ((μ.prod ν) ⊗ₘ K).map (fun z : (B × T) × Y => (z.1.1, z.2)) =
      μ ⊗ₘ averagedKernel K ν := by
  let L := averagedKernel K ν
  let e := fun z : (B × T) × Y => (z.1.1, z.2)
  have he : Measurable e := by dsimp [e]; fun_prop
  ext A hA
  let f : B × Y → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA (μ := ((μ.prod ν) ⊗ₘ K).map e),
    ← lintegral_indicator_one hA (μ := μ ⊗ₘ L)]
  change (∫⁻ w, f w ∂(((μ.prod ν) ⊗ₘ K).map e)) = _
  rw [lintegral_map hf he]
  change (∫⁻ w, (f ∘ e) w ∂((μ.prod ν) ⊗ₘ K)) = ∫⁻ w, f w ∂(μ ⊗ₘ L)
  rw [Measure.lintegral_compProd (hf.comp he), Measure.lintegral_compProd hf]
  have hg : Measurable (fun w : B × T => ∫⁻ y, f (w.1, y) ∂K w) :=
    (hf.comp he).lintegral_kernel_prod_right' (κ := K)
  change (∫⁻ w : B × T, (∫⁻ y, f (w.1, y) ∂K w) ∂(μ.prod ν)) = _
  rw [lintegral_prod _ hg.aemeasurable]
  apply lintegral_congr
  intro b
  rw [show L b = _ from averagedKernel_apply K ν b]
  have hb : Measurable (fun y : Y => f (b, y)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hb.aemeasurable]
  rfl

section GroupReplacement

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Keep records outside `I` and draw the records in `I` from the second dataset. -/
def datasetOverwrite (I : Finset (Fin n)) (S T : Dataset X n) : Dataset X n :=
  fun i => if i ∈ I then T i else S i

private theorem datasetOverwrite_measurable (I : Finset (Fin n)) :
    Measurable (fun z : Dataset X n × Dataset X n => datasetOverwrite I z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ I
  · have hm : Measurable (fun z : Dataset X n × Dataset X n => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    simpa only [datasetOverwrite, ite_eq_left hi] using hm
  · have hm : Measurable (fun z : Dataset X n × Dataset X n => z.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    simpa only [datasetOverwrite, ite_eq_right hi] using hm

omit [MeasurableSpace X] in
/-- Replacing a specified group changes at most the size of that group. -/
theorem datasetChangeCount_overwrite_le (I : Finset (Fin n)) (S T : Dataset X n) :
    datasetChangeCount S (datasetOverwrite I S T) ≤ I.card := by
  classical
  unfold datasetChangeCount
  rw [Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  by_contra h
  have hne : S i ≠ datasetOverwrite I S T i := (Finset.mem_filter.mp hi).2
  exact hne (by simp [datasetOverwrite, h])

/-- Independently drawing two heterogeneous datasets and overwriting a
group selects exactly the intended product law on the replaced records. -/
theorem datasetOverwrite_productLaw (I : Finset (Fin n)) (P Q : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    ((Measure.pi P).prod (Measure.pi Q)).map (fun z => datasetOverwrite I z.1 z.2) =
      Measure.pi (fun i => if i ∈ I then Q i else P i) := by
  let R (i : Fin n) := if i ∈ I then Q i else P i
  haveI (i : Fin n) : IsProbabilityMeasure (R i) := by
    dsimp [R]
    split_ifs <;> infer_instance
  apply Eq.symm
  apply Measure.pi_eq (μ := R)
  intro A hA
  let A₀ (i : Fin n) := if i ∈ I then Set.univ else A i
  let A₁ (i : Fin n) := if i ∈ I then A i else Set.univ
  have h₀ (i : Fin n) : MeasurableSet (A₀ i) := by dsimp [A₀]; split_ifs <;> simp [hA]
  have h₁ (i : Fin n) : MeasurableSet (A₁ i) := by dsimp [A₁]; split_ifs <;> simp [hA]
  have he : (fun z : Dataset X n × Dataset X n => datasetOverwrite I z.1 z.2) ⁻¹'
      Set.univ.pi A = (Set.univ.pi A₀) ×ˢ (Set.univ.pi A₁) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro i
        by_cases hi : i ∈ I
        · simp [A₀, hi]
        · simpa [A₀, datasetOverwrite, hi] using h i
      · intro i
        by_cases hi : i ∈ I
        · simpa [A₁, datasetOverwrite, hi] using h i
        · simp [A₁, hi]
    · rintro ⟨h₀', h₁'⟩ i
      by_cases hi : i ∈ I
      · simpa [A₁, datasetOverwrite, hi] using h₁' i
      · simpa [A₀, datasetOverwrite, hi] using h₀' i
  rw [Measure.map_apply (datasetOverwrite_measurable I) (MeasurableSet.univ_pi hA), he,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ I <;> simp [A₀, A₁, R, hi]

/-- Both conditional group-privacy inequalities hold after averaging the
new records against any exact replacement law. -/
theorem datasetOverwrite_output_groupPrivacy (M : Mechanism X Y n) {ε δ : ℝ}
    (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (I : Finset (Fin n)) (S : Dataset X n) (Q : Measure (Dataset X n))
    [IsProbabilityMeasure Q] (A : Set Y) (hA : MeasurableSet A) :
    let F := ∫⁻ T, M.kernel (datasetOverwrite I S T) A ∂Q
    let a := approxDPFactor ε ^ I.card
    let b := recordContractionDefect ε δ 1 I.card
    M.kernel S A ≤ a * F + b ∧ F ≤ a * M.kernel S A + b := by
  dsimp only
  let a := approxDPFactor ε ^ I.card
  let b := recordContractionDefect ε δ 1 I.card
  let f (T : Dataset X n) := M.kernel (datasetOverwrite I S T) A
  have hf : Measurable f := (M.kernel.measurable_coe hA).comp
    ((datasetOverwrite_measurable I).comp (measurable_const.prodMk measurable_id))
  have h₁ (T : Dataset X n) : M.kernel S A ≤ a * f T + b := by
    have h := hM.changeCount_bound_of_le M hε hδ S (datasetOverwrite I S T)
      (datasetChangeCount_overwrite_le I S T) A hA
    simpa only [a, b, f, recordContractionFactor_one] using h
  have h₂ (T : Dataset X n) : f T ≤ a * M.kernel S A + b := by
    have h := hM.changeCount_bound_of_le M hε hδ (datasetOverwrite I S T) S
      (r := I.card) (by rw [datasetChangeCount_symm]; exact datasetChangeCount_overwrite_le I S T) A hA
    simpa only [a, b, f, recordContractionFactor_one] using h
  constructor
  · have h := lintegral_mono (μ := Q) h₁
    rw [lintegral_add_left (measurable_const.fun_mul hf), lintegral_const_mul _ hf] at h
    simpa using h
  · simpa using lintegral_mono (μ := Q) h₂

end GroupReplacement

end FormalDP
