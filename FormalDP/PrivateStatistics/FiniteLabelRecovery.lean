import FormalDP.PrivateStatistics.RandomCopyPrivacy
import FormalDP.LinearAlgebra.Euclidean
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Exact group-privacy averaging when one among finitely many record types changes. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace FormalDP

variable {T J X Y : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype J] [Nonempty J] [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

private theorem finite_label_mask_map [DecidableEq T] (L : Measure T) [IsProbabilityMeasure L] (t : T) :
    let p : Icc (0 : ℝ) 1 := ⟨L.real {t}, measureReal_nonneg, measureReal_le_one⟩
    L.map (fun x => decide (x = t)) = bernoulliMeasure true false p := by
  classical
  let f (x : T) : Bool := decide (x = t)
  let p : Icc (0 : ℝ) 1 := ⟨L.real {t}, measureReal_nonneg, measureReal_le_one⟩
  change L.map f = bernoulliMeasure true false p
  letI : IsProbabilityMeasure (L.map f) := (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
  have he : f ⁻¹' {true} = {t} := by
    ext x
    simp [f]
  have htrue : (L.map f) {true} = (bernoulliMeasure true false p) {true} := by
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), he,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ofReal_measureReal (μ := L) (s := {t}) (measure_ne_top _ _)).symm
  refine Measure.ext_of_singleton fun b => ?_
  cases b
  · have hc : ({true} : Set Bool)ᶜ = {false} := by
      ext b
      cases b <;> simp
    rw [← hc, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _), htrue]
  · exact htrue

private theorem finite_label_outputReal (L : Measure T) [IsProbabilityMeasure L]
    (M : Mechanism X Y n) (f : T → X) (B : Set Y) (hB : MeasurableSet B) :
    ((iidLaw (L.map f) n).bind M.kernel).real B =
      ∫ S, (M.kernel (fun i => f (S i))).real B ∂iidLaw L n := by
  have hf : Measurable f := measurable_of_finite _
  have hF : Measurable (fun S : Dataset T n => fun i => f (S i)) :=
    Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
  rw [← iidLaw_map L n f hf, measureReal_def, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe M.kernel hB) hF, lintegral_fintype,
    ENNReal.toReal_sum, integral_fintype (Integrable.of_finite)]
  · simp only [smul_eq_mul, measureReal_def, ENNReal.toReal_mul]
    apply Finset.sum_congr rfl
    intro S _
    ring
  · intro S _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Recovery of a label that changes just one record type has the same exact
binomial privacy allowance as a single rare record. The reference database
may vary with the fixed draws of all the other record types. -/
theorem iid_finiteType_private_label_recovery_le
    (M : Mechanism X Y n) {ε δ : ℝ} (hM : IsApproxDP M ε δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (L : Measure T) [IsProbabilityMeasure L] (t : T)
    (f : J → T → X) (ref : T → X) (hagree : ∀ j x, x ≠ t → f j x = ref x)
    (B : J → Set Y) (hB : ∀ j, MeasurableSet (B j))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j))) :
    let p := L.real {t}
    (∑ j, ((iidLaw (L.map (f j)) n).bind M.kernel).real (B j)) /
        (Fintype.card J : ℝ) ≤
      (1 + p * (Real.exp ε - 1)) ^ n / (Fintype.card J : ℝ) +
        if ε = 0 then (n : ℝ) * p * δ
        else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  classical
  let p : Icc (0 : ℝ) 1 := ⟨L.real {t}, measureReal_nonneg, measureReal_le_one⟩
  let m := (Fintype.card J : ℝ)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  let G (S : Dataset T n) : Dataset Bool n := fun i => decide (S i = t)
  let R (S : Dataset T n) (j : J) := M.kernel (fun i => f j (S i))
  let Q (S : Dataset T n) := M.kernel (fun i => ref (S i))
  let c (k : Fin (n + 1)) := Real.exp ((k.val : ℝ) * ε)
  let a (k : Fin (n + 1)) := if ε = 0 then (k.val : ℝ) * δ
    else δ * (c k - 1) / (Real.exp ε - 1)
  let u (S : Dataset T n) := (∑ j, (R S j).real (B j)) / m
  let H (k : Fin (n + 1)) := c k * (1 / m) + a k
  have hG : (iidLaw L n).map G = bernoulliSampleLaw n p := by
    let g (x : T) : Bool := decide (x = t)
    change (iidLaw L n).map (fun S i => g (S i)) = _
    rw [iidLaw_map L n g (measurable_of_finite g)]
    change iidLaw (L.map (fun x => decide (x = t))) n = _
    rw [finite_label_mask_map L t]
    rfl
  have hv (S : Dataset T n) : ∑ j, (Q S).real (B j) ≤ 1 := by
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) B :=
      fun _ _ _ _ hij => hdisj hij
    simpa [Q] using (sum_measureReal_le_measureReal_univ (μ := Q S) (fun j _ => hB j) hpair)
  have hcount (S : Dataset T n) (j : J) :
      datasetChangeCount (fun i => f j (S i)) (fun i => ref (S i)) ≤
        (bernoulliPositiveCount (G S)).val := by
    unfold datasetChangeCount bernoulliPositiveCount
    simp only [Fintype.card_subtype]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    change decide (S i = t) = true
    exact decide_eq_true (by
      by_contra hc
      exact hi (hagree j (S i) hc))
  have hpoint (S : Dataset T n) : u S ≤ H (bernoulliPositiveCount (G S)) := by
    let k := bernoulliPositiveCount (G S)
    have hcomp (j : J) : (R S j).real (B j) ≤ c k * (Q S).real (B j) + a k :=
      hM.changeCount_real_le_of_le M hε hδ _ _ (hcount S j) _ (hB j)
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcomp j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
    calc
      u S ≤ (c k * (∑ j, (Q S).real (B j)) + m * a k) / m :=
        div_le_div_of_nonneg_right hs hm.le
      _ ≤ (c k * 1 + m * a k) / m := by
        gcongr
        exact hv S
      _ = H k := by dsimp [H]; field_simp
  have hInt : (∫ S, u S ∂iidLaw L n) ≤ ∫ S, H (bernoulliPositiveCount (G S)) ∂iidLaw L n :=
    integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have hPush : (∫ S, H (bernoulliPositiveCount (G S)) ∂iidLaw L n) =
      ∑ k : Fin (n + 1), bernoulliCountMass n p k * H k := by
    rw [← integral_map (μ := iidLaw L n) (φ := fun S => bernoulliPositiveCount (G S))
      (measurable_of_finite _).aemeasurable (measurable_of_finite H).aestronglyMeasurable]
    change (∫ k, H k ∂(iidLaw L n).map (bernoulliPositiveCount ∘ G)) = _
    rw [← Measure.map_map (measurable_of_finite bernoulliPositiveCount) (measurable_of_finite G),
      hG, integral_fintype Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_eq_mul, measureReal_def, bernoulliSampleLaw_map_positiveCount_singleton,
      ENNReal.toReal_ofReal (bernoulliCountMass_nonneg n p.property.1 p.property.2 k)]
  have hsum :
      (∑ j, ((iidLaw (L.map (f j)) n).bind M.kernel).real (B j)) / m =
      ∫ S, u S ∂iidLaw L n := by
    simp_rw [finite_label_outputReal L M _ _ (hB _)]
    simp only [u, R, div_eq_mul_inv]
    rw [integral_mul_const, integral_finsetSum _ fun _ _ => Integrable.of_finite]
  have hfinal := binomial_average_groupPrivacy_le p.property.1 p.property.2 H (fun _ => 1 / m)
    (fun _ => le_rfl) (fun _ => le_rfl)
  change (∑ j, ((iidLaw (L.map (f j)) n).bind M.kernel).real (B j)) / m ≤ _
  rw [hsum]
  exact hInt.trans (hPush.le.trans (by
    simpa only [p, m, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hfinal))

/-- The background label is absent, and every actual record type receives
equal weight within the rare part of the population. -/
def multiTypeLabelWeight (k : ℕ) (mass : Icc (0 : ℝ) 1) : Fin (k + 1) → ℝ :=
  Fin.cases (1 - mass.val) (fun _ => mass.val / (k : ℝ))

private theorem multiTypeLabelWeight_nonneg (k : ℕ) (mass : Icc (0 : ℝ) 1) (t : Fin (k + 1)) :
    0 ≤ multiTypeLabelWeight k mass t := by
  refine Fin.cases ?_ (fun j => ?_) t
  · simpa [multiTypeLabelWeight] using sub_nonneg.mpr mass.property.2
  · simpa [multiTypeLabelWeight] using div_nonneg mass.property.1 (Nat.cast_nonneg (α := ℝ) k)

/-- The finite probability weights for the independent population labels. -/
def multiTypeLabelLaw (k : ℕ) (mass : Icc (0 : ℝ) 1) : Measure (Fin (k + 1)) :=
  ∑ t : Fin (k + 1), ENNReal.ofReal (multiTypeLabelWeight k mass t) • Measure.dirac t

private theorem multiTypeLabelLaw_isProbability {k : ℕ} (hk : 0 < k) (mass : Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (multiTypeLabelLaw k mass) := by
  constructor
  unfold multiTypeLabelLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => multiTypeLabelWeight_nonneg k mass t),
    ← ENNReal.ofReal_one]
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [multiTypeLabelWeight, Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hk']
  ring

private theorem multiTypeLabelLaw_singleton (k : ℕ) (mass : Icc (0 : ℝ) 1) (t : Fin (k + 1)) :
    multiTypeLabelLaw k mass {t} = ENNReal.ofReal (multiTypeLabelWeight k mass t) := by
  classical
  unfold multiTypeLabelLaw
  rw [Measure.finsetSum_apply, Finset.sum_eq_single t]
  · simp [Measure.smul_apply]
  · intro u _ hut
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton t)]
    simp [hut, smul_eq_mul]
  · simp

private def multiTypeRecord {X J : Type*} {k : ℕ} (x : Fin k → J → X) (x₀ : X)
    (u : Fin k → J) : Fin (k + 1) → X :=
  Fin.cases x₀ (fun j => x j (u j))

/-- The actual population behind a multi-type label tuple. Repeated record
values at different labels contribute all their masses through the pushforward. -/
def multiTypePopulation {X J : Type*} [MeasurableSpace X] {k : ℕ} (hk : 0 < k)
    (mass : Icc (0 : ℝ) 1) (x : Fin k → J → X) (x₀ : X) (u : Fin k → J) :
    ProbabilityMeasure X := by
  letI := multiTypeLabelLaw_isProbability hk mass
  exact ⟨(multiTypeLabelLaw k mass).map (multiTypeRecord x x₀ u),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

/-- The exact mean of the population, including coincident records. -/
theorem multiTypePopulation_mean {X J : Type*} [MeasurableSpace X] {k d : ℕ}
    (hk : 0 < k) (mass : Icc (0 : ℝ) 1) (x : Fin k → J → X) (x₀ : X) (u : Fin k → J)
    (f : X → E d) (hf : Measurable f) :
    (∫ z, f z ∂(multiTypePopulation hk mass x x₀ u : Measure X)) =
      (1 - mass.val) • f x₀ + (mass.val / (k : ℝ)) • ∑ j, f (x j (u j)) := by
  letI := multiTypeLabelLaw_isProbability hk mass
  change (∫ z, f z ∂(multiTypeLabelLaw k mass).map (multiTypeRecord x x₀ u)) = _
  rw [integral_map (measurable_of_finite _).aemeasurable hf.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [measureReal_def, multiTypeLabelLaw_singleton,
    Fin.sum_univ_succ, multiTypeLabelWeight, multiTypeRecord, Fin.cases_zero, Fin.cases_succ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr mass.property.2),
    ENNReal.toReal_ofReal (div_nonneg mass.property.1 (Nat.cast_nonneg (α := ℝ) k)),
    Finset.smul_sum]

/-- With other coordinates of the rare-label tuple held fixed, recovering
one coordinate obeys the exact binomial comparison at mass mass/k. -/
theorem multiTypePopulation_private_coordinate_recovery
    {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype J] [Nonempty J]
    {k n : ℕ} (hk : 0 < k)
    (M : Mechanism X Y n) {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (mass : Icc (0 : ℝ) 1) (x : Fin k → J → X) (x₀ : X)
    (u : Fin k → J) (j : Fin k) (B : J → Set Y) (hB : ∀ a, MeasurableSet (B a))
    (hdisj : Pairwise (fun a b => Disjoint (B a) (B b))) :
    let p := mass.val / (k : ℝ)
    (∑ a, ((iidLaw (multiTypePopulation hk mass x x₀ (Function.update u j a) : Measure X) n).bind
      M.kernel).real (B a)) / (Fintype.card J : ℝ) ≤
      (1 + p * (Real.exp ε - 1)) ^ n / (Fintype.card J : ℝ) +
        if ε = 0 then (n : ℝ) * p * δ
        else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  let L := multiTypeLabelLaw k mass
  letI : IsProbabilityMeasure L := multiTypeLabelLaw_isProbability hk mass
  have hagree (a : J) (t : Fin (k + 1)) (ht : t ≠ j.succ) :
      multiTypeRecord x x₀ (Function.update u j a) t = multiTypeRecord x x₀ u t := by
    refine Fin.cases ?_ (fun i hi => ?_) t ht
    · intro _
      rfl
    · have hne : i ≠ j := fun he => hi (congrArg Fin.succ he)
      simp [multiTypeRecord, Function.update_of_ne hne]
  have h := iid_finiteType_private_label_recovery_le M hM hε hδ L j.succ _ _ hagree B hB hdisj
  have hp : L.real {j.succ} = mass.val / (k : ℝ) := by
    rw [measureReal_def, show L {j.succ} = _ from multiTypeLabelLaw_singleton k mass j.succ,
      ENNReal.toReal_ofReal (multiTypeLabelWeight_nonneg k mass _)]
    simp [multiTypeLabelWeight]
  dsimp only at h ⊢
  rw [hp] at h
  exact h

/-- A uniform average on all tuples is bounded by a uniform average
bound along every fiber in one distinguished coordinate. -/
theorem uniform_finite_tuple_average_le {k : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (j : Fin k) (f : (Fin k → J) → ℝ) (C : ℝ)
    (h : ∀ u, (∑ a, f (Function.update u j a)) / (Fintype.card J : ℝ) ≤ C) :
    (∑ u, f u) / (Fintype.card (Fin k → J) : ℝ) ≤ C := by
  classical
  let H := {l : Fin k // l ≠ j} → J
  let e : (Fin k → J) ≃ J × H := Equiv.funSplitAt j J
  let a₀ : J := Classical.choice inferInstance
  let m := (Fintype.card J : ℝ)
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have hU : (0 : ℝ) < Fintype.card (Fin k → J) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k → J))
  have hupd (v : H) (a : J) :
      Function.update (e.symm (a₀, v)) j a = e.symm (a, v) := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hl, Function.update_of_ne]
  have hrow (v : H) : (∑ a, f (e.symm (a,v))) ≤ C * m := by
    have hv := (div_le_iff₀ hm).1 (h (e.symm (a₀, v)))
    simp_rw [hupd] at hv
    exact hv
  apply (div_le_iff₀ hU).2
  calc
    _ = ∑ p : J × H, f (e.symm p) := (Equiv.sum_comp e.symm f).symm
    _ = ∑ v : H, ∑ a : J, f (e.symm (a,v)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ _ : H, C * m := Finset.sum_le_sum fun v _ => hrow v
    _ = _ := by
      rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      unfold m
      ring

/-- Averaging over the complete uniform rare-label tuple only after bounding
each fixed context gives the same recovery allowance for each coordinate. -/
theorem multiTypePopulation_private_uniform_recovery
    {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype J] [Nonempty J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {k n : ℕ} (hk : 0 < k)
    (M : Mechanism X Y n) {ε δ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (mass : Icc (0 : ℝ) 1) (x : Fin k → J → X) (x₀ : X)
    (decode : Y → Fin k → J) (hdecode : Measurable decode) (j : Fin k) :
    let p := mass.val / (k : ℝ)
    (∑ u : Fin k → J, ((iidLaw (multiTypePopulation hk mass x x₀ u : Measure X) n).bind M.kernel).real
      {y | decode y j = u j}) / (Fintype.card (Fin k → J) : ℝ) ≤
      (1 + p * (Real.exp ε - 1)) ^ n / (Fintype.card J : ℝ) +
        if ε = 0 then (n : ℝ) * p * δ
        else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  dsimp only
  apply uniform_finite_tuple_average_le j
  intro u
  let B (a : J) : Set Y := {y | decode y j = a}
  have hB (a : J) : MeasurableSet (B a) := by
    exact ((measurable_pi_apply j).comp hdecode) (measurableSet_singleton a)
  have hdisj : Pairwise (fun a b => Disjoint (B a) (B b)) := by
    intro a b hab
    exact Set.disjoint_left.2 (fun y ha hb => hab (ha.symm.trans hb))
  have h := multiTypePopulation_private_coordinate_recovery hk M hM hε hδ mass x x₀ u j B hB hdisj
  simpa only [Function.update_self] using h


section Tracer

/-- On a finite input space, a randomized answering rule can be sampled as
one independent deterministic answering function. This transfers a tracer's
uniform deterministic-answer bound to probability kernels, without an extra
assumption on the answer space. -/
theorem finiteInput_tracer_event_le_of_deterministic
    {C Ω Y : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace Ω] [MeasurableSpace Y] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (input : Ω → C) (hInput : Measurable input) (B : Set (Ω × Y)) (hB : MeasurableSet B)
    (A : C → Measure Y) [∀ c, IsProbabilityMeasure (A c)] {bound : ℝ≥0∞}
    (h : ∀ a : C → Y, ρ {ω | (ω, a (input ω)) ∈ B} ≤ bound) :
    (∫⁻ ω, A (input ω) (Prod.mk ω ⁻¹' B) ∂ρ) ≤ bound := by
  classical
  let eval : Ω × (C → Y) → Y := fun w => w.2 (input w.1)
  have hEval : Measurable eval := by
    intro s hs
    have he : eval ⁻¹' s = ⋃ c : C, (input ⁻¹' {c}) ×ˢ ((fun a : C → Y => a c) ⁻¹' s) := by
      ext z
      simp [eval]
    rw [he]
    exact MeasurableSet.iUnion fun c => (hInput (measurableSet_singleton c)).prod
      ((measurable_pi_apply c) hs)
  let E : Set (Ω × (C → Y)) := (fun w => (w.1, eval w)) ⁻¹' B
  have hE : MeasurableSet E := (measurable_fst.prodMk hEval) hB
  let π := Measure.pi A
  calc
    _ = (ρ.prod π) E := by
      rw [Measure.prod_apply hE]
      apply lintegral_congr
      intro ω
      have hmp := measurePreserving_eval A (input ω)
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable (measurable_prodMk_left (x := ω) hB)]
      rfl
    _ = ∫⁻ a, ρ {ω | (ω, a (input ω)) ∈ B} ∂π := Measure.prod_apply_symm hE
    _ ≤ _ := (lintegral_mono h).trans_eq (by simp)

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem tracerSection_integrable (M : Mechanism X Y n) (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (D : Ω → Dataset X n) (hD : Measurable D)
    {B : Set (Ω × Y)} (hB : MeasurableSet B) :
    Integrable (fun ω => (M.kernel (D ω)).real (Prod.mk ω ⁻¹' B)) ρ := by
  let κ := M.kernel.comap D hD
  have h : Measurable (fun ω => (κ ω).real (Prod.mk ω ⁻¹' B)) :=
    (Kernel.measurable_kernel_prodMk_left (κ := κ) hB).ennreal_toReal
  refine Integrable.of_bound h.aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- A tracer's event bound for every fixed sample of labels yields the exact
binomial comparison for the genuine iid populations. The private release is
compared with the *same* tracer section before averaging the code state. -/
theorem iid_finiteType_private_trace_event_le (M : Mechanism X Y n)
    {ε δ γ : ℝ} (hM : IsApproxDP M ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (L : Measure T) [IsProbabilityMeasure L] (t : T)
    (f ref : Ω → T → X) (hf : ∀ j, Measurable (fun ω => f ω j))
    (href : ∀ j, Measurable (fun ω => ref ω j))
    (hagree : ∀ ω j, j ≠ t → f ω j = ref ω j)
    (B : Set (Ω × Y)) (hB : MeasurableSet B)
    (hRef : ∀ S : Dataset T n, (∫ ω, (M.kernel (fun i => ref ω (S i))).real
      (Prod.mk ω ⁻¹' B) ∂ρ) ≤ γ) :
    let p := L.real {t}
    (∫ ω, ((iidLaw (L.map (f ω)) n).bind M.kernel).real (Prod.mk ω ⁻¹' B) ∂ρ) ≤
      γ * (1 + p * (Real.exp ε - 1)) ^ n +
        if ε = 0 then (n : ℝ) * p * δ
        else δ * ((1 + p * (Real.exp ε - 1)) ^ n - 1) / (Real.exp ε - 1) := by
  classical
  let p : Icc (0 : ℝ) 1 := ⟨L.real {t}, measureReal_nonneg, measureReal_le_one⟩
  let mask (S : Dataset T n) : Dataset Bool n := fun i => decide (S i = t)
  let u (S : Dataset T n) := ∫ ω, (M.kernel (fun i => f ω (S i))).real (Prod.mk ω ⁻¹' B) ∂ρ
  let v (S : Dataset T n) := ∫ ω, (M.kernel (fun i => ref ω (S i))).real (Prod.mk ω ⁻¹' B) ∂ρ
  let c (k : Fin (n + 1)) := Real.exp ((k.val : ℝ) * ε)
  let a (k : Fin (n + 1)) := if ε = 0 then (k.val : ℝ) * δ
    else δ * (c k - 1) / (Real.exp ε - 1)
  let H (k : Fin (n + 1)) := c k * γ + a k
  have hUi (S : Dataset T n) : Integrable (fun ω => (M.kernel (fun i => f ω (S i))).real
      (Prod.mk ω ⁻¹' B)) ρ :=
    tracerSection_integrable M ρ _ (Measurable.of_eval (fun i => hf (S i))) hB
  have hVi (S : Dataset T n) : Integrable (fun ω => (M.kernel (fun i => ref ω (S i))).real
      (Prod.mk ω ⁻¹' B)) ρ :=
    tracerSection_integrable M ρ _ (Measurable.of_eval (fun i => href (S i))) hB
  have hMask : (iidLaw L n).map mask = bernoulliSampleLaw n p := by
    let g (x : T) : Bool := decide (x = t)
    change (iidLaw L n).map (fun S i => g (S i)) = _
    rw [iidLaw_map L n g (measurable_of_finite g)]
    change iidLaw (L.map (fun x => decide (x = t))) n = _
    rw [finite_label_mask_map L t]
    rfl
  have hcount (ω : Ω) (S : Dataset T n) :
      datasetChangeCount (fun i => f ω (S i)) (fun i => ref ω (S i)) ≤
        (bernoulliPositiveCount (mask S)).val := by
    unfold datasetChangeCount bernoulliPositiveCount
    simp only [Fintype.card_subtype]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    change decide (S i = t) = true
    exact decide_eq_true (by
      by_contra hc
      exact hi (hagree ω (S i) hc))
  have hpoint (S : Dataset T n) : u S ≤ H (bernoulliPositiveCount (mask S)) := by
    let k := bernoulliPositiveCount (mask S)
    have hcomp (ω : Ω) :
        (M.kernel (fun i => f ω (S i))).real (Prod.mk ω ⁻¹' B) ≤
          c k * (M.kernel (fun i => ref ω (S i))).real (Prod.mk ω ⁻¹' B) + a k :=
      hM.changeCount_real_le_of_le M hε hδ _ _ (hcount ω S) _ (measurable_prodMk_left hB)
    have h := integral_mono (hUi S) (((hVi S).const_mul (c k)).add (integrable_const (a k))) hcomp
    change u S ≤ ∫ ω, c k * (M.kernel (fun i => ref ω (S i))).real (Prod.mk ω ⁻¹' B) + a k ∂ρ at h
    rw [integral_add ((hVi S).const_mul (c k)) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at h
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hRef S) (Real.exp_pos _).le) _)
  have hInt : (∫ S, u S ∂iidLaw L n) ≤ ∫ S, H (bernoulliPositiveCount (mask S)) ∂iidLaw L n :=
    integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have hPush : (∫ S, H (bernoulliPositiveCount (mask S)) ∂iidLaw L n) =
      ∑ k : Fin (n + 1), bernoulliCountMass n p k * H k := by
    rw [← integral_map (μ := iidLaw L n) (φ := fun S => bernoulliPositiveCount (mask S))
      (measurable_of_finite _).aemeasurable (measurable_of_finite H).aestronglyMeasurable]
    change (∫ k, H k ∂(iidLaw L n).map (bernoulliPositiveCount ∘ mask)) = _
    rw [← Measure.map_map (measurable_of_finite bernoulliPositiveCount) (measurable_of_finite mask),
      hMask, integral_fintype Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_eq_mul, measureReal_def, bernoulliSampleLaw_map_positiveCount_singleton,
      ENNReal.toReal_ofReal (bernoulliCountMass_nonneg n p.property.1 p.property.2 k)]
  have hswap :
      (∫ ω, ((iidLaw (L.map (f ω)) n).bind M.kernel).real (Prod.mk ω ⁻¹' B) ∂ρ) =
        ∫ S, u S ∂iidLaw L n := by
    simp_rw [finite_label_outputReal L M _ _ (measurable_prodMk_left hB),
      integral_fintype Integrable.of_finite, smul_eq_mul]
    rw [integral_finsetSum _ (fun S _ => (hUi S).const_mul _)]
    apply Finset.sum_congr rfl
    intro S _
    exact integral_const_mul _ _
  have hfinal := binomial_average_groupPrivacy_le p.property.1 p.property.2 H (fun _ => γ)
    (fun _ => le_rfl) (fun _ => le_rfl)
  rw [hswap]
  exact hInt.trans (hPush.le.trans hfinal)

end Tracer

end FormalDP
