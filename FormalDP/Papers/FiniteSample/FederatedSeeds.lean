import FormalDP.Probability.UniformPMF
import FormalDP.Papers.FiniteSample.FederatedMultiplicative
import FormalDP.Papers.FiniteSample.FederatedAdditive
import FormalDP.PrivateStatistics.BernoulliRounding
import FormalDP.PrivateStatistics.FederatedParallel
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Explicit independent local random seeds for the one-round releases. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Classical
open scoped ENNReal

namespace FormalDP

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- A site can realize the multiplicative report with one independent
standard Laplace draw. -/
def federatedMultiplicativeSeedMap (f : X → ℝ) (d ε slope : ℝ) (z : Dataset X n × ℝ) : ℝ :=
  if 0 < ε ∧ slope ≠ 0 then federatedSiteSampleMean f z.1 + (d/((n:ℝ)*ε))*z.2 else 0

theorem federatedMultiplicativeSeedMap_measurable (f : X → ℝ) (hf : Measurable f) (d ε slope : ℝ) :
    Measurable (federatedMultiplicativeSeedMap (n := n) f d ε slope) := by
  unfold federatedMultiplicativeSeedMap
  split_ifs
  · exact ((measurable_federatedSiteSampleMean f hf).comp measurable_fst).add (measurable_const.mul measurable_snd)
  · exact measurable_const

theorem federatedMultiplicativeSeedMap_law (f : X → ℝ) (hf : Measurable f) (d ε slope : ℝ)
    (S : Dataset X n) :
    standardLaplaceLaw.map (fun z => federatedMultiplicativeSeedMap f d ε slope (S,z)) =
      (federatedMultiplicativeSiteRelease f hf d ε slope).kernel S := by
  unfold federatedMultiplicativeSeedMap federatedMultiplicativeSiteRelease
  by_cases ha : 0 < ε ∧ slope ≠ 0
  · simp only [ite_eq_left ha, federatedSiteLaplaceRelease, laplaceRelease_apply, laplaceLocationLaw]
  · simp only [ite_eq_right ha, Mechanism.deterministic_apply, Measure.map_const, measure_univ, one_smul]

/-- Uniform randomization on the real unit interval, represented as its
unit-mass Lebesgue restriction. -/
def unitBernoulliSeedLaw : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure unitBernoulliSeedLaw := by
  constructor
  simp [unitBernoulliSeedLaw, Real.volume_Icc]

private theorem measurable_decide_of_measurableSet {Z : Type*} [MeasurableSpace Z]
    {E : Z → Prop} [DecidablePred E] (h : MeasurableSet {x | E x}) :
    Measurable (fun x => decide (E x)) := by
  apply measurable_to_bool
  simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using h

private theorem measurable_bernoulliThreshold (p : Icc (0:ℝ) 1) :
    Measurable (fun u : ℝ => decide (u ≤ p.val)) :=
  measurable_decide_of_measurableSet measurableSet_Iic

/-- Thresholding an independent uniform seed implements the specified
Bernoulli law, including both endpoint probabilities. -/
theorem unitBernoulliSeedLaw_map (p : Icc (0:ℝ) 1) :
    unitBernoulliSeedLaw.map (fun u : ℝ => decide (u ≤ p.val)) = bernoulliMeasure true false p := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_bernoulliThreshold p) (measurableSet_singleton _), unitBernoulliSeedLaw]
  cases b
  · have h : (fun u : ℝ => decide (u ≤ p.val)) ⁻¹' ({false} : Set Bool) = Ioi p.val := by
      ext u
      simp [not_le]
    rw [h, Measure.restrict_apply measurableSet_Ioi]
    have he : Ioi p.val ∩ Icc (0:ℝ) 1 = Ioc p.val 1 := by
      ext u
      constructor
      · rintro ⟨hl,_,hr⟩; exact ⟨hl,hr⟩
      · rintro ⟨hl,hr⟩; exact ⟨hl,p.property.1.trans hl.le,hr⟩
    rw [he, Real.volume_Ioc]
    simp [bernoulliMeasure_apply _ (measurableSet_singleton _), ENNReal.ofReal,
      Real.toNNReal_of_nonneg (sub_nonneg.mpr p.property.2)]
    rfl
  · have h : (fun u : ℝ => decide (u ≤ p.val)) ⁻¹' ({true} : Set Bool) = Iic p.val := by
      ext u
      simp
    rw [h, Measure.restrict_apply measurableSet_Iic]
    have he : Iic p.val ∩ Icc (0:ℝ) 1 = Icc 0 p.val := by
      ext u
      constructor
      · rintro ⟨hr,hl,_⟩; exact ⟨hl,hr⟩
      · rintro ⟨hl,hr⟩; exact ⟨hr,hl,hr.trans p.property.2⟩
    rw [he, Real.volume_Icc, sub_zero]
    simp [bernoulliMeasure_apply _ (measurableSet_singleton _), ENNReal.ofReal,
      Real.toNNReal_of_nonneg p.property.1]
    rfl

/-- The recordwise uniforms and public random offset are independent local
draws before the site publishes its offset and bin together. -/
def shiftedBinomialSeedLaw (n L : ℕ) (hL : 0 < L) : Measure (Dataset ℝ n × Fin L) :=
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  (iidLaw unitBernoulliSeedLaw n).prod (uniformOfFintype (Fin L)).toMeasure

instance (n L : ℕ) (hL : 0 < L) : IsProbabilityMeasure (shiftedBinomialSeedLaw n L hL) := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  unfold shiftedBinomialSeedLaw
  infer_instance

/-- A deterministic report from a site's data and its independent local
rounding and shifting seeds. -/
def shiftedBinomialSeedMap (p : X → Icc (0:ℝ) 1) (z : Dataset X n × (Dataset ℝ n × Fin L)) :
    Fin L × ℕ :=
  shiftedCountReport (bernoulliPositiveCount (fun i => decide (z.2.1 i ≤ (p (z.1 i)).val))).val z.2.2

theorem shiftedBinomialSeedMap_measurable (p : X → Icc (0:ℝ) 1) (hp : Measurable p) :
    Measurable (shiftedBinomialSeedMap (n := n) (L := L) p) := by
  have hbit : Measurable (fun z : Dataset X n × (Dataset ℝ n × Fin L) =>
      fun i : Fin n => decide (z.2.1 i ≤ (p (z.1 i)).val)) := by
    apply Measurable.of_eval
    intro i
    apply measurable_decide_of_measurableSet
    apply measurableSet_le
    · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_subtypeVal.comp hp).comp ((measurable_pi_apply i).comp measurable_fst)
  let f (z : Dataset Bool n × Fin L) := shiftedCountReport (bernoulliPositiveCount z.1).val z.2
  exact (measurable_of_countable f).comp (hbit.prodMk (measurable_snd.comp measurable_snd))

/-- The seeded implementation has exactly the same joint public offset and
bin law as Bernoulli preprocessing followed by the integer count kernel. -/
theorem shiftedBinomialSeedMap_law (p : X → Icc (0:ℝ) 1) (hp : Measurable p)
    (n L : ℕ) (hL : 0 < L) (S : Dataset X n) :
    (shiftedBinomialSeedLaw n L hL).map (fun z => shiftedBinomialSeedMap p (S,z)) =
      (bernoulliRoundedMechanism (shiftedBinaryCountRelease n L hL) p hp).kernel S := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let U := (uniformOfFintype (Fin L)).toMeasure
  let r (u : Dataset ℝ n) (i : Fin n) := decide (u i ≤ (p (S i)).val)
  let g (a : Dataset Bool n × Fin L) := shiftedCountReport (bernoulliPositiveCount a.1).val a.2
  have hr : Measurable r :=
    Measurable.of_eval (fun i => (measurable_bernoulliThreshold (p (S i))).comp (measurable_pi_apply i))
  have hg : Measurable g := measurable_of_countable _
  have hmap : (iidLaw unitBernoulliSeedLaw n).map r = bernoulliRoundingKernel n p hp S := by
    haveI (i : Fin n) : IsProbabilityMeasure (unitBernoulliSeedLaw.map (fun u : ℝ => decide (u ≤ (p (S i)).val))) := by
      rw [unitBernoulliSeedLaw_map]
      infer_instance
    unfold iidLaw
    rw [Measure.pi_map_pi (fun i => (measurable_bernoulliThreshold (p (S i))).aemeasurable)]
    simp only [unitBernoulliSeedLaw_map, bernoulliRoundingKernel, Kernel.coe_mk]
  have hprod : ((iidLaw unitBernoulliSeedLaw n).prod U).map (Prod.map r id) =
      ((iidLaw unitBernoulliSeedLaw n).map r).prod U := by
    rw [← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id]
  have hseed : (shiftedBinomialSeedLaw n L hL).map (fun z => shiftedBinomialSeedMap p (S,z)) =
      ((bernoulliRoundingKernel n p hp S).prod U).map g := by
    change ((iidLaw unitBernoulliSeedLaw n).prod U).map (g ∘ Prod.map r id) = _
    rw [← Measure.map_map hg (hr.prodMap measurable_id), hprod,hmap]
  rw [hseed]
  ext A hA
  rw [bernoulliRoundedMechanism, Kernel.comp_apply' _ _ _ hA,
    Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
  apply lintegral_congr
  intro B
  rw [shiftedBinaryCountRelease, Kernel.comap_apply, shiftedCountKernel_apply]
  rfl

private def taggedShiftedReport (y : Fin L × ℕ) : Bool × ℕ × ℕ := (true,y.1.val,y.2)

/-- A possibly inactive site's seed retains the same type even when its
original additive allowance is zero. Active sites draw a genuine offset. -/
def optionalShiftedBinomialSeedLaw (n L : ℕ) (active : Prop) [Decidable active]
    (hL : active → 0 < L) : Measure (Dataset ℝ n × ℕ) :=
  if h : active then (shiftedBinomialSeedLaw n L (hL h)).map (Prod.map id Fin.val)
  else Measure.dirac (fun _ => 0, 0)

instance (n L : ℕ) (active : Prop) [Decidable active] (hL : active → 0 < L) :
    IsProbabilityMeasure (optionalShiftedBinomialSeedLaw n L active hL) := by
  unfold optionalShiftedBinomialSeedLaw
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff ((measurable_id.prodMap (measurable_of_countable _)).aemeasurable)).mpr inferInstance
  · infer_instance

/-- A site with zero budget or zero slope sends the fixed no-report value. -/
def optionalShiftedBinomialSeedMap (L : ℕ) (p : X → Icc (0:ℝ) 1) (active : Prop) [Decidable active]
    (z : Dataset X n × (Dataset ℝ n × ℕ)) : Bool × ℕ × ℕ :=
  if active then
    (true, z.2.2, ((bernoulliPositiveCount (fun i => decide (z.2.1 i ≤ (p (z.1 i)).val))).val + z.2.2) / L)
  else (false,0,0)

theorem optionalShiftedBinomialSeedMap_measurable (L : ℕ) (p : X → Icc (0:ℝ) 1) (hp : Measurable p)
    (active : Prop) [Decidable active] :
    Measurable (optionalShiftedBinomialSeedMap (n := n) L p active) := by
  let q (z : Dataset X n × (Dataset ℝ n × ℕ)) :=
    fun i : Fin n => decide (z.2.1 i ≤ (p (z.1 i)).val)
  have hq : Measurable q := by
    apply Measurable.of_eval
    intro i
    apply measurable_decide_of_measurableSet
    apply measurableSet_le
    · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_subtypeVal.comp hp).comp ((measurable_pi_apply i).comp measurable_fst)
  let g (e : Dataset Bool n × ℕ) :=
    if active then (true,e.2, ((bernoulliPositiveCount e.1).val + e.2) / L) else (false,0,0)
  exact (measurable_of_countable g).comp (hq.prodMk (measurable_snd.comp measurable_snd))

theorem optionalShiftedBinomialSeedMap_active_law (L : ℕ) (p : X → Icc (0:ℝ) 1) (hp : Measurable p)
    (active : Prop) [Decidable active] (ha : active) (hL : active → 0 < L) (S : Dataset X n) :
    (optionalShiftedBinomialSeedLaw n L active hL).map (fun z => optionalShiftedBinomialSeedMap L p active (S,z)) =
      ((bernoulliRoundedMechanism (shiftedBinaryCountRelease n L (hL ha)) p hp).kernel S).map taggedShiftedReport := by
  have h₁ : Measurable (fun z : Dataset ℝ n × ℕ => optionalShiftedBinomialSeedMap L p active (S,z)) :=
    (optionalShiftedBinomialSeedMap_measurable L p hp active).comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (fun z : Dataset ℝ n × Fin L => shiftedBinomialSeedMap p (S,z)) :=
    (shiftedBinomialSeedMap_measurable p hp).comp (measurable_const.prodMk measurable_id)
  rw [optionalShiftedBinomialSeedLaw, dite_eq_left ha,
    Measure.map_map h₁ (measurable_id.prodMap (measurable_of_countable _)),
    ← shiftedBinomialSeedMap_law p hp n L (hL ha) S, Measure.map_map (measurable_of_countable _) h₂]
  congr 1
  funext z
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, optionalShiftedBinomialSeedMap, ite_eq_left ha, shiftedBinomialSeedMap, shiftedCountReport, taggedShiftedReport]

omit [MeasurableSpace X] in
theorem optionalShiftedBinomialSeedMap_inactive_law (L : ℕ) (p : X → Icc (0:ℝ) 1)
    (active : Prop) [Decidable active] (ha : ¬active) (hL : active → 0 < L) (S : Dataset X n) :
    (optionalShiftedBinomialSeedLaw n L active hL).map (fun z => optionalShiftedBinomialSeedMap L p active (S,z)) =
      Measure.dirac ((false,0,0) : Bool × ℕ × ℕ) := by
  simp only [optionalShiftedBinomialSeedMap, ite_eq_right ha, Measure.map_const, measure_univ, one_smul]

section Sites

variable {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]

/-- The private seed for the pure branch is one standard Laplace variable. -/
def federatedMultiplicativeSeed : ProbabilityMeasure ℝ :=
  ⟨standardLaplaceLaw, inferInstance⟩

/-- The public site message type has a no-report value for inactive sites. -/
abbrev FederatedOptionalAdditiveOutput := Bool × ℕ × ℕ

/-- The local additive seed has one independent uniform per record and a
potentially absent discrete offset. -/
abbrev FederatedOptionalAdditiveSeed (n : ℕ) := Dataset ℝ n × ℕ

private theorem active_width_pos {δ slope : ℝ} (hi : 0 < δ ∧ slope ≠ 0) :
    0 < shiftedBinomialCeilWidth (min (1/2) δ) :=
  shiftedBinomialCeilWidth_pos (lt_min (by norm_num) hi.1)

/-- Explicit seed law at an active site with a capped additive allowance. -/
def federatedOptionalAdditiveSeedLaw (n : ℕ) (δ slope : ℝ) :
    ProbabilityMeasure (FederatedOptionalAdditiveSeed n) :=
  ⟨optionalShiftedBinomialSeedLaw n (shiftedBinomialCeilWidth (min (1/2) δ))
    (0 < δ ∧ slope ≠ 0) active_width_pos, inferInstance⟩

/-- Actual local implementation with the additive seed law. -/
def federatedOptionalAdditiveSeedMap (p : X → Icc (0:ℝ) 1) (δ slope : ℝ) :
    Dataset X n × FederatedOptionalAdditiveSeed n → FederatedOptionalAdditiveOutput :=
  optionalShiftedBinomialSeedMap (shiftedBinomialCeilWidth (min (1/2) δ)) p (0 < δ ∧ slope ≠ 0)

theorem federatedOptionalAdditiveSeedMap_measurable (p : X → Icc (0:ℝ) 1) (hp : Measurable p)
    (δ slope : ℝ) : Measurable (federatedOptionalAdditiveSeedMap (n := n) p δ slope) :=
  optionalShiftedBinomialSeedMap_measurable _ p hp _

/-- Local seed averaging shows privacy of each fully published additive site
message, including the no-report case. -/
theorem federatedOptionalAdditiveSeedMap_isApproxDP (p : X → Icc (0:ℝ) 1) (hp : Measurable p)
    (δ slope : ℝ) (S T : Dataset X n) (hST : Adjacent S T)
    (A : Set (FederatedOptionalAdditiveOutput)) (hA : MeasurableSet A) :
    ((federatedOptionalAdditiveSeedLaw n δ slope : Measure _).map
      (fun z => federatedOptionalAdditiveSeedMap p δ slope (S,z))) A ≤
      approxDPFactor 0 * ((federatedOptionalAdditiveSeedLaw n δ slope : Measure _).map
        (fun z => federatedOptionalAdditiveSeedMap p δ slope (T,z))) A + approxDPDefect δ := by
  unfold federatedOptionalAdditiveSeedMap
  change ((optionalShiftedBinomialSeedLaw n _ _ active_width_pos).map
    (fun z => optionalShiftedBinomialSeedMap (shiftedBinomialCeilWidth (min (1/2) δ)) p (0 < δ ∧ slope ≠ 0) (S,z))) A ≤ _
  change _ ≤ approxDPFactor 0 * ((optionalShiftedBinomialSeedLaw n _ _ active_width_pos).map
    (fun z => optionalShiftedBinomialSeedMap (shiftedBinomialCeilWidth (min (1/2) δ)) p (0 < δ ∧ slope ≠ 0) (T,z))) A + approxDPDefect δ
  by_cases hi : 0 < δ ∧ slope ≠ 0
  · rw [optionalShiftedBinomialSeedMap_active_law _ p hp _ hi _ S,
      optionalShiftedBinomialSeedMap_active_law _ p hp _ hi _ T,
      Measure.map_apply (measurable_of_countable _) hA, Measure.map_apply (measurable_of_countable _) hA]
    have hd := roundedShiftedBinomialMechanism_isApproxDP (δ := min (1/2) δ) n (lt_min (by norm_num) hi.1) p hp S T hST _ ((measurable_of_countable taggedShiftedReport) hA)
    apply hd.trans
    gcongr
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  · rw [optionalShiftedBinomialSeedMap_inactive_law _ p _ hi _ S,
      optionalShiftedBinomialSeedMap_inactive_law _ p _ hi _ T]
    simp only [approxDPFactor, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact le_add_right le_rfl

private def activeDecode {δ slope : ℝ} (hi : 0 < δ ∧ slope ≠ 0) :
    FederatedOptionalAdditiveOutput → Fin (shiftedBinomialCeilWidth (min (1/2) δ)) × ℕ :=
  fun y => if h : y.2.1 < shiftedBinomialCeilWidth (min (1/2) δ) then (⟨y.2.1,h⟩,y.2.2)
    else (⟨0, active_width_pos hi⟩,0)

private theorem activeDecode_measurable {δ slope : ℝ} (hi : 0 < δ ∧ slope ≠ 0) :
    Measurable (activeDecode hi) :=
  measurable_of_countable _

/-- Decoder for the no-report representation of the full additive vector. -/
def federatedOptionalAdditiveDecode (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ)
    (y : ι → FederatedOptionalAdditiveOutput)
    (i : FederatedAdditiveSite δ p) :
    Fin (shiftedBinomialCeilWidth (min (1/2) (δ i.val))) × ℕ :=
  activeDecode i.property (y i.val)

omit [Fintype ι] in
theorem federatedOptionalAdditiveDecode_measurable (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ) :
    Measurable (federatedOptionalAdditiveDecode δ p) :=
  Measurable.of_eval (fun i => (activeDecode_measurable i.property).comp (measurable_pi_apply i.val))

/-- On genuine active messages, decoding the seeded representation recovers
the exact full-input additive kernel already used in the risk theorem. -/
theorem federatedOptionalAdditiveDecode_law (n : ι → ℕ) (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ)
    (r : ∀ i, D i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) (S : ∀ i, Dataset (D i) (n i)) :
    (Measure.pi (fun i => (federatedOptionalAdditiveSeedLaw (n i) (δ i) ((p i).linear 1) : Measure _).map
        (fun z => federatedOptionalAdditiveSeedMap (r i) (δ i) ((p i).linear 1) (S i,z)))).map
      (federatedOptionalAdditiveDecode δ p) =
      federatedActiveAdditiveReport n δ p r hr S := by
  let μ (i : ι) := (federatedOptionalAdditiveSeedLaw (n i) (δ i) ((p i).linear 1) : Measure _).map
      (fun z => federatedOptionalAdditiveSeedMap (r i) (δ i) ((p i).linear 1) (S i,z))
  have hmeas (i : ι) : Measurable (fun z =>
      federatedOptionalAdditiveSeedMap (r i) (δ i) ((p i).linear 1) (S i,z)) :=
    (federatedOptionalAdditiveSeedMap_measurable (r i) (hr i) _ _).comp (measurable_const.prodMk measurable_id)
  letI (i : ι) : IsProbabilityMeasure (μ i) := (Measure.isProbabilityMeasure_map_iff (hmeas i).aemeasurable).mpr inferInstance
  let A := FederatedAdditiveSite δ p
  let select (y : ι → FederatedOptionalAdditiveOutput) (i : A) := y i.val
  have hsel : Measurable select := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have hmap : (Measure.pi μ).map select = Measure.pi (fun i : A => μ i.val) := by
    let P (i : ι) := 0 < δ i ∧ (p i).linear 1 ≠ 0
    have hPres := (measurePreserving_fst (μ := Measure.pi (fun i : Subtype P => μ i.val))
      (ν := Measure.pi (fun i : {i // ¬P i} => μ i.val))).comp
        (measurePreserving_piEquivPiSubtypeProd μ P)
    exact hPres.map_eq
  let g (y : ∀ i : A, FederatedOptionalAdditiveOutput) (i : A) := activeDecode i.property (y i)
  have hg : Measurable g :=
    Measurable.of_eval (fun i => (activeDecode_measurable i.property).comp (measurable_pi_apply i))
  have hlocal (i : A) : (μ i.val).map (activeDecode i.property) =
      (bernoulliRoundedMechanism
        (shiftedBinaryCountRelease (n i.val) (shiftedBinomialCeilWidth (min (1/2) (δ i.val)))
          (active_width_pos i.property)) (r i.val) (hr i.val)).kernel (S i.val) := by
    unfold μ federatedOptionalAdditiveSeedMap
    change (((optionalShiftedBinomialSeedLaw (n i.val) _ _ active_width_pos).map
      (fun z => optionalShiftedBinomialSeedMap _ (r i.val) (0 < δ i.val ∧ (p i.val).linear 1 ≠ 0)
        (S i.val,z))).map (activeDecode i.property)) = _
    rw [optionalShiftedBinomialSeedMap_active_law _ (r i.val) (hr i.val) _ i.property _ (S i.val),
      Measure.map_map (activeDecode_measurable i.property) (measurable_of_countable _)]
    have he : activeDecode i.property ∘ taggedShiftedReport = id := by
      funext y
      simp only [Function.comp_apply, activeDecode, taggedShiftedReport, id_eq]
      exact dif_pos y.1.isLt
    rw [he, Measure.map_id]
  letI (i : A) : IsProbabilityMeasure ((μ i.val).map (activeDecode i.property)) := by
    rw [hlocal]
    infer_instance
  change (Measure.pi μ).map (g ∘ select) = _
  rw [← Measure.map_map hg hsel, hmap]
  unfold g
  rw [Measure.pi_map_pi (fun i : A => (activeDecode_measurable i.property).aemeasurable)]
  simp only [hlocal, federatedActiveAdditiveReport, Kernel.comap_apply, federatedShiftedBinomialReport,
    independentSiteKernel, Kernel.coe_mk]
  rfl

omit [Fintype ι] in
/-- The multiplicative site mechanism is exactly the kernel induced by the
local deterministic function of its data and private Laplace seed. -/
theorem federatedMultiplicative_parallelSite_eq (n : ι → ℕ) (ε d slope : ι → ℝ)
    (f : ∀ i, D i → ℝ) (hf : ∀ i, Measurable (f i)) (i : ι) :
    FederatedProtocol.parallelLocalKernel (fun _ => federatedMultiplicativeSeed)
      (fun j => federatedMultiplicativeSeedMap (n := n j) (f j) (d j) (ε j) (slope j))
      (fun j => federatedMultiplicativeSeedMap_measurable (f j) (hf j) (d j) (ε j) (slope j)) i =
      (federatedMultiplicativeSiteRelease (n := n i) (f i) (hf i) (d i) (ε i) (slope i)).kernel := by
  ext S A _
  rw [FederatedProtocol.parallelLocalKernel_apply]
  exact congrArg (fun μ : Measure ℝ => μ A) (federatedMultiplicativeSeedMap_law (f i) (hf i) _ _ _ S)

omit [Fintype ι] in
/-- This version of local privacy plugs directly into the complete transcript
constructor for independent local seed releases. -/
theorem federatedOptionalAdditive_parallelSite_isApproxDP (n : ι → ℕ) (δ slope : ι → ℝ)
    (r : ∀ i, D i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i)) (i : ι) :
    IsApproxDPKernel
      (FederatedProtocol.parallelLocalKernel (fun j => federatedOptionalAdditiveSeedLaw (n j) (δ j) (slope j))
        (fun j => federatedOptionalAdditiveSeedMap (r j) (δ j) (slope j))
        (fun j => federatedOptionalAdditiveSeedMap_measurable (r j) (hr j) (δ j) (slope j)) i)
      Adjacent 0 (δ i) := by
  intro S T hST A hA
  rw [FederatedProtocol.parallelLocalKernel_apply, FederatedProtocol.parallelLocalKernel_apply]
  exact federatedOptionalAdditiveSeedMap_isApproxDP (r i) (hr i) (δ i) (slope i) S T hST A hA

/-- Decoding the parallel seed-generated output vector gives the experiment
under which the capped additive estimator's risk is analyzed. -/
theorem federatedOptionalAdditive_parallelOutput_map_eq (n : ι → ℕ) (δ : ι → ℝ) (p : ι → ℝ →ᵃ[ℝ] ℝ)
    (r : ∀ i, D i → Icc (0:ℝ) 1) (hr : ∀ i, Measurable (r i))
    (ν : ∀ i, Measure (Dataset (D i) (n i))) [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi (fun i => (ν i).bind
      (FederatedProtocol.parallelLocalKernel
        (fun j => federatedOptionalAdditiveSeedLaw (n j) (δ j) ((p j).linear 1))
        (fun j => federatedOptionalAdditiveSeedMap (r j) (δ j) ((p j).linear 1))
        (fun j => federatedOptionalAdditiveSeedMap_measurable (r j) (hr j) (δ j) ((p j).linear 1)) i))).map
      (federatedOptionalAdditiveDecode δ p) =
        (Measure.pi ν).bind (federatedActiveAdditiveReport n δ p r hr) := by
  rw [← independentSiteKernel_product_bind,
    Measure.map_comp _ _ (federatedOptionalAdditiveDecode_measurable δ p)]
  congr 1
  ext S A hA
  rw [Kernel.map_apply _ (federatedOptionalAdditiveDecode_measurable δ p)]
  simp only [independentSiteKernel, Kernel.coe_mk, FederatedProtocol.parallelLocalKernel_apply]
  exact congrArg (fun μ => μ A) (federatedOptionalAdditiveDecode_law n δ p r hr S)

end Sites

end FormalDP
end
