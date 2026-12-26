import FormalDP.Papers.FiniteSample.VectorPacking
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Random sign mean packing for several rare record types. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace FormalDP

private theorem finite_independent_sign_moments
    {I Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : I → Ω → ℝ) (hind : iIndepFun ξ μ)
    (hcenter : ∀ i, (∫ x, ξ i x ∂μ) = 0) (hunit : ∀ i x, ξ i x ^ 2 = 1)
    (s : Finset I) :
    (∫ x, (∑ i ∈ s, ξ i x)^2 ∂μ) = (s.card : ℝ) ∧
    (∫ x, (∑ i ∈ s, ξ i x)^4 ∂μ) = 3 * (s.card : ℝ)^2 - 2 * (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let S (x : Ω) := ∑ j ∈ s, ξ j x
    have hInd : IndepFun S (ξ i) μ := by
      have he : (∑ j ∈ s, ξ j) = S := by
        funext x
        simp only [Finset.sum_apply, S]
      rw [← he]
      exact hind.indepFun_finsetSum_of_notMem (fun _ => measurable_of_finite _) hi
    have hcross (a : ℕ) : (∫ x, S x ^ a * ξ i x ∂μ) = 0 := by
      have h := hInd.integral_fun_comp_mul_comp
        (f := fun x : ℝ => x ^ a) (g := fun x => x)
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
        (measurable_id.pow_const a).aestronglyMeasurable measurable_id.aestronglyMeasurable
      rw [h, hcenter, mul_zero]
    have h2 : ∀ x, (ξ i x + S x)^2 = S x^2 + 2 * (S x * ξ i x) + 1 := by
      intro x
      calc
        _ = S x^2 + 2 * (S x * ξ i x) + ξ i x^2 := by ring
        _ = _ := by rw [hunit]
    have h4 : ∀ x, (ξ i x + S x)^4 =
        S x^4 + 4 * (S x^3 * ξ i x) + 6 * S x^2 + 4 * (S x * ξ i x) + 1 := by
      intro x
      calc
        _ = S x^4 + 4 * (S x^3 * ξ i x) + 6 * S x^2 * ξ i x^2 +
            4 * (S x * (ξ i x * ξ i x^2)) + (ξ i x^2)^2 := by ring
        _ = _ := by rw [hunit, mul_one, mul_one, one_pow]
    have hcross1 : (∫ x, S x * ξ i x ∂μ) = 0 := by simpa only [pow_one] using hcross 1
    have hS2 : (∫ x, S x ^ 2 ∂μ) = (s.card : ℝ) := ih.1
    have hS4 : (∫ x, S x ^ 4 ∂μ) = 3 * (s.card : ℝ)^2 - 2 * (s.card : ℝ) := ih.2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    change ((∫ x, (ξ i x + S x)^2 ∂μ) = _) ∧ ((∫ x, (ξ i x + S x)^4 ∂μ) = _)
    constructor
    · simp_rw [h2]
      rw [integral_add (f := fun x => S x^2 + 2 * (S x * ξ i x)) Integrable.of_finite Integrable.of_finite,
        integral_add (f := fun x => S x^2) Integrable.of_finite Integrable.of_finite,
        integral_const_mul, hcross1, hS2]
      simp
    · simp_rw [h4]
      rw [integral_add (f := fun x => S x^4 + 4 * (S x^3 * ξ i x) + 6 * S x^2 + 4 * (S x * ξ i x))
          Integrable.of_finite Integrable.of_finite,
        integral_add (f := fun x => S x^4 + 4 * (S x^3 * ξ i x) + 6 * S x^2)
          Integrable.of_finite Integrable.of_finite,
        integral_add (f := fun x => S x^4 + 4 * (S x^3 * ξ i x))
          Integrable.of_finite Integrable.of_finite,
        integral_add (f := fun x => S x^4) Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul, integral_const_mul, hcross, hcross1, hS4, hS2]
      simp
      ring

private theorem finite_small_ball_of_moments
    {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Ω → ℝ) {r : ℝ}
    (hr : 0 < r) (h2 : (∫ x, S x^2 ∂μ) = 2*r)
    (h4 : (∫ x, S x^4 ∂μ) ≤ 12*r^2) :
    1 / 12 ≤ μ.real {x | r ≤ S x ^ 2} := by
  let A : Set Ω := {x | r ≤ S x ^ 2}
  let j : Ω → ℝ := A.indicator (fun _ => 1)
  have hA : MeasurableSet A := Set.toFinite _ |>.measurableSet
  have hminor : (∫ x in Aᶜ, S x ^ 2 ∂μ) ≤ r := by
    calc
      _ ≤ ∫ _ in Aᶜ, r ∂μ := by
        apply setIntegral_mono_on Integrable.of_finite.integrableOn integrableOn_const hA.compl
        intro x hx
        exact le_of_lt (not_le.mp hx)
      _ = μ.real Aᶜ * r := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ r := by
        have hs : μ.real Aᶜ ≤ 1 := measureReal_le_one
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hr.le
  have hmajor : r ≤ ∫ x in A, S x^2 ∂μ := by
    have he := integral_add_compl hA
      (Integrable.of_finite : Integrable (fun x => S x^2) μ)
    rw [h2] at he
    linarith
  have hJ (x : Ω) : 0 ≤ j x := by
    by_cases hx : x ∈ A <;> simp [j, hx]
  have hJs (x : Ω) : j x ^ 2 = j x := by
    by_cases hx : x ∈ A <;> simp [j, hx]
  have hJL : (∫ x, j x ^ 2 ∂μ) = μ.real A := by
    simp only [hJs, j, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have hL {f : Ω → ℝ} : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq (measurable_of_finite f).aestronglyMeasurable).mpr Integrable.of_finite
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => S x^2) (g := j) (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hJ) hL hL
  norm_num [Real.rpow_two, ← Real.sqrt_eq_rpow, pow_mul] at hcs
  rw [hJL] at hcs
  simp only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] at hcs
  have hprod : (fun x => S x ^ 2 * j x) = A.indicator (fun x => S x ^ 2) := by
    funext x
    by_cases hx : x ∈ A <;> simp [j, hx]
  rw [hprod, integral_indicator hA] at hcs
  have H : r ≤ Real.sqrt (12*r^2) * Real.sqrt (μ.real A) :=
    hmajor.trans (hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _)))
  have hsq := (sq_le_sq₀ hr.le (by positivity)).mpr H
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 12*r^2),
    Real.sq_sqrt (measureReal_nonneg : 0 ≤ μ.real A)] at hsq
  have hq : 1 ≤ 12 * μ.real A := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
    linarith [show (12 * μ.real A) * r^2 = 12 * r^2 * μ.real A by ring]
  linarith

private def packingFairBit : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure packingFairBit := by
  unfold packingFairBit
  infer_instance

private def packingSign (b : Bool) : ℝ := if b then 1 else -1

private def packingRowLaw (k M : ℕ) : Measure (Fin k × Fin M → Bool) :=
  Measure.pi (fun _ : Fin k × Fin M => packingFairBit)

private instance (k M : ℕ) : IsProbabilityMeasure (packingRowLaw k M) := by
  unfold packingRowLaw
  infer_instance

private def packingDifference {k M : ℕ} (u v : Fin k → Fin M) (x : Fin k × Fin M → Bool) : ℝ :=
  ∑ j, (packingSign (x (j, u j)) - packingSign (x (j, v j)))

private theorem packingRow_small_ball {k M : ℕ} (u v : Fin k → Fin M) (hne : u ≠ v) :
    1 / 12 ≤ (packingRowLaw k M).real
      {x | (hammingDist u v : ℝ) ≤ packingDifference u v x ^ 2} := by
  classical
  let D : Finset (Fin k) := Finset.univ.filter (fun j => u j ≠ v j)
  let I := {j // j ∈ D} × Bool
  let pick (j : I) : Fin k × Fin M :=
    (j.1.val, if j.2 then u j.1.val else v j.1.val)
  have hpick : Function.Injective pick := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have h₁ : i = j := Subtype.ext (congrArg Prod.fst h)
    subst j
    have hne' := (Finset.mem_filter.mp i.property).2
    have h₂ := congrArg Prod.snd h
    cases b <;> cases c <;> simp [pick] at h₂ ⊢
    · exact (hne' h₂.symm).elim
    · exact (hne' h₂).elim
  let T (j : I) (b : Bool) := if j.2 then packingSign b else -packingSign b
  let W (j : I) (x : Fin k × Fin M → Bool) := x (pick j)
  let ξ (j : I) (x : Fin k × Fin M → Bool) := T j (W j x)
  let μ := packingRowLaw k M
  have hbase : iIndepFun (fun i (x : Fin k × Fin M → Bool) => x i) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hW : iIndepFun W μ := hbase.precomp hpick
  have hξ : iIndepFun ξ μ := hW.comp T (fun _ => measurable_of_finite _)
  have hcenter (i : I) : (∫ x, ξ i x ∂μ) = 0 := by
    have hm : μ.map (W i) = packingFairBit :=
      (measurePreserving_eval (fun _ : Fin k × Fin M => packingFairBit) (pick i)).map_eq
    calc
      _ = ∫ b, T i b ∂μ.map (W i) := by
        rw [integral_map (measurable_of_finite _).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]
      _ = _ := by
        rw [hm]
        unfold packingFairBit
        rw [integral_bernoulliMeasure]
        cases h : i.2 <;> norm_num [T, h, packingSign, smul_eq_mul]
  have hunit (i : I) (x : Fin k × Fin M → Bool) : ξ i x ^ 2 = 1 := by
    cases h : i.2 <;> cases hb : W i x <;> norm_num [ξ, T, packingSign, h, hb]
  have hsum (x : Fin k × Fin M → Bool) :
      (∑ i : I, ξ i x) = packingDifference u v x := by
    unfold I
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j : {j // j ∈ D}, (packingSign (x (j.val, u j.val)) - packingSign (x (j.val, v j.val))) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [ξ, T, W, pick]
        ring
      _ = _ := by
        let f (j : Fin k) := packingSign (x (j, u j)) - packingSign (x (j, v j))
        change (∑ j : {j // j ∈ D}, f j.val) = _
        rw [Finset.sum_coe_sort]
        unfold D packingDifference
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : u j = v j <;> simp [hj, f]
  have hcard : (Fintype.card I : ℝ) = 2 * (hammingDist u v : ℝ) := by
    unfold I
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.cast_mul,
      show D.card = hammingDist u v from rfl]
    ring
  obtain ⟨h2, h4⟩ := finite_independent_sign_moments ξ hξ hcenter hunit Finset.univ
  simp only [Finset.card_univ, hcard, hsum] at h2 h4
  have hr : (0 : ℝ) < hammingDist u v := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hne (hammingDist_eq_zero.mp h))
  exact finite_small_ball_of_moments (packingDifference u v) hr h2 (by nlinarith)

private theorem iid_packing_count_tail {A : Type*} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] (g : A → Bool) (hg : Measurable g)
    {τ : ℝ} (hτ : 0 < τ) (hp : τ ≤ P.real (g ⁻¹' {true})) (d : ℕ) (hd : 0 < d) :
    (iidLaw P d).real {x | (datasetCounts (fun i => g (x i)) true : ℝ) < (d : ℝ) * τ / 2} ≤
      Real.exp (-(d : ℝ) * τ ^ 2 / 2) := by
  let Q := P.map g
  letI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let f (x : Dataset A d) : DatasetCountProfile Bool d :=
    datasetCountProfile (fun i => g (x i))
  have hf : Measurable f :=
    (measurable_of_finite (datasetCountProfile (n := d))).comp
      (Measurable.of_eval (fun i => hg.comp (measurable_pi_apply i)))
  have hmap : (iidLaw P d).map f = iidCountLaw Q d := by
    change (iidLaw P d).map (datasetCountProfile ∘ (fun x : Dataset A d => fun i => g (x i))) = _
    have hVec : Measurable (fun x : Dataset A d => fun i => g (x i)) :=
      Measurable.of_eval (fun i => hg.comp (measurable_pi_apply i))
    rw [← Measure.map_map (measurable_of_finite (datasetCountProfile (X := Bool) (n := d))) hVec,
      iidLaw_map P d g hg]
    rfl
  have hQ : τ ≤ Q.real {true} := by
    rw [measureReal_def, show Q {true} = P (g ⁻¹' {true}) from
      Measure.map_apply hg (measurableSet_singleton true)]
    exact hp
  let B : Set (DatasetCountProfile Bool d) := {c | (c.val true : ℝ) < (d : ℝ) * τ / 2}
  have hB : MeasurableSet B := Set.toFinite _ |>.measurableSet
  have hend : (iidLaw P d).real {x | (datasetCounts (fun i => g (x i)) true : ℝ) < (d : ℝ) * τ / 2} =
      (iidCountLaw Q d).real B := by
    change (iidLaw P d).real (f ⁻¹' B) = _
    rw [measureReal_def, measureReal_def, ← hmap, Measure.map_apply hf hB]
  have hs : B ⊆ {c | (d : ℝ) * τ / 2 ≤ -((c.val true : ℝ) - (d : ℝ) * Q.real {true})} := by
    intro c hc
    change (c.val true : ℝ) < (d : ℝ) * τ / 2 at hc
    change (d : ℝ) * τ / 2 ≤ -((c.val true : ℝ) - (d : ℝ) * Q.real {true})
    linarith [mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) d)]
  have hm := (iidCountLaw_subgaussian Q d true).neg.measure_ge_le
    (ε := (d : ℝ) * τ / 2) (by positivity)
  rw [hend]
  calc
    _ ≤ (iidCountLaw Q d).real {c | (d : ℝ) * τ / 2 ≤ -((c.val true : ℝ) - (d : ℝ) * Q.real {true})} :=
      measureReal_mono hs (measure_ne_top _ _)
    _ ≤ _ := hm
    _ = _ := by
      push_cast
      congr 1
      field_simp
      ring

private theorem exists_vectorSign_table_separation (d k M : ℕ) (hd : 0 < d) (hM : 0 < M)
    (r : (Fin k → Fin M) → (Fin k → Fin M) → ℝ)
    (hr : ∀ u v, u ≠ v → 0 < r u v) (hself : ∀ u, r u u = 0)
    (s : (Fin k → Fin M) → (Fin k → Fin M) → (Fin k × Fin M → Bool) → ℝ)
    (hs : ∀ u v x, 0 ≤ s u v x) {τ : ℝ} (hτ : 0 < τ)
    (hsize : 2 * (k : ℝ) * Real.log M < (d : ℝ) * τ ^ 2 / 2)
    (hsmallBall : ∀ u v, u ≠ v → τ ≤ (packingRowLaw k M).real {x | r u v ≤ s u v x}) :
    ∃ w : Fin d → (Fin k × Fin M → Bool), ∀ u v,
      ((d : ℝ) * τ / 2) * r u v ≤ ∑ i, s u v (w i) := by
  classical
  let R := Fin k × Fin M → Bool
  let Ω := Fin d → R
  let P : Measure Ω := iidLaw (packingRowLaw k M) d
  let bad (p : (Fin k → Fin M) × (Fin k → Fin M)) : Set Ω :=
    {w | ∑ i, s p.1 p.2 (w i) < ((d : ℝ) * τ / 2) * r p.1 p.2}
  have hbad (p : (Fin k → Fin M) × (Fin k → Fin M)) :
      P.real (bad p) ≤ Real.exp (-(d : ℝ) * τ ^ 2 / 2) := by
    obtain ⟨u,v⟩ := p
    by_cases h : u = v
    · subst v
      have he : bad (u,u) = ∅ := by
        ext w
        change (∑ i : Fin d, s u u (w i)) < ((d : ℝ) * τ / 2) * r u u ↔ False
        rw [hself, mul_zero, iff_false, not_lt]
        exact Finset.sum_nonneg (fun i _ => hs u u (w i))
      rw [he, measureReal_empty]
      exact Real.exp_nonneg _
    · let g (x : R) : Bool := decide (r u v ≤ s u v x)
      have hp : τ ≤ (packingRowLaw k M).real (g ⁻¹' {true}) := by
        have he : g ⁻¹' {true} = {x | r u v ≤ s u v x} := by
          ext x
          exact decide_eq_true_iff
        rw [he]
        exact hsmallBall u v h
      have hcount (w : Ω) : r u v * (datasetCounts (fun i => g (w i)) true : ℝ) ≤
          ∑ i, s u v (w i) := by
        have hC : (datasetCounts (fun i => g (w i)) true : ℝ) =
            ∑ i : Fin d, if g (w i) = true then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, datasetCounts,
            Fintype.card_subtype]
        rw [hC, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : g (w i) = true
        · simp only [ite_eq_left hi, mul_one]
          exact of_decide_eq_true hi
        · simp only [ite_eq_right hi, mul_zero]
          exact hs u v (w i)
      have hsub : bad (u,v) ⊆ {w | (datasetCounts (fun i => g (w i)) true : ℝ) < (d : ℝ) * τ / 2} := by
        intro w hw
        change (∑ i : Fin d, s u v (w i)) < ((d : ℝ) * τ / 2) * r u v at hw
        change (datasetCounts (fun i => g (w i)) true : ℝ) < (d : ℝ) * τ / 2
        apply (mul_lt_mul_iff_right₀ (hr u v h)).mp
        calc
          _ ≤ ∑ i, s u v (w i) := hcount w
          _ < (d : ℝ) * τ / 2 * r u v := hw
          _ = _ := mul_comm _ _
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (iid_packing_count_tail (packingRowLaw k M) g (measurable_of_finite _) hτ hp d hd)
  have hnotfull : P.real (⋃ p, bad p) < 1 := by
    refine ((measureReal_iUnion_fintype_le bad).trans
      (Finset.sum_le_sum fun p _ => hbad p)).trans_lt ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hkexp : (M : ℝ)^k = Real.exp ((k : ℝ) * Real.log M) := by
      rw [Real.exp_nat_mul, Real.exp_log hM']
    simp only [hkexp, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ⋃ p, bad p := by
    by_contra! hn
    have he : (⋃ p, bad p) = Set.univ := Set.eq_univ_of_forall hn
    simp [he, probReal_univ] at hnotfull
  refine ⟨w, fun u v => ?_⟩
  have hp : w ∉ bad (u,v) := fun h => hw (Set.mem_iUnion.2 ⟨(u,v),h⟩)
  exact le_of_not_gt hp

/-- A finite random-sign table exists with simultaneous Euclidean separation
in the number of unequal rare labels. The probability union bound uses the
constants of the multi-type population packing. -/
theorem exists_vectorSign_multitype_packing (d k M : ℕ) (hd : 0 < d) (hM : 0 < M)
    (hsize : 2 * (k : ℝ) * Real.log M < (d : ℝ) / 288) :
    ∃ x : Fin k → Fin M → VectorSignRecord d, ∀ u v : Fin k → Fin M,
      (d : ℝ) / 24 * (hammingDist u v : ℝ) ≤
        ‖∑ j, (vectorSignRecordValue (x j (u j)) - vectorSignRecordValue (x j (v j)))‖^2 := by
  let R := Fin k × Fin M → Bool
  let r (u v : Fin k → Fin M) := (hammingDist u v : ℝ)
  let s (u v : Fin k → Fin M) (x : R) := packingDifference u v x ^ 2
  have hr (u v : Fin k → Fin M) (h : u ≠ v) : 0 < r u v := by
    change (0 : ℝ) < (hammingDist u v : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (fun hh => h (hammingDist_eq_zero.mp hh))
  have hself (u : Fin k → Fin M) : r u u = 0 := by simp [r]
  have hsize' : 2 * (k : ℝ) * Real.log M < (d : ℝ) * ((1 : ℝ) / 12) ^ 2 / 2 := by
    linarith
  obtain ⟨w, hw⟩ := exists_vectorSign_table_separation d k M hd hM r hr hself s
    (fun _ _ _ => sq_nonneg _) (by positivity) hsize' packingRow_small_ball
  let tab (j : Fin k) (a : Fin M) : VectorSignRecord d := fun i => w i (j,a)
  refine ⟨tab, fun u v => ?_⟩
  have he : ‖∑ j, (vectorSignRecordValue (tab j (u j)) - vectorSignRecordValue (tab j (v j)))‖^2 =
      ∑ i : Fin d, s u v (w i) := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    change (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
      (∑ j, (vectorSignRecordValue (tab j (u j)) - vectorSignRecordValue (tab j (v j)))) = _
    rw [map_sum]
    simp only [map_sub, PiLp.projₗ_apply, vectorSignRecordValue_apply]
    rfl
  rw [he]
  have h := hw u v
  linarith

private def packingRowSum {k M : ℕ} (u : Fin k → Fin M) (x : Fin k × Fin M → Bool) : ℝ :=
  ∑ j, packingSign (x (j, u j))

private theorem packingRowSum_secondMoment {k M : ℕ} (u : Fin k → Fin M) :
    (∫ x, packingRowSum u x ^ 2 ∂packingRowLaw k M) = k := by
  let ξ (j : Fin k) (x : Fin k × Fin M → Bool) := packingSign (x (j, u j))
  let pick (j : Fin k) := (j, u j)
  let μ := packingRowLaw k M
  have hI : Function.Injective pick := fun _ _ h => congrArg Prod.fst h
  have hbase : iIndepFun (fun i (x : Fin k × Fin M → Bool) => x i) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hξ : iIndepFun ξ μ :=
    (hbase.precomp hI).comp (fun _ => packingSign) (fun _ => measurable_of_finite _)
  have hcenter (j : Fin k) : (∫ x, ξ j x ∂μ) = 0 := by
    change (∫ x, packingSign (x (pick j)) ∂μ) = 0
    rw [← integral_map (μ := μ) (φ := fun x : Fin k × Fin M → Bool => x (pick j))
        (f := packingSign) (measurable_pi_apply (pick j)).aemeasurable
        (measurable_of_finite packingSign).aestronglyMeasurable,
      show μ.map (fun x => x (pick j)) = packingFairBit from
        (measurePreserving_eval (fun _ : Fin k × Fin M => packingFairBit) (pick j)).map_eq]
    unfold packingFairBit
    rw [integral_bernoulliMeasure]
    norm_num [packingSign, smul_eq_mul]
  have hunit (j : Fin k) (x : Fin k × Fin M → Bool) : ξ j x ^ 2 = 1 := by
    cases h : x (j, u j) <;> norm_num [ξ, packingSign, h]
  change (∫ x, (∑ j, ξ j x) ^ 2 ∂μ) = k
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (finite_independent_sign_moments ξ hξ hcenter hunit Finset.univ).1

private theorem packingRowSum_tail {k M : ℕ} (hk : 0 < k) (u : Fin k → Fin M) :
    (packingRowLaw k M).real {x | 10 * Real.sqrt (k : ℝ) < |packingRowSum u x|} ≤ 1 / 100 := by
  let μ := packingRowLaw k M
  have hn : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs : (10 * Real.sqrt (k : ℝ)) ^ 2 = 100 * (k : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hn.le]
    ring
  have hsub : {x | 10 * Real.sqrt (k : ℝ) < |packingRowSum u x|} ⊆
      {x | 100 * (k : ℝ) ≤ packingRowSum u x ^ 2} := by
    intro x hx
    change 10 * Real.sqrt (k : ℝ) < |packingRowSum u x| at hx
    change 100 * (k : ℝ) ≤ packingRowSum u x ^ 2
    rw [← hs, ← sq_abs (packingRowSum u x)]
    exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 hx.le
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun x => packingRowSum u x ^ 2) (ae_of_all _ (fun _ => sq_nonneg _))
    Integrable.of_finite (100 * (k : ℝ))
  rw [packingRowSum_secondMoment] at h
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 100 * k by positivity)).mp
  nlinarith only [h]

private def packingClip (x : ℝ) : ℝ := max (-(1 / 2 : ℝ)) (min (1 / 2) x)

private theorem packingClip_abs_le (x : ℝ) : |packingClip x| ≤ 1 / 2 := by
  unfold packingClip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem packingClip_eq {x : ℝ} (hx : |x| ≤ 1 / 2) : packingClip x = x := by
  unfold packingClip
  have h := abs_le.mp hx
  rw [min_eq_right h.2, max_eq_right (by linarith [h.1])]

private theorem packingClip_dist (x y : ℝ) : |packingClip x - packingClip y| ≤ |x - y| := by
  unfold packingClip
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

private theorem clippedPackingRow_small_ball {k M : ℕ} (hk : 0 < k) {h : ℝ}
    (hh : 0 < h) (hcap : h * (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2)
    (u v : Fin k → Fin M) (huv : u ≠ v) :
    1 / 24 ≤ (packingRowLaw k M).real
      {x | (hammingDist u v : ℝ) * h ^ 2 ≤
        (packingClip (h * packingRowSum u x) - packingClip (h * packingRowSum v x)) ^ 2} := by
  let A : Set (Fin k × Fin M → Bool) := {x | (hammingDist u v : ℝ) ≤ packingDifference u v x ^ 2}
  let B : Set (Fin k × Fin M → Bool) := {x | 10 * Real.sqrt (k : ℝ) < |packingRowSum u x|}
  let C : Set (Fin k × Fin M → Bool) := {x | 10 * Real.sqrt (k : ℝ) < |packingRowSum v x|}
  let D : Set (Fin k × Fin M → Bool) := {x | (hammingDist u v : ℝ) * h ^ 2 ≤
    (packingClip (h * packingRowSum u x) - packingClip (h * packingRowSum v x)) ^ 2}
  have he {t : ℝ} (ht : |t| ≤ 10 * Real.sqrt (k : ℝ)) : packingClip (h * t) = h * t := by
    apply packingClip_eq
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left ht hh.le).trans hcap
  have hsub : A ⊆ D ∪ (B ∪ C) := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Or.inr (Or.inl hb)
    by_cases hc : x ∈ C
    · exact Or.inr (Or.inr hc)
    apply Or.inl
    change (hammingDist u v : ℝ) * h ^ 2 ≤
      (packingClip (h * packingRowSum u x) - packingClip (h * packingRowSum v x)) ^ 2
    rw [he (t := packingRowSum u x) (le_of_not_gt hb), he (t := packingRowSum v x) (le_of_not_gt hc), ← mul_sub, mul_pow,
      show packingRowSum u x - packingRowSum v x = packingDifference u v x by
        unfold packingRowSum packingDifference
        rw [Finset.sum_sub_distrib], mul_comm _ (h ^ 2)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hA : 1 / 12 ≤ (packingRowLaw k M).real A := packingRow_small_ball u v huv
  have hB : (packingRowLaw k M).real B ≤ 1 / 100 := packingRowSum_tail hk u
  have hC : (packingRowLaw k M).real C ≤ 1 / 100 := packingRowSum_tail hk v
  have hD := (measureReal_mono (μ := packingRowLaw k M) hsub (measure_ne_top _ _)).trans
    (measureReal_union_le D (B ∪ C))
  have hBC := measureReal_union_le (μ := packingRowLaw k M) B C
  change 1 / 24 ≤ (packingRowLaw k M).real D
  linarith

/-- The clipped sign-table packing inside the half cube used for the
empirical-mean-only lower bound. One label change costs no more than 2h in
any individual coordinate, while the full Euclidean separation grows
linearly with the Hamming distance of the label tuples. -/
theorem exists_clippedVectorSign_packing (d k M : ℕ) (hd : 0 < d) (hk : 0 < k) (hM : 0 < M)
    (hsize : 2 * (k : ℝ) * Real.log M < (d : ℝ) / 1152)
    {h : ℝ} (hh : 0 < h) (hcap : h * (10 * Real.sqrt (k : ℝ)) ≤ 1 / 2) :
    ∃ θ : (Fin k → Fin M) → Fin d → ℝ,
      (∀ u i, |θ u i| ≤ 1 / 2) ∧
      (∀ u j a i, |θ (Function.update u j a) i - θ u i| ≤ 2 * h) ∧
      (∀ u v, (d : ℝ) / 48 * (hammingDist u v : ℝ) * h ^ 2 ≤
        ‖(WithLp.toLp 2 (θ u) : E d) - WithLp.toLp 2 (θ v)‖ ^ 2) := by
  let R := Fin k × Fin M → Bool
  let r (u v : Fin k → Fin M) := (hammingDist u v : ℝ) * h ^ 2
  let s (u v : Fin k → Fin M) (x : R) :=
    (packingClip (h * packingRowSum u x) - packingClip (h * packingRowSum v x)) ^ 2
  have hr (u v : Fin k → Fin M) (hne : u ≠ v) : 0 < r u v := by
    have hd : (0 : ℝ) < (hammingDist u v : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun hz => hne (hammingDist_eq_zero.mp hz))
    exact mul_pos hd (sq_pos_of_pos hh)
  have hself (u : Fin k → Fin M) : r u u = 0 := by simp [r]
  have hsize' : 2 * (k : ℝ) * Real.log M < (d : ℝ) * ((1 : ℝ) / 24) ^ 2 / 2 := by
    linarith
  obtain ⟨w, hw⟩ := exists_vectorSign_table_separation d k M hd hM r hr hself s
    (fun _ _ _ => sq_nonneg _) (by positivity) hsize' (clippedPackingRow_small_ball hk hh hcap)
  refine ⟨fun u i => packingClip (h * packingRowSum u (w i)), fun _ _ => packingClip_abs_le _, ?_, ?_⟩
  · intro u j a i
    apply (packingClip_dist _ _).trans
    rw [← mul_sub, abs_mul, abs_of_pos hh]
    have he : packingRowSum (Function.update u j a) (w i) - packingRowSum u (w i) =
        packingSign (w i (j,a)) - packingSign (w i (j,u j)) := by
      unfold packingRowSum
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp
      · intro l _ hne
        simp [Function.update_of_ne hne]
      · simp
    rw [he, mul_comm 2 h]
    exact mul_le_mul_of_nonneg_left (by cases (w i (j,a)) <;> cases (w i (j,u j)) <;>
      norm_num [packingSign]) hh.le
  · intro u v
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hrow := hw u v
    change ((d : ℝ) * (1 / 24) / 2) * ((hammingDist u v : ℝ) * h ^ 2) ≤ _ at hrow
    convert hrow using 1
    ring

end FormalDP
