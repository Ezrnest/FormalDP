import FormalDP.Probability.TotalVariation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Completeness of probability laws for event total variation

The event-TV Cauchy condition is formulated directly on measurable sets.  The
construction below takes the pointwise real limits of all measurable-set
values and then verifies countable additivity, so no density or standard
Borel representation is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace FormalDP

variable {Z : Type*} [MeasurableSpace Z]

/-- A probability-law sequence is Cauchy in event total variation. -/
def probabilityTVCauchy (μ : ℕ → ProbabilityMeasure Z) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      probabilityTV (μ n : Measure Z) (μ m : Measure Z) < ENNReal.ofReal ε

private theorem probabilityTV_cauchy_uniform
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      probabilityTV (μ n : Measure Z) (μ m : Measure Z) < ENNReal.ofReal ε := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ (ε / 2) hhalf)
  refine ⟨N, fun n hn m hm => ?_⟩
  have hnk : ∀ᶠ k in atTop,
      probabilityTV (μ n : Measure Z) (μ k : Measure Z) < ENNReal.ofReal (ε / 2) :=
    hN n hn
  have hmk : ∀ᶠ k in atTop,
      probabilityTV (μ m : Measure Z) (μ k : Measure Z) < ENNReal.ofReal (ε / 2) :=
    hN m hm
  obtain ⟨k, hk⟩ := (hnk.and hmk).exists
  have htri := probabilityTV_triangle (μ n : Measure Z) (μ k : Measure Z)
    (μ m : Measure Z)
  have hrev : probabilityTV (μ k : Measure Z) (μ m : Measure Z) =
      probabilityTV (μ m : Measure Z) (μ k : Measure Z) :=
    probabilityTV_symm _ _
  rw [hrev] at htri
  calc
    probabilityTV (μ n : Measure Z) (μ m : Measure Z) ≤
        probabilityTV (μ n : Measure Z) (μ k : Measure Z) +
          probabilityTV (μ m : Measure Z) (μ k : Measure Z) := htri
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add hk.1 hk.2
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem probabilityTV_cauchy_real
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    (A : Set Z) (hA : MeasurableSet A) :
    CauchySeq (fun n => (μ n : Measure Z).real A) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := probabilityTV_cauchy_uniform hμ ε hε
  refine ⟨N, fun n hn m hm => ?_⟩
  have htv := hN n hn m hm
  have hev := probabilityTV_event_le (μ n : Measure Z) (μ m : Measure Z) A hA
  have hreal : |(μ n : Measure Z).real A - (μ m : Measure Z).real A| < ε := by
    have hleft : ENNReal.ofReal
        |(μ n : Measure Z).real A - (μ m : Measure Z).real A| <
        ENNReal.ofReal ε := lt_of_le_of_lt hev htv
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hleft
  simpa [Real.dist_eq] using hreal

private noncomputable def probabilityTVLimitReal
    (μ : ℕ → ProbabilityMeasure Z) (A : Set Z) : ℝ :=
  Filter.limUnder atTop (fun n => (μ n : Measure Z).real A)

private theorem probabilityTVLimitReal_tendsto
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    (A : Set Z) (hA : MeasurableSet A) :
    Tendsto (fun n => (μ n : Measure Z).real A) atTop
      (𝓝 (probabilityTVLimitReal μ A)) := by
  exact (probabilityTV_cauchy_real hμ A hA).tendsto_limUnder

private theorem probabilityTVLimitReal_nonneg
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    (A : Set Z) (hA : MeasurableSet A) : 0 ≤ probabilityTVLimitReal μ A := by
  apply ge_of_tendsto (probabilityTVLimitReal_tendsto hμ A hA)
  exact Eventually.of_forall (fun n => measureReal_nonneg)

private noncomputable def probabilityTVLimitValue
    (μ : ℕ → ProbabilityMeasure Z) (A : Set Z) : ℝ≥0∞ :=
  ENNReal.ofReal (probabilityTVLimitReal μ A)

private theorem probabilityTVLimitValue_tendsto
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    (A : Set Z) (hA : MeasurableSet A) :
    Tendsto (fun n => (μ n : Measure Z) A) atTop
      (𝓝 (probabilityTVLimitValue μ A)) := by
  have h := ENNReal.tendsto_ofReal (probabilityTVLimitReal_tendsto hμ A hA)
  apply h.congr'
  filter_upwards [] with n
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  simpa [Measure.real] using
    (ENNReal.ofReal_toReal (measure_ne_top (μ n : Measure Z) A))

private theorem probabilityTVLimitReal_empty
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ) :
    probabilityTVLimitReal μ ∅ = 0 := by
  apply tendsto_nhds_unique (probabilityTVLimitReal_tendsto hμ ∅ MeasurableSet.empty)
  simpa using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private theorem probabilityTVLimitReal_le_one
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    (A : Set Z) (hA : MeasurableSet A) :
    probabilityTVLimitReal μ A ≤ 1 := by
  apply le_of_tendsto (probabilityTVLimitReal_tendsto hμ A hA)
  exact Eventually.of_forall (fun n => measureReal_le_one)

private theorem probabilityTVLimitReal_finset_le
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    {f : ℕ → Set Z} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (k : ℕ) :
    (∑ i ∈ Finset.range k, probabilityTVLimitReal μ (f i)) ≤
      probabilityTVLimitReal μ (⋃ i, f i) := by
  have hsum : Tendsto
      (fun n => ∑ i ∈ Finset.range k, (μ n : Measure Z).real (f i)) atTop
      (𝓝 (∑ i ∈ Finset.range k, probabilityTVLimitReal μ (f i))) := by
    apply tendsto_finset_sum
    intro i hi
    exact probabilityTVLimitReal_tendsto hμ (f i) (hf i)
  have hle : ∀ n,
      (∑ i ∈ Finset.range k, (μ n : Measure Z).real (f i)) ≤
        (μ n : Measure Z).real (⋃ i, f i) := by
    intro n
    have hsumENN :
        (∑ i ∈ Finset.range k, (μ n : Measure Z) (f i)) ≤
          (μ n : Measure Z) (⋃ i, f i) := by
      rw [measure_iUnion hd hf]
      exact ENNReal.sum_le_tsum _
    have hreal := ENNReal.toReal_mono
      (measure_ne_top (μ n : Measure Z) (⋃ i, f i)) hsumENN
    rw [ENNReal.toReal_sum (fun i hi => measure_ne_top (μ n : Measure Z) (f i))]
      at hreal
    simpa [Measure.real] using hreal
  exact le_of_tendsto_of_tendsto hsum
    (probabilityTVLimitReal_tendsto hμ (⋃ i, f i) (MeasurableSet.iUnion hf))
    (Eventually.of_forall hle)

private theorem probabilityTV_real_tail_tendsto_zero
    (ν : ProbabilityMeasure Z) {f : ℕ → Set Z}
    (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    Tendsto
      (fun k => (ν : Measure Z).real (⋃ j, f (k + j))) atTop (𝓝 0) := by
  have htotal : (∑' i, (ν : Measure Z) (f i)) ≠ ∞ := by
    rw [← measure_iUnion hd hf]
    exact measure_ne_top (ν : Measure Z) (⋃ i, f i)
  have hshift (k : ℕ) : Pairwise (Function.onFun Disjoint (fun j => f (k + j))) := by
    intro i j hij
    apply hd
    intro h
    exact hij (Nat.add_left_cancel h)
  have hshift_top (k : ℕ) : (∑' j, (ν : Measure Z) (f (k + j))) ≠ ∞ := by
    apply ne_top_of_le_ne_top htotal
    simpa only [Function.comp_apply] using
      (ENNReal.tsum_comp_le_tsum_of_injective
        (fun i j hij => Nat.add_left_cancel hij)
        (fun i => (ν : Measure Z) (f i)))
  have htail : Tendsto
      (fun k => ∑' j, (ν : Measure Z) (f (j + k))) atTop (𝓝 0) := by
    exact ENNReal.tendsto_sum_nat_add (fun i => (ν : Measure Z) (f i)) htotal
  have htail_real : Tendsto
      (fun k => (∑' j, (ν : Measure Z) (f (j + k))).toReal) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun k => by
      simpa only [Nat.add_comm] using hshift_top k)).mpr
    exact htail
  apply htail_real.congr'
  filter_upwards [] with k
  rw [Measure.real, measure_iUnion (hshift k) (fun j => hf (k + j))]
  simpa [Nat.add_comm]

private def probabilityTVFinsetComplement (k : ℕ) : Set ℕ :=
  (Finset.range k : Set ℕ)ᶜ

private theorem probabilityTV_real_finset_compl_tendsto_zero
    (ν : ProbabilityMeasure Z) {f : ℕ → Set Z}
    (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    Tendsto
      (fun k => (ν : Measure Z).real
        (⋃ i : probabilityTVFinsetComplement k, f i)) atTop (𝓝 0) := by
  have htotal : (∑' i, (ν : Measure Z) (f i)) ≠ ∞ := by
    rw [← measure_iUnion hd hf]
    exact measure_ne_top (ν : Measure Z) (⋃ i, f i)
  have htail : Tendsto
      (fun k => ∑' i : probabilityTVFinsetComplement k,
        (ν : Measure Z) (f i))
      atTop (𝓝 0) := by
    have hrange : StrictMono (Finset.range : ℕ → Finset ℕ) := by
      intro k l hkl
      change Finset.range k ⊂ Finset.range l
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.range_mono hkl.le, ?_⟩
      intro heq
      have hcard := congrArg Finset.card heq
      simp at hcard
      omega
    have hrange_tendsto :
        Tendsto (fun k : ℕ => Finset.range k) atTop
          (atTop : Filter (Finset ℕ)) := by
      refine tendsto_atTop.2 ?_
      intro s
      by_cases hs : s.Nonempty
      · let b : ℕ := s.max' hs + 1
        refine eventually_atTop.2 ⟨b, ?_⟩
        intro k hk
        intro x hx
        have hxm : x ≤ s.max' hs := Finset.le_max' s x hx
        have hbk : s.max' hs + 1 ≤ k := hk
        exact Finset.mem_range.mpr (by omega)
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs0
        exact Filter.Eventually.of_forall (fun k => Finset.empty_subset _)
    change Tendsto
      (fun k => ∑' i : {x : ℕ // x ∉ (Finset.range k : Set ℕ)},
        (ν : Measure Z) (f i)) atTop (𝓝 0)
    exact (ENNReal.tendsto_tsum_compl_atTop_zero htotal).comp hrange_tendsto
  have htail_top (k : ℕ) :
      (∑' i : probabilityTVFinsetComplement k,
        (ν : Measure Z) (f i)) ≠ ∞ := by
    have htail_eq :
        (∑' i : probabilityTVFinsetComplement k,
          (ν : Measure Z) (f i)) =
          (ν : Measure Z) (⋃ i : probabilityTVFinsetComplement k, f i) := by
      symm
      apply measure_iUnion
      · intro i j hij
        apply hd
        intro h
        exact hij (Subtype.ext h)
      · intro i
        exact hf i
    rw [htail_eq]
    apply ne_top_of_le_ne_top (measure_ne_top (ν : Measure Z) (⋃ i, f i))
    apply measure_mono
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨(i : ℕ), hi⟩
  have htail_real : Tendsto
      (fun k => (∑' i : probabilityTVFinsetComplement k,
        (ν : Measure Z) (f i)).toReal) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff htail_top).mpr
    exact htail
  apply htail_real.congr'
  filter_upwards [] with k
  have hmeasure :
      (ν : Measure Z) (⋃ i : probabilityTVFinsetComplement k, f i) =
        ∑' i : probabilityTVFinsetComplement k, (ν : Measure Z) (f i) := by
    apply measure_iUnion
    · intro i j hij
      apply hd
      intro h
      exact hij (Subtype.ext h)
    · intro i
      exact hf i
  rw [Measure.real, hmeasure]

set_option maxHeartbeats 1000000 in
private theorem probabilityTV_real_finset_decomposition
    (ν : ProbabilityMeasure Z) {f : ℕ → Set Z}
    (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) (k : ℕ) :
    (ν : Measure Z).real (⋃ i, f i) =
      (∑ i ∈ Finset.range k, (ν : Measure Z).real (f i)) +
        (ν : Measure Z).real
          (⋃ i : probabilityTVFinsetComplement k, f i) := by
  have hU :
      (ν : Measure Z) (⋃ i, f i) =
        ∑' i, (ν : Measure Z) (f i) :=
    measure_iUnion hd hf
  have htail :
      (ν : Measure Z) (⋃ i : probabilityTVFinsetComplement k, f i) =
        ∑' i : probabilityTVFinsetComplement k, (ν : Measure Z) (f i) := by
    apply measure_iUnion
    · intro i j hij
      apply hd
      intro h
      exact hij (Subtype.ext h)
    · intro i
      exact hf i
  have hsplit :
      (∑ i ∈ Finset.range k, (ν : Measure Z) (f i)) +
          ∑' i : probabilityTVFinsetComplement k, (ν : Measure Z) (f i) =
        ∑' i, (ν : Measure Z) (f i) := by
    change
      (∑ i ∈ Finset.range k, (ν : Measure Z) (f i)) +
          ∑' i : ↥((Finset.range k : Set ℕ)ᶜ), (ν : Measure Z) (f i) =
        ∑' i, (ν : Measure Z) (f i)
    rw [tsum_subtype ((Finset.range k : Set ℕ)ᶜ)
      (fun i : ℕ => (ν : Measure Z) (f i)), sum_eq_tsum_indicator]
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro i
    by_cases hi : i < k <;> simp [Set.indicator, hi]
  have hsplit' :
      (ν : Measure Z) (⋃ i, f i) =
        (∑ i ∈ Finset.range k, (ν : Measure Z) (f i)) +
          (ν : Measure Z)
            (⋃ i : probabilityTVFinsetComplement k, f i) := by
    rw [hU, htail]
    exact hsplit.symm
  have htopU : (ν : Measure Z) (⋃ i, f i) ≠ ∞ :=
    measure_ne_top (ν : Measure Z) _
  have htopSum :
      (∑ i ∈ Finset.range k, (ν : Measure Z) (f i)) ≠ ∞ := by
    rw [ENNReal.sum_ne_top]
    intro i hi
    exact measure_ne_top (ν : Measure Z) _
  have htopTail :
      (ν : Measure Z) (⋃ i : probabilityTVFinsetComplement k, f i) ≠ ∞ := by
    apply ne_top_of_le_ne_top htopU
    apply measure_mono
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨(i : ℕ), hi⟩
  have hreal := congrArg ENNReal.toReal hsplit'
  rw [ENNReal.toReal_add htopSum htopTail,
    ENNReal.toReal_sum (fun i hi => measure_ne_top (ν : Measure Z) _)] at hreal
  simpa [Measure.real] using hreal

set_option maxHeartbeats 1000000 in
private theorem probabilityTVLimitReal_iUnion
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    {f : ℕ → Set Z} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    probabilityTVLimitReal μ (⋃ i, f i) =
      ∑' i, probabilityTVLimitReal μ (f i) := by
  let U : Set Z := ⋃ i, f i
  let S : ℝ := ∑' i, probabilityTVLimitReal μ (f i)
  have hnonneg : ∀ i, 0 ≤ probabilityTVLimitReal μ (f i) := by
    intro i
    exact probabilityTVLimitReal_nonneg hμ (f i) (hf i)
  have hpartial : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, probabilityTVLimitReal μ (f i)) ≤
        probabilityTVLimitReal μ U := by
    intro k
    simpa [U] using probabilityTVLimitReal_finset_le hμ hf hd k
  have hSsumm : Summable (fun i => probabilityTVLimitReal μ (f i)) := by
    apply summable_of_sum_range_le hnonneg
    intro k
    exact hpartial k
  have hSL : S ≤ probabilityTVLimitReal μ U := by
    exact Real.tsum_le_of_sum_range_le hnonneg (fun k => hpartial k)
  have hUS : probabilityTVLimitReal μ U ≤ S := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨N, hN⟩ := probabilityTV_cauchy_uniform hμ δ hδ
    let g : ℕ → Set Z := fun i => f i
    have htailT := probabilityTV_real_finset_compl_tendsto_zero
      (μ N) (fun i => hf i) hd
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_order.1 htailT).2 δ hδ)
    let V : Set Z := ⋃ i : probabilityTVFinsetComplement K, f i
    have htailN :
        (μ N : Measure Z).real V < δ := by
      simpa [V] using hK K (le_rfl)
    have hsumT : Tendsto
        (fun n => ∑ i ∈ Finset.range K, (μ n : Measure Z).real (f i)) atTop
          (𝓝 (∑ i ∈ Finset.range K, probabilityTVLimitReal μ (f i))) := by
      apply tendsto_finset_sum
      intro i hi
      exact probabilityTVLimitReal_tendsto hμ (f i) (hf i)
    have hsumEventually : ∀ᶠ n in atTop,
        (∑ i ∈ Finset.range K, (μ n : Measure Z).real (f i)) <
          (∑ i ∈ Finset.range K, probabilityTVLimitReal μ (f i)) + δ :=
      (tendsto_order.1 hsumT).2 _ (by linarith)
    have hpartialS :
        (∑ i ∈ Finset.range K, probabilityTVLimitReal μ (f i)) ≤ S := by
      dsimp [S]
      exact hSsumm.sum_le_tsum (Finset.range K) (fun i hi => hnonneg i)
    have hsumBound : ∀ᶠ n in atTop,
        (∑ i ∈ Finset.range K, (μ n : Measure Z).real (f i)) < S + δ :=
      hsumEventually.mono (fun n hn =>
        lt_of_lt_of_le hn (by
          simpa [add_comm] using (add_le_add_right hpartialS δ)))
    have hNevent : ∀ᶠ n in atTop, N ≤ n := eventually_ge_atTop N
    have hUnionBound : ∀ᶠ n in atTop,
        (μ n : Measure Z).real U < S + 3 * δ := by
      filter_upwards [hsumBound, hNevent] with n hsum hn
      have htv := hN n hn N (le_rfl)
      have htvtop : probabilityTV (μ n : Measure Z) (μ N : Measure Z) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          (probabilityTV_le_one _ _)
      have htvreal :
          (probabilityTV (μ n : Measure Z) (μ N : Measure Z)).toReal < δ := by
        have htvreal' :=
          (ENNReal.toReal_lt_toReal htvtop ENNReal.ofReal_ne_top).mpr htv
        simpa [ENNReal.toReal_ofReal hδ.le] using htvreal'
      have htail_le :
          (μ n : Measure Z).real V ≤ (μ N : Measure Z).real V + δ := by
        have htail_meas : MeasurableSet V := by
          dsimp [V]
          exact MeasurableSet.iUnion (fun i => hf i)
        have hone := probabilityTV_event_oneSided_le
          (μ n : Measure Z) (μ N : Measure Z)
          V htail_meas
        have hsumtop :
            (μ N : Measure Z) V +
                probabilityTV (μ n : Measure Z) (μ N : Measure Z) ≠ ∞ :=
          ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htvtop⟩
        have hreal := ENNReal.toReal_mono hsumtop hone
        rw [ENNReal.toReal_add (measure_ne_top _ _) htvtop] at hreal
        have hreal' :
            (μ n : Measure Z).real V ≤
              (μ N : Measure Z).real V +
                (probabilityTV (μ n : Measure Z) (μ N : Measure Z)).toReal := by
          simpa [Measure.real] using hreal
        linarith
      have hdec := probabilityTV_real_finset_decomposition
        (μ n) hf hd K
      rw [show (μ n : Measure Z).real U =
          (μ n : Measure Z).real (⋃ i, f i) by rfl, hdec]
      dsimp [δ, V] at htailN hsum htail_le htvreal ⊢
      linarith
    have hlimit := probabilityTVLimitReal_tendsto hμ U (MeasurableSet.iUnion hf)
    have hupper : probabilityTVLimitReal μ U ≤ S + 3 * δ :=
      le_of_tendsto hlimit (hUnionBound.mono (fun n hn => hn.le))
    dsimp [δ] at hupper
    linarith
  exact le_antisymm hUS hSL

private theorem probabilityTVLimitReal_univ
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ) :
    probabilityTVLimitReal μ Set.univ = 1 := by
  apply tendsto_nhds_unique (probabilityTVLimitReal_tendsto hμ Set.univ
    MeasurableSet.univ)
  simpa [Measure.real] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

private noncomputable def probabilityTVLimitMeasure
    (μ : ℕ → ProbabilityMeasure Z) (hμ : probabilityTVCauchy μ) : Measure Z :=
  Measure.ofMeasurable
    (fun A _ => probabilityTVLimitValue μ A)
    (by
      rw [probabilityTVLimitValue, probabilityTVLimitReal_empty hμ]
      simp)
    (by
      intro f hf hd
      rw [probabilityTVLimitValue,
        probabilityTVLimitReal_iUnion hμ hf hd]
      apply ENNReal.ofReal_tsum_of_nonneg
        (fun i => probabilityTVLimitReal_nonneg hμ (f i) (hf i))
      apply summable_of_sum_range_le
        (fun i => probabilityTVLimitReal_nonneg hμ (f i) (hf i))
      intro k
      exact probabilityTVLimitReal_finset_le hμ hf hd k)

private theorem probabilityTVLimitMeasure_apply
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    (A : Set Z) (hA : MeasurableSet A) :
    probabilityTVLimitMeasure μ hμ A = probabilityTVLimitValue μ A := by
  unfold probabilityTVLimitMeasure
  exact Measure.ofMeasurable_apply A hA

private theorem probabilityTVLimitMeasure_real_apply
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ)
    (A : Set Z) (hA : MeasurableSet A) :
    (probabilityTVLimitMeasure μ hμ).real A =
      probabilityTVLimitReal μ A := by
  rw [Measure.real, probabilityTVLimitMeasure_apply hμ A hA,
    probabilityTVLimitValue]
  exact ENNReal.toReal_ofReal
    (probabilityTVLimitReal_nonneg hμ A hA)

private theorem probabilityTVLimitMeasure_univ
    {μ : ℕ → ProbabilityMeasure Z} (hμ : probabilityTVCauchy μ) :
    probabilityTVLimitMeasure μ hμ Set.univ = 1 := by
  rw [probabilityTVLimitMeasure_apply hμ Set.univ MeasurableSet.univ,
    probabilityTVLimitValue,
    probabilityTVLimitReal_univ hμ]
  simp

theorem probabilityMeasure_exists_probabilityTV_tendsto_of_cauchy
    (μ : ℕ → ProbabilityMeasure Z) (hμ : probabilityTVCauchy μ) :
    ∃ ν : ProbabilityMeasure Z,
      Tendsto (fun n => probabilityTV (μ n : Measure Z) (ν : Measure Z)) atTop
        (𝓝 0) := by
  let M : Measure Z := probabilityTVLimitMeasure μ hμ
  have hM_univ : M Set.univ = 1 := by
    simpa [M] using probabilityTVLimitMeasure_univ hμ
  let ν : ProbabilityMeasure Z := ⟨M, ⟨hM_univ⟩⟩
  have hνreal (A : Set Z) (hA : MeasurableSet A) :
      (ν : Measure Z).real A = probabilityTVLimitReal μ A := by
    change M.real A = probabilityTVLimitReal μ A
    simpa [M] using probabilityTVLimitMeasure_real_apply hμ A hA
  refine ⟨ν, ?_⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall (fun n =>
      lt_of_lt_of_le ha (bot_le : (0 : ℝ≥0∞) ≤
        probabilityTV (μ n : Measure Z) (ν : Measure Z)))
  · intro b hb
    by_cases hbtop : b = ∞
    · subst b
      exact Eventually.of_forall (fun n =>
        (lt_top_iff_ne_top).2
          (ne_top_of_le_ne_top ENNReal.one_ne_top
            (probabilityTV_le_one _ _)))
    · have hbreal : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbtop
      let c : ℝ := b.toReal / 2
      have hc : 0 < c := by dsimp [c]; linarith
      obtain ⟨N, hN⟩ := probabilityTV_cauchy_uniform hμ c hc
      filter_upwards [eventually_ge_atTop N] with n hn
      have hTVle :
          probabilityTV (μ n : Measure Z) (ν : Measure Z) ≤
            ENNReal.ofReal c := by
        apply iSup_le
        intro A
        apply iSup_le
        intro hA
        have hdiffT : Tendsto
            (fun m => |(μ n : Measure Z).real A -
              (μ m : Measure Z).real A|) atTop
              (𝓝 |(μ n : Measure Z).real A - probabilityTVLimitReal μ A|) := by
          exact (tendsto_const_nhds.sub
            (probabilityTVLimitReal_tendsto hμ A hA)).abs
        have hdiffEvent : ∀ᶠ m in atTop,
            |(μ n : Measure Z).real A - (μ m : Measure Z).real A| ≤ c := by
          filter_upwards [eventually_ge_atTop N] with m hm
          have hpair := hN n hn m hm
          have hevent := probabilityTV_event_le
            (μ n : Measure Z) (μ m : Measure Z) A hA
          have hlt : ENNReal.ofReal
              |(μ n : Measure Z).real A - (μ m : Measure Z).real A| <
                ENNReal.ofReal c := lt_of_le_of_lt hevent hpair
          exact ((ENNReal.ofReal_lt_ofReal_iff hc).mp hlt).le
        have hdiff_le := le_of_tendsto hdiffT hdiffEvent
        have hdiffν :
            |(μ n : Measure Z).real A - (ν : Measure Z).real A| ≤ c := by
          simpa [hνreal A hA] using hdiff_le
        exact ENNReal.ofReal_le_ofReal hdiffν
      rw [← ENNReal.ofReal_toReal hbtop]
      exact lt_of_le_of_lt hTVle
        ((ENNReal.ofReal_lt_ofReal_iff hbreal).2 (by dsimp [c]; linarith))


end FormalDP
