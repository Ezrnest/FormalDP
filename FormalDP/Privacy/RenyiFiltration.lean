import FormalDP.Privacy.ZCDP
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Martingale.Convergence

/-!
# Rényi privacy from finite observations

The divergence of two laws on an increasing sequence of observations
is the supremum of the divergences on the finite stages, provided the
observations generate the whole sigma-algebra. Absolute continuity
at every finite stage alone would be insufficient. A uniform moment
bound controls small events, and the upward theorem recovers the full
likelihood ratio.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology symmDiff
namespace FormalDP
variable {X : Type*} [m : MeasurableSpace X]

/-- Hölder's inequality on an event, including zero-probability events. -/
theorem renyiMoment_event_le (a : RenyiOrder) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {C : ℝ≥0∞} (hC : C ≠ ∞) (h : renyiMoment a P Q ≤ C) (s : Set X) :
    P s ≤ C ^ (1 / (a : ℝ)) * (Q s) ^ (1 / Real.conjExponent (a : ℝ)) := by
  have hac : P ≪ Q := by
    by_contra hn
    rw [(renyiMoment_eq_top_iff a P Q).mpr (.inl hn)] at h
    exact hC (top_unique h)
  rw [renyiMoment_of_ac _ _ _ hac] at h
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (Q.restrict s)
    (Real.HolderConjugate.conjExponent a.property)
    (P.measurable_rnDeriv Q).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ, Measure.setLIntegral_rnDeriv hac] at hh
  exact hh.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
    ((setLIntegral_le_lintegral s _).trans h)
    (one_div_nonneg.mpr (zero_le_one.trans a.property.le))) _)

private theorem absCont_of_event_bounds (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (F : Filtration ℕ m)
    (hF : (⨆ i, F i) = m) {C : ℝ≥0∞} (hC : C ≠ ∞) {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ∀ s, MeasurableSet[F i] s → P s ≤ C * Q s ^ r) : P ≪ Q := by
  let A := {s : Set X | ∃ i, MeasurableSet[F i] s}
  have ha : IsSetRing A := by
    refine ⟨⟨0, @MeasurableSet.empty X (F 0)⟩, ?_, ?_⟩
    · rintro s t ⟨i,hi⟩ ⟨j,hj⟩
      exact ⟨max i j, MeasurableSet.union (F.mono (le_max_left i j) s hi) (F.mono (le_max_right i j) t hj)⟩
    · rintro s t ⟨i,hi⟩ ⟨j,hj⟩
      exact ⟨max i j, MeasurableSet.diff (F.mono (le_max_left i j) s hi) (F.mono (le_max_right i j) t hj)⟩
  have hu : ∃ D, D.Countable ∧ D ⊆ A ∧ (P + Q) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr ⟨0, .univ⟩, by simp⟩
  have hg : m = MeasurableSpace.generateFrom A := by
    refine le_antisymm (hF.ge.trans ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact iSup_le fun i s hs => MeasurableSpace.measurableSet_generateFrom (s := A) ⟨i,hs⟩
    · rintro s ⟨i,hs⟩
      exact F.le i s hs
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hq
  have ht : Tendsto (fun ε : ℝ≥0∞ => C * ε ^ r + ε) (𝓝[>] 0) (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul
      (ENNReal.continuous_rpow_const (y := r) |>.continuousWithinAt
        (x := (0 : ℝ≥0∞)) (s := Set.Ioi 0)) (.inr hC)
    simpa [ENNReal.zero_rpow_of_pos hr] using hh.add (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨t,⟨i,hi⟩,hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing ha hu hg hs hε
  rw [Measure.add_apply] at hlt
  have hqt : Q t ≤ ε := by
    calc
      Q t ≤ Q (s ∪ (t ∆ s)) := measure_mono (by intro x hx; by_cases hs : x ∈ s <;> simp [Set.mem_symmDiff,hx,hs])
      _ ≤ Q s + Q (t ∆ s) := measure_union_le _ _
      _ ≤ ε := by rw [hq, zero_add]; exact le_trans le_add_self hlt.le
  calc
    P s ≤ P (t ∪ (t ∆ s)) := measure_mono (by intro x hx; by_cases ht : x ∈ t <;> simp [Set.mem_symmDiff,hx,ht])
    _ ≤ P t + P (t ∆ s) := measure_union_le _ _
    _ ≤ _ := add_le_add ((h i t hi).trans (mul_le_mul_right (ENNReal.rpow_le_rpow hqt hr.le) _))
      (le_trans le_self_add hlt.le)

variable {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    (a : RenyiOrder) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : (i : ℕ) → X → Y i) (hf : ∀ i, Measurable (f i))
    (hmono : Monotone (fun i => MeasurableSpace.comap (f i) inferInstance))
    (hgen : (⨆ i, MeasurableSpace.comap (f i) inferInstance) = m)

include hf hmono hgen

/-- A fixed order strictly above one suffices to rule out singular
mass in the limit. No limiting absolute continuity is assumed. -/
theorem absCont_of_renyiMoment_maps {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ i, renyiMoment a (P.map (f i)) (Q.map (f i)) ≤ C) : P ≪ Q := by
  let F : Filtration ℕ m := ⟨_, hmono, fun i => (hf i).comap_le⟩
  have ha : 0 < (a : ℝ) := zero_lt_one.trans a.property
  have hr : 0 < 1 / Real.conjExponent (a : ℝ) :=
    one_div_pos.mpr (div_pos ha (sub_pos.mpr a.property))
  apply absCont_of_event_bounds P Q F hgen
    (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr ha.le) hC) hr
  intro i s hs
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  haveI : IsProbabilityMeasure (P.map (f i)) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
  haveI : IsProbabilityMeasure (Q.map (f i)) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
  rw [← Measure.map_apply (hf i) ht, ← Measure.map_apply (hf i) ht]
  exact renyiMoment_event_le a _ _ hC (h i) t

/-- The order-a Rényi moment on all observations, with the extended
convention at singular laws or infinite moments. -/
theorem renyiMoment_eq_iSup_maps :
    renyiMoment a P Q = ⨆ i, renyiMoment a (P.map (f i)) (Q.map (f i)) := by
  let C := ⨆ i, renyiMoment a (P.map (f i)) (Q.map (f i))
  refine le_antisymm ?_ (iSup_le fun i => renyiMoment_map_le a P Q (f i) (hf i))
  change renyiMoment a P Q ≤ C
  by_cases hC : C = ∞
  · rw [hC]; exact le_top
  have hU (i) : renyiMoment a (P.map (f i)) (Q.map (f i)) ≤ C :=
    le_iSup (fun j => renyiMoment a (P.map (f j)) (Q.map (f j))) i
  have hac := absCont_of_renyiMoment_maps a P Q f hf hmono hgen hC hU
  let F : Filtration ℕ m := ⟨_, hmono, fun i => (hf i).comap_le⟩
  let g := fun x => (P.rnDeriv Q x).toReal
  let u := fun (i : ℕ) (x : X) => ENNReal.ofReal ((Q[g | F i] x) ^ (a : ℝ))
  have hg : Integrable g Q := Measure.integrable_toReal_rnDeriv
  have hm : StronglyMeasurable[⨆ i, F i] g := by
    rw [show (⨆ i, F i) = m from hgen]
    exact (P.measurable_rnDeriv Q).ennreal_toReal.stronglyMeasurable
  have hu (i : ℕ) : Measurable (u i) := by
    have hc : Measurable (Q[g | F i]) := stronglyMeasurable_condExp.measurable.mono (F.le i) le_rfl
    exact (hc.pow_const (a : ℝ)).ennreal_ofReal
  have hb (i : ℕ) : ∫⁻ x, u i x ∂Q ≤ C := by
    haveI : IsProbabilityMeasure (P.map (f i)) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
    haveI : IsProbabilityMeasure (Q.map (f i)) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
    apply le_trans _ (hU i)
    rw [renyiMoment_of_ac _ _ _ (hac.map (hf i)), lintegral_rnDeriv_rpow_eq,
      lintegral_map (by fun_prop) (hf i)]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [toReal_rnDeriv_map hac (hf i)] with x hx
    rw [hx]
  rw [renyiMoment_of_ac a P Q hac, lintegral_rnDeriv_rpow_eq]
  refine le_trans ?_ ((lintegral_liminf_le (μ := Q) (u := atTop) hu).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hb).frequently))
  apply lintegral_mono_ae
  filter_upwards [hg.tendsto_ae_condExp (ℱ := F) hm] with x hx
  have ht : Tendsto (fun i => u i x) atTop (𝓝 (ENNReal.ofReal ((g x) ^ (a : ℝ)))) :=
    ENNReal.tendsto_ofReal ((Real.continuous_rpow_const
      (zero_le_one.trans a.property.le)).continuousAt.tendsto.comp hx)
  exact ht.liminf_eq.ge

theorem renyiDivergence_le_iff_maps (b : ℝ) :
    renyiDivergence a P Q ≤ (b : EReal) ↔
      ∀ i, renyiDivergence a (P.map (f i)) (Q.map (f i)) ≤ (b : EReal) := by
  haveI (i : ℕ) : IsProbabilityMeasure (P.map (f i)) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
  haveI (i : ℕ) : IsProbabilityMeasure (Q.map (f i)) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
  simp_rw [renyiDivergence_le_iff_moment]
  rw [renyiMoment_eq_iSup_maps a P Q f hf hmono hgen, iSup_le_iff]

/-- Exact recovery, even when the divergence on the limit is infinite. -/
theorem renyiDivergence_eq_iSup_maps :
    renyiDivergence a P Q = ⨆ i, renyiDivergence a (P.map (f i)) (Q.map (f i)) := by
  let g := fun i => renyiDivergence a (P.map (f i)) (Q.map (f i))
  refine le_antisymm ?_ (iSup_le fun i => renyiDivergence_map_le a P Q (f i) (hf i))
  haveI : IsProbabilityMeasure (P.map (f 0)) := Measure.isProbabilityMeasure_map (hf 0).aemeasurable
  haveI : IsProbabilityMeasure (Q.map (f 0)) := Measure.isProbabilityMeasure_map (hf 0).aemeasurable
  have hn : (0 : EReal) ≤ ⨆ i, g i :=
    (renyiDivergence_nonneg a _ _).trans (le_iSup g 0)
  change _ ≤ ⨆ i, g i
  generalize he : (⨆ i, g i) = v at hn ⊢
  induction v with
  | bot => exact False.elim (not_le_of_gt EReal.bot_lt_zero hn)
  | top => exact le_top
  | coe b =>
    apply (renyiDivergence_le_iff_maps a P Q f hf hmono hgen b).mpr
    exact fun i => (le_iSup g i).trans_eq he

end FormalDP
end
