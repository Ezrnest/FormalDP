import FormalDP.Privacy.AdaptiveRecords

/-!
# Adaptive Rényi composition with a pathwise bound

Continuation kernels are constructed backwards. At a given prefix
the remaining allowance is fixed, even when the next cost is a function
of the prefix. All the intermediate conditions are almost sure.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

/-- Composition when only the last state is kept. -/
private theorem bind_countable {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace.CountableOrCountablyGenerated U V]
    (a : RenyiOrder) (P Q : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (K L : Kernel U V) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P.bind K) (Q.bind L) ≤ ((b + c : ℝ) : EReal) := by
  have hp := renyiDivergence_map_le a (P ⊗ₘ K) (Q ⊗ₘ L) Prod.snd measurable_snd
  change renyiDivergence a (P ⊗ₘ K).snd (Q ⊗ₘ L).snd ≤ _ at hp
  rw [Measure.snd_compProd, Measure.snd_compProd] at hp
  exact hp.trans (renyiDivergence_adaptive_ae_le a P Q hQP K L b c hbase hstage)

/-- The likelihood statistic takes values in a countably generated
space and preserves the full divergence. Only its conditional laws
require the countably generated version of adaptive composition. -/
theorem renyiDivergence_bind_adaptive_ae_le {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V]
    (a : RenyiOrder) (P Q : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (K L : Kernel U V) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P.bind K) (Q.bind L) ≤ ((b + c : ℝ) : EReal) := by
  have hac : K ∘ₘ P ≪ L ∘ₘ Q := by
    refine Measure.AbsolutelyContinuous.comp
      ((renyiDivergence_le_iff_ac_integral a P Q b).mp hbase).1 ?_
    filter_upwards [hstage] with x hx using
      ((renyiDivergence_le_iff_ac_integral a _ _ c).mp hx).1
  let f := fun y => ((K ∘ₘ P).rnDeriv (L ∘ₘ Q) y).toReal
  have hf : Measurable f := ((K ∘ₘ P).measurable_rnDeriv (L ∘ₘ Q)).ennreal_toReal
  letI : IsMarkovKernel (K.map f) := Kernel.IsMarkovKernel.map _ hf
  letI : IsMarkovKernel (L.map f) := Kernel.IsMarkovKernel.map _ hf
  have h : ∀ᵐ x ∂P, renyiDivergence a (K.map f x) (L.map f x) ≤ (c : EReal) := by
    filter_upwards [hstage] with x hx
    rw [Kernel.map_apply _ hf, Kernel.map_apply _ hf]
    exact (renyiDivergence_map_le a _ _ f hf).trans hx
  have hm := bind_countable a P Q hQP _ _ b c hbase h
  change renyiDivergence a (K.map f ∘ₘ P) (L.map f ∘ₘ Q) ≤ _ at hm
  rw [← Measure.map_comp P K hf, ← Measure.map_comp Q L hf] at hm
  exact (renyiDivergence_map_likelihood a _ _ hac) ▸ hm

/-- Keeping the entire history is allowed for arbitrary measurable
spaces, even if the second release admits no countable generator. -/
theorem renyiDivergence_joint_ae_le {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V]
    (a : RenyiOrder) (P Q : Measure U) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (K L : Kernel U V) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ ((b + c : ℝ) : EReal) := by
  rw [Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod]
  refine renyiDivergence_bind_adaptive_ae_le a _ _ hQP _ _ b c hbase ?_
  filter_upwards [hstage] with x hx
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.dirac_prod]
  exact (renyiDivergence_map_le a _ _ _ measurable_prodMk_left).trans hx

/-- Pathwise composition for two inhomogeneous Markov chains. `spent`
and `cost` are in Rényi divergence units at the specified order. They
are used only in almost sure statements. No uniform cap on the cost
of a particular step is needed. -/
theorem renyiDivergence_pathwise_le {S : ℕ → Type*} [∀ t, MeasurableSpace (S t)]
    (a : RenyiOrder) (T : ℕ)
    (P Q : (t : ℕ) → Measure (S t))
    [∀ t, IsProbabilityMeasure (P t)] [∀ t, IsProbabilityMeasure (Q t)]
    (K L : (t : ℕ) → Kernel (S t) (S (t+1)))
    [∀ t, IsMarkovKernel (K t)] [∀ t, IsMarkovKernel (L t)]
    (hP : ∀ t, t < T → P (t+1) = (P t).bind (K t))
    (hQ : ∀ t, t < T → Q (t+1) = (Q t).bind (L t))
    (b B : ℝ) (hbase : renyiDivergence a (P 0) (Q 0) ≤ (b : EReal)) (hrev : Q 0 ≪ P 0)
    (spent cost : (t : ℕ) → S t → ℝ)
    (hzero : ∀ s, spent 0 s = 0)
    (hstep : ∀ t, t < T → ∀ᵐ s ∂P t, L t s ≪ K t s ∧
      renyiDivergence a (K t s) (L t s) ≤ (cost t s : EReal) ∧
      ∀ᵐ s' ∂K t s, spent (t+1) s' = spent t s + cost t s)
    (hcap : ∀ᵐ s ∂P T, spent T s ≤ B) :
    renyiDivergence a (P T) (Q T) ≤ ((b + B : ℝ) : EReal) := by
  have continuation (t : ℕ) (ht : t ≤ T) :
      ∃ U V : Kernel (S t) (S T), IsMarkovKernel U ∧ IsMarkovKernel V ∧
        P T = (P t).bind U ∧ Q T = (Q t).bind V ∧
        ∀ᵐ s ∂P t, renyiDivergence a (U s) (V s) ≤ ((B - spent t s : ℝ) : EReal) := by
    induction ht using Nat.decreasingInduction with
    | self =>
      refine ⟨Kernel.id, Kernel.id, inferInstance, inferInstance, ?_, ?_, ?_⟩
      · exact Measure.bind_dirac.symm
      · exact Measure.bind_dirac.symm
      · filter_upwards [hcap] with s hs
        rw [renyiDivergence_self]
        exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hs)
    | of_succ t ht ih =>
      obtain ⟨U,V,hU,hV,hPU,hQV,hUV⟩ := ih
      refine ⟨U ∘ₖ K t, V ∘ₖ L t, inferInstance, inferInstance, ?_, ?_, ?_⟩
      · rw [← Measure.comp_assoc, ← hP t ht]
        exact hPU
      · rw [← Measure.comp_assoc, ← hQ t ht]
        exact hQV
      · rw [hP t ht] at hUV
        filter_upwards [hstep t ht, Measure.ae_ae_of_ae_bind (K t).aemeasurable hUV]
          with s hs htail
        rw [Kernel.comp_apply, Kernel.comp_apply,
          show B - spent t s = cost t s + (B - (spent t s + cost t s)) by ring]
        refine renyiDivergence_bind_adaptive_ae_le a _ _ hs.1 _ _ _ _ hs.2.1 ?_
        filter_upwards [hs.2.2, htail] with z hz hz'
        rwa [← hz]
  obtain ⟨U,V,hU,hV,hPU,hQV,hUV⟩ := continuation 0 (Nat.zero_le T)
  rw [hPU,hQV]
  refine renyiDivergence_bind_adaptive_ae_le a _ _ hrev _ _ _ _ hbase ?_
  simpa only [hzero,sub_zero] using hUV

end FormalDP
end
