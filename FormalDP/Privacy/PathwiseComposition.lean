import FormalDP.Privacy.RenyiComposition

/-!
# Adaptive Rényi composition with a pathwise bound

Continuation kernels are constructed backwards. At a given prefix
the remaining allowance is fixed, even when the next cost is a function
of the prefix. All the intermediate conditions are almost sure.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace FormalDP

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
    (b B : ℝ) (hbase : renyiDivergence a (P 0) (Q 0) ≤ (b : EReal))
    (spent cost : (t : ℕ) → S t → ℝ)
    (hzero : ∀ s, spent 0 s = 0)
    (hstep : ∀ t, t < T → ∀ᵐ s ∂P t,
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
        refine renyiDivergence_bind_adaptive_ae_le a _ _ _ _ _ _ hs.1 ?_
        filter_upwards [hs.2, htail] with z hz hz'
        rwa [← hz]
  obtain ⟨U,V,hU,hV,hPU,hQV,hUV⟩ := continuation 0 (Nat.zero_le T)
  rw [hPU,hQV]
  refine renyiDivergence_bind_adaptive_ae_le a _ _ _ _ _ _ hbase ?_
  simpa only [hzero,sub_zero] using hUV

end FormalDP
end
