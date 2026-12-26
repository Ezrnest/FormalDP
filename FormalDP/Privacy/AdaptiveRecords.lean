import FormalDP.Privacy.Composition
import FormalDP.Probability.IndependentRecords
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Rényi privacy of adaptive records

Conditional bounds are needed only at realized histories. Inside a round
independent unchanged releases leave the cost of the changed site exact.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Classical
namespace FormalDP

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Adaptive composition on almost every public history. No condition is
placed on null histories, and the bound need not be strictly positive. -/
theorem renyiDivergence_adaptive_ae_le [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (a : RenyiOrder) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (b c : ℝ) (hbase : renyiDivergence a P Q ≤ (b : EReal))
    (hstage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ (c : EReal)) :
    renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ ((b + c : ℝ) : EReal) := by
  obtain ⟨x,hx⟩ := hstage.exists
  have hc := (renyiDivergence_nonneg a (K x) (L x)).trans hx
  obtain ⟨N,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hstage)
  let K' := Kernel.piecewise hm L K
  have hk : K' =ᵐ[P] K := by
    have hN : ∀ᵐ y ∂P, y ∉ N := by simpa [ae_iff] using hz
    filter_upwards [hN] with y hy
    simp [K', Kernel.piecewise_apply, hy]
  rw [← Measure.compProd_congr hk]
  refine renyiDivergence_adaptive_le a P Q hQP K' L b c hbase fun y => ?_
  by_cases hy : y ∈ N
  · simpa only [K', Kernel.piecewise_apply, ite_eq_left hy, renyiDivergence_self] using hc
  · simp only [K', Kernel.piecewise_apply, ite_eq_right hy]
    exact of_not_not fun h => hy (hs h)

/-- Adding independent randomness to the right preserves every order,
even when the two input laws are mutually singular. -/
theorem renyiDivergence_prod_same_right (a : RenyiOrder)
    (R : Measure X) (P Q : Measure Y) [IsProbabilityMeasure R]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    renyiDivergence a (P.prod R) (Q.prod R) = renyiDivergence a P Q := by
  let K := (Kernel.id : Kernel Y Y) ×ₖ Kernel.const Y R
  have he (μ : Measure Y) [IsProbabilityMeasure μ] : μ.bind K = μ.prod R := by
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.prod_apply hA]
    refine lintegral_congr fun y => ?_
    unfold K
    rw [Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hA]
  apply le_antisymm
  · simpa only [he] using renyiDivergence_kernel_le a P Q K
  · simpa using renyiDivergence_map_le a (P.prod R) (Q.prod R) Prod.fst measurable_fst

/-- Publish all independent sites when only one local law changes. -/
theorem renyiDivergence_pi_single {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ j, MeasurableSpace (M j)] (a : RenyiOrder) (P Q : ∀ j, Measure (M j))
    [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)]
    (i : ι) (h : ∀ j, j ≠ i → P j = Q j) :
    renyiDivergence a (Measure.pi P) (Measure.pi Q) = renyiDivergence a (P i) (Q i) := by
  let f := fun z : M i × (∀ j, M j) => Function.update z.2 i z.1
  have he : Function.update Q i (P i) = P := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · rw [Function.update_of_ne hj, h j hj]
  apply le_antisymm
  · have hb := renyiDivergence_map_le a ((P i).prod (Measure.pi Q))
      ((Q i).prod (Measure.pi Q)) f (measurable_dependent_update i)
    unfold f at hb
    rw [pi_dependent_update_replace, pi_dependent_update_replace, he,
      Function.update_eq_self, renyiDivergence_prod_same_right] at hb
    exact hb
  · have hb := renyiDivergence_map_le a (Measure.pi P) (Measure.pi Q) _ (measurable_pi_apply i)
    rw [(measurePreserving_eval P i).map_eq, (measurePreserving_eval Q i).map_eq] at hb
    exact hb

end FormalDP
end
