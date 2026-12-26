import FormalDP.Privacy.ZCDP

/-!
# Rényi moments and divergence bounds for finite product measures

The coordinate spaces may be different. The moment identity also holds
for empty products and infinite moments.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

private theorem renyiMoment_dependent_fin (a : RenyiOrder) (n : ℕ)
    {D : Fin n → Type*} [∀ i, MeasurableSpace (D i)]
    (P Q : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    renyiMoment a (Measure.pi P) (Measure.pi Q) = ∏ i, renyiMoment a (P i) (Q i) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty P, Measure.pi_of_empty Q]
    simp [renyiMoment_self]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove D 0
    rw [← renyiMoment_measurableEquiv a (Measure.pi P) (Measure.pi Q) e,
      (measurePreserving_piFinSuccAbove P 0).map_eq,
      (measurePreserving_piFinSuccAbove Q 0).map_eq, renyiMoment_prod, ih, Fin.prod_univ_succ]
    rfl

variable {ι : Type*} [Fintype ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]

/-- Finite products, including heterogeneous spaces and infinite moments. -/
theorem renyiMoment_fintype (a : RenyiOrder) (P Q : ∀ i, Measure (D i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    renyiMoment a (Measure.pi P) (Measure.pi Q) = ∏ i, renyiMoment a (P i) (Q i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← Measure.pi_map_piCongrLeft e P, ← Measure.pi_map_piCongrLeft e Q,
    renyiMoment_measurableEquiv, renyiMoment_dependent_fin]
  exact e.prod_comp (fun i => renyiMoment a (P i) (Q i))

theorem renyiDivergence_fintype_le (a : RenyiOrder) (P Q : ∀ i, Measure (D i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (c : ι → ℝ) (hc : ∀ i, renyiDivergence a (P i) (Q i) ≤ (c i : EReal)) :
    renyiDivergence a (Measure.pi P) (Measure.pi Q) ≤ ((∑ i, c i : ℝ) : EReal) := by
  rw [renyiDivergence_le_iff_moment, renyiMoment_fintype, Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_le_prod fun i _ => (renyiDivergence_le_iff_moment a _ _ _).mp (hc i)

/-- Independent noise has unit likelihood moment, including for singular input laws. -/
theorem renyiDivergence_prod_same_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (a : RenyiOrder) (R : Measure X) (P Q : Measure Y) [IsProbabilityMeasure R]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    renyiDivergence a (P.prod R) (Q.prod R) = renyiDivergence a P Q := by
  simp [renyiDivergence, renyiMoment_prod, renyiMoment_self]

/-- Only the varying coordinate contributes to the divergence of the product. -/
theorem renyiDivergence_pi_single {M : ι → Type*} [∀ j, MeasurableSpace (M j)]
    (a : RenyiOrder) (P Q : ∀ j, Measure (M j))
    [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)]
    (i : ι) (h : ∀ j, j ≠ i → P j = Q j) :
    renyiDivergence a (Measure.pi P) (Measure.pi Q) = renyiDivergence a (P i) (Q i) := by
  unfold renyiDivergence
  rw [renyiMoment_fintype, Finset.prod_eq_single i]
  · intro j _ hji
    rw [h j hji, renyiMoment_self]
  · simp

end FormalDP
end
