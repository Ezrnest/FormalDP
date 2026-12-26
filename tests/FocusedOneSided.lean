import FormalDP.Privacy.RenyiComposition

/-! The exceptional history has positive mass under the second law only. -/

open FormalDP MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
private def P : Measure Bool := Measure.dirac false
private def Q : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
private def a : RenyiOrder := ⟨2, by norm_num⟩

private instance : IsProbabilityMeasure P := by unfold P; infer_instance
private instance : IsProbabilityMeasure Q := by
  constructor
  simp [Q, ENNReal.inv_two_add_inv_two]

-- The first kernel echoes the history. The second always outputs false.
private def K : Kernel Bool Bool := Kernel.id
private def L : Kernel Bool Bool := Kernel.const Bool P

private instance : IsMarkovKernel K := by unfold K; infer_instance
private instance : IsMarkovKernel L := by unfold L; infer_instance

-- The base likelihood ratio is two at false and zero at true.
private theorem base : renyiDivergence a P Q = (Real.log 2 : ℝ) := by
  let w : Bool → ℝ≥0∞ := fun x => if x then 0 else 2
  have hw : Measurable w := measurable_of_countable _
  have he : Q.withDensity w = P := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    rw [Q, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    by_cases h : false ∈ s <;> by_cases h' : true ∈ s <;>
      simp [P, w, h, h', ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
  have hPQ : P ≪ Q := he ▸ withDensity_absolutelyContinuous Q w
  have hm : renyiMoment a P Q = 2 := by
    rw [renyiMoment_of_ac a _ _ hPQ]
    have hr := Measure.rnDeriv_withDensity Q hw
    rw [he] at hr
    refine (lintegral_congr_ae (hr.mono fun x hx => congrArg
      (fun y => y ^ (a : ℝ)) hx)).trans ?_
    simp [Q, lintegral_smul_measure, lintegral_add_measure, w, a, sq, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
  rw [renyiDivergence_finite_formula a _ _ (by simp [hm]) (by simp [hm]), hm]
  norm_num [a]

private theorem stage : ∀ᵐ x ∂P, renyiDivergence a (K x) (L x) ≤ ((0 : ℝ) : EReal) := by
  rw [P, ae_dirac_iff (Set.to_countable _).measurableSet]
  simp [K, Kernel.id_apply, L, P, renyiDivergence_self]

example : ¬ Q ≪ P := by
  intro h
  have := h (show P {true} = 0 by simp [P])
  simp [Q] at this

example : Q {true} = 2⁻¹ ∧ renyiDivergence a (K true) (L true) = ⊤ := by
  refine ⟨by simp [Q], renyiDivergence_of_not_ac _ _ _ ?_⟩
  intro h
  have := h (show L true {true} = 0 by simp [L, P])
  simp [K, Kernel.id_apply] at this

-- Retaining the first coordinate makes the one-sided bound exact.
example : renyiDivergence a (P ⊗ₘ K) (Q ⊗ₘ L) = (Real.log 2 : ℝ) := by
  apply le_antisymm
  · simpa only [add_zero] using
      renyiDivergence_adaptive_ae_le a P Q K L (Real.log 2) 0 base.le stage
  · have h := renyiDivergence_map_le a (P ⊗ₘ K) (Q ⊗ₘ L) Prod.fst measurable_fst
    change renyiDivergence a (P ⊗ₘ K).fst (Q ⊗ₘ L).fst ≤ _ at h
    simpa only [Measure.fst_compProd, base] using h

example : renyiDivergence a (K ∘ₘ P) (L ∘ₘ P) ≤ ((0 : ℝ) : EReal) :=
  renyiDivergence_mixture_ae_le a P K L 0 stage

end
