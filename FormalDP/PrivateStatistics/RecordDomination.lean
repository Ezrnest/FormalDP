import FormalDP.PrivateStatistics.RecordTranscript
import FormalDP.Probability.DominatedKernel

/-!
# Common transcript reference from sample privacy

In Definition II.2 a path through single-record replacements connects
any two input data sets. Every randomized input law then gives a common
reference for every parameter, even when the input supports change.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open scoped NNReal

namespace IsRecordPrivate

private theorem ac_of_coordinates {I W : Type*} [Fintype I] [MeasurableSpace W]
    {A : I → Type*} (P : (∀ i, A i) → Measure W)
    (h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → P x ≪ P y)
    (x y : ∀ i, A i) : P x ≪ P y := by
  classical
  let z (S : Finset I) : ∀ i, A i := fun i => if i ∈ S then y i else x i
  have ht (S : Finset I) : P x ≪ P (z S) := by
    induction S using Finset.induction_on with
    | empty => simpa [z] using Measure.AbsolutelyContinuous.refl (P x)
    | @insert i S _ ih =>
      refine ih.trans (h i _ _ ?_)
      intro j hj
      simp [z,hj]
  simpa [z] using ht Finset.univ

variable {ι W : Type*} [Fintype ι] [MeasurableSpace W] {n : ι → ℕ} {ρ : ι → ℝ}
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    {K : Kernel (RecordData D) W} [IsMarkovKernel K] (h : IsRecordPrivate K ρ)

include h

theorem absolutelyContinuous (x y : RecordData D) : K x ≪ K y := by
  classical
  refine ac_of_coordinates K ?_ x y
  intro i x y hxy
  let f := Function.update x i
  have he : f (y i) = y := by
    funext j
    by_cases hj : j = i
    · subst j
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hj _ _).trans (hxy j hj)
  have hk : ∀ j (a b : ∀ k, D i k), (∀ k, k ≠ j → a k = b k) → K (f a) ≪ K (f b) := by
    intro j a b hab
    by_cases hj : a j = b j
    · have heq : a = b := funext fun k => by
        by_cases hh : k = j
        · exact hh.symm ▸ hj
        · exact hab k hh
      rw [heq]
    have ha : RecordAdjacent (f a i) (f b i) := by
      simpa only [f, Function.update_self] using (show RecordAdjacent a b from ⟨j,hj,hab⟩)
    have hr (k : ι) (hk : k ≠ i) : f a k = f b k := by simp [f,hk]
    let a₂ : RenyiOrder := ⟨2, by norm_num⟩
    exact ((renyiDivergence_le_iff_ac_integral a₂ _ _ _).mp (h i (f a) (f b) ha hr a₂)).1
  simpa only [he, show f (x i) = x from Function.update_eq_self _ _] using
    ac_of_coordinates (fun a => K (f a)) hk (x i) (y i)

theorem bind_ac (μ ν : Measure (RecordData D)) [NeZero ν] : μ.bind K ≪ ν.bind K :=
  kernel_comp_absolutelyContinuous_of_all K h.absolutelyContinuous μ ν

/-- Assumption 1(vii), domination for any input experiment, including
singular laws and non-product inputs. No posterior hypothesis is used. -/
theorem positive_density [MeasurableSpace.CountablyGenerated W]
    {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ (RecordData D)) [IsMarkovKernel P]
    (ν : Measure (RecordData D)) [IsProbabilityMeasure ν] :
    ∃ q : Θ → W → ℝ≥0, Measurable (fun z : Θ × W => q z.1 z.2) ∧
      (∀ θ y, 0 < q θ y) ∧ ∀ θ,
        (ν.bind K).withDensity (fun y => (q θ y : ℝ≥0∞)) = (P θ).bind K :=
  exists_kernel_density_pos (K ∘ₖ P) (ν.bind K)
    (fun θ => h.bind_ac (P θ) ν) (fun θ => h.bind_ac ν (P θ))

end IsRecordPrivate
end FormalDP
end
