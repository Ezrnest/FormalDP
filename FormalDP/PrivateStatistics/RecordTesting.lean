import FormalDP.Privacy.ClientPrivacy
import FormalDP.Privacy.RenyiKL

/-!
# KL and binary testing for heterogeneous record spaces
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {Y : Type*} [MeasurableSpace Y]

section Sample
variable {n : ℕ} {D : Fin n → Type*} [∀ j, MeasurableSpace (D j)] {ρ δ : ℝ}
    {K : Kernel (∀ j, D j) Y} [IsMarkovKernel K]

theorem IsSampleZCDP.toApproxDP (h : IsSampleZCDP K ρ) (hρ : 0 ≤ ρ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    IsApproxDPKernel K RecordAdjacent (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ :=
  (isSampleZCDP_iff_kernel.mp h).toApproxDP hρ hδ

end Sample

/-- The two input laws may be arbitrary, including dependence within and across sites. -/
theorem IsRecordPrivate.klDiv_bind_le {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    (K : Kernel (RecordData D) Y) [IsMarkovKernel K]
    (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    (μ ν : Measure (RecordData D)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.klDiv (μ.bind K) (ν.bind K) ≤
      ENNReal.ofReal ((∑ i, (n i : ℝ) * Real.sqrt (ρ i))^2) := by
  refine klDiv_bind_le_of_uniform_zcdp K (sq_nonneg _) ?_ μ ν
  intro x y a
  simpa using h.group hρ x y (fun _ => Finset.univ) (by simp) a

/-- Heterogeneous record spaces and arbitrary input laws. -/
theorem IsRecordPrivate.testing_lower_exp {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {D : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (D i j)]
    (K : Kernel (RecordData D) Y) [IsMarkovKernel K]
    (h : IsRecordPrivate K ρ) (hρ : ∀ i, 0 ≤ ρ i)
    (μ ν : Measure (RecordData D)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Y} (hs : MeasurableSet s) :
    ENNReal.ofReal (Real.exp (-((∑ i, (n i : ℝ) * Real.sqrt (ρ i))^2)) / 2) ≤
      (ν.bind K) s + (μ.bind K) sᶜ := by
  rw [add_comm]
  exact BinaryTesting.bretagnolleHuber_event (sq_nonneg _) (h.klDiv_bind_le K hρ μ ν) hs

end FormalDP
end
