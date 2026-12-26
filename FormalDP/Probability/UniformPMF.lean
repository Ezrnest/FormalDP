import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform

/-!
# Probability / Uniform PMFs

Finite sampling kernels use a probability mass function before passing to a measure.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP

variable {α : Type*}

/-- Equal masses on the members of a nonempty finite set. -/
def uniformOfFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun x => if x ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s ?_ ?_
  · have h : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel h (ENNReal.natCast_ne_top _)
  · intro x hx
    simp [hx]

open scoped Classical in
@[simp] theorem uniformOfFinset_apply (s : Finset α) (hs : s.Nonempty) (x : α) :
    uniformOfFinset s hs x = if x ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := rfl

/-- Equal masses on all elements of a finite type. -/
def uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformOfFinset Finset.univ Finset.univ_nonempty

variable [Fintype α] [Nonempty α]

@[simp] theorem uniformOfFintype_apply (x : α) :
    uniformOfFintype α x = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [uniformOfFintype]

theorem toMeasure_uniformOfFintype_apply [MeasurableSpace α] (s : Set α)
    (hs : MeasurableSet s) [Fintype s] :
    (uniformOfFintype α).toMeasure s = Fintype.card s / Fintype.card α := by
  classical
  rw [PMF.toMeasure_apply _ hs, tsum_fintype]
  simp [Set.indicator, ← Finset.sum_filter, Fintype.card_subtype, div_eq_mul_inv]

end FormalDP
