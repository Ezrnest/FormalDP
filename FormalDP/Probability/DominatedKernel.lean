import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Measurable densities of randomized observations

A fixed reference for the input induces a reference for every
randomization. If the output laws are equivalent one can choose a
finite and strictly positive density on the entire product space.
These version choices assert no smoothness with respect to the input.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open scoped NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y)

theorem bind_absolutelyContinuous {μ ν : Measure X} (h : μ ≪ ν) :
    μ.bind K ≪ ν.bind K := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.bind_apply hs K.aemeasurable, lintegral_eq_zero_iff (K.measurable_coe hs)] at h0 ⊢
  exact h.ae_le h0

variable [IsFiniteKernel K] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (ν : Measure Y) [IsFiniteMeasure ν]

/-- Jointly measurable finite density. The equality of measures holds
at every input, regardless of the null sets of any parameter law. -/
theorem exists_kernel_density (h : ∀ x, K x ≪ ν) :
    ∃ q : X → Y → ℝ≥0, Measurable (fun z : X × Y => q z.1 z.2) ∧
      ∀ x, ν.withDensity (fun y => (q x y : ℝ≥0∞)) = K x := by
  let L := Kernel.const X ν
  refine ⟨fun x y => (K.rnDeriv L x y).toNNReal,
    (Kernel.measurable_rnDeriv K L).ennreal_toNNReal, ?_⟩
  intro x
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ (h x))
  have he : K.rnDeriv L x =ᵐ[ν] (K x).rnDeriv ν :=
    Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x)
  filter_upwards [he, Measure.rnDeriv_lt_top (K x) ν] with y hy ht
  rw [hy, ENNReal.coe_toNNReal ht.ne]

/-- A strictly positive version under two-sided absolute continuity. -/
theorem exists_kernel_density_pos (h : ∀ x, K x ≪ ν) (hr : ∀ x, ν ≪ K x) :
    ∃ q : X → Y → ℝ≥0, Measurable (fun z : X × Y => q z.1 z.2) ∧
      (∀ x y, 0 < q x y) ∧
      ∀ x, ν.withDensity (fun y => (q x y : ℝ≥0∞)) = K x := by
  obtain ⟨q,hq,hl⟩ := exists_kernel_density K ν h
  refine ⟨fun x y => if 0 < q x y then q x y else 1,
    Measurable.ite (measurableSet_lt measurable_const hq) hq measurable_const, ?_, ?_⟩
  · intro x y
    change 0 < if 0 < q x y then q x y else 1
    split_ifs with hp
    · exact hp
    · exact one_pos
  intro x
  have hm : Measurable (q x) := hq.comp measurable_prodMk_left
  have hp : ∀ᵐ y ∂K x, 0 < q x y := by
    rw [← hl x, ae_withDensity_iff hm.coe_nnreal_ennreal]
    exact Filter.Eventually.of_forall fun y hy => pos_of_ne_zero (by simpa using hy)
  refine (withDensity_congr_ae ?_).trans (hl x)
  filter_upwards [(hr x).ae_le hp] with y hy
  rw [ite_eq_left hy]

end FormalDP
end
