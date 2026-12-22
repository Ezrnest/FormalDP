import FormalDP.Probability.MeasurableEncoding
import FormalDP.Probability.ConditionalTransport
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Changing the representation of observations

A measurable encoding with a left inverse preserves the statistical
experiment when the mechanism first decodes its input. Densities,
joint laws and conditional expectations can all be compared under
this same map.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

namespace MeasurableEncoding
variable {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
    (e : MeasurableEncoding X Y) (μ : Measure X)

theorem embedding [MeasurableEq Y] : MeasurableEmbedding e.encode := by
  apply MeasurableEmbedding.of_measurable_inverse e.measurable_encode _
    e.measurable_decode e.leftInverse
  have he : Set.range e.encode = {y | e.encode (e.decode y) = y} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact congrArg e.encode (e.leftInverse x)
    · exact fun h => ⟨_,h⟩
  rw [he]
  exact measurableSet_eq_fun (e.measurable_encode.comp e.measurable_decode) measurable_id

/-- This equality holds even if measurability of the density is only
available for certain parameter values in a larger family. -/
theorem density_map [MeasurableEq Y] (q : X → ℝ≥0∞) :
    (μ.map e.encode).withDensity (q ∘ e.decode) = (μ.withDensity q).map e.encode := by
  ext A hA
  rw [Measure.map_apply e.measurable_encode hA, withDensity_apply _ hA,
    withDensity_apply _ (e.measurable_encode hA), ← lintegral_indicator hA,
    e.embedding.lintegral_map, ← lintegral_indicator (e.measurable_encode hA)]
  apply lintegral_congr
  intro x
  by_cases hx : e.encode x ∈ A
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ e.encode ⁻¹' A from hx)]
    simp
  rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show x ∉ e.encode ⁻¹' A from hx)]

variable (K : Kernel X V) [IsMarkovKernel K]

omit [IsMarkovKernel K] in
theorem bind_decode : (μ.map e.encode).bind (K.comap e.decode e.measurable_decode) = μ.bind K := by
  rw [bind_map_input _ _ e.measurable_encode _ (Kernel.measurable _)]
  exact congrArg μ.bind (funext fun x => congrArg (⇑K) (e.leftInverse x))

variable [IsProbabilityMeasure μ]

theorem joint :
    MeasurePreserving (Prod.map e.encode id) (μ ⊗ₘ K)
      (μ.map e.encode ⊗ₘ K.comap e.decode e.measurable_decode) := by
  haveI : IsProbabilityMeasure (μ.map e.encode) := Measure.isProbabilityMeasure_map
    e.measurable_encode.aemeasurable
  have hm := e.measurable_encode.prodMap (measurable_id (α := V))
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) e.measurable_encode]
  apply lintegral_congr
  intro x
  rw [Kernel.comap_apply, e.decode_encode]
  rfl

variable [MeasurableEq Y] {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Pull back a conditional expectation from the encoded joint space.
This version also respects the convention for a nonintegrable input. -/
theorem conditional (f : X → B) :
    let R := μ ⊗ₘ K
    let T := μ.map e.encode ⊗ₘ K.comap e.decode e.measurable_decode
    T[f ∘ e.decode ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›] ∘ Prod.map e.encode id =ᵐ[R]
      R[f ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›] := by
  intro R T
  haveI : IsProbabilityMeasure (μ.map e.encode) :=
    Measure.isProbabilityMeasure_map e.measurable_encode.aemeasurable
  let π := Prod.map e.encode (id : V → V)
  have he : (f ∘ e.decode ∘ Prod.fst) ∘ π = f ∘ Prod.fst := by
    funext z
    simp [π]
  have hm : MeasurableEmbedding π := e.embedding.prodMap MeasurableEmbedding.id
  have hp := e.joint μ K
  by_cases hi : Integrable (f ∘ e.decode ∘ Prod.fst) T
  · have hh := condExp_pullback hp
      (show MeasurableSpace.comap (Prod.snd : Y × V → V) _ ≤ _ from measurable_snd.comap_le) hi
    rw [MeasurableSpace.comap_comp] at hh
    change T[f ∘ e.decode ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›] ∘ π =ᵐ[R]
      R[(f ∘ e.decode ∘ Prod.fst) ∘ π | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›] at hh
    rwa [he] at hh
  have hn : ¬ Integrable (f ∘ Prod.fst) R := by
    rw [← he, ← hm.integrable_map_iff, show R.map π = T from hp.map_eq]
    exact hi
  rw [condExp_of_not_integrable hi, condExp_of_not_integrable hn]
  exact Filter.EventuallyEq.rfl

/-- The same readout is a version of the conditional mean in either
experiment. No choice of a version on the image complement is needed. -/
theorem projection_iff (f : X → B) (t : V → B) :
    let R := μ ⊗ₘ K
    let T := μ.map e.encode ⊗ₘ K.comap e.decode e.measurable_decode
    (t ∘ Prod.snd =ᵐ[T] T[f ∘ e.decode ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]) ↔
      (t ∘ Prod.snd =ᵐ[R] R[f ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]) := by
  intro R T
  let g := T[f ∘ e.decode ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›]
  let π := Prod.map e.encode (id : V → V)
  have he : MeasurableEmbedding π := e.embedding.prodMap MeasurableEmbedding.id
  have hh : (t ∘ Prod.snd =ᵐ[T] g) ↔ (t ∘ Prod.snd =ᵐ[R] g ∘ π) := by
    rw [← show R.map π = T from (e.joint μ K).map_eq]
    exact he.ae_map_iff
  have hc := e.conditional μ K f
  exact hh.trans ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩

/-- All moments of the conditional mean agree, including products of
different coordinates of a projected vector. -/
theorem conditional_integral {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : X → B) (g : B → C) :
    let R := μ ⊗ₘ K
    let T := μ.map e.encode ⊗ₘ K.comap e.decode e.measurable_decode
    (∫ z, g (T[f ∘ e.decode ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›] z) ∂T) =
      ∫ z, g (R[f ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›] z) ∂R := by
  intro R T
  rw [← (e.joint μ K).integral_comp (e.embedding.prodMap MeasurableEmbedding.id)]
  exact integral_congr_ae ((e.conditional μ K f).fun_comp g)

end MeasurableEncoding
end FormalDP
end
