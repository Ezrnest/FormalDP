import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Conditional expectations under maps of experiments

Pull back a conditioning σ-algebra along a measure-preserving map.
For a measurable observation that can be recovered almost surely
from a readout, the readout preserves all posterior means.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

/-- Conditional expectation pulls back through a measure-preserving map when the conditioning
sigma-algebra is pulled back too. No injectivity or measurable inverse is required. -/
theorem condExp_pullback {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω]
    {m : MeasurableSpace Ω'} [mΩ' : MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {π : Ω → Ω'} (hπ : MeasurePreserving π μ ν)
    (hm : m ≤ mΩ') {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {f : Ω' → B} (hf : Integrable f ν) :
    (fun x => ν[f | m] (π x)) =ᵐ[μ] μ[(fun x => f (π x)) | m.comap π] := by
  have hdom : m.comap π ≤ mΩ :=
    (MeasurableSpace.comap_mono hm).trans hπ.measurable.comap_le
  have hg : Integrable (fun x => ν[f | m] (π x)) μ :=
    hπ.integrable_comp_of_integrable integrable_condExp
  apply ae_eq_condExp_of_forall_setIntegral_eq hdom (hπ.integrable_comp_of_integrable hf)
  · intro s hs hfin
    exact hg.integrableOn
  · intro s hs hfin
    obtain ⟨t, ht, rfl⟩ := hs
    have hmap (g : Ω' → B) (hg : AEStronglyMeasurable g ν) :
        (∫ x in π ⁻¹' t, g (π x) ∂μ) = ∫ y in t, g y ∂ν := by
      have he := setIntegral_map (μ := μ) (g := π) (hm t ht)
        (show AEStronglyMeasurable g (μ.map π) by rw [hπ.map_eq]; exact hg)
        hπ.measurable.aemeasurable
      rw [hπ.map_eq] at he
      exact he.symm
    simp only [Function.comp_def]
    rw [hmap _ integrable_condExp.aestronglyMeasurable, hmap _ hf.aestronglyMeasurable]
    exact setIntegral_condExp hm hf ht
  · exact (stronglyMeasurable_condExp.comp_measurable
      (show @Measurable Ω Ω' (m.comap π) m π by exact Measurable.of_comap_le le_rfl)).aestronglyMeasurable

/-- A readout can discard null histories without changing any posterior
mean if it admits a measurable recovery almost surely. -/
theorem condExp_of_recover_ae {Ω U V B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → V) (hZ : Measurable Z)
    (code : U → V) (hc : Measurable code)
    (read : V → U) (hr : Measurable read)
    (he : ∀ᵐ z ∂μ.map Z, code (read z) = z) (f : Ω → B) :
    μ[f | MeasurableSpace.comap (read ∘ Z) inferInstance] =ᵐ[μ]
      μ[f | MeasurableSpace.comap Z inferInstance] := by
  have hm : Measurable[MeasurableSpace.comap Z inferInstance] Z := Measurable.of_comap_le le_rfl
  have hle : MeasurableSpace.comap (read ∘ Z) inferInstance ≤
      MeasurableSpace.comap Z inferInstance := (hr.comp hm).comap_le
  refine (condExp_condExp_of_le (μ := μ) (f := f) hle hZ.comap_le).symm.trans
    (condExp_of_aestronglyMeasurable' (hr.comp hZ).comap_le ?_ integrable_condExp)
  obtain ⟨g,hg,h⟩ :=
    (stronglyMeasurable_condExp (μ := μ) (m := MeasurableSpace.comap Z inferInstance)
      (f := f)).exists_eq_measurable_comp
  rw [h]
  refine ⟨g ∘ code ∘ (read ∘ Z), hg.comp_measurable (hc.comp (Measurable.of_comap_le le_rfl)), ?_⟩
  exact ae_of_ae_map hZ.aemeasurable (he.mono fun _ hz => congrArg g hz.symm)

end FormalDP
end
