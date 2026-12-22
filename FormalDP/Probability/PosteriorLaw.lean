import FormalDP.Probability.PublicTranscript
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Constructions.Pi

/-! Regular conditional laws for factored posteriors. -/

noncomputable section
open MeasureTheory MeasurableSpace ProbabilityTheory Set
namespace FormalDP
namespace PublicTranscript
namespace PosteriorFactors

variable {ι Ω Y : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, StandardBorelSpace (D i)]
    [∀ i, Nonempty (D i)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → Y} {X : Ω → ∀ i, D i}
    (hp : PosteriorFactors μ (MeasurableSpace.comap G inferInstance)
      (fun i => MeasurableSpace.comap (fun z => X z i) inferInstance))
    (hG : Measurable G) (hX : Measurable X)
include hp hG hX

private theorem rectangle (A : ∀ i, Set (D i)) (hA : ∀ i, MeasurableSet (A i)) :
    ∀ᵐ g ∂μ.map G, (condDistrib X G μ g).real (univ.pi A) =
      ∏ i, (condDistrib (fun z => X z i) G μ g).real (A i) := by
  let B (i : ι) := (fun z => X z i) ⁻¹' A i
  have he : X ⁻¹' univ.pi A = ⋂ i, B i := by
    ext z
    simp [B, Set.mem_pi]
  have hB (i : ι) : MeasurableSet[MeasurableSpace.comap (fun z => X z i) inferInstance] (B i) :=
    ⟨A i, hA i, rfl⟩
  have hj := condDistrib_ae_eq_condExp (μ := μ) hG hX (MeasurableSet.univ_pi hA)
  rw [he] at hj
  have hi (i : ι) := condDistrib_ae_eq_condExp (μ := μ) hG ((measurable_pi_apply i).comp hX) (hA i)
  apply (ae_map_iff hG.aemeasurable (measurableSet_eq_fun
    ((condDistrib X G μ).measurable_coe (MeasurableSet.univ_pi hA)).ennreal_toReal
    (Finset.measurable_fun_prod _ fun i _ =>
      ((condDistrib (fun z => X z i) G μ).measurable_coe (hA i)).ennreal_toReal))).mpr
  filter_upwards [hj, ae_all_iff.2 hi, hp B hB] with z hjz hiz hpz
  exact hjz.trans (hpz.trans (Finset.prod_congr rfl fun i _ => (hiz i).symm))

/-- `lem:posterior-factorization`. A countable generating algebra in each
coordinate lets us choose a single full-measure set of transcripts on which
the posterior measures agree on *all* measurable sets. -/
theorem condDistrib_pi :
    ∀ᵐ g ∂μ.map G, condDistrib X G μ g =
      Measure.pi (fun i => condDistrib (fun z => X z i) G μ g) := by
  let C (i : ι) := generateSetAlgebra (countableGeneratingSet (D i))
  have hC (i : ι) : generateFrom (C i) = by apply_assumption := by
    unfold C
    rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have halg (i : ι) : IsSetAlgebra (C i) := isSetAlgebra_generateSetAlgebra
  have hpi (i : ι) : IsPiSystem (C i) := fun _ h _ k _ => (halg i).inter_mem h k
  letI : ∀ i, Countable ↥(C i) := fun i =>
    (countable_generateSetAlgebra (countable_countableGeneratingSet (α := D i))).to_subtype
  have hrect : ∀ᵐ g ∂μ.map G, ∀ A : ∀ i, ↥(C i),
      (condDistrib X G μ g).real (univ.pi (fun i => (A i).val)) =
        ∏ i, (condDistrib (fun z => X z i) G μ g).real (A i).val := by
    apply ae_all_iff.2
    intro A
    apply hp.rectangle hG hX
    intro i
    rw [← hC i]
    exact measurableSet_generateFrom (A i).property
  filter_upwards [hrect] with g hg
  symm
  refine Measure.pi_eq_generateFrom hC hpi
    (fun i => ⟨fun _ => univ, fun _ => (halg i).univ_mem,
      fun _ => measure_lt_top _ _, iUnion_const _⟩) ?_
  intro A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _)).mp
  rw [ENNReal.toReal_prod]
  exact hg (fun i => ⟨A i, hA i⟩)

end PosteriorFactors
end PublicTranscript
end FormalDP
end
