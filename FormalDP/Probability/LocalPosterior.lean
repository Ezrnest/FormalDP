import FormalDP.Probability.IndependentKernels
import FormalDP.Probability.PosteriorKernel

/-!
# Posterior factorization after local preprocessing

Changing one client's input via a measurable map may discard part of
the original data. The conditional law of the discarded part is local
to that client. This remains true for different input spaces and maps
at each site.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
open Set

section
variable {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
    {μ : Measure X} {ν : Measure Y} {η : Measure V}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]

private theorem weighted_event (R : Kernel Y X) [IsMarkovKernel R]
    (f : Y → ℝ≥0∞) (hf : Measurable f) {A : Set X} (ha : MeasurableSet A) :
    (∫⁻ z, (Prod.snd ⁻¹' A).indicator (f ∘ Prod.fst) z ∂ν ⊗ₘ R) =
      ∫⁻ y, f y * R y A ∂ν := by
  rw [Measure.lintegral_compProd ((hf.comp measurable_fst).indicator (measurable_snd ha))]
  apply lintegral_congr
  intro y
  exact lintegral_indicator_const ha (f y)

/-- Posterior disintegration through a measurable transformation. First
draw the transformed data conditionally on the output, then draw the
original data conditionally on the transformed data. -/
theorem disintegrate_comap (f : X → Y) (hf : Measurable f) (K : Kernel Y V) [IsMarkovKernel K]
    (R : Kernel Y X) [IsMarkovKernel R] (P : Kernel V Y) [IsMarkovKernel P]
    (hR : μ.map (fun x => (f x,x)) = ν ⊗ₘ R)
    (hP : (ν ⊗ₘ K).map Prod.swap = η ⊗ₘ P) :
    (μ ⊗ₘ K.comap f hf).map Prod.swap = η ⊗ₘ (R ∘ₖ P) := by
  apply Measure.ext_prod
  intro B A hb ha
  rw [Measure.map_apply measurable_swap (hb.prod ha), preimage_swap_prod,
    Measure.compProd_apply_prod ha hb, Measure.compProd_apply_prod hb ha]
  let g (y : Y) := K y B
  let r (y : Y) := R y A
  have hg : Measurable g := K.measurable_coe hb
  have hr : Measurable r := R.measurable_coe ha
  calc
    _ = ∫⁻ y, g y * R y A ∂ν := by
      rw [← weighted_event R g hg ha, ← hR,
        lintegral_map ((hg.comp measurable_fst).indicator (measurable_snd ha)) (show Measurable (fun x => (f x,x)) from hf.prodMk measurable_id),
        ← lintegral_indicator ha]
      rfl
    _ = ∫⁻ y, r y * K y B ∂ν := lintegral_congr fun _ => mul_comm _ _
    _ = _ := by
      rw [← weighted_event K r hr hb]
      have hm : Measurable ((Prod.fst ⁻¹' B).indicator (fun z : V × Y => r z.2)) :=
        (hr.comp measurable_snd).indicator (measurable_fst hb)
      have he := lintegral_map (μ := ν ⊗ₘ K) hm measurable_swap
      rw [hP, Measure.lintegral_compProd hm] at he
      refine he.symm.trans ?_
      rw [← lintegral_indicator hb]
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ B
      · simp only [Set.indicator_of_mem hv, Set.indicator_of_mem
          (show (v,_) ∈ Prod.fst ⁻¹' B from hv), Kernel.comp_apply' R P v ha, r]
      · simp only [Set.indicator_of_notMem hv, Set.indicator_of_notMem
          (show (v,_) ∉ Prod.fst ⁻¹' B from hv), lintegral_zero]

end

namespace HasProductPosterior
variable {ι V : Type*} [Fintype ι] [MeasurableSpace V]
    {D X : ι → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (D i)] (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (K : Kernel (∀ i, D i) V) [IsMarkovKernel K]

/-- A product disintegration suffices for the posterior event identities. -/
theorem of_disintegration (η : Measure V) [IsProbabilityMeasure η]
    (Q : ∀ i, Kernel V (D i)) [∀ i, IsMarkovKernel (Q i)]
    (h : (Measure.pi ν ⊗ₘ K).map Prod.swap = η ⊗ₘ independentKernel Q) :
    HasProductPosterior ν K := by
  letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  let μ := Measure.pi ν ⊗ₘ K
  have he : μ.map Prod.snd = η := by
    change μ.snd = η
    rw [← Measure.fst_map_swap, show μ.map Prod.swap = _ from h, Measure.fst_compProd]
  have hc : ⇑(condDistrib Prod.fst Prod.snd μ) =ᵐ[μ.map Prod.snd] ⇑(independentKernel Q) :=
    condDistrib_ae_eq_of_measure_eq_compProd Prod.snd measurable_fst.aemeasurable (by rw [he]; exact h)
  have hi (i : ι) :
      ⇑(condDistrib (fun z => z.1 i) Prod.snd μ) =ᵐ[μ.map Prod.snd] ⇑(Q i) := by
    have hu := condDistrib_comp (μ := μ) (mβ := ‹MeasurableSpace V›) Prod.snd measurable_fst.aemeasurable
      (show Measurable (Function.eval (β := D) i) from measurable_pi_apply _)
    filter_upwards [hc,hu] with v hv hv'
    refine hv'.trans ?_
    rw [Kernel.map_apply _ (measurable_pi_apply i), hv, independentKernel_apply]
    exact (measurePreserving_eval _ i).map_eq
  intro A hA
  choose B hB hb using hA
  have hrect : (⋂ i, A i) = Prod.fst ⁻¹' univ.pi B := by
    ext z
    simp [← hb, Set.mem_pi]
  rw [hrect]
  have hj := condDistrib_ae_eq_condExp (μ := μ) measurable_snd measurable_fst
    (MeasurableSet.univ_pi hB)
  have hp (i : ι) := condDistrib_ae_eq_condExp (μ := μ) measurable_snd
    ((measurable_pi_apply i).comp measurable_fst) (hB i)
  filter_upwards [hj, ae_all_iff.mpr hp, ae_of_ae_map measurable_snd.aemeasurable hc,
    ae_of_ae_map measurable_snd.aemeasurable (ae_all_iff.mpr hi)] with z hz hz' hz₀ hz₁
  refine hz.symm.trans ?_
  rw [hz₀, independentKernel_apply, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hz₁ i, ← hb i]
  exact hz' i

/-- A factored posterior gives actual local Markov kernels for
sampling the full data conditionally on the output. -/
theorem disintegration (h : HasProductPosterior ν K) :
    ∃ Q : ∀ i, Kernel V (D i), ∃ _ : ∀ i, IsMarkovKernel (Q i),
      (Measure.pi ν ⊗ₘ K).map Prod.swap = (Measure.pi ν).bind K ⊗ₘ independentKernel Q := by
  letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  let μ := Measure.pi ν ⊗ₘ K
  let Q (i : ι) := condDistrib (fun z => z.1 i) Prod.snd μ
  have hm : μ.map Prod.snd = (Measure.pi ν).bind K := Measure.snd_compProd _ _
  refine ⟨Q, fun i => inferInstanceAs (IsMarkovKernel (condDistrib (fun z => z.1 i) Prod.snd μ)), ?_⟩
  have hi : ⇑(condDistrib Prod.fst Prod.snd μ) =ᵐ[(Measure.pi ν).bind K] ⇑(independentKernel Q) :=
    h.condDistrib_pi
  rw [← Measure.compProd_congr hi, ← hm]
  exact (compProd_map_condDistrib (μ := μ) (X := Prod.snd) measurable_fst.aemeasurable).symm

variable {ν K} [∀ i, StandardBorelSpace (X i)]

/-- Replacing each input with a local measurable function preserves
the product posterior. The functions need not be injective. -/
theorem comap (h : HasProductPosterior ν K)
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → D i) (hf : ∀ i, MeasurePreserving (f i) (μ i) (ν i)) :
    HasProductPosterior μ (K.comap (fun x i => f i (x i))
      (measurable_pi_lambda _ fun i => (hf i).measurable.comp (measurable_pi_apply i))) := by
  letI : ∀ i, Nonempty (X i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  let R (i) := condDistrib id (f i) (μ i)
  have he := LocalKernels.disintegrate_pi μ f (fun i => (hf i).measurable)
  rw [show (fun i => (μ i).map (f i)) = ν from funext fun i => (hf i).map_eq] at he
  obtain ⟨Q,hQ,hq⟩ := h.disintegration
  have hh := disintegrate_comap (fun (x : ∀ i, X i) i => f i (x i))
    (measurable_pi_lambda _ fun i => (hf i).measurable.comp (measurable_pi_apply i))
    K (localKernels R) (independentKernel Q) he hq
  rw [LocalKernels.comp_independent] at hh
  exact of_disintegration μ _ ((Measure.pi ν).bind K) (fun i => R i ∘ₖ Q i) hh

/-- Uniform factorization over product populations is stable under
all local preprocessing maps, also for data outside the model support. -/
theorem preprocess
    (h : ∀ (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)], HasProductPosterior ν K)
    (f : ∀ i, X i → D i) (hf : ∀ i, Measurable (f i))
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    HasProductPosterior μ (K.comap (fun x i => f i (x i))
      (measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i))) := by
  let ν := fun i => (μ i).map (f i)
  letI (i : ι) : IsProbabilityMeasure (ν i) :=
    Measure.isProbabilityMeasure_map (hf i).aemeasurable
  exact (h ν).comap μ f (fun i => ⟨hf i, rfl⟩)

end HasProductPosterior

end FormalDP
end
