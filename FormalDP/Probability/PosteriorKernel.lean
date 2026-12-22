import FormalDP.Probability.ConditionalTransport
import FormalDP.Probability.PosteriorLaw

/-!
# Posterior factorization on the joint law of data and output

A factorization proved on a space with auxiliary random variables descends to
the observed experiment. A measurable change of output preserving all
information up to null sets also preserves the factorization.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

variable {ι Ω Ξ U V : Type*} [Fintype ι]
    [MeasurableSpace Ω] {F : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ]
    [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure Ω} [IsFiniteMeasure μ]

namespace PublicTranscript
namespace PosteriorFactors

private theorem pullback_event {ν : Measure Ξ} [IsFiniteMeasure ν] {π : Ω → Ξ}
    (hπ : MeasurePreserving π μ ν) (hF : F ≤ mΞ)
    (E : Set Ξ) (hE : MeasurableSet E) :
    (fun z => ν[eventIndicator E | F] (π z)) =ᵐ[μ]
      μ[eventIndicator (π ⁻¹' E) | F.comap π] := by
  have hh : (fun z => eventIndicator E (π z)) = eventIndicator (π ⁻¹' E) :=
    funext fun _ => (Set.indicator_comp_right (s := E) π (g := (1 : Ξ → ℝ))).symm
  rw [← hh]
  exact condExp_pullback hπ hF
    (show Integrable (eventIndicator E) ν from (integrable_const (1 : ℝ)).indicator hE)

/-- A factorization on the pullbacks of the public and private σ-algebras
descends to their original space. No inverse map is needed. -/
theorem of_map {ν : Measure Ξ} [IsFiniteMeasure ν] {π : Ω → Ξ}
    (hπ : MeasurePreserving π μ ν)
    (hF : F ≤ mΞ)
    {B : ι → MeasurableSpace Ξ} (hB : ∀ i, B i ≤ mΞ)
    (h : PosteriorFactors μ (F.comap π) (fun i => (B i).comap π)) :
    PosteriorFactors ν F B := by
  intro A hA
  have ha (i : ι) := hB i (A i) (hA i)
  have hj := pullback_event hπ hF (⋂ i, A i) (MeasurableSet.iInter ha)
  rw [Set.preimage_iInter] at hj
  suffices hh : ∀ᵐ z ∂μ.map π, ν[eventIndicator (⋂ i, A i) | F] z =
      ∏ i, ν[eventIndicator (A i) | F] z by rwa [hπ.map_eq] at hh
  apply (ae_map_iff hπ.measurable.aemeasurable (measurableSet_eq_fun
    (stronglyMeasurable_condExp.mono hF).measurable (Finset.measurable_fun_prod _ fun i _ =>
      (stronglyMeasurable_condExp.mono hF).measurable))).mpr
  filter_upwards [hj, h (fun i => π ⁻¹' A i) (fun i => ⟨A i, hA i, rfl⟩),
    ae_all_iff.2 (fun i => pullback_event hπ hF (A i) (ha i))] with z hz h' hi
  exact hz.trans (h'.trans (Finset.prod_congr rfl fun i _ => (hi i).symm))

/-- Pull a factorization back to any realization of the experiment. -/
theorem pullback {ν : Measure Ξ} [IsFiniteMeasure ν] {π : Ω → Ξ}
    (hπ : MeasurePreserving π μ ν)
    (hF : F ≤ mΞ)
    {B : ι → MeasurableSpace Ξ} (hB : ∀ i, B i ≤ mΞ)
    (h : PosteriorFactors ν F B) :
    PosteriorFactors μ (F.comap π) (fun i => (B i).comap π) := by
  intro A hA
  choose E hE e using hA
  rw [← show (fun i => π ⁻¹' E i) = A from funext e]
  have ha (i : ι) := hB i (E i) (hE i)
  have hj := pullback_event hπ hF (⋂ i, E i) (MeasurableSet.iInter ha)
  rw [Set.preimage_iInter] at hj
  filter_upwards [hj, hπ.quasiMeasurePreserving.ae (h E hE),
    ae_all_iff.2 (fun i => pullback_event hπ hF (E i) (ha i))] with z hz h' hi
  exact hz.symm.trans (h'.trans (Finset.prod_congr rfl fun i _ => hi i))

/-- Recovering the observation almost surely preserves posterior factorization. -/
theorem of_recover {G : Ω → V} (hG : Measurable G)
    {B : ι → MeasurableSpace Ω} (h : PosteriorFactors μ (MeasurableSpace.comap G inferInstance) B)
    (code : U → V) (hc : Measurable code)
    (read : V → U) (hr : Measurable read)
    (he : ∀ᵐ z ∂μ.map G, code (read z) = z) :
    PosteriorFactors μ (MeasurableSpace.comap (read ∘ G) inferInstance) B := by
  intro A hA
  have hh (f : Ω → ℝ) := condExp_of_recover_ae μ G hG code hc read hr he f
  refine (hh _).trans ((h A hA).trans ?_)
  filter_upwards [ae_all_iff.mpr (fun i => hh (eventIndicator (A i)))] with z hz
  exact Finset.prod_congr rfl fun i _ => (hz i).symm

end PosteriorFactors
end PublicTranscript

variable {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (K : Kernel (∀ i, D i) V) [IsMarkovKernel K]

/-- On the data-output joint distribution, the data coordinates remain
conditionally independent given the output. This event formulation makes
sense even for input spaces without regular conditional laws. -/
def HasProductPosterior : Prop :=
  PublicTranscript.PosteriorFactors (Measure.pi ν ⊗ₘ K)
    (MeasurableSpace.comap Prod.snd inferInstance)
    (fun i => MeasurableSpace.comap (fun z => z.1 i) inferInstance)

namespace HasProductPosterior

/-- It suffices to realize the joint distribution with any auxiliary
randomness and check the posterior factorization in that realization. -/
theorem of_realization {X : Ω → ∀ i, D i} {G : Ω → V}
    (hπ : MeasurePreserving (fun z => (X z, G z)) μ (Measure.pi ν ⊗ₘ K))
    (h : PublicTranscript.PosteriorFactors μ (MeasurableSpace.comap G inferInstance)
      (fun i => MeasurableSpace.comap (fun z => X z i) inferInstance)) :
    HasProductPosterior ν K := by
  apply PublicTranscript.PosteriorFactors.of_map hπ measurable_snd.comap_le
    (fun i => ((measurable_pi_apply i).comp measurable_fst).comap_le)
  simpa only [MeasurableSpace.comap_comp, Function.comp_def] using h

variable {ν K}

/-- A.3 as an equality of probability kernels almost everywhere under
the actual output marginal. The null set is common to all measurable tests. -/
theorem condDistrib_pi [∀ i, StandardBorelSpace (D i)] (h : HasProductPosterior ν K) :
    letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    ∀ᵐ g ∂(Measure.pi ν).bind K,
      condDistrib Prod.fst Prod.snd (Measure.pi ν ⊗ₘ K) g =
      Measure.pi (fun i =>
        condDistrib (fun z => z.1 i) Prod.snd (Measure.pi ν ⊗ₘ K) g) := by
  letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  have he := PublicTranscript.PosteriorFactors.condDistrib_pi (X := Prod.fst)
    (G := Prod.snd) h measurable_snd measurable_fst
  rwa [show (Measure.pi ν ⊗ₘ K).map Prod.snd = (Measure.pi ν).bind K from
    Measure.snd_compProd _ _] at he

/-- If an injective measurable encoding with measurable decoder has a
product posterior, so does the original release. This works even when
the equality relation in the coded space need not be measurable. -/
theorem of_encoding (h : HasProductPosterior ν K)
    (L : Kernel (∀ i, D i) U) [IsMarkovKernel L]
    (code : U → V) (hc : Measurable code)
    (read : V → U) (hr : Measurable read) (he : Function.LeftInverse read code)
    (hl : ∀ x, K x = (L x).map code) :
    HasProductPosterior ν L := by
  have hm : MeasurePreserving (Prod.map id code) (Measure.pi ν ⊗ₘ L) (Measure.pi ν ⊗ₘ K) := by
    have hk : K = L.map code :=
      Kernel.ext fun x => (hl x).trans (Kernel.map_apply _ hc _).symm
    exact ⟨measurable_id.prodMap hc, by rw [hk, Measure.compProd_map hc]⟩
  have hp := PublicTranscript.PosteriorFactors.pullback hm measurable_snd.comap_le
    (fun i => ((measurable_pi_apply i).comp measurable_fst).comap_le) h
  have hσ : MeasurableSpace.comap (code ∘ Prod.snd : (∀ i, D i) × U → V) inferInstance =
      MeasurableSpace.comap Prod.snd inferInstance := by
    apply le_antisymm
    · exact (hc.comp (Measurable.of_comap_le le_rfl)).comap_le
    · have h' : (Prod.snd : (∀ i, D i) × U → U) = read ∘ (code ∘ Prod.snd) :=
        funext fun z => (he z.2).symm
      conv_lhs => rw [h']
      exact (hr.comp (Measurable.of_comap_le le_rfl)).comap_le
  unfold HasProductPosterior
  rw [← hσ]
  simpa only [MeasurableSpace.comap_comp, Function.comp_def, Prod.map_fst, Prod.map_snd,
    id_eq] using hp

/-- Releasing an almost surely reversible readout preserves the posterior property. -/
theorem readout (h : HasProductPosterior ν K)
    (L : Kernel (∀ i, D i) U) [IsMarkovKernel L]
    (read : V → U) (hr : Measurable read)
    (code : U → V) (hc : Measurable code)
    (hl : L = K.map read) (he : ∀ᵐ z ∂(Measure.pi ν).bind K, code (read z) = z) :
    HasProductPosterior ν L := by
  refine of_realization ν L (μ := Measure.pi ν ⊗ₘ K) (X := Prod.fst)
    (G := read ∘ Prod.snd) ⟨measurable_id.prodMap hr, ?_⟩ ?_
  · rw [hl, Measure.compProd_map hr]
    rfl
  · refine PublicTranscript.PosteriorFactors.of_recover measurable_snd h code hc read hr ?_
    rwa [show (Measure.pi ν ⊗ₘ K).map Prod.snd = (Measure.pi ν).bind K from
      Measure.snd_compProd _ _]

end HasProductPosterior
end FormalDP
end
