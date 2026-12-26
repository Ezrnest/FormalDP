import FormalDP.Probability.StoppedDisintegration

/-!
# Posterior law on the actual stopped history

The stopped disintegration uses the local kernels at the recorded
length. Agreement with the round recursion and termination are required
only almost surely under the product population under consideration.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
namespace IndexedStopping
open IndexedHistory
variable {G : Type*} {Y : ℕ → Type*} [MeasurableSpace G] [∀ t, MeasurableSpace (Y t)]
    (S : IndexedStopping G Y)
local notation "Path" => IndexedPath G Y
local notation "Hist" => IndexedHistory G Y
variable {U : Type*} [MeasurableSpace U] (K : Kernel U (IndexedPath G Y))

/-- The public record with the length included. -/
def release := K.map S.record

instance [IsMarkovKernel K] : IsMarkovKernel (S.release K) :=
  Kernel.IsMarkovKernel.map K S.measurable_record

theorem release_apply (x : U) : S.release K x = (K x).map S.record :=
  Kernel.map_apply K S.measurable_record x

end IndexedStopping

open HiddenProtocol (Family)
open IndexedHistory IndexedStopping
namespace IndexedProtocol

variable {ι : Type*} {G : Type*} {D : ι → Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ i, MeasurableSpace (D i)]
    [∀ t i, MeasurableSpace (H t i)] [∀ t i, MeasurableSpace (M t i)]
    [∀ t, MeasurableSpace (A t)]
    (P : IndexedProtocol G D H M A)
local notation "Data" => Family D
local notation "Pick" => IndexedDraws M H
local notation "Hist" => IndexedHistory G (IndexedBatch M A)
local notation "Stage" => IndexedState G H M A
variable [Fintype ι]
variable (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
variable [∀ i, StandardBorelSpace (D i)] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)]
local instance dataBeliefs_atRecord_markov (i : ι) :
    IsMarkovKernel (atRecord (fun t => P.dataBeliefs ν t i)) :=
  ⟨fun r => inferInstanceAs (IsProbabilityMeasure (P.dataBeliefs ν r.1 i r.2))⟩

variable (K : Kernel (Family D) (IndexedPath G (IndexedBatch M A))) [IsMarkovKernel K]
    (he : ∀ t, ∀ᵐ x ∂Measure.pi ν, (K x).map (IndexedHistory.take t) = P.publicAt x t)
include he

theorem prefix_disintegration (t : ℕ) :
    let μ := Measure.pi ν ⊗ₘ K
    μ.map (fun z => (take t z.2,z.1)) =
      μ.map (take t ∘ Prod.snd) ⊗ₘ independentKernel (P.dataBeliefs ν t) := by
  intro μ
  letI := Kernel.IsMarkovKernel.map K (measurable_take t)
  have hc : ⇑(K.map (take t)) =ᵐ[Measure.pi ν] ⇑(P.publicKernel t) := by
    filter_upwards [he t] with x hx
    rw [Kernel.map_apply _ (measurable_take t),hx,publicKernel_apply]
  have hu : μ.map (Prod.map id (take t)) = Measure.pi ν ⊗ₘ P.publicKernel t := by
    rw [show μ = _ from rfl,← Measure.compProd_map (measurable_take t)]
    exact Measure.compProd_congr hc
  have hm : Measurable (Prod.map (id : Data → _) (take (G := G) (Y := IndexedBatch M A) t)) :=
    measurable_id.prodMap (measurable_take t)
  have hf : μ.map (take t ∘ Prod.snd) = (Measure.pi ν).bind (P.publicKernel t) := by
    have hh := congrArg (Measure.map Prod.snd) hu
    rw [Measure.map_map measurable_snd hm] at hh
    exact hh.trans (Measure.snd_compProd _ _)
  rw [hf, ← P.data_disintegration ν t, ← hu, Measure.map_map measurable_swap hm]
  rfl

variable (S : IndexedStopping G (IndexedBatch M A))
    (ht : ∀ᵐ x ∂Measure.pi ν, ∀ᵐ g ∂K x, S.terminates g)

include ht

theorem stopped_disintegration :
    (Measure.pi ν ⊗ₘ S.release K).map Prod.swap =
      (Measure.pi ν).bind (S.release K) ⊗ₘ
        independentKernel (fun i => atRecord (fun t => P.dataBeliefs ν t i)) := by
  let μ := Measure.pi ν ⊗ₘ K
  have ha : ∀ᵐ z ∂μ, S.terminates z.2 :=
    Measure.ae_compProd_of_ae_ae (measurable_snd S.measurable_terminates) ht
  have h := S.disintegrate_record measurable_snd ha measurable_fst
    (fun t => independentKernel (P.dataBeliefs ν t)) (P.prefix_disintegration ν K he)
  have hm : Measurable (Prod.map (id : Family D → _) S.record) :=
    measurable_id.prodMap S.measurable_record
  have hu : μ.map (Prod.map id S.record) = Measure.pi ν ⊗ₘ S.release K :=
    (Measure.compProd_map S.measurable_record).symm
  have hf : μ.map (S.record ∘ Prod.snd) = (Measure.pi ν).bind (S.release K) := by
    have hh := congrArg (Measure.map Prod.snd) hu
    rw [Measure.map_map measurable_snd hm] at hh
    exact hh.trans (Measure.snd_compProd _ _)
  rw [← hu,Measure.map_map measurable_swap hm,← hf]
  exact h

theorem stopped_posterior :
    HasProductPosterior ν (S.release K) :=
  HasProductPosterior.of_disintegration ν _ _
    (fun i => atRecord (fun t => P.dataBeliefs ν t i)) (P.stopped_disintegration ν K he S ht)

/-- The version selected by a realized record uses exactly the local
posteriors for that length. -/
theorem conditional_stopped :
    letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    ∀ᵐ r ∂(Measure.pi ν).bind (S.release K),
      condDistrib Prod.fst Prod.snd (Measure.pi ν ⊗ₘ S.release K) r =
        Measure.pi (fun i => P.dataBeliefs ν r.1 i r.2) := by
  letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  let μ := Measure.pi ν ⊗ₘ S.release K
  have hm : μ.map Prod.snd = (Measure.pi ν).bind (S.release K) :=
    Measure.snd_compProd _ _
  rw [← hm]
  apply condDistrib_ae_eq_of_measure_eq_compProd
    (κ := independentKernel (fun i => atRecord (fun t => P.dataBeliefs ν t i)))
    measurable_snd.aemeasurable measurable_fst.aemeasurable
  rw [hm]
  exact P.stopped_disintegration ν K he S ht

theorem stopped_data_posterior :
    letI : ∀ i, Nonempty (D i) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    ∀ᵐ r ∂(Measure.pi ν).bind (S.release K),
      condDistrib Prod.fst Prod.snd (Measure.pi ν ⊗ₘ S.release K) r =
        Measure.pi (fun i =>
          condDistrib (fun z => z.1 i) Prod.snd (Measure.pi ν ⊗ₘ S.release K) r) :=
  (P.stopped_posterior ν K he S ht).condDistrib_pi

end IndexedProtocol
end FormalDP
end
