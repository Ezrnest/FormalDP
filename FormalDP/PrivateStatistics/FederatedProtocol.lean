import FormalDP.Probability.RandomTapes
import FormalDP.Probability.PublicTranscript
import FormalDP.Probability.PosteriorLaw
import FormalDP.Privacy.ZCDP
import FormalDP.PrivateStatistics.Risk.TVModulus
import Mathlib.Probability.Kernel.Composition.Prod

/-! Complete transcript kernels and record-level privacy for heterogeneous sites. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FormalDP

section
open Set
variable {ι : Type*} [Fintype ι] {D S : ι → Type*}
  [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSpace (S i)]

variable {U : Type*} [MeasurableSpace U]

/-- Reassociating the public seed and then pairing site records and seeds
gives a product of the public seed law and all local state laws. -/
theorem independentPi_seed_pair_map (P : (i : ι) → Measure (D i))
    (Q : (i : ι) → Measure (S i)) (R : Measure U)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] [IsProbabilityMeasure R] :
    ((Measure.pi P).prod (R.prod (Measure.pi Q))).map
        (fun x : ((i : ι) → D i) × (U × ((i : ι) → S i)) =>
          ((fun i => (x.1 i, x.2.2 i)), x.2.1)) =
      (Measure.pi (fun i => (P i).prod (Q i))).prod R := by
  let m := Measure.pi P
  let r := Measure.pi Q
  let f (x : ((i : ι) → D i) × ((i : ι) → S i)) := fun i => (x.1 i, x.2 i)
  have hf : Measurable f := by unfold f; fun_prop
  let swapSeed (x : U × ((i : ι) → S i)) := (x.2, x.1)
  have hs : Measurable swapSeed := measurable_swap
  have hmap : (R.prod r).map swapSeed = r.prod R := (Measure.measurePreserving_swap (μ := R) (ν := r)).map_eq
  have h1 : (m.prod (R.prod r)).map (Prod.map id swapSeed) = m.prod (r.prod R) := by
    rw [← Measure.map_prod_map _ _ measurable_id hs, Measure.map_id, hmap]
  have h2 : (m.prod (r.prod R)).map MeasurableEquiv.prodAssoc.symm = (m.prod r).prod R :=
    (measurePreserving_prodAssoc m r R).symm.map_eq
  have h3 : ((m.prod r).prod R).map (Prod.map f id) =
      (Measure.pi (fun i => (P i).prod (Q i))).prod R := by
    rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, independentPi_pair_map]
  rw [← h3, ← h2, ← h1,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hs),
    Measure.map_map (hf.prodMap measurable_id)
      (MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap hs))]
  rfl

end

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}

/-- Each site's local state is its own ordered records and its private seed.
The public and private seed laws are kept separate from all data laws. -/
structure FederatedProtocol (PublicSeed : Type*) (PrivateSeed X : ι → Type*)
    (Message : Type*) (n : ι → ℕ) [MeasurableSpace PublicSeed] [MeasurableSpace Message]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (PrivateSeed i)] where
  protocol : PublicTranscript.Protocol PublicSeed (fun i => Dataset (X i) (n i) × PrivateSeed i) Message
  publicSeedLaw : ProbabilityMeasure PublicSeed
  privateSeedLaw : (i : ι) → ProbabilityMeasure (PrivateSeed i)

namespace FederatedProtocol

variable (P : FederatedProtocol PublicSeed PrivateSeed X Message n)

/-- One coordinate of this product is the public seed and each other coordinate
is the corresponding site's private seed. -/
def seedLaw : Measure (PublicSeed × ((i : ι) → PrivateSeed i)) :=
  (P.publicSeedLaw : Measure PublicSeed).prod
    (Measure.pi fun i => (P.privateSeedLaw i : Measure (PrivateSeed i)))

instance : IsProbabilityMeasure P.seedLaw := by
  unfold seedLaw
  infer_instance

/-- Run the public protocol from deterministic inputs and a realization of the seeds. -/
def fullTranscript (z : ((i : ι) → Dataset (X i) (n i)) ×
    (PublicSeed × ((i : ι) → PrivateSeed i))) : PublicSeed × (ℕ → ι × Message) :=
  P.protocol.completeWithSenders (fun a => a.2.1) (fun i a => (a.1 i, a.2.2 i)) z

theorem measurable_fullTranscript : Measurable P.fullTranscript := by
  have hseed : Measurable (fun a : ((i : ι) → Dataset (X i) (n i)) ×
      (PublicSeed × ((i : ι) → PrivateSeed i)) => a.2.1) := measurable_fst.comp measurable_snd
  have hstate (i : ι) : Measurable (fun a : ((i : ι) → Dataset (X i) (n i)) ×
      (PublicSeed × ((i : ι) → PrivateSeed i)) => (a.1 i, a.2.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  rw [show P.fullTranscript = P.protocol.completeWithSenders (fun a => a.2.1)
    (fun i a => (a.1 i, a.2.2 i)) from rfl]
  apply Measurable.of_comap_le
  rw [P.protocol.completeWithSenders_comap, P.protocol.complete_comap]
  exact iSup_le (fun r => (P.protocol.measurable_history _ _ hseed hstate r).comap_le)

/-- The actual Markov kernel from complete deterministic inputs to the
published transcript, integrating the independent seeds. -/
def transcriptKernel : Kernel ((i : ι) → Dataset (X i) (n i)) (PublicSeed × (ℕ → ι × Message)) :=
  (Kernel.id ×ₖ Kernel.const _ P.seedLaw).map P.fullTranscript

instance : IsMarkovKernel P.transcriptKernel := by
  exact Kernel.IsMarkovKernel.map _ P.measurable_fullTranscript

/-- Sample-level zCDP of the entire public transcript (`def:full-transcript-zcdp`).
Other clients' databases are fixed arbitrarily. Neither the messages separately
nor the unobserved private seeds are required to satisfy another budget. -/
def IsTranscriptZCDP (ρ : ι → ℝ) : Prop :=
  ∀ i S T, Adjacent (S i) (T i) → (∀ j, j ≠ i → S j = T j) →
    ∀ a : RenyiOrder, renyiDivergence a (P.transcriptKernel S) (P.transcriptKernel T) ≤
      ((a : ℝ) * ρ i : ℝ)

/-- The recorded transcript privacy budget applies to replacing one record
at the given site, holding all other sites' ordered data fixed. -/
def IsPrivate (ε δ : ι → ℝ) : Prop :=
  ∀ i, IsApproxDPKernel P.transcriptKernel
    (fun S T => Adjacent (S i) (T i) ∧ ∀ j, j ≠ i → S j = T j) (ε i) (δ i)

/-- The actual output law at any heterogeneous independent site input law. -/
def outputLaw (ν : (i : ι) → Measure (Dataset (X i) (n i))) :
    Measure (PublicSeed × (ℕ → ι × Message)) :=
  (Measure.pi ν).bind P.transcriptKernel

instance (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (P.outputLaw ν) := by
  unfold outputLaw
  infer_instance

/-- Sampling independent site data and all seeds first, then running the protocol,
is the same experiment as integrating its complete transcript kernel. -/
theorem outputLaw_eq_map (ν : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (ν i)] :
    P.outputLaw ν = ((Measure.pi ν).prod P.seedLaw).map P.fullTranscript := by
  ext B hB
  rw [outputLaw, Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.map_apply P.measurable_fullTranscript hB,
    Measure.prod_apply (P.measurable_fullTranscript hB)]
  apply lintegral_congr fun S => ?_
  rw [transcriptKernel, Kernel.map_apply' _ P.measurable_fullTranscript _ hB,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  exact Measure.map_apply (by fun_prop) (P.measurable_fullTranscript hB)

/-- Data and seed space on which the transcript and every site's raw score
are defined jointly. -/
abbrev ExperimentSpace {ι : Type*} (PublicSeed : Type*) (PrivateSeed X : ι → Type*)
    (n : ι → ℕ) :=
  ((i : ι) → Dataset (X i) (n i)) × (PublicSeed × ((i : ι) → PrivateSeed i))

local notation "Sample" => ExperimentSpace PublicSeed PrivateSeed X n

omit [MeasurableSingletonClass ι] in
/-- The private site states are independent and jointly independent of the
initial public record under any product input law. -/
theorem independentStates (A : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (A i)] :
    let R := (Measure.pi A).prod P.seedLaw
    let B := fun i => MeasurableSpace.comap (fun z : Sample => (z.1 i, z.2.2 i)) inferInstance
    iIndep B R ∧ Indep (⨆ i, B i)
      (MeasurableSpace.comap (fun z : Sample => z.2.1) inferInstance) R := by
  let D (i : ι) := Dataset (X i) (n i)
  let Ω := ((i : ι) → D i) × (PublicSeed × ((i : ι) → PrivateSeed i))
  let μ : Measure Ω := (Measure.pi A).prod P.seedLaw
  let seed (z : Ω) := z.2.1
  let sites (z : Ω) (i : ι) := (z.1 i, z.2.2 i)
  let state (i : ι) (z : Ω) := sites z i
  let both (z : Ω) := (sites z, seed z)
  let M (i : ι) := (A i).prod (P.privateSeedLaw i : Measure (PrivateSeed i))
  let U := (P.publicSeedLaw : Measure PublicSeed)
  have hseed : Measurable seed := by unfold seed; fun_prop
  have hsites : Measurable sites := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hstate (i : ι) : Measurable (state i) := (measurable_pi_apply i).comp hsites
  have hboth : Measurable both := hsites.prodMk hseed
  have hmap : μ.map both = (Measure.pi M).prod U :=
    independentPi_seed_pair_map A (fun i => (P.privateSeedLaw i : Measure (PrivateSeed i))) U
  have hmapSites : μ.map sites = Measure.pi M := by
    rw [show sites = Prod.fst ∘ both from rfl, ← Measure.map_map measurable_fst hboth, hmap,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmapSeed : μ.map seed = U := by
    rw [show seed = Prod.snd ∘ both from rfl, ← Measure.map_map measurable_snd hboth, hmap,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hindFun : iIndepFun state μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hstate i).aemeasurable)).2
    change μ.map sites = _
    rw [hmapSites]
    congr 1
    funext i
    rw [show state i = (fun y => y i) ∘ sites from rfl,
      ← Measure.map_map (measurable_pi_apply i) hsites, hmapSites,
      (measurePreserving_eval M i).map_eq]
  have hind : iIndep (fun i => MeasurableSpace.comap (state i) inferInstance) μ :=
    (iIndepFun_iff_iIndep _ _ _).1 hindFun
  have hpubFun : IndepFun sites seed μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hsites.aemeasurable hseed.aemeasurable).2
    exact hmap.trans (by rw [hmapSites, hmapSeed])
  have hpub : Indep (⨆ i, MeasurableSpace.comap (state i) inferInstance)
      (MeasurableSpace.comap seed inferInstance) μ := by
    apply indep_of_indep_of_le_left hpubFun
    apply iSup_le
    intro i
    have hmeas : Measurable[MeasurableSpace.comap sites inferInstance] sites :=
      Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply i).comp hmeas).comap_le
  exact ⟨hind, hpub⟩

/-- Raw-data posterior factorization in `lem:posterior-factorization`, in the
conditional-expectation formulation on rectangles. The actual transcript
includes the public seed, the sender and every public message. -/
theorem data_independence_and_posterior
    (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)] :
    let R := (Measure.pi ν).prod P.seedLaw
    let B := fun i => MeasurableSpace.comap (fun z : Sample => z.1 i) inferInstance
    iIndep B R ∧ PublicTranscript.PosteriorFactors R
      (MeasurableSpace.comap P.fullTranscript inferInstance) B := by
  let seed (z : Sample) := z.2.1
  let state (i : ι) (z : Sample) := (z.1 i, z.2.2 i)
  have hseed : Measurable seed := measurable_fst.comp measurable_snd
  have hstate (i : ι) : Measurable (state i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hle (i : ι) : MeasurableSpace.comap (fun z : Sample => z.1 i) inferInstance ≤
      MeasurableSpace.comap (state i) inferInstance := by
    have hm : Measurable[MeasurableSpace.comap (state i) inferInstance] (state i) :=
      Measurable.of_comap_le le_rfl
    exact (measurable_fst.comp hm).comap_le
  obtain ⟨hind,hpub⟩ := P.independentStates ν
  refine ⟨iIndep_of_iIndep_of_le hind hle, ?_⟩
  intro B hB
  exact P.protocol.posteriorFactors_completeWithSenders seed state hseed hstate hind hpub B
    (fun i => hle i _ (hB i))

/-- `lem:posterior-factorization` (A.3) on the space of transcript values.
The joint posterior and the product of the site posteriors agree as measures
outside one null set under the complete transcript law. -/
theorem posteriorLaw_pi [∀ i, StandardBorelSpace (X i)]
    (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)] :
    letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
    let R := (Measure.pi ν).prod P.seedLaw
    ∀ᵐ g ∂P.outputLaw ν, condDistrib (fun z : Sample => z.1) P.fullTranscript R g =
      Measure.pi (fun i => condDistrib (fun z : Sample => z.1 i) P.fullTranscript R g) := by
  letI : ∀ i, Nonempty (Dataset (X i) (n i)) := fun i => nonempty_of_isProbabilityMeasure (ν i)
  rw [P.outputLaw_eq_map ν]
  exact (P.data_independence_and_posterior ν).2.condDistrib_pi
    (X := fun z : Sample => z.1) P.measurable_fullTranscript measurable_fst

/-- Risk of any measurable readout of the full public transcript. -/
def readoutRisk (ν : (i : ι) → Measure (Dataset (X i) (n i)))
    (readout : PublicSeed × (ℕ → ι × Message) → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, metricSquaredLoss θ (readout g) ∂P.outputLaw ν

set_option linter.unusedSectionVars false in
/-- Measurable readouts preserve a two-point transcript lower bound. -/
theorem readoutRisk_pair_lower
    (ν ν' : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ν' i)]
    (readout : PublicSeed × (ℕ → ι × Message) → ℝ) (hm : Measurable readout)
    (θ θ' : ℝ) {u : ℝ≥0∞} (h : probabilityTV (P.outputLaw ν) (P.outputLaw ν') ≤ u) :
    ENNReal.ofReal (dist θ θ' ^ 2 / 4) * (1 - u) ≤
      P.readoutRisk ν readout θ + P.readoutRisk ν' readout θ' := by
  letI : IsProbabilityMeasure ((P.outputLaw ν).map readout) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((P.outputLaw ν').map readout) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv := (probabilityTV_map_le (P.outputLaw ν) (P.outputLaw ν') readout hm).trans h
  have hr := metricSquaredLoss_pair_lower_of_probabilityTV_le _ _ θ θ' hv
  rw [lintegral_map (measurable_metricSquaredLoss θ) hm,
    lintegral_map (measurable_metricSquaredLoss θ') hm] at hr
  exact hr

end FederatedProtocol
end FormalDP
end
