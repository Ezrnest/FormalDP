import FormalDP.Probability.IndependentRecords
import FormalDP.Privacy.RenyiComposition
import FormalDP.PrivateStatistics.FederatedProtocol
import FormalDP.PrivateStatistics.BernoulliHellinger

/-! Holding all but one site's sampling law fixed yields a central private experiment. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace FormalDP

namespace FederatedProtocol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {PublicSeed Message : Type*}
  [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {X PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}
  (P : FederatedProtocol PublicSeed PrivateSeed X Message n)

private def siteContextKernel (i : ι) :
    Kernel (Dataset (X i) (n i) × ((j : ι) → Dataset (X j) (n j)))
      (PublicSeed × (ℕ → ι × Message)) :=
  P.transcriptKernel.comap (fun z => Function.update z.2 i z.1) (measurable_dependent_update i)

private instance (i : ι) : IsMarkovKernel (P.siteContextKernel i) := by
  unfold siteContextKernel
  infer_instance

/-- The central mechanism at one site after averaging the other independent
databases under a common background law. The complete transcript is its output. -/
def averagedSiteMechanism (ν : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι) :
    Mechanism (X i) (PublicSeed × (ℕ → ι × Message)) (n i) where
  kernel := averagedKernel (P.siteContextKernel i) (Measure.pi ν)
  markov := inferInstance

/-- For any fixed background law, averaging over the other clients preserves
the full transcript budget at every order. The background may be chosen
separately at each parameter value. -/
theorem averagedSiteMechanism_zCDP
    (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    {ρ : ι → ℝ} (hP : P.IsTranscriptZCDP ρ) (i : ι) :
    IsZCDP (P.averagedSiteMechanism ν i) (ρ i) := by
  intro S T hST a
  change renyiDivergence a (averagedKernel (P.siteContextKernel i) (Measure.pi ν) S)
    (averagedKernel (P.siteContextKernel i) (Measure.pi ν) T) ≤ _
  rw [averagedKernel_apply, averagedKernel_apply]
  apply renyiDivergence_mixture_le
  intro x
  exact hP i (Function.update x i S) (Function.update x i T) (by simpa using hST)
    (fun j hj => by simp only [Function.update_of_ne hj]) a

/-- The averaged site channel reproduces the *joint* law of the raw site data
and the transcript. Equality of output marginals alone would not identify the
projected site score in `cor:matrix-score-decomposition`. -/
theorem measurePreserving_site_fullTranscript
    (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) :
    MeasurePreserving (fun z => (z.1 i, P.fullTranscript z))
      ((Measure.pi ν).prod P.seedLaw)
      (ν i ⊗ₘ (P.averagedSiteMechanism ν i).kernel) := by
  let D := (i : ι) → Dataset (X i) (n i)
  let π := Measure.pi ν
  let u := fun z : Dataset (X i) (n i) × D => Function.update z.2 i z.1
  let t := fun z : ExperimentSpace PublicSeed PrivateSeed X n => (z.1 i, P.fullTranscript z)
  have ht : Measurable t :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk P.measurable_fullTranscript
  have hu : Measurable u := measurable_dependent_update i
  have he : ((ν i).prod π).map u = π := by
    simpa [π, u] using pi_dependent_update_replace ν i (ν i)
  refine ⟨ht, ?_⟩
  ext B hB
  let f (x : D) := P.seedLaw (Prod.mk x ⁻¹' (t ⁻¹' B))
  have hf : Measurable f := measurable_measure_prodMk_left (ht hB)
  have hi : (∫⁻ x, f x ∂π) =
      ∫⁻ d, ∫⁻ x, f (Function.update x i d) ∂π ∂ν i := by
    calc
      _ = ∫⁻ z, f (u z) ∂(ν i).prod π := by rw [← lintegral_map hf hu, he]
      _ = _ := lintegral_prod _ (hf.comp hu).aemeasurable
  rw [Measure.map_apply ht hB, Measure.prod_apply (ht hB), Measure.compProd_apply hB]
  refine hi.trans ?_
  apply lintegral_congr
  intro d
  change _ = averagedKernel (P.siteContextKernel i) π d (Prod.mk d ⁻¹' B)
  have hd := measurable_prodMk_left (x := d) hB
  rw [averagedKernel_apply, Measure.bind_apply hd (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro x
  change f (Function.update x i d) =
    P.transcriptKernel (Function.update x i d) (Prod.mk d ⁻¹' B)
  rw [transcriptKernel, Kernel.map_apply' _ P.measurable_fullTranscript _ hd,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_apply (by fun_prop) (P.measurable_fullTranscript hd)]
  simp only [f, t, Set.preimage_preimage, Function.update_self]

/-- Averaging a parameter-independent site context preserves the designated
site's record-replacement budget on the complete transcript. -/
theorem averagedSiteMechanism_private
    (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ) (i : ι) :
    IsApproxDP (P.averagedSiteMechanism ν i) (ε i) (δ i) := by
  intro S T hST A hA
  change averagedKernel (P.siteContextKernel i) (Measure.pi ν) S A ≤
    approxDPFactor (ε i) * averagedKernel (P.siteContextKernel i) (Measure.pi ν) T A +
      approxDPDefect (δ i)
  rw [averagedKernel_apply, averagedKernel_apply, Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [siteContextKernel, Kernel.comap_apply]
  have hpoint (u : (j : ι) → Dataset (X j) (n j)) :
      P.transcriptKernel (Function.update u i S) A ≤
        approxDPFactor (ε i) * P.transcriptKernel (Function.update u i T) A +
          approxDPDefect (δ i) :=
    hP i _ _ ⟨by simpa using hST, (fun j hj => by simp [Function.update_of_ne hj])⟩ A hA
  calc
    _ ≤ ∫⁻ u, approxDPFactor (ε i) * P.transcriptKernel (Function.update u i T) A +
        approxDPDefect (δ i) ∂(Measure.pi ν) := lintegral_mono hpoint
    _ = _ := by
      have hm : Measurable (fun u => P.transcriptKernel (Function.update u i T) A) :=
        (P.transcriptKernel.measurable_coe hA).comp
          ((measurable_dependent_update i).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_add_left (measurable_const.fun_mul hm), lintegral_const_mul _ hm,
        lintegral_const, measure_univ, mul_one]

/-- Sampling a new law at the designated site in its averaged mechanism
is exactly the full federated output with one site marginal changed. -/
theorem averagedSiteMechanism_output (ν : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι)
    (R : Measure (Dataset (X i) (n i))) [IsProbabilityMeasure R] :
    R.bind (P.averagedSiteMechanism ν i).kernel = P.outputLaw (Function.update ν i R) := by
  change R.bind (averagedKernel (P.siteContextKernel i) (Measure.pi ν)) =
    (Measure.pi (Function.update ν i R)).bind P.transcriptKernel
  rw [averagedKernel_comp, ← pi_dependent_update_replace ν i R]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (P.transcriptKernel.measurable_coe hA) (measurable_dependent_update i)]
  rfl

/-- A finite reference that dominates every full-input transcript law also
dominates every averaged site mechanism. -/
theorem averagedSiteMechanism_absolutelyContinuous (ν : (i : ι) → Measure (Dataset (X i) (n i)))
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι) {μ : Measure (PublicSeed × (ℕ → ι × Message))}
    (hμ : ∀ u, P.transcriptKernel u ≪ μ) (S : Dataset (X i) (n i)) :
    (P.averagedSiteMechanism ν i).kernel S ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hA0
  change averagedKernel (P.siteContextKernel i) (Measure.pi ν) S A = 0
  rw [averagedKernel_apply, Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [siteContextKernel, Kernel.comap_apply]
  simp_rw [show ∀ u, P.transcriptKernel (Function.update u i S) A = 0
    from fun u => hμ _ hA0, lintegral_zero]

/-- A single dominating law for complete transcripts of finite input data. -/
def finiteInputTranscriptReference [∀ i, Fintype (X i)] :
    Measure (PublicSeed × (ℕ → ι × Message)) :=
  ∑ S : (i : ι) → Dataset (X i) (n i), P.transcriptKernel S

instance [∀ i, Fintype (X i)] : IsFiniteMeasure P.finiteInputTranscriptReference := by
  unfold finiteInputTranscriptReference
  infer_instance

omit [MeasurableSingletonClass ι] in
/-- Every fixed complete database gives an output law dominated by the
same finite reference. -/
theorem transcriptKernel_ac_finiteInputTranscriptReference [∀ i, Fintype (X i)]
    (S : (i : ι) → Dataset (X i) (n i)) :
    P.transcriptKernel S ≪ P.finiteInputTranscriptReference := by
  apply Measure.absolutelyContinuous_of_le
  exact Finset.single_le_sum (f := fun S => P.transcriptKernel S)
    (fun T _ => Measure.zero_le (P.transcriptKernel T)) (Finset.mem_univ S)

omit [DecidableEq ι] [MeasurableSingletonClass ι] in
/-- Complete transcript outputs under any independent site laws are
dominated by each reference that dominates all fixed-input releases. -/
theorem outputLaw_absolutelyContinuous
    (ν : (i : ι) → Measure (Dataset (X i) (n i)))
    {μ : Measure (PublicSeed × (ℕ → ι × Message))}
    (hμ : ∀ u, P.transcriptKernel u ≪ μ) : P.outputLaw ν ≪ μ := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hA0
  rw [outputLaw, Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp_rw [show ∀ u, P.transcriptKernel u A = 0 from fun u => hμ u hA0, lintegral_zero]

end FederatedProtocol

namespace FederatedProtocol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {PublicSeed Message : Type*}
  [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (PrivateSeed i)] {n : ι → ℕ}
  (P : FederatedProtocol PublicSeed PrivateSeed (fun _ => Bool) Message n)

/-- Each one-site hybrid obeys the mixed Fisher/transport bound for the
site's own record budget, after averaging all other input databases. -/
theorem outputLaw_site_hellinger
    (ν : (i : ι) → Measure (Dataset Bool (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    {ε δ : ι → ℝ} (hP : P.IsPrivate ε δ) (i : ι) (hn : 0 < n i)
    (hε : 0 ≤ ε i) (hδ : 0 ≤ δ i) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (p q : Icc (0 : ℝ) 1) (hp : p.val ∈ Icc η (1 - η)) (hq : q.val ∈ Icc η (1 - η))
    {μ : Measure (PublicSeed × (ℕ → ι × Message))} [IsFiniteMeasure μ]
    (hμ : ∀ u, P.transcriptKernel u ≪ μ) :
    let t := |p.val - q.val|
    let b := (n i : ℝ) * min 1 ((n i : ℝ) * (Real.exp (ε i) - 1)^2)
    let ω := (n i : ℝ) * min 1 (δ i * Real.sqrt (n i))
    let a := (n i : ℝ) * δ i
    2 - 2 * PublicTranscript.transcriptAffinity μ
      (P.outputLaw (Function.update ν i (bernoulliSampleLaw (n i) p)))
      (P.outputLaw (Function.update ν i (bernoulliSampleLaw (n i) q))) ≤
      (128 / η^4) * (b * t^2 + min (ω * t^2) (a * t)) := by
  dsimp only
  rw [← P.averagedSiteMechanism_output ν i (bernoulliSampleLaw (n i) p),
    ← P.averagedSiteMechanism_output ν i (bernoulliSampleLaw (n i) q)]
  exact PublicTranscript.hellingerSq_le_bernoulli_mixed (P.averagedSiteMechanism ν i) hn
    (P.averagedSiteMechanism_private ν hP i) hε hδ hη hη1 p q hp hq
    (P.averagedSiteMechanism_absolutelyContinuous ν i hμ)

end FederatedProtocol
end FormalDP
