import FormalDP.PrivateStatistics.FederatedSiteComparison
import FormalDP.Statistics.Scores.Posterior

/-!
# Site contributions to transcript Fisher information

The parameter is fixed throughout. The site channel averages the other data
at this parameter, so its score denotes projection of just the selected
client's input score. No derivative of the averaging law is taken.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace FormalDP
namespace FederatedProtocol

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {PublicSeed Message : Type*} [MeasurableSpace PublicSeed] [MeasurableSpace Message]
  {X PrivateSeed : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (PrivateSeed i)]
  {n : ι → ℕ} {p : ℕ} (P : FederatedProtocol PublicSeed PrivateSeed X Message n)
  (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]

local notation "Sample" => ExperimentSpace PublicSeed PrivateSeed X n
local notation "R" => Measure.prod (Measure.pi ν) (seedLaw P)
local notation "F" => MeasurableSpace.comap (fullTranscript P) inferInstance

omit [MeasurableSingletonClass ι] in
private theorem site_preserving (i : ι) : MeasurePreserving (fun z : Sample => z.1 i) R (ν i) :=
  (measurePreserving_eval ν i).comp measurePreserving_fst

/-- Site score on the joint experiment of all data and all random seeds. -/
def siteInputScore (i : ι) (s : Score (ν i) p) : Score R p where
  toFun z := s.toFun (z.1 i)
  memLp := s.memLp.comp_measurePreserving (P.site_preserving ν i)
  centered := by
    have h := P.site_preserving ν i
    have e := integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable s.toFun _ by rw [h.map_eq]; exact s.memLp.aestronglyMeasurable)
    rw [h.map_eq] at e
    exact e.symm.trans s.centered

omit [MeasurableSingletonClass ι] in
private theorem siteInputScore_local (i : ι) (s : Score (ν i) p) :
    AEStronglyMeasurable[MeasurableSpace.comap (fun z : Sample => z.1 i) inferInstance]
      (P.siteInputScore ν i s).toFun R := by
  let e := fun z : Sample => z.1 i
  have he : Measurable[MeasurableSpace.comap e inferInstance] e := Measurable.of_comap_le le_rfl
  have h := s.memLp.aestronglyMeasurable
  exact ⟨h.mk _ ∘ e, h.stronglyMeasurable_mk.comp_measurable he,
    (P.site_preserving ν i).quasiMeasurePreserving.ae h.ae_eq_mk⟩

/-- The full data and transcript pair has its defining joint kernel law. -/
theorem measurePreserving_data_fullTranscript
    (μ : Measure ((i : ι) → Dataset (X i) (n i))) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Sample => (z.1, P.fullTranscript z))
      (μ.prod P.seedLaw) (μ ⊗ₘ P.transcriptKernel) := by
  have hm := measurable_fst.prodMk P.measurable_fullTranscript
  refine ⟨hm, ?_⟩
  ext B hB
  rw [Measure.map_apply hm hB, Measure.prod_apply (hm hB), Measure.compProd_apply hB]
  apply lintegral_congr
  intro x
  have hx := measurable_prodMk_left (x := x) hB
  rw [transcriptKernel, Kernel.map_apply' _ P.measurable_fullTranscript _ hx,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_apply (by fun_prop) (P.measurable_fullTranscript hx)]
  rfl

/-- The canonical conditional score on the output space pulls back to
the data-and-seed conditional expectation, for any input law. -/
theorem projected_data_score
    {μ : Measure ((i : ι) → Dataset (X i) (n i))} [IsProbabilityMeasure μ] (s : Score μ p) :
    (kernelScore s P.transcriptKernel).toFun ∘ P.fullTranscript =ᵐ[μ.prod P.seedLaw]
      (μ.prod P.seedLaw)[s.toFun ∘ Prod.fst | F] := by
  have h := condExp_comp_measurePreserving (P.measurePreserving_data_fullTranscript μ)
    measurable_snd.comap_le ((jointScore s P.transcriptKernel).memLp.integrable (by norm_num))
  rw [MeasurableSpace.comap_comp] at h
  refine Filter.EventuallyEq.trans ?_ h
  exact Filter.Eventually.of_forall fun x =>
    congrFun (kernelScore_comp_snd s P.transcriptKernel) (x.1, P.fullTranscript x)

variable [DecidableEq ι]

/-- Pulling the score of the averaged channel back through the complete
transcript gives the conditional expectation of the site's raw score. -/
theorem projected_site_score (i : ι) (s : Score (ν i) p) :
    (kernelScore s (P.averagedSiteMechanism ν i).kernel).toFun ∘ P.fullTranscript =ᵐ[R]
      R[(P.siteInputScore ν i s).toFun | F] := by
  let K := (P.averagedSiteMechanism ν i).kernel
  have h := condExp_comp_measurePreserving (P.measurePreserving_site_fullTranscript ν i)
    measurable_snd.comap_le ((jointScore s K).memLp.integrable (by norm_num))
  rw [MeasurableSpace.comap_comp] at h
  refine Filter.EventuallyEq.trans ?_ h
  exact Filter.Eventually.of_forall fun x =>
    congrFun (kernelScore_comp_snd s K) (x.1 i, P.fullTranscript x)

/-- Each site contribution is exactly a single-channel Fisher operator,
including when either the score or the contribution vanishes. -/
theorem projected_site_information (i : ι) (s : Score (ν i) p) :
    secondMoment (R[(P.siteInputScore ν i s).toFun | F])
      ((P.siteInputScore ν i s).memLp.condExp (by norm_num)) =
      fisherInformation (kernelScore s (P.averagedSiteMechanism ν i).kernel) := by
  let K := (P.averagedSiteMechanism ν i).kernel
  have h : MeasurePreserving P.fullTranscript R (K ∘ₘ ν i) :=
    (show MeasurePreserving Prod.snd (ν i ⊗ₘ K) (K ∘ₘ ν i) from
      ⟨measurable_snd, Measure.snd_compProd _ _⟩).comp (P.measurePreserving_site_fullTranscript ν i)
  rw [← secondMoment_score, ← secondMoment_comp_measurePreserving _ _ _ h]
  exact secondMoment_congr_ae _ _ (P.projected_site_score ν i s).symm

/-- `cor:matrix-score-decomposition` on the actual output space. The regularity
input `hproj` is the score-projection identity in Assumption 1(vii). The site
scores may be heterogeneous and need only be centered and square integrable. -/
theorem fisher_eq_sum_site_information
    {Q : Measure (PublicSeed × (ℕ → ι × Message))} (t : Score Q p)
    (s : ∀ i, Score (ν i) p) (hQ : Q = P.outputLaw ν)
    (hproj : t.toFun ∘ P.fullTranscript =ᵐ[R]
      R[(fun z : Sample => ∑ i, (s i).toFun (z.1 i)) | F]) :
    fisherInformation t =
      ∑ i, fisherInformation (kernelScore (s i) (P.averagedSiteMechanism ν i).kernel) := by
  have h : MeasurePreserving P.fullTranscript R Q :=
    ⟨P.measurable_fullTranscript, ((P.outputLaw_eq_map ν).symm.trans hQ.symm)⟩
  let r (i : ι) := P.siteInputScore ν i (s i)
  obtain ⟨hind,hp⟩ := P.data_independence_and_posterior ν
  have he := hp.secondMoment_condExp_sum P.measurable_fullTranscript.comap_le
    (fun i => ((measurable_pi_apply i).comp measurable_fst).comap_le)
    hind r (fun i => P.siteInputScore_local ν i (s i))
  rw [← secondMoment_score, ← secondMoment_comp_measurePreserving _ _ _ h]
  refine Eq.trans (secondMoment_congr_ae _ _ hproj) (he.trans ?_)
  exact Finset.sum_congr rfl fun i _ => P.projected_site_information ν i (s i)

end FederatedProtocol
end FormalDP
end
