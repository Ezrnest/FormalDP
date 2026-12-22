import FormalDP.Papers.FederatedVanTrees.Domination.CompactRealization
import FormalDP.PrivateStatistics.StoppedPosterior

/-!
# Fisher contraction for a random-length public transcript

Only the stopped law is required to satisfy transcript privacy.
All conditional moments are computed under the joint law of the
original data, the stopping time and the finite public history.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol FederatedProtocol
namespace RoundProtocol
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A)
    (S : PublicStopping G (Batch ι M A)) (h : P.Stops S)

include h

theorem stopped_information (c : Family H)
    {μ : Measure ((i : ι) → Dataset (X i) (n i))} [IsProbabilityMeasure μ] (s : Score μ p) :
    fisherInformation (kernelScore s (P.stoppedKernel S)) =
      fisherInformation (kernelScore s ((P.stopped S c).releaseKernel .all)) := by
  refine kernelScore_fisher_of_readout_ae s (P.stopped S c).pathKernel
    (P.stoppedKernel S) S.record S.measurable_record _ (PublicStopping.measurable_pad P.emptyRound)
    ?_ (P.pad_record_ae S c h μ)
  ext x B hB
  rw [Kernel.map_apply _ S.measurable_record, P.stoppedKernel_read S c]

variable {Θ : Set (E p)} (F : CompactSample Θ X n) {θ : E p} (hr : F.RegularAt θ)
local notation "laws" => (fun i j => CompactLikelihood.law (F i j) θ)
local notation "scores" => (fun i j => CompactLikelihood.pointScore (F i j) (hr i j))

include hr

theorem stopped_observedInformation (c : Family H) :
    F.observedInformation (P.stoppedKernel S) θ =
      F.observedInformation ((P.stopped S c).releaseKernel .all) θ := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  rw [F.observed_at hr, F.observed_at hr, P.stopped_information S h c]

theorem stopped_observedSite (c : Family H) (i : ι) :
    F.observedSite (P.stoppedKernel S) θ i =
      F.observedSite ((P.stopped S c).releaseKernel .all) θ i := by
  letI (i) (j) : IsProbabilityMeasure (laws i j) := (F i j).probability θ (hr i j).mem
  let ν := fun i => Measure.pi (laws i)
  let s := independentScore (laws i) (scores i)
  have he := measurePreserving_eval ν i
  let u : Score (Measure.pi ν) p := {
    toFun := fun x => s.toFun (x i)
    memLp := s.memLp.comp_measurePreserving he
    centered := by
      have hh := integral_map he.measurable.aemeasurable
        (show AEStronglyMeasurable s.toFun _ by rw [he.map_eq]; exact s.memLp.aestronglyMeasurable)
      rw [he.map_eq] at hh
      exact hh.symm.trans s.centered }
  have hi := P.stopped_information S h c u
  rw [kernelScore_information, kernelScore_information] at hi
  exact congrArg (operatorMatrix p) hi

/-- Corollary A.4 with the observation equal to the variable-length record. -/
theorem stopped_score_decomposition :
    F.observedInformation (P.stoppedKernel S) θ =
      ∑ i, F.observedSite (P.stoppedKernel S) θ i := by
  let c : Family H := Classical.choice inferInstance
  simp_rw [P.stopped_observedInformation S h F hr c, P.stopped_observedSite S h F hr c]
  exact (P.stopped S c).compact_score_decomposition F hr .all

variable (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsStoppedZCDP S ρ)
include hρ hP

/-- Theorem III.3, retaining singular and zero site information. -/
theorem stopped_matrix_contraction :
    F.observedInformation (P.stoppedKernel S) θ =
      ∑ i, F.observedSite (P.stoppedKernel S) θ i ∧
    ∀ i, let L := F.observedSite (P.stoppedKernel S) θ i
         L.PosSemidef ∧ (F.info θ i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef hr i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  let c : Family H := Classical.choice inferInstance
  have hh : (P.stopped S c).IsPrivate .all ρ := (P.stopped_zcdp_iff S c h ρ).mpr hP
  simp_rw [P.stopped_observedInformation S h F hr c, P.stopped_observedSite S h F hr c]
  exact (P.stopped S c).compact_matrix_contraction F hr hρ hh

theorem stopped_matrix_allocation :
    ∃ B : ι → Matrix (Fin p) (Fin p) ℝ, F.observedInformation (P.stoppedKernel S) θ =
        ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
      ∀ i, F.observedSite (P.stoppedKernel S) θ i =
        CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
        (B i).PosSemidef ∧ (informationProjection (F.info_posSemidef hr i) - B i).PosSemidef ∧
        Matrix.trace (B i) ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  let c : Family H := Classical.choice inferInstance
  have hh : (P.stopped S c).IsPrivate .all ρ := (P.stopped_zcdp_iff S c h ρ).mpr hP
  simp_rw [P.stopped_observedInformation S h F hr c, P.stopped_observedSite S h F hr c]
  exact (P.stopped S c).compact_matrix_allocation F hr hρ hh

theorem stopped_heterogeneous_trace :
    Matrix.trace (F.observedInformation (P.stoppedKernel S) θ) ≤
      heterogeneousTraceBudget n ρ (F.info θ) := by
  let c : Family H := Classical.choice inferInstance
  have hh : (P.stopped S c).IsPrivate .all ρ := (P.stopped_zcdp_iff S c h ρ).mpr hP
  rw [P.stopped_observedInformation S h F hr c]
  exact (P.stopped S c).compact_heterogeneous_trace F hr hρ hh

omit hr in
/-- One measurable allocation realizes the stopped information at
all interior points and after integration over the prior. -/
theorem stoppedAllocation_spec [StandardBorelSpace G] (π : CompactPrior Θ)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law) :
    ∃ B, IsAllocationOn Θ F.info n ρ B ∧
      (∀ θ ∈ interior Θ, ∀ i, let J := F.info θ i
        F.observedSite (P.stoppedKernel S) θ i = CFC.sqrt J * B θ i * CFC.sqrt J) ∧
      F.total π B =
        π.information + ∫ θ, F.observedInformation (P.stoppedKernel S) θ ∂π.law := by
  let c : Family H := Classical.choice inferInstance
  have hh : (P.stopped S c).IsPrivate .all ρ := (P.stopped_zcdp_iff S c h ρ).mpr hP
  obtain ⟨hb,he⟩ := (P.stopped S c).compactAllocation_spec π hρ hh F hi
  refine ⟨_, hb, fun θ hθ i => ?_, he.trans ?_⟩
  · rw [P.stopped_observedSite S h F (F.regularAt_of_interior hθ) c]
    exact (P.stopped S c).compactAllocation_site π hρ hh F hθ i
  · refine congrArg (π.information + ·) (integral_congr_ae ?_)
    filter_upwards [π.ae_interior] with θ hθ
    exact (P.stopped_observedInformation S h F (F.regularAt_of_interior hθ) c).symm

omit h hr hP
variable {W : Type*} [MeasurableSpace W]
    (Q : RoundProtocol G (fun i => Dataset W (n i)) H M A)

/-- A.5 and III.1 under transcript privacy at the public stopping time. -/
theorem stopped_trace_contraction (hs : Q.Stops S) (hQ : Q.IsStoppedZCDP S ρ)
    (M₀ : CompactLikelihood Θ W) (hm : M₀.RegularAt θ) :
    let R : CompactSample Θ (fun _ : ι => W) n := fun _ _ => M₀
    let K := Q.stoppedKernel S
    Matrix.trace (R.observedInformation K θ) ≤ federatedTraceBudget n ρ (M₀.information θ) ∧
    ∀ i, Matrix.trace (R.observedSite K θ i) ≤
      min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖M₀.information θ‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p (M₀.information θ))) := by
  intro R K
  let c : Family H := Classical.choice inferInstance
  have hh : (Q.stopped S c).IsPrivate .all ρ := (Q.stopped_zcdp_iff S c hs ρ).mpr hQ
  have hr : R.RegularAt θ := fun _ _ => hm
  dsimp only [K]
  simp_rw [Q.stopped_observedInformation S hs R hr c, Q.stopped_observedSite S hs R hr c]
  exact (Q.stopped S c).compact_trace_contraction hρ hh M₀ hm

end RoundProtocol
end FormalDP
end
