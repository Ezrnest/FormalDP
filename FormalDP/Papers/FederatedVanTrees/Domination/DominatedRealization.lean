import FormalDP.Papers.FederatedVanTrees.Domination.DominatedInformation
import FormalDP.Papers.FederatedVanTrees.Domination.DominatedVanTrees
import FormalDP.Papers.FederatedVanTrees.Domination.CompactRealization

/-!
# The allocation realized by the original dominated experiment

The same measurable allocation represents the conditional moment of
each site, the information of any supplied transcript score, and the
total information in B.1. Feasibility is required on the whole domain,
including boundary points that are null for the prior.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol FederatedProtocol
section
variable {p d : ℕ} {ι V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    (P : Kernel (∀ i, Dataset (X i) (n i)) V) [IsMarkovKernel P]
variable {Θ : Set (E p)} (π : CompactPrior Θ) (hρ : ∀ i, 0 ≤ ρ i)
    (hP : IsPrivateTranscript P ρ) (F : DominatedSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

namespace Transcript

def dominatedAllocation := compactAllocation P π (F.model π)

omit [DecidableEq ι] in
/-- Each conditional site moment is invariant under the change of density
version at interior points. -/
theorem dominated_site_eq {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    F.projectedSite P θ i =
      (F.model π).observedSite P θ i := by
  let μ := fun i j => (F i j).law θ
  letI (i) (j) : IsProbabilityMeasure (μ i j) :=
    (F i j).probability θ (interior_subset hθ)
  letI (i : ι) : IsProbabilityMeasure (F.law θ i) := by
    change IsProbabilityMeasure (Measure.pi (μ i))
    infer_instance
  let R := Measure.pi (F.law θ) ⊗ₘ P
  have he : (F.model π).siteGradient θ i =ᵐ[F.law θ i] F.siteGradient θ i := by
    have hc (j) := (Measure.quasiMeasurePreserving_eval (μ i) j).ae
      ((F i j).compactModel_score π.compact.measurableSet hθ)
    filter_upwards [ae_all_iff.mpr hc] with x hx
    exact Finset.sum_congr rfl fun j _ => hx j
  have hp : MeasurePreserving (fun z => z.1 i) R (F.law θ i) :=
    (measurePreserving_eval (F.law θ) i).comp
      (show MeasurePreserving Prod.fst R (Measure.pi (F.law θ)) from
        ⟨measurable_fst, Measure.fst_compProd _ _⟩)
  have hc : R[(fun z => (F.model π).siteGradient θ i (z.1 i)) |
      MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace V)] =ᵐ[R]
      R[(fun z => F.siteGradient θ i (z.1 i)) |
        MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace V)] :=
    condExp_congr_ae (hp.quasiMeasurePreserving.ae
      (p := fun x => (F.model π).siteGradient θ i x = F.siteGradient θ i x) he)
  rw [DominatedSample.projectedSite, CompactSample.observedSite, F.model_law π (interior_subset hθ)]
  ext u v
  rw [scoreInformation_apply, scoreInformation_apply]
  apply integral_congr_ae
  filter_upwards [hc] with z hz
  rw [hz]

end Transcript
namespace IsPrivateTranscript
variable {P}
open Transcript
include hρ hP

theorem dominatedAllocation_site {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let J := F.info θ i
    F.projectedSite P θ i =
      CFC.sqrt J * Transcript.dominatedAllocation P π F θ i * CFC.sqrt J := by
  rw [Transcript.dominated_site_eq P π F hθ, ← F.model_info π hθ]
  exact hP.compactAllocation_site π hρ (F.model π) hθ i

theorem dominatedAllocation_apply {θ : E p} (hθ : θ ∈ interior Θ)
    {t : V → E p} (ht : F.HasProjection P θ t) :
    allocatedFisher F.info (Transcript.dominatedAllocation P π F) θ =
      F.transcriptInformation P θ t := by
  rw [Transcript.dominated_score_decomposition P F
    (F.regularAt_of_interior π.compact.measurableSet hθ) ht (by
      letI (i) (j) : IsProbabilityMeasure ((F i j).law θ) := (F i j).probability θ (interior_subset hθ)
      exact hP.posterior _)]
  exact Finset.sum_congr rfl fun i _ => (hP.dominatedAllocation_site π hρ F hθ i).symm

variable [MeasurableSpace.CountablyGenerated V]
include hi

theorem dominatedAllocation_feasible :
    IsAllocationOn Θ F.info n ρ (Transcript.dominatedAllocation P π F) := by
  let D := F.problem π hi hρ
  have ha := (hP.scoreAllocation_spec π.density π.smooth π.energy hρ
    ((F.model π).scores π.nonempty)
    ((F.model π).scores_integrable π (F.model_integrable π hi))).1
  exact D.domain_of_feasible isOpen_interior.measurableSet
    (fun _ hx => F.problem_information π hi hρ hx) ha

variable {u : E p → V → E p}
    (hu : ∀ᵐ θ ∂π.law, F.HasProjection P θ (u θ))
include hu

theorem dominatedAllocation_total :
    F.total π (Transcript.dominatedAllocation P π F) =
      π.information + ∫ θ, F.transcriptInformation P θ (u θ) ∂π.law := by
  rw [← F.model_total π, dominatedAllocation,
    hP.compactAllocation_total π hρ (F.model π), F.model_average _ π hi hu]

/-- B.1 bounds the risk by the value at the protocol's own allocation.
Taking the infimum gives B.2, and the identity target gives III.4. -/
theorem dominatedAllocation_risk (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let ℓ := fun B => ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ℓ B) ≤ ℓ (Transcript.dominatedAllocation P π F) ∧
    ℓ (Transcript.dominatedAllocation P π F) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  intro L ℓ
  refine ⟨iInf₂_le _ (hP.dominatedAllocation_feasible π hρ F hi), ?_⟩
  unfold ℓ
  rw [hP.dominatedAllocation_total π hρ F hi hu]
  exact F.transcript_trace π P hi hu ψ hψ f hf

end IsPrivateTranscript
end

namespace RoundProtocol
variable {p d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A) {T : RoundHorizon}
local notation "Hist" => RoundHorizon.Output G (Batch ι M A) T
variable {Θ : Set (E p)} (π : CompactPrior Θ) (hρ : ∀ i, 0 ≤ ρ i)
    (hP : P.IsPrivate T ρ) (F : DominatedSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

def dominatedAllocation (T : RoundHorizon) :=
  Transcript.dominatedAllocation (P.releaseKernel T) π F

/-- Each conditional site moment is invariant under the change of density
version at interior points. -/
theorem dominated_site_eq (T : RoundHorizon) {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    F.projectedSite (P.releaseKernel T) θ i =
      (F.model π).observedSite (P.releaseKernel T) θ i :=
  Transcript.dominated_site_eq (P.releaseKernel T) π F hθ i

include hρ hP

theorem dominatedAllocation_site {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let J := F.info θ i
    F.projectedSite (P.releaseKernel T) θ i =
      CFC.sqrt J * P.dominatedAllocation π F T θ i * CFC.sqrt J :=
  (P.private_transcript hP).dominatedAllocation_site π hρ F hθ i

theorem dominatedAllocation_apply {θ : E p} (hθ : θ ∈ interior Θ)
    {t : Hist → E p} (ht : F.HasProjection (P.releaseKernel T) θ t) :
    allocatedFisher F.info (P.dominatedAllocation π F T) θ =
      F.transcriptInformation (P.releaseKernel T) θ t :=
  (P.private_transcript hP).dominatedAllocation_apply π hρ F hθ ht

variable [StandardBorelSpace G]
include hi

theorem dominatedAllocation_feasible :
    IsAllocationOn Θ F.info n ρ (P.dominatedAllocation π F T) :=
  (P.private_transcript hP).dominatedAllocation_feasible π hρ F hi

variable {u : E p → RoundHorizon.Output G (Batch ι M A) T → E p}
    (hu : ∀ᵐ θ ∂π.law, F.HasProjection (P.releaseKernel T) θ (u θ))
include hu

theorem dominatedAllocation_total :
    F.total π (P.dominatedAllocation π F T) =
      π.information + ∫ θ, F.transcriptInformation (P.releaseKernel T) θ (u θ) ∂π.law :=
  (P.private_transcript hP).dominatedAllocation_total π hρ F hi hu

/-- B.1 bounds the risk by the value at the protocol's own allocation.
Taking the infimum gives B.2, and the identity target gives III.4. -/
theorem dominatedAllocation_risk (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let ℓ := fun B => ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ℓ B) ≤ ℓ (P.dominatedAllocation π F T) ∧
    ℓ (P.dominatedAllocation π F T) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).dominatedAllocation_risk π hρ F hi hu ψ hψ f hf

end RoundProtocol
end FormalDP
end
