import FormalDP.Papers.FederatedVanTrees.Domination.PointwiseInformation

/-!
# Realized allocations of an original public transcript

A single measurable allocation represents all client contributions at
all interior points. It gives the actual integrated transcript information,
so the passage from B.1 to B.2 can use the original joint experiment.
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
    (hP : IsPrivateTranscript P ρ) (F : CompactSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

namespace Transcript

/-- The normalized experiment's site information equals the actual
client term in A.4 at every interior parameter. -/
theorem compact_siteFisher_eq (h : (interior Θ).Nonempty)
    {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let S := F.scores h
    siteFisher P (fun i j => S.record i j θ) (S.score θ) i =
      F.observedSite P θ i := by
  intro S
  let K := P
  let R := Measure.pi (S.law θ) ⊗ₘ K
  let s := S.siteScore θ i
  have he : S.law θ = F.law θ := F.scores_law h hθ
  have ha : s.toFun =ᵐ[S.law θ i] F.siteGradient θ i := by
    have h' := F.scores_gradient h hθ i
    rw [← he] at h'
    exact h'
  have hp : MeasurePreserving (fun z => z.1 i) R (S.law θ i) :=
    (measurePreserving_eval (S.law θ) i).comp
      (show MeasurePreserving Prod.fst R (Measure.pi (S.law θ)) from
        ⟨measurable_fst, Measure.fst_compProd _ _⟩)
  have hc : R[(fun z => s.toFun (z.1 i)) | MeasurableSpace.comap Prod.snd
      (inferInstance : MeasurableSpace V)] =ᵐ[R]
      R[(fun z => F.siteGradient θ i (z.1 i)) | MeasurableSpace.comap Prod.snd
        (inferInstance : MeasurableSpace V)] :=
    condExp_congr_ae (hp.quasiMeasurePreserving.ae (p := fun x => s.toFun x = F.siteGradient θ i x) ha)
  have hh := sitePublic_information P (S.law θ) i s
  refine (congrArg (operatorMatrix p) hh).trans ?_
  unfold CompactSample.observedSite
  rw [← he]
  ext u v
  rw [scoreInformation_apply, scoreInformation_apply]
  apply integral_congr_ae
  filter_upwards [hc] with z hz
  rw [hz]

/-- We can assign zero on the boundary of the domain. The prior has
no mass there and the allocation constraints still hold everywhere. -/
def compactAllocation :=
  (interior Θ).indicator (scoreAllocation P (F.scores π.nonempty))

end Transcript
namespace IsPrivateTranscript
variable {P}
open Transcript
include hρ hP

theorem compactAllocation_site {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let J := F.info θ i
    F.observedSite P θ i =
      CFC.sqrt J * Transcript.compactAllocation P π F θ i * CFC.sqrt J := by
  intro J
  let S := F.scores π.nonempty
  have hc := (hP.matrix_contraction (fun i j => S.record i j θ) (S.score θ) hρ).2 i
  have hh := informationAllocation_spec
    (clientFisher_posSemidef (fun i j => S.record i j θ) (S.score θ) i) hc.1 hc.2.1
  have he : J = clientFisher (fun i j => S.record i j θ) (S.score θ) i :=
    congrArg (operatorMatrix p) (F.scores_information π.nonempty hθ i).symm
  unfold compactAllocation
  rw [Set.indicator_of_mem hθ, ← Transcript.compact_siteFisher_eq P F π.nonempty hθ, he]
  exact hh.2.2.1.symm

/-- The allocation represents the original information at each interior
parameter, not only after averaging over the prior. -/
theorem compactAllocation_apply {θ : E p} (hθ : θ ∈ interior Θ) :
    allocatedFisher F.info (Transcript.compactAllocation P π F) θ =
      F.observedInformation P θ := by
  rw [Transcript.compact_score_decomposition P F (F.regularAt_of_interior hθ) (by
    letI (i) (j) : IsProbabilityMeasure ((F i j).law θ) := (F i j).probability θ (interior_subset hθ)
    exact hP.posterior _)]
  exact Finset.sum_congr rfl fun i _ => (hP.compactAllocation_site π hρ F hθ i).symm

theorem compactAllocation_total :
    F.total π (Transcript.compactAllocation P π F) =
      π.information + F.observedAverage π P := by
  unfold CompactSample.total allocationInformation
  congr 1
  ext i j
  apply integral_congr_ae
  filter_upwards [π.ae_interior] with θ hθ
  rw [hP.compactAllocation_apply π hρ F hθ]

variable [MeasurableSpace.CountablyGenerated V]
include hi

/-- Feasibility on the entire parameter set and exact recovery of the
integrated information under the true joint law. -/
theorem compactAllocation_spec :
    IsAllocationOn Θ F.info n ρ (Transcript.compactAllocation P π F) ∧
      F.total π (Transcript.compactAllocation P π F) =
        π.information + ∫ θ, F.observedInformation P θ ∂π.law := by
  let D := F.problem π hi hρ
  have ha := (hP.scoreAllocation_spec π.density π.smooth π.energy hρ (F.scores π.nonempty)
    (F.scores_integrable π hi)).1
  refine ⟨D.domain_of_feasible isOpen_interior.measurableSet
    (fun _ hx => F.problem_information π hi hρ hx) ha, ?_⟩
  rw [hP.compactAllocation_total π hρ F, F.observedAverage_eq_integral π _ hi]

/-- From B.1 to B.2 with the intermediate, protocol-specific value
kept explicit. Both inequalities hold for the same decision rule. -/
theorem compactAllocation_risk (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let ℓ := fun B => ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ℓ B) ≤ ℓ (Transcript.compactAllocation P π F) ∧
    ℓ (Transcript.compactAllocation P π F) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (F.law θ)).bind P ∂π.law := by
  intro L ℓ
  refine ⟨iInf₂_le _ (hP.compactAllocation_spec π hρ F hi).1, ?_⟩
  unfold ℓ
  rw [hP.compactAllocation_total π hρ F]
  exact F.observed_trace π P hi ψ hψ f hf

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
    (hP : P.IsPrivate T ρ) (F : CompactSample Θ X n)
    (hi : ∀ i, Integrable (fun θ => ‖F.siteInformation θ i‖) π.law)

/-- The normalized experiment's site information equals the actual
client term in A.4 at every interior parameter. -/
theorem compact_siteFisher_eq (h : (interior Θ).Nonempty) (T : RoundHorizon)
    {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let S := F.scores h
    P.siteFisher (fun i j => S.record i j θ) (S.score θ) T i =
      F.observedSite (P.releaseKernel T) θ i :=
  Transcript.compact_siteFisher_eq (P.releaseKernel T) F h hθ i

/-- We can assign zero on the boundary of the domain. The prior has
no mass there and the allocation constraints still hold everywhere. -/
def compactAllocation (T : RoundHorizon) :=
  Transcript.compactAllocation (P.releaseKernel T) π F

include hρ hP

theorem compactAllocation_site {θ : E p} (hθ : θ ∈ interior Θ) (i : ι) :
    let J := F.info θ i
    F.observedSite (P.releaseKernel T) θ i =
      CFC.sqrt J * P.compactAllocation π F T θ i * CFC.sqrt J :=
  (P.private_transcript hP).compactAllocation_site π hρ F hθ i

/-- The allocation represents the original information at each interior
parameter, not only after averaging over the prior. -/
theorem compactAllocation_apply {θ : E p} (hθ : θ ∈ interior Θ) :
    allocatedFisher F.info (P.compactAllocation π F T) θ =
      F.observedInformation (P.releaseKernel T) θ :=
  (P.private_transcript hP).compactAllocation_apply π hρ F hθ

theorem compactAllocation_total :
    F.total π (P.compactAllocation π F T) =
      π.information + F.observedAverage π (P.releaseKernel T) :=
  (P.private_transcript hP).compactAllocation_total π hρ F

variable [StandardBorelSpace G]
include hi

/-- Feasibility on the entire parameter set and exact recovery of the
integrated information under the true joint law. -/
theorem compactAllocation_spec :
    IsAllocationOn Θ F.info n ρ (P.compactAllocation π F T) ∧
      F.total π (P.compactAllocation π F T) =
        π.information + ∫ θ, F.observedInformation (P.releaseKernel T) θ ∂π.law :=
  (P.private_transcript hP).compactAllocation_spec π hρ F hi

/-- From B.1 to B.2 with the intermediate, protocol-specific value
kept explicit. Both inequalities hold for the same decision rule. -/
theorem compactAllocation_risk (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : Hist → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let ℓ := fun B => ENNReal.ofReal (Matrix.trace (L * (F.total π B)⁻¹ * Lᵀ))
    (⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ℓ B) ≤ ℓ (P.compactAllocation π F T) ∧
    ℓ (P.compactAllocation π F T) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2)
        ∂(Measure.pi (F.law θ)).bind (P.releaseKernel T) ∂π.law :=
  (P.private_transcript hP).compactAllocation_risk π hρ F hi ψ hψ f hf

end RoundProtocol
end FormalDP
end
