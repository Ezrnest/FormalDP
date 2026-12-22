import FormalDP.Papers.FederatedVanTrees.BayesianRisk.TranscriptInformation
import FormalDP.PrivateStatistics.ProtocolHorizon
import FormalDP.Statistics.Scores.Transport.ConditionalScore

/-!
# Pointwise information in the original public history

The public record and its serial encoding give the same conditional Fisher
operator. This also holds with the other sites averaged at a fixed parameter.
All the site kernels and score projections in the final bounds take values
on the original public history, including its initial public random variable.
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
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A) {T : RoundHorizon}

/-- The whole experiment is unchanged by serialization. -/
theorem kernel_information (T : RoundHorizon) {μ : Measure ((i : ι) → Dataset (X i) (n i))}
    [IsProbabilityMeasure μ] (s : Score μ p) :
    fisherInformation (kernelScore s (P.implementation T).transcriptKernel) =
      fisherInformation (kernelScore s (P.releaseKernel T)) := by
  refine kernelScore_fisher_of_recover s (P.releaseKernel T) _ (P.encodeOutput T)
    (P.measurable_encodeOutput T) ?_ ((kernelScore s (P.releaseKernel T)).toFun ∘ P.decodeOutput T)
    ((kernelScore_stronglyMeasurable _ _).comp_measurable (P.measurable_decodeOutput T))
    (fun y => by rw [Function.comp_apply, P.decode_encodeOutput])
  apply Kernel.ext
  intro x
  rw [P.implementation_law, Kernel.map_apply _ (P.measurable_encodeOutput T), P.releaseKernel_apply]

section Sites
variable (ν : (i : ι) → Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]

/-- Fix one site and average the others under their current laws. -/
def sitePublicKernel (T : RoundHorizon) (i : ι) : Kernel (Dataset (X i) (n i)) (RoundHorizon.Output G (Batch ι M A) T) :=
  Transcript.siteKernel (P.releaseKernel T) ν i

instance (T : RoundHorizon) (i : ι) : IsMarkovKernel (P.sitePublicKernel ν T i) := by
  unfold sitePublicKernel
  infer_instance

/-- Privacy of the original averaged channel at every order, for any
background law, without an additional privacy budget. -/
theorem sitePublicKernel_zCDP (hP : P.IsPrivate T ρ) (i : ι) :
    FormalDP.IsZCDP ⟨P.sitePublicKernel ν T i, inferInstance⟩ (ρ i) :=
  (P.private_transcript hP).site_private (Measure.pi ν) i

/-- The averaged channels are related by exactly the same encoding. -/
theorem sitePublicKernel_record (T : RoundHorizon) (i : ι) :
    ((P.implementation T).averagedSiteMechanism ν i).kernel =
      (P.sitePublicKernel ν T i).map (P.encodeOutput T) := by
  apply Kernel.ext
  intro x
  simp only [FederatedProtocol.averagedSiteMechanism, sitePublicKernel, Transcript.siteKernel,
    recordContextKernel,
    Kernel.map_apply _ (P.measurable_encodeOutput T), averagedKernel_apply,
    Measure.map_comp _ _ (P.measurable_encodeOutput T)]
  congr 1
  funext y
  rw [Kernel.map_apply _ (P.measurable_encodeOutput T), Kernel.comap_apply, Kernel.comap_apply,
    Kernel.comap_apply, P.releaseKernel_apply]
  exact P.implementation_law T (Function.update y i x)

theorem site_information (T : RoundHorizon) (i : ι) (s : Score (ν i) p) :
    fisherInformation (kernelScore s ((P.implementation T).averagedSiteMechanism ν i).kernel) =
      fisherInformation (kernelScore s (P.sitePublicKernel ν T i)) :=
  kernelScore_fisher_of_recover s _ _ (P.encodeOutput T) (P.measurable_encodeOutput T)
    (P.sitePublicKernel_record ν T i)
    ((kernelScore s (P.sitePublicKernel ν T i)).toFun ∘ P.decodeOutput T)
    ((kernelScore_stronglyMeasurable _ _).comp_measurable (P.measurable_decodeOutput T))
    (fun y => by rw [Function.comp_apply, P.decode_encodeOutput])

/-- Corollary A.4 for simultaneous rounds on the actual output space. -/
theorem fisher_eq_sum_site_information (T : RoundHorizon) (s : ∀ i, Score (ν i) p) :
    fisherInformation (kernelScore (independentScore ν s) (P.releaseKernel T)) =
      ∑ i, fisherInformation (kernelScore (s i) (P.sitePublicKernel ν T i)) :=
  (P.product_posterior ν T).fisher_eq_sum s

end Sites

section Heterogeneous
variable (μ : (i : ι) → Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (μ i j)]
    (s : ∀ i j, Score (μ i j) p)

local notation "laws" => (fun i => Measure.pi (μ i))
local notation "S" => (fun i => independentScore (μ i) (s i))
local notation "observed" => kernelScore (independentScore laws S) (P.releaseKernel T)

/-- Contribution of one site to the original public history. -/
def siteFisher (T : RoundHorizon) (i : ι) :=
  Transcript.siteFisher (P.releaseKernel T) μ s i

/-- Allocation supported on the range of the site's entire Fisher matrix. -/
def siteAllocation (T : RoundHorizon) (i : ι) :=
  Transcript.siteAllocation (P.releaseKernel T) μ s i

variable (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsPrivate T ρ)
include hρ hP

/-- Theorem III.3 in contribution form, including singular raw information. -/
theorem matrix_contraction :
    operatorMatrix p (fisherInformation observed) = ∑ i, P.siteFisher μ s T i ∧
    ∀ i, let L := P.siteFisher μ s T i
         L.PosSemidef ∧ (clientFisher μ s i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (clientFisher_posSemidef μ s i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) :=
  (P.private_transcript hP).matrix_contraction μ s hρ

/-- Theorem III.3 in allocation form, with exact square-root reconstruction. -/
theorem matrix_allocation :
    operatorMatrix p (fisherInformation observed) =
      ∑ i, CFC.sqrt (clientFisher μ s i) * P.siteAllocation μ s T i *
        CFC.sqrt (clientFisher μ s i) ∧
    ∀ i, let B := P.siteAllocation μ s T i
         B.PosSemidef ∧ (informationProjection (clientFisher_posSemidef μ s i) - B).PosSemidef ∧
           Matrix.trace B ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) :=
  (P.private_transcript hP).matrix_allocation μ s hρ

theorem heterogeneous_trace :
    Matrix.trace (operatorMatrix p (fisherInformation observed)) ≤
      heterogeneousTraceBudget n ρ (clientFisher μ s) :=
  (P.private_transcript hP).heterogeneous_trace μ s hρ

end Heterogeneous

section Measurability
variable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace.CountablyGenerated G]
    (μ : (i : ι) → Fin (n i) → Kernel Θ (X i)) [∀ i j, IsMarkovKernel (μ i j)]
    (s : ∀ θ i j, Score (μ i j θ) p)
    (hs : ∀ i j, Measurable (fun z : Θ × X i => (s z.1 i j).toFun z.2))

local notation "laws" => (fun θ i j => μ i j θ)
include hs

/-- The actual contributions are measurable as functions of the parameter. -/
theorem siteFisher_stronglyMeasurable (T : RoundHorizon) (i : ι) :
    StronglyMeasurable (fun θ => P.siteFisher (laws θ) (s θ) T i) :=
  Transcript.siteFisher_stronglyMeasurable (P.releaseKernel T) μ s hs i

/-- III.4 uses the same allocations as III.3, even when the rank varies. -/
theorem siteAllocation_stronglyMeasurable (T : RoundHorizon) (i : ι) :
    StronglyMeasurable (fun θ => P.siteAllocation (laws θ) (s θ) T i) :=
  Transcript.siteAllocation_stronglyMeasurable (P.releaseKernel T) μ s hs i

end Measurability

section Homogeneous
variable {Y : Type*} [MeasurableSpace Y]
    (Q : RoundProtocol G (fun i => Dataset Y (n i)) H M A)
    {μ : Measure Y} [IsProbabilityMeasure μ] (s : Score μ p)
    (hρ : ∀ i, 0 ≤ ρ i) (hQ : Q.IsPrivate T ρ)
include hρ hQ
local notation "laws" => (fun i => iidLaw μ (n i))
local notation "S" => (fun i => iidScore s (n i))
local notation "observed" => kernelScore (independentScore laws S) (Q.releaseKernel T)
local notation "traces" => (fun i => Matrix.trace (operatorMatrix p
  (fisherInformation (kernelScore (S i) (Q.sitePublicKernel laws T i)))))

/-- Lemma A.5, with the contribution of every individual site identified. -/
theorem iid_client_traces :
    Matrix.trace (operatorMatrix p (fisherInformation observed)) = ∑ i, traces i ∧
      ∀ i, traces i ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖fisherInformation s‖ ∧
        traces i ≤ (n i : ℝ) * Matrix.trace (operatorMatrix p (fisherInformation s)) :=
  (Q.private_transcript hQ).iid_client_traces s hρ

/-- Proposition III.1 for fixed and countably many simultaneous rounds. -/
theorem trace_contraction :
    Matrix.trace (operatorMatrix p (fisherInformation observed)) ≤
      federatedTraceBudget n ρ (fisherInformation s) :=
  (Q.private_transcript hQ).trace_contraction s hρ

end Homogeneous
end RoundProtocol
end FormalDP
end
