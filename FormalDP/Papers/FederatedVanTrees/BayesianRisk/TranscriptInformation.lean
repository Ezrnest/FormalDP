import FormalDP.Papers.FederatedVanTrees.BayesianRisk.TraceConsequence
import FormalDP.PrivateStatistics.TranscriptPrivacy
import FormalDP.Statistics.Scores.PosteriorInformation

/-!
# Client information bounds for a private public transcript

Proposition III.1 and Theorem III.3 require only sample-level privacy
and preservation of posterior independence. Apply the results directly
to the public kernel with any of the protocol representations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open FederatedProtocol

variable {p : ℕ} {ι W : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace W]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ι → ℕ} {ρ : ι → ℝ}
    (K : Kernel (∀ i, Dataset (X i) (n i)) W) [IsMarkovKernel K]

namespace Transcript

/-- Average the other sites at their current laws, holding the selected
dataset fixed. This is the channel for the site's projected score. -/
abbrev siteKernel (ν : ∀ i, Measure (Dataset (X i) (n i))) [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) := averagedKernel (recordContextKernel K i) (Measure.pi ν)

end Transcript

section Heterogeneous
variable (μ : (i : ι) → Fin (n i) → Measure (X i)) [∀ i j, IsProbabilityMeasure (μ i j)]
    (s : ∀ i j, Score (μ i j) p)

local notation "laws" => (fun i => Measure.pi (μ i))
local notation "S" => (fun i => independentScore (μ i) (s i))
local notation "observed" => kernelScore (independentScore laws S) K

namespace Transcript

/-- Contribution of one site to the original public history. -/
def siteFisher (i : ι) :=
  operatorMatrix p (fisherInformation (kernelScore (S i) (siteKernel K laws i)))

/-- Allocation supported on the range of the site's entire Fisher matrix. -/
def siteAllocation (i : ι) :=
  informationAllocation (clientFisher_posSemidef μ s i) (siteFisher K μ s i)

end Transcript
open Transcript
namespace IsPrivateTranscript
variable {K} (hρ : ∀ i, 0 ≤ ρ i) (h : IsPrivateTranscript K ρ)
include hρ h

/-- Theorem III.3 in contribution form, including singular raw information. -/
theorem matrix_contraction :
    operatorMatrix p (fisherInformation observed) = ∑ i, siteFisher K μ s i ∧
    ∀ i, let L := siteFisher K μ s i
         L.PosSemidef ∧ (clientFisher μ s i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (clientFisher_posSemidef μ s i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  constructor
  · rw [(h.posterior laws).fisher_eq_sum, map_sum]
    rfl
  · intro i
    have h := singleClient_matrix_zcdp_information (μ i) (s i)
      (siteKernel K laws i) (hρ i) (h.site_private (Measure.pi laws) i).toProductZCDP
    rw [Fintype.card_fin] at h
    exact h

/-- Theorem III.3 in allocation form, with exact square-root reconstruction. -/
theorem matrix_allocation :
    operatorMatrix p (fisherInformation observed) =
      ∑ i, CFC.sqrt (clientFisher μ s i) * siteAllocation K μ s i *
        CFC.sqrt (clientFisher μ s i) ∧
    ∀ i, let B := siteAllocation K μ s i
         B.PosSemidef ∧ (informationProjection (clientFisher_posSemidef μ s i) - B).PosSemidef ∧
           Matrix.trace B ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  obtain ⟨he, ha⟩ := h.matrix_contraction μ s hρ
  have hb (i : ι) := informationAllocation_spec (clientFisher_posSemidef μ s i)
    (ha i).1 (ha i).2.1
  constructor
  · rw [he]
    exact Finset.sum_congr rfl fun i _ => (hb i).2.2.1.symm
  · intro i
    exact ⟨(hb i).1, (hb i).2.1, (hb i).2.2.2.trans_le (ha i).2.2⟩

theorem heterogeneous_trace :
    Matrix.trace (operatorMatrix p (fisherInformation observed)) ≤
      heterogeneousTraceBudget n ρ (clientFisher μ s) := by
  obtain ⟨he,h⟩ := h.matrix_contraction μ s hρ
  rw [he, Matrix.trace_sum]
  exact Finset.sum_le_sum fun i _ => clientTraceCap_bound (clientFisher_posSemidef μ s i)
    (h i).1 (h i).2.1 (h i).2.2

end IsPrivateTranscript
end Heterogeneous

namespace Transcript
variable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace.CountableOrCountablyGenerated Θ W]
    (μ : (i : ι) → Fin (n i) → Kernel Θ (X i)) [∀ i j, IsMarkovKernel (μ i j)]
    (s : ∀ θ i j, Score (μ i j θ) p)
    (hs : ∀ i j, Measurable (fun z : Θ × X i => (s z.1 i j).toFun z.2))

local notation "laws" => (fun θ i j => μ i j θ)
include hs

/-- The actual contributions are measurable as functions of the parameter. -/
theorem siteFisher_stronglyMeasurable (i : ι) :
    StronglyMeasurable (fun θ => siteFisher K (laws θ) (s θ) i) := by
  refine independentRecord_information_measurable K (fun θ j => Measure.pi (laws θ j))
    (fun j => measurable_pi_probability (fun θ => laws θ j) (fun k => (μ j k).measurable))
    i (fun θ => independentScore (laws θ i) (s θ i)) ?_
  exact Finset.measurable_fun_sum
    (f := fun j (z : Θ × Dataset (X i) (n i)) => (s z.1 i j).toFun (z.2 j))
    Finset.univ fun j _ =>
    (hs i j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- III.4 uses the same allocations as III.3, even when the rank varies. -/
theorem siteAllocation_stronglyMeasurable (i : ι) :
    StronglyMeasurable (fun θ => siteAllocation K (laws θ) (s θ) i) :=
  informationAllocation_stronglyMeasurable
    (fun θ => clientFisher_posSemidef (laws θ) (s θ) i)
    (clientFisher_stronglyMeasurable μ s hs i) (siteFisher_stronglyMeasurable K μ s hs i)

end Transcript

open Transcript
namespace IsPrivateTranscript
variable {Y : Type*} [MeasurableSpace Y]
    {L : Kernel (∀ i, Dataset Y (n i)) W} [IsMarkovKernel L]
    {μ : Measure Y} [IsProbabilityMeasure μ] (s : Score μ p)
    (hρ : ∀ i, 0 ≤ ρ i) (h : IsPrivateTranscript L ρ)
include hρ h
local notation "laws" => (fun i => iidLaw μ (n i))
local notation "S" => (fun i => iidScore s (n i))
local notation "observed" => kernelScore (independentScore laws S) L
local notation "traces" => (fun i => Matrix.trace (operatorMatrix p
  (fisherInformation (kernelScore (S i) (siteKernel L laws i)))))

/-- Lemma A.5, with the contribution of every individual site identified. -/
theorem iid_client_traces :
    Matrix.trace (operatorMatrix p (fisherInformation observed)) = ∑ i, traces i ∧
      ∀ i, traces i ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖fisherInformation s‖ ∧
        traces i ≤ (n i : ℝ) * Matrix.trace (operatorMatrix p (fisherInformation s)) := by
  constructor
  · rw [(h.posterior laws).fisher_eq_sum, map_sum, Matrix.trace_sum]
  · intro i
    exact le_min_iff.mp (singleClient_zcdp_information_min
      ⟨siteKernel L laws i, inferInstance⟩ s (hρ i) (h.site_private (Measure.pi laws) i))

/-- Proposition III.1 for the full public transcript. -/
theorem trace_contraction :
    Matrix.trace (operatorMatrix p (fisherInformation observed)) ≤
      federatedTraceBudget n ρ (fisherInformation s) := by
  obtain ⟨he,h⟩ := h.iid_client_traces s hρ
  rw [he]
  exact Finset.sum_le_sum fun i _ => le_min (h i).1 (h i).2

end IsPrivateTranscript
end FormalDP
end
