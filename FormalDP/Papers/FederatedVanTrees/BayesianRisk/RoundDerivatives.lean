import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RoundInformation
import FormalDP.Statistics.Scores.ProductProjection

/-!
# Derivatives of the law of the original public history

Bounded test differentiation is required only for the individual record
laws. It yields the score of the full transcript and the separate scores
obtained by varying one client's parameter. Any independent description
of the output law on a neighbourhood gives those same information bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open HiddenProtocol FederatedProtocol Filter Topology
namespace RoundProtocol
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {G M A : Type*} [MeasurableSpace G] [MeasurableSpace M] [MeasurableSpace A]
    [StandardBorelSpace M] [StandardBorelSpace A]
    [Nonempty M] [Nonempty A] {H : ι → Type*} [∀ i, MeasurableSpace (H i)]
    [∀ i, StandardBorelSpace (H i)] [∀ i, Nonempty (H i)] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : RoundProtocol G (fun i => Dataset (X i) (n i)) H M A) {T : RoundHorizon}
local notation "Hist" => RoundHorizon.Output G (Batch ι M A) T
variable {θ : E p}
section Heterogeneous
variable (μ : (i : ι) → Fin (n i) → E p → Measure (X i))
    [∀ i j x, IsProbabilityMeasure (μ i j x)]
    (s : ∀ i j, Score (μ i j θ) p)
    (hs : ∀ i j, HasTestScoreAt (μ i j) θ (s i j))
local notation "laws" => (fun x i j => μ i j x)
local notation "sites" => (fun x i => Measure.pi (laws x i))
local notation "S" => (fun i => independentScore (laws θ i) (s i))

include hs
/-- The contribution of site i is the Fisher information of the complete
history when only i's parameter varies and the others stay at θ. -/
theorem one_site_derivative (T : RoundHorizon) (i : ι) :
    let Q := fun x => P.releaseKernel T ∘ₘ Measure.pi (Function.update (sites θ) i (sites x i))
    ∃ r : Score (Q θ) p, HasTestScoreAt Q θ r ∧
      r.toFun = (kernelScore (S i) (P.sitePublicKernel (sites θ) T i)).toFun ∧
      operatorMatrix p (fisherInformation r) = P.siteFisher (laws θ) s T i := by
  intro Q
  obtain ⟨r, hr, he, hf⟩ := HasTestScoreAt.one_marginal (fun i x => sites x i) S
    (P.releaseKernel T) i (HasTestScoreAt.independent (μ i) (s i) (hs i))
  exact ⟨r, hr, he, congrArg (operatorMatrix p) hf⟩

/-- Assumption 1(vii) in the sense of bounded tests for the actual
transcript law. The number of rounds is unrestricted. -/
theorem transcript_derivative (T : RoundHorizon) :
    HasTestScoreAt (fun x => P.releaseKernel T ∘ₘ Measure.pi (sites x)) θ
      (kernelScore (independentScore (sites θ) S) (P.releaseKernel T)) :=
  (HasTestScoreAt.independent (fun i x => sites x i) S
    (fun i => HasTestScoreAt.independent (μ i) (s i) (hs i))).kernel (P.releaseKernel T)

variable {Q : E p → Measure (RoundHorizon.Output G (Batch ι M A) T)} {r : Score (Q θ) p}
    (hr : HasTestScoreAt Q θ r)
    (he : (fun x => P.releaseKernel T ∘ₘ Measure.pi
      (fun i => Measure.pi (fun j => μ i j x))) =ᶠ[𝓝 θ] Q)
include hr he

/-- The score projection of Assumption 1(vii) on the joint raw data and
the original public history, without introducing the internal seed space. -/
theorem transcript_projection :
    let R := Measure.pi (sites θ) ⊗ₘ P.releaseKernel T
    r.toFun ∘ Prod.snd =ᵐ[R] R[(independentScore (sites θ) S).toFun ∘ Prod.fst |
      MeasurableSpace.comap Prod.snd inferInstance] :=
  (HasTestScoreAt.independent (fun i x => sites x i) S
    (fun i => HasTestScoreAt.independent (μ i) (s i) (hs i))).projection (P.releaseKernel T) hr he


/-- Both the vector identity and the second moment identity of A.4 for
a score computed from a local description of the public record law. -/
theorem transcript_score_decomposition :
    (r.toFun =ᵐ[Q θ] fun g =>
      ∑ i, (kernelScore (S i) (P.sitePublicKernel (sites θ) T i)).toFun g) ∧
    operatorMatrix p (fisherInformation r) = ∑ i, P.siteFisher (laws θ) s T i := by
  refine ⟨HasTestScoreAt.independent_kernel_sum (fun i x => sites x i) S (P.releaseKernel T)
    (fun i => HasTestScoreAt.independent (μ i) (s i) (hs i)) hr he, ?_⟩
  rw [← (P.transcript_derivative μ s hs T).fisher_eq hr he,
    P.fisher_eq_sum_site_information, map_sum]
  rfl

variable (hρ : ∀ i, 0 ≤ ρ i) (hP : P.IsPrivate T ρ)
include hρ hP

/-- III.3 for independently differentiated public laws. The matrices are
precisely the one-site derivative contributions, including at rank zero. -/
theorem transcript_matrix_contraction :
    operatorMatrix p (fisherInformation r) = ∑ i, P.siteFisher (laws θ) s T i ∧
      ∀ i, let L := P.siteFisher (laws θ) s T i
           L.PosSemidef ∧ (clientFisher (laws θ) s i - L).PosSemidef ∧
             Matrix.trace (rangeInverse (clientFisher_posSemidef (laws θ) s i).isHermitian * L) ≤
               (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  rw [← (P.transcript_derivative μ s hs T).fisher_eq hr he]
  exact P.matrix_contraction (laws θ) s hρ hP

end Heterogeneous

section Homogeneous
variable {Y : Type*} [MeasurableSpace Y]
    (P₀ : RoundProtocol G (fun i => Dataset Y (n i)) H M A)
    {μ : E p → Measure Y} [∀ x, IsProbabilityMeasure (μ x)] {s : Score (μ θ) p}
    (hs : HasTestScoreAt μ θ s)
    {Q : E p → Measure (RoundHorizon.Output G (Batch ι M A) T)} {r : Score (Q θ) p}
    (hr : HasTestScoreAt Q θ r)
    (he : (fun x => P₀.releaseKernel T ∘ₘ Measure.pi (fun i => iidLaw (μ x) (n i))) =ᶠ[𝓝 θ] Q)
    (hρ : ∀ i, 0 ≤ ρ i) (hP : P₀.IsPrivate T ρ)
include hs hr he hρ hP

/-- III.1 as an inequality between input and output derivatives. -/
theorem transcript_trace_contraction :
    Matrix.trace (operatorMatrix p (fisherInformation r)) ≤
      federatedTraceBudget n ρ (fisherInformation s) := by
  have ht := P₀.transcript_derivative (fun _ _ => μ) (fun _ _ => s) (fun _ _ => hs) T
  rw [← ht.fisher_eq hr he]
  exact P₀.trace_contraction s hρ hP

end Homogeneous


end RoundProtocol
end FormalDP
end
