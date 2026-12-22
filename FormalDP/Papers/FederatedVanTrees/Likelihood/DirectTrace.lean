import FormalDP.Papers.FederatedVanTrees.Domination.DominatedInformation
import FormalDP.Papers.FederatedVanTrees.Domination.DominatedRisk
import FormalDP.Papers.FederatedVanTrees.Records.RecordMinimax

/-!
# Homogeneous information and risk in the original protocol model

The privacy test is on the released observation, with every other
client's data fixed. The per-site contribution and the scalar
denominator are displayed with the one-observation Fisher operator.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
variable {p : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ} {ρ : ι → ℝ}
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {Θ : Set (E p)} (F : DominatedFamily Θ X) (hρ : ∀ i, 0 ≤ ρ i)
include hρ

namespace IndexedProtocol
variable {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]
    (P : IndexedProtocol G (fun i => Dataset X (n i)) H M A)
    (O : PublicObservation G (IndexedBatch M A)) (hs : P.Terminates O)
    (hp : IsRecordPrivate (D := fun i (_ : Fin (n i)) => X) (P.observe O) ρ)
include hs hp

/-- Proposition III.1 and Lemma A.5, including the two separate
upper bounds for each site's projected score. -/
theorem direct_trace_contraction {θ : E p} (hr : F.RegularAt θ)
    {t : O.Output → E p}
    (ht : DominatedSample.HasProjection (fun _ _ => F) (P.observe O) θ t) :
    let R : DominatedSample Θ (fun _ : ι => X) n := fun _ _ => F
    Matrix.trace (R.transcriptInformation (P.observe O) θ t) ≤
      ∑ i, min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖F.information θ‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))) ∧
    ∀ i, Matrix.trace (R.projectedSite (P.observe O) θ i) ≤
      min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖F.information θ‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))) := by
  classical
  exact (P.direct_uniform_transcript O hs hp).dominated_trace_contraction hρ F hr ht

/-- Theorem III.2 for the actual observation, without a prior bound on
the estimator or a separate regularity hypothesis on its output law. -/
theorem direct_trace_van_trees (π : CompactPrior Θ)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • F.information θ‖) π.law)
    (f : O.Output → E p) (hf : Measurable f) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, ∑ i, min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖F.information θ‖)
          ((n i : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))) ∂π.law) +
        π.information.trace)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2)
        ∂(Measure.pi (fun i => iidLaw (F.law θ) (n i))).bind (P.observe O) ∂π.law := by
  classical
  exact (P.direct_uniform_transcript O hs hp).dominatedVanTrees π hρ F hi f hf

end IndexedProtocol

namespace DominatedFamily

/-- Theorem III.2 followed by the supremum over the parameter domain
and the infimum over all public protocols. -/
theorem iid_minimax (π : CompactPrior Θ) (n : ι → ℕ)
    (hi : ∀ i, Integrable (fun θ => ‖(n i : ℝ) • F.information θ‖) π.law) :
    ENNReal.ofReal ((p : ℝ)^2 /
      ((∫ θ, ∑ i, min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖F.information θ‖)
          ((n i : ℝ) * Matrix.trace (operatorMatrix p (F.information θ))) ∂π.law) +
        π.information.trace)) ≤
      publicMinimaxRisk (D := fun i (_ : Fin (n i)) => X) ρ Θ
        (fun θ i => iidLaw (F.law θ) (n i)) id := by
  refine le_iInf fun P => le_trans ?_
    (RecordSample.prior_average_le_sup π
      (fun θ => P.risk (fun i => iidLaw (F.law θ) (n i)) θ))
  exact P.protocol.direct_trace_van_trees F hρ P.observation P.stops P.privacy π hi P.read P.measurable

end DominatedFamily
end FormalDP
end
