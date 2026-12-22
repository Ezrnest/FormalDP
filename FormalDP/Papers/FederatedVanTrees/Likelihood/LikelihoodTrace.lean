import FormalDP.Papers.FederatedVanTrees.Likelihood.AssumptionOne
import FormalDP.Papers.FederatedVanTrees.Records.RecordMinimax

/-!
# Comparing the trace and matrix bounds in a single experiment

The two bounds refer to the same observation law and prior.
Equality of the individual Fisher matrices suffices for the homogeneous
formula, even for observations taking values in different spaces.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace RecordSample
variable {p : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ}
    {X : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (X i j)]
    {Θ : Set (E p)} (F : RecordSample Θ X) (h : F.HasFiniteInformation)
    (π : CompactPrior Θ) (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
    {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)

/-- The only homogeneity needed to pass from III.3 to III.1. -/
def CommonInformation (θ : E p) (J : E p →L[ℝ] E p) : Prop :=
  ∀ i j, scoreInformation ((F i).recordLaw θ j) ((F i).recordGradient θ j) = J

omit [Fintype ι] in
include h in
theorem common_site_information {θ} (hr : F.RegularAt θ) {J : E p →L[ℝ] E p}
    (hj : F.CommonInformation θ J) (i : ι) :
    F.info θ i = operatorMatrix p ((n i : ℝ) • J) := by
  rw [F.info_eq_sum h hr]
  have he (j : Fin (n i)) : ((F i).record (h i) j).information θ = J := hj i j
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,map_smul,Nat.cast_smul_eq_nsmul]

include h in
theorem common_trace_budget {θ} (hr : F.RegularAt θ) {J : E p →L[ℝ] E p}
    (hj : F.CommonInformation θ J) (ρ : ι → ℝ) :
    heterogeneousTraceBudget n ρ (F.info θ) = federatedTraceBudget n ρ J := by
  rw [funext (F.common_site_information h hr hj),heterogeneousTraceBudget_iid]

variable [∀ i j, StandardBorelSpace (X i j)]
include h hi hρ

theorem trace_budget_integrable :
    Integrable (fun θ => heterogeneousTraceBudget n ρ (F.info θ)) π.law := by
  let D := F.problem h π hi hρ
  refine D.traceBudget_integrable.congr ?_
  filter_upwards [π.ae_interior] with θ hθ
  rw [← funext (F.problem_information h π hi hρ hθ)]
  rfl

/-- All feasible matrix allocations dominate the heterogeneous trace
lower bound. The comparison includes a zero-dimensional parameter. -/
theorem trace_le_matrix :
    ENNReal.ofReal ((p:ℝ)^2 /
      ((∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) + π.information.trace)) ≤
      ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B) := by
  let D := F.problem h π hi hρ
  have he : (∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) =
      ∫ θ, D.traceBudget θ ∂D.prior := by
    refine integral_congr_ae ?_
    filter_upwards [π.ae_interior] with θ hθ
    rw [← funext (F.problem_information h π hi hρ hθ)]
    rfl
  have hj : D.J₀ = π.information := π.fisher
  rw [he, ← hj]
  exact (D.trace_lower (hj.symm ▸ π.posDef)).trans
    ((F.design h π hi hρ).value (extendedInverseLoss 1)).le

/-- This comparison of both minima requires no transcript density,
even when the infimum includes arbitrary public stopping rules. -/
theorem common_minimax (I : E p → E p →L[ℝ] E p)
    (hj : ∀ᵐ θ ∂π.law, F.CommonInformation θ (I θ)) :
    let W := ⨅ A, ⨅ _ : IsAllocationOn Θ F.info n ρ A, extendedInverseLoss 1 (F.total π A)
    ENNReal.ofReal ((p:ℝ)^2 /
      ((∫ θ, federatedTraceBudget n ρ (I θ) ∂π.law) + π.information.trace)) ≤ W ∧
    W ≤ publicMinimaxRisk ρ Θ F.law id := by
  refine ⟨?_,F.matrix_minimax π h hi hρ⟩
  have he : (∫ θ, heterogeneousTraceBudget n ρ (F.info θ) ∂π.law) =
      ∫ θ, federatedTraceBudget n ρ (I θ) ∂π.law := by
    refine integral_congr_ae ?_
    filter_upwards [π.ae_interior,hj] with θ hθ hh
    exact F.common_trace_budget h (F.regularAt_of_interior h π.compact.measurableSet hθ) hh ρ
  rw [← he]
  exact F.trace_le_matrix h π hi hρ

end RecordSample

namespace IndexedProtocol

variable {p : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ}
    {X : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (X i j)]
    [∀ i j, StandardBorelSpace (X i j)]
    {G : Type*} {H M : ℕ → ι → Type*} {A : ℕ → Type*}
    [MeasurableSpace G] [∀ t i, MeasurableSpace (H t i)]
    [∀ t i, MeasurableSpace (M t i)] [∀ t, MeasurableSpace (A t)]
    [StandardBorelSpace G] [∀ t i, StandardBorelSpace (H t i)]
    [∀ t i, StandardBorelSpace (M t i)] [∀ t, StandardBorelSpace (A t)]
    (Q : IndexedProtocol G (fun i => ∀ j, X i j) H M A)
    (O : PublicObservation G (IndexedBatch M A)) (hs : Q.Terminates O)
    {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hp : IsRecordPrivate (Q.observe O) ρ)
    {Θ : Set (E p)} (F : RecordSample Θ X) (π : CompactPrior Θ)
    (L : F.Likelihood (Q.observe O)) (h : L.AssumptionOne π)
local notation "K" => Q.observe O


local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
include hs hρ hp h


/-- A.5 and III.1. The trace of the given likelihood and each
individual contribution are controlled at a fixed parameter. -/
theorem likelihood_trace_contraction {θ} (hθ : θ ∈ Θ) {I : E p →L[ℝ] E p}
    (hi : F.CommonInformation θ I) :
    Matrix.trace (L.information θ) ≤
      ∑ i, min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖I‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p I)) ∧
    ∀ i, Matrix.trace (F.contribution K θ i) ≤
      min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖I‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p I)) := by
  classical
  have hk := Q.direct_transcript O hs hp
  have r := h.regular θ hθ
  obtain ⟨he,ha⟩ := L.matrix_contraction h.finite r (h.projects θ hθ) hρ hk
  suffices hh : ∀ i, Matrix.trace (F.contribution K θ i) ≤
      min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖I‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p I)) by
    rw [he,Matrix.trace_sum]
    exact ⟨Finset.sum_le_sum (fun i _ => hh i),hh⟩
  intro i
  have ht := clientTraceCap_bound (F.info_posSemidef h.finite r i)
    (ha i).1 (ha i).2.1 (ha i).2.2
  rw [F.common_site_information h.finite r hi,clientTraceCap,
    ContinuousLinearEquiv.symm_apply_apply,norm_smul,Real.norm_natCast,map_smul,
    Matrix.trace_smul,smul_eq_mul] at ht
  exact ht.trans_eq (by congr 1; ring)

/-- III.2 and III.4 in order. For the integrated step the individual
information matrices need agree only almost everywhere. -/
theorem likelihood_trace_van_trees (I : E p → E p →L[ℝ] E p)
    (hi : ∀ᵐ θ ∂π.law, F.CommonInformation θ (I θ)) :
    let b := fun θ => ∑ i, min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)^2 * ‖I θ‖)
        ((n i : ℝ) * Matrix.trace (operatorMatrix p (I θ)))
    let J := π.information + ∫ θ, L.information θ ∂π.law
    let W := ⨅ A, ⨅ _ : IsAllocationOn Θ F.info n ρ A, extendedInverseLoss 1 (F.total π A)
    Integrable b π.law ∧ (∀ᵐ θ ∂π.law, Matrix.trace (L.information θ) ≤ b θ) ∧
    ENNReal.ofReal ((p:ℝ)^2 / ((∫ θ, b θ ∂π.law) + π.information.trace)) ≤ W ∧
    W ≤ ENNReal.ofReal (Matrix.trace J⁻¹) ∧
    ∀ f : O.Output → E p, Measurable f → ENNReal.ofReal (Matrix.trace J⁻¹) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro b J W
  have he : (fun θ => heterogeneousTraceBudget n ρ (F.info θ)) =ᵐ[π.law] b := by
    filter_upwards [π.concentrated,hi] with θ hθ hh
    exact F.common_trace_budget h.finite (h.regular θ hθ) hh ρ
  obtain ⟨_,_,_,_,_,_,hw,hr⟩ := Q.likelihood_matrix_van_trees O hs hρ hp F π L h
  refine ⟨(F.trace_budget_integrable h.finite π h.integrable hρ).congr he,?_,?_,hw,hr⟩
  · filter_upwards [π.concentrated,hi] with θ hθ hh
    exact (Q.likelihood_trace_contraction O hs hρ hp F π L h hθ hh).1
  · rw [← integral_congr_ae he]
    exact F.trace_le_matrix h.finite π h.integrable hρ

end IndexedProtocol
end FormalDP
end
