import FormalDP.PrivateStatistics.DirectTranscript
import FormalDP.Papers.FederatedVanTrees.Records.RecordRisk

/-!
# The public transcript bounds on the original protocol

We impose privacy on the published observation. Only a record confined
to finite stops requires almost sure termination. The same allocation
works for every estimator and target. The lower bound at this allocation
can be stronger than the design optimum.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace IndexedProtocol

variable {p d : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ}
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
    {Θ : Set (E p)} (F : RecordSample Θ X) (h : F.HasFiniteInformation)
    (π : CompactPrior Θ) (hi : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ
local notation "K" => Q.observe O
local notation "B₀" => F.allocation K h π
include hs hρ hp h

/-- III.3 at a regular parameter, with the supplied version of the
score on the original transcript. No prior is needed. -/
theorem direct_matrix_contraction {θ : E p} (hr : F.RegularAt θ)
    {t : O.Output → E p} (ht : F.HasProjection (Q.observe O) θ t) :
    F.transcriptInformation K θ t = ∑ i, F.contribution K θ i ∧
    ∀ i, let L := F.contribution K θ i
         L.PosSemidef ∧ (F.info θ i - L).PosSemidef ∧
           Matrix.trace (rangeInverse (F.info_posSemidef h hr i).isHermitian * L) ≤
             (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  classical
  exact F.matrix_contraction K h hr ht hρ (Q.direct_transcript O hs hp)

include hi

/-- A single jointly measurable projected score and feasible allocation
realize all regular interior parameters and the prior average. -/
theorem direct_information :
    IsAllocationOn Θ F.info n ρ B₀ ∧
    ∃ t : E p → O.Output → E p, Measurable (Function.uncurry t) ∧
      (∀ θ ∈ interior Θ, F.HasProjection K θ (t θ) ∧
        F.transcriptInformation K θ (t θ) = allocatedFisher F.info B₀ θ ∧
        ∀ i, F.contribution K θ i =
          CFC.sqrt (F.info θ i) * B₀ θ i * CFC.sqrt (F.info θ i)) ∧
      Integrable (fun θ => F.transcriptInformation K θ (t θ)) π.law ∧
      F.total π B₀ = π.information + ∫ θ, F.transcriptInformation K θ (t θ) ∂π.law := by
  classical
  have hk := Q.direct_transcript O hs hp
  obtain ⟨t,hm,ht,hi'⟩ := F.exists_integrable_projection K h π hi
  refine ⟨F.allocation_feasible K h π hi hρ hk, t, hm, ?_, hi',
    F.allocation_total K h π hi hρ hk (s := t) (π.ae_interior.mono ht)⟩
  intro θ hθ
  exact ⟨ht θ hθ, (F.allocation_apply K h π hρ hk hθ (ht θ hθ)).symm,
    F.allocation_site K h π hρ hk hθ⟩

/-- III.4 and III.5 together. The optimal value is bounded by the loss
of the actual transcript allocation and then by the original Bayes risk. -/
theorem direct_matrix_van_trees (f : O.Output → E p) (hf : Measurable f) :
    let V := ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, extendedInverseLoss 1 (F.total π B)
    V = ENNReal.ofReal (⨆ Y : Mat, F.dual π ρ 1 Y) ∧
    V ≤ ENNReal.ofReal (Matrix.trace (F.total π B₀)⁻¹) ∧
    ENNReal.ofReal (Matrix.trace (F.total π B₀)⁻¹) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  classical
  intro V
  have hk := Q.direct_transcript O hs hp
  have hb := F.allocation_feasible K h π hi hρ hk
  refine ⟨(F.exact_matrix_dual h π hi hρ).1, ?_, F.allocation_identity K h π hi hρ hk f hf⟩
  refine iInf_le_of_le B₀ (iInf_le_of_le hb ?_)
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one (F.total_posDef h π hi hρ hb)]
  simp only [finiteInverseLoss, Matrix.one_mul, le_refl]

/-- B.2 in both primal and dual form for an arbitrary rectangular target. -/
theorem direct_functional_van_trees (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : O.Output → E d) (hf : Measurable f) :
    let L := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let V := ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ENNReal.ofReal (F.loss π L B)
    V = ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ, F.dual π ρ L Y) ∧
    V ≤ ENNReal.ofReal (F.loss π L B₀) ∧
    ENNReal.ofReal (F.loss π L B₀) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  classical
  intro L V
  have hk := Q.direct_transcript O hs hp
  exact ⟨F.functional_dual h π hi hρ L,
    iInf_le_of_le B₀ (iInf_le _ (F.allocation_feasible K h π hi hρ hk)),
    F.allocation_risk K h π hi hρ hk ψ hψ f hf⟩

end IndexedProtocol
end FormalDP
end
