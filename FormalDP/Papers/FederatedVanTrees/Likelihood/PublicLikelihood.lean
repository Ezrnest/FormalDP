import FormalDP.Papers.FederatedVanTrees.Likelihood.BoundaryAllocation
import FormalDP.Papers.FederatedVanTrees.Records.DirectProtocol

/-!
# Actual public likelihood and site projections

Construct all posterior score contributions on the public output of
the original protocol. We use exactly these representatives in the
cross moment identities, the Fisher bound and the risk bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
namespace RecordSample
variable {p : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ} {D : (i : ι) → Fin (n i) → Type*}
    [∀ i j, MeasurableSpace (D i j)] [∀ i j, StandardBorelSpace (D i j)] {U : Set (E p)}
    (F : RecordSample U D) {V : Type*} [MeasurableSpace V]
    (K : Kernel (RecordData D) V) [IsMarkovKernel K]
    (h : F.HasFiniteInformation) {θ : E p} (hr : F.RegularAt θ)

include h hr in
/-- The two cross moment identities in the proof of A.4 with arbitrary
versions of the projected scores. The posterior condition is only at θ. -/
theorem site_projection_cross
    (ha : letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hr.mem
          HasProductPosterior (F.law θ) K)
    (t : ι → V → E p) (ht : ∀ i, F.HasSiteProjection K θ i (t i))
    {i j : ι} (hij : i ≠ j) (a b : E p) :
    let R := Measure.pi (F.law θ) ⊗ₘ K
    R[(fun z => ⟪(F i).gradientSum θ (z.1 i),a⟫ * ⟪(F j).gradientSum θ (z.1 j),b⟫) |
        MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›] =ᵐ[R]
      (fun z => ⟪t i z.2,a⟫ * ⟪t j z.2,b⟫) ∧
    ∫ y, ⟪t i y,a⟫ * ⟪t j y,b⟫ ∂(Measure.pi (F.law θ)).bind K = 0 := by
  classical
  intro R
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hr.mem
  letI : ∀ i j, IsProbabilityMeasure ((F i).recordLaw θ j) :=
    fun i j => (F i).probability j θ hr.mem
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (Measure.pi (F.law θ))
  let s (i) : Score (F.law θ i) p :=
    independentScore ((F i).recordLaw θ) (fun j => ((F i).record (h i) j).pointScore
      ((F i).regularAt_of_site (h i) hr.mem (hr.integrable i) (hr.centered i) (hr.finite i) j))
  let w (i) := (kernelScore (s i)
    (averagedKernel (recordContextKernel K i) (Measure.pi (F.law θ)))).toFun
  have he (k) : w k ∘ Prod.snd =ᵐ[R] t k ∘ Prod.snd :=
    (independentRecord_projection (F.law θ) K k (s k)).trans (ht k).symm
  have ho (k) : w k =ᵐ[(Measure.pi (F.law θ)).bind K] t k :=
    (ae_bind_snd_iff (Measure.pi (F.law θ)) K _).mpr (he k)
  constructor
  · refine (ha.conditional_cross s hij a b).trans ?_
    filter_upwards [he i, he j] with z hi hj
    exact congrArg₂ (· * ·) (congrArg (fun x => ⟪x,a⟫) hi) (congrArg (fun x => ⟪x,b⟫) hj)
  · refine Eq.trans (integral_congr_ae ?_) (ha.cross_eq_zero s hij a b)
    filter_upwards [ho i,ho j] with y hi hj
    exact congrArg₂ (· * ·) (congrArg (fun x => ⟪x,a⟫) hi.symm)
      (congrArg (fun x => ⟪x,b⟫) hj.symm)

omit [∀ i j, StandardBorelSpace (D i j)] in
include h hr in
/-- Fixed-parameter version of the site projection. Since the assertion
is local, no measurable choice across different parameters is needed. -/
theorem pointwise_site_score (i : ι) :
    ∃ t : Score ((Measure.pi (F.law θ)).bind K) p,
      Measurable t.toFun ∧ F.HasSiteProjection K θ i t.toFun ∧
        F.contribution K θ i = operatorMatrix p (fisherInformation t) := by
  classical
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hr.mem
  letI : ∀ i j, IsProbabilityMeasure ((F i).recordLaw θ j) :=
    fun i j => (F i).probability j θ hr.mem
  letI : Nonempty (RecordData D) := nonempty_of_isProbabilityMeasure (Measure.pi (F.law θ))
  let s : Score (F.law θ i) p :=
    independentScore ((F i).recordLaw θ) (fun j => ((F i).record (h i) j).pointScore
      ((F i).regularAt_of_site (h i) hr.mem (hr.integrable i) (hr.centered i) (hr.finite i) j))
  let L := averagedKernel (recordContextKernel K i) (Measure.pi (F.law θ))
  let v := kernelScore s L
  have he : L ∘ₘ F.law θ i = (Measure.pi (F.law θ)).bind K :=
    independentRecord_mixture (F.law θ) K i
  let t : Score ((Measure.pi (F.law θ)).bind K) p :=
    ⟨v.toFun, by rw [← he]; exact v.memLp, by rw [← he]; exact v.centered⟩
  have ht : F.HasSiteProjection K θ i t.toFun := independentRecord_projection (F.law θ) K i s
  have hν : MeasurePreserving Prod.snd (Measure.pi (F.law θ) ⊗ₘ K)
      ((Measure.pi (F.law θ)).bind K) := ⟨measurable_snd, Measure.snd_compProd _ _⟩
  exact ⟨t,(kernelScore_stronglyMeasurable s L).measurable,ht,congrArg (operatorMatrix p)
    (fisher_eq_scoreInformation_of_measurePreserving t hν ht).symm⟩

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
    {Θ : Set (E p)} (F : RecordSample Θ X) (h : F.HasFiniteInformation)
    (π : CompactPrior Θ)
local notation "K" => Q.observe O

include hs h in
/-- A.4 for any given transcript likelihood with the projection identity.
Privacy, a prior, and differentiation of a marginal transcript density
under an integral are not needed for this implication. -/
theorem direct_score_decomposition
    (hr : ∀ θ ∈ Θ, F.RegularAt θ) (hj : F.JointScores) (hm : MeasurableSet Θ) (hne : Θ.Nonempty)
    (L : F.Likelihood K) (hL : ∀ θ ∈ Θ, L.Projects θ) :
    ∃ t : ι → ∀ θ : Θ, Score ((Measure.pi (F.law θ)).bind K) p,
      (∀ i, Measurable (fun z : Θ × O.Output => (t i z.1).toFun z.2)) ∧
      ∀ θ : Θ, (L.score θ =ᵐ[(Measure.pi (F.law θ)).bind K] fun y => ∑ i, (t i θ).toFun y) ∧
        (∀ i, F.HasSiteProjection K θ i (t i θ).toFun ∧
          F.contribution K θ i = operatorMatrix p (fisherInformation (t i θ))) ∧
        (∀ i j, i ≠ j → ∀ a b : E p, ∫ y, ⟪(t i θ).toFun y,a⟫ * ⟪(t j θ).toFun y,b⟫
          ∂(Measure.pi (F.law θ)).bind K = 0) ∧
        L.information θ = ∑ i, operatorMatrix p (fisherInformation (t i θ)) := by
  obtain ⟨t,ht,he⟩ := F.joint_projections h hr hj hm hne K
  refine ⟨t,ht,fun θ => ?_⟩
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability θ.property
  have ha := Q.observe_posterior (F.law θ) O hs
  have hr' := hr θ θ.property
  have hl := hL θ θ.property
  refine ⟨F.projection_unique K h hr' ((L.projects_iff θ.property).mp hl) (he θ).1,
    (he θ).2,fun i j hij a b => ?_, (L.score_decomposition h hr' hl ha).trans
      (Finset.sum_congr rfl fun i _ => ((he θ).2 i).2)⟩
  exact (F.site_projection_cross K h hr' ha (fun i => (t i θ).toFun)
    (fun i => ((he θ).2 i).1) hij a b).2

include hs h in
/-- Corollary A.4 for a given likelihood at a single parameter. This
also covers a boundary point where a projection identity is supplied.
Both conditional and unconditional cross moments are retained. -/
theorem pointwise_decomposition {θ : E p} (hr : F.RegularAt θ)
    (L : F.Likelihood K) (hL : L.Projects θ) :
    let R := Measure.pi (F.law θ) ⊗ₘ K
    let P := (Measure.pi (F.law θ)).bind K
    ∃ t : ι → Score P p, (∀ i, Measurable (t i).toFun) ∧
      (∀ i, F.HasSiteProjection K θ i (t i).toFun ∧
        F.contribution K θ i = operatorMatrix p (fisherInformation (t i))) ∧
      (L.score θ =ᵐ[P] fun y => ∑ i, (t i).toFun y) ∧
      (∀ i j, i ≠ j → ∀ a b : E p,
        R[(fun z => ⟪(F i).gradientSum θ (z.1 i),a⟫ * ⟪(F j).gradientSum θ (z.1 j),b⟫) |
          MeasurableSpace.comap Prod.snd (inferInstanceAs (MeasurableSpace O.Output))] =ᵐ[R]
            (fun z => ⟪(t i).toFun z.2,a⟫ * ⟪(t j).toFun z.2,b⟫) ∧
        ∫ y, ⟪(t i).toFun y,a⟫ * ⟪(t j).toFun y,b⟫ ∂P = 0) ∧
      L.information θ = ∑ i, operatorMatrix p (fisherInformation (t i)) := by
  classical
  intro R P
  letI : ∀ i, IsProbabilityMeasure (F.law θ i) := F.probability hr.mem
  have ha := Q.observe_posterior (F.law θ) O hs
  choose t hm ht using F.pointwise_site_score K h hr
  have hp := F.site_projection_sum K hr (fun i => (t i).toFun) hm (fun i => (ht i).1)
  exact ⟨t,hm,ht,F.projection_unique K h hr ((L.projects_iff hr.mem).mp hL) hp,
    fun _ _ hij => F.site_projection_cross K h hr ha (fun i => (t i).toFun)
      (fun i => (ht i).1) hij, (L.score_decomposition h hr hL ha).trans
        (Finset.sum_congr rfl fun i _ => (ht i).2)⟩

include hs hρ hp in
/-- III.3–III.5 and B.2 in the application setting. Fix the protocol,
observation and sampling experiment before selecting an estimator or
functional. One actual transcript likelihood and one feasible allocation
work at every parameter, including the boundary. -/
theorem direct_likelihood (r : F.Regularity π (Q.observe O)) :
    let B₀ := F.closedAllocation r.finite r.regular K
    IsAllocationOn Θ F.info n ρ B₀ ∧
    ∃ L : F.Likelihood K, IsProbabilityMeasure L.ref ∧
      Measurable (fun z : E p × O.Output => L.density z.1 z.2) ∧
      (∀ y, ContDiffOn ℝ 1 (fun t => (L.density t y : ℝ)) Θ) ∧
      (∀ θ ∈ Θ, L.Differentiable θ ∧ L.Projects θ ∧
        L.information θ = ∑ i, F.contribution K θ i ∧
        L.information θ = allocatedFisher F.info B₀ θ ∧
        ∀ i, F.contribution K θ i =
          CFC.sqrt (F.info θ i) * B₀ θ i * CFC.sqrt (F.info θ i)) ∧
      Integrable L.information π.law ∧
      F.total π B₀ = π.information + ∫ θ, L.information θ ∂π.law ∧
      ∀ (d : ℕ) (ψ : E p → E d), ContDiffOn ℝ 1 ψ Θ → ∀ f : O.Output → E d, Measurable f →
        let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
        let R := ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B, ENNReal.ofReal (F.loss π D B)
        R = ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ, F.dual π ρ D Y) ∧
        R ≤ ENNReal.ofReal (F.loss π D B₀) ∧
        ENNReal.ofReal (F.loss π D B₀) ≤
          ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  classical
  intro B₀
  have hk := Q.direct_transcript O hs hp
  obtain ⟨L,hν,hm,hc,hl⟩ := r.observed
  have ha := π.concentrated.mono (fun θ hθ => (hl θ hθ).2.1)
  have he := (F.closedAllocation_total r.finite r.regular K π).trans
    (L.allocation r.finite π r.integrable ha hρ hk).2
  have hb := F.closedAllocation_feasible r.finite r.regular r.joint π.compact.measurableSet
    (π.nonempty.mono interior_subset) K hρ hk
  refine ⟨hb,L,hν,hm,hc,?_,L.integrable_information r.finite π r.integrable ha,he,
    fun d ψ hψ f hf => ?_⟩
  · intro θ hθ
    have hu := (L.matrix_contraction r.finite (r.regular θ hθ) (hl θ hθ).2.1 hρ hk).1
    have ht (i : ι) := (F.closedAllocation_site r.finite r.regular K hρ hk hθ i).2.2.1.symm
    exact ⟨Filter.Eventually.of_forall (hl θ hθ).1, (hl θ hθ).2.1,hu,
      hu.trans (Finset.sum_congr rfl fun i _ => ht i),ht⟩
  · intro D R
    refine ⟨F.functional_dual r.finite π r.integrable hρ D,
      iInf_le_of_le B₀ (iInf_le _ hb),?_⟩
    unfold RecordSample.loss
    rw [show F.total π B₀ = _ from he]
    exact L.vanTrees_trace r.finite π r.integrable ha ψ hψ f hf

end IndexedProtocol
end FormalDP
end
