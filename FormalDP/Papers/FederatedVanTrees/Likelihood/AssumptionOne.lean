import FormalDP.Papers.FederatedVanTrees.Likelihood.PublicLikelihood

/-!
# Assumption 1 and a given public transcript likelihood

The raw experiment, the compact prior and the actual transcript
density supply the three groups of inputs. At a fixed parameter one
can whiten the site projections even at the boundary. The integrated
bound needs only a measurable representative on the interior, since
the prior gives the boundary mass zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData

private theorem centered_covariance {p : ℕ} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] (s : Score μ p) :
    operatorMatrix p (scoreInformation μ s.toFun) = coordinateCovarianceMatrix s.toFun μ := by
  ext a b
  rw [scoreInformation_apply,coordinateCovarianceMatrix_apply s.memLp,s.centered]
  simp only [inner_zero_left,zero_mul,sub_zero,EuclideanSpace.inner_basisFun_real]

namespace RecordSample
variable {p d : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ}
    {X : (i : ι) → Fin (n i) → Type*} [∀ i j, MeasurableSpace (X i j)]
    {Θ : Set (E p)} {F : RecordSample Θ X} {π : CompactPrior Θ}
    {V : Type*} [MeasurableSpace V] {K : Kernel (RecordData X) V}

namespace Likelihood

/-- `ass:van-trees-regularity`. The densities and differentiation of
the local normalizations belong to the record model. The prior carries
(iv)–(vi), without requiring boundary smoothness. The second identity
in (vii) follows from the first. No output envelope is assumed. -/
structure AssumptionOne (L : F.Likelihood K) (π : CompactPrior Θ) : Prop where
  regular : ∀ θ ∈ Θ, F.RegularAt θ
  integrable : ∀ i, Integrable (fun θ => ‖(F i).information θ‖) π.law
  differentiable : ∀ θ ∈ Θ, L.Differentiable θ
  projects : ∀ θ ∈ Θ, L.Projects θ

namespace AssumptionOne
variable {L : F.Likelihood K} (h : L.AssumptionOne π)
include h

theorem finite : F.HasFiniteInformation :=
  fun i θ hθ => (h.regular θ (interior_subset hθ)).finite i

/-- `eq:raw-score-regularity`, using the actual log gradients.
The same covariance identity also holds for the whole client. -/
theorem raw_identities {θ} (hθ : θ ∈ Θ) (i : ι) :
    let M := F i
    (∀ j, (∫ y, M.recordGradient θ j y ∂M.recordLaw θ j) = 0 ∧
      operatorMatrix p (scoreInformation (M.recordLaw θ j) (M.recordGradient θ j)) =
        coordinateCovarianceMatrix (M.recordGradient θ j) (M.recordLaw θ j)) ∧
    (∫ x, M.gradientSum θ x ∂F.law θ i) = 0 ∧
    F.info θ i = coordinateCovarianceMatrix (M.gradientSum θ) (F.law θ i) ∧
    F.info θ i = ∑ j, operatorMatrix p
      (scoreInformation (M.recordLaw θ j) (M.recordGradient θ j)) := by
  intro M
  have hr := h.regular θ hθ
  letI (j : Fin (n i)) : IsProbabilityMeasure (M.recordLaw θ j) := M.probability j θ hθ
  letI : IsProbabilityMeasure (F.law θ i) := F.probability hθ i
  have hu := M.regularAt_of_site (h.finite i) hθ (hr.integrable i)
    (hr.centered i) (hr.finite i)
  let s : Score (F.law θ i) p := independentScore (M.recordLaw θ)
    (fun j => (M.record (h.finite i) j).pointScore (hu j))
  refine ⟨fun j => ⟨hr.centered i j,(M.record (h.finite i) j).pointScore_covariance (hu j)⟩,
    s.centered,?_,F.info_eq_sum h.finite hr i⟩
  exact centered_covariance s

/-- The covariance of the full raw score is the sum of the site
information matrices, also at regular boundary points. -/
theorem full_identities {θ} (hθ : θ ∈ Θ) :
    let μ := Measure.pi (F.law θ)
    MemLp (F.fullGradient θ) 2 μ ∧ (∫ x, F.fullGradient θ x ∂μ) = 0 ∧
    coordinateCovarianceMatrix (F.fullGradient θ) μ = ∑ i, F.info θ i := by
  intro μ
  letI (i : ι) : IsProbabilityMeasure (F.law θ i) := F.probability hθ i
  letI : IsProbabilityMeasure μ := F.data_probability hθ
  letI (i : ι) (j : Fin (n i)) : IsProbabilityMeasure ((F i).recordLaw θ j) :=
    (F i).probability j θ hθ
  have hr := h.regular θ hθ
  let r (i) : Score (F.law θ i) p :=
    independentScore ((F i).recordLaw θ) (fun j => ((F i).record (h.finite i) j).pointScore
      ((F i).regularAt_of_site (h.finite i) hθ (hr.integrable i)
        (hr.centered i) (hr.finite i) j))
  let s : Score μ p := independentScore (F.law θ) r
  refine ⟨s.memLp,s.centered,?_⟩
  have hj : operatorMatrix p (fisherInformation s) = ∑ i, F.info θ i := by
    unfold s
    rw [independentScore_fisher,map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (operatorMatrix p) (fisher_eq_scoreInformation (r i) Filter.EventuallyEq.rfl)
  rw [← hj, fisher_eq_scoreInformation s Filter.EventuallyEq.rfl]
  exact (centered_covariance s).symm

theorem ae_projects : ∀ᵐ θ ∂π.law, L.Projects θ :=
  π.concentrated.mono (fun θ hθ => h.projects θ hθ)

variable [∀ i j, StandardBorelSpace (X i j)] [IsMarkovKernel K]

theorem score_identities {θ} (hθ : θ ∈ Θ) :
    let R := Measure.pi (F.law θ) ⊗ₘ K
    let P := (Measure.pi (F.law θ)).bind K
    MemLp (L.score θ) 2 P ∧ (∫ y, L.score θ y ∂P) = 0 ∧
    L.Projects θ ∧ L.information θ = operatorMatrix p (scoreInformation R
      (R[F.fullGradient θ ∘ Prod.fst | MeasurableSpace.comap Prod.snd ‹MeasurableSpace V›])) := by
  have hp := h.projects θ hθ
  have hu := L.regular h.finite (h.regular θ hθ) hp
  exact ⟨hu.1,hu.2,hp,L.information_eq h.finite (h.regular θ hθ) hp⟩

theorem score_covariance {θ} (hθ : θ ∈ Θ) :
    L.information θ =
      coordinateCovarianceMatrix (L.score θ) ((Measure.pi (F.law θ)).bind K) := by
  letI := F.data_probability hθ
  obtain ⟨hm,hz,_⟩ := h.score_identities hθ
  exact centered_covariance (μ := (Measure.pi (F.law θ)).bind K) ⟨L.score θ,hm,hz⟩

/-- Every realization of the projected score under any reference
measure gives the same Fisher matrix, separately at each parameter. -/
theorem information_unique {M : F.Likelihood K} (hm : M.AssumptionOne π) {θ} (hθ : θ ∈ Θ) :
    L.information θ = M.information θ :=
  (h.score_identities hθ).2.2.2.trans (hm.score_identities hθ).2.2.2.symm

variable [MeasurableSpace.CountablyGenerated V]

theorem integrable_information : Integrable L.information π.law :=
  L.integrable_information h.finite π h.integrable h.ae_projects

/-- The prior plus the actual average information is nonsingular before
any privacy or protocol restriction is imposed. -/
theorem total_posDef :
    (π.information + ∫ θ, L.information θ ∂π.law).PosDef := by
  apply π.posDef.add_posSemidef
  refine matrix_integral_posSemidef _ h.integrable_information ?_
  filter_upwards [π.concentrated] with θ hθ
  letI := F.data_probability hθ
  obtain ⟨hm,hz,_⟩ := h.score_identities hθ
  let s : Score ((Measure.pi (F.law θ)).bind K) p := ⟨L.score θ,hm,hz⟩
  have he := fisher_eq_scoreInformation s Filter.EventuallyEq.rfl
  exact (operatorMatrix_posSemidef_iff _).mpr
    (he ▸ fisherInformation_positiveSemidefinite s)

/-- The identity case of B.1 and the trace step in the proof of III.2.
Both use the given observed log-likelihood and apply to arbitrary
measurable estimates, even with infinite squared risk. -/
theorem identity_risk :
    let J := π.information + ∫ θ, L.information θ ∂π.law
    (p : ℝ)^2 / ((∫ θ, (L.information θ).trace ∂π.law) + π.information.trace) ≤ J⁻¹.trace ∧
    ∀ f : V → E p, Measurable f → ENNReal.ofReal J⁻¹.trace ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  intro J
  have hJ : J.PosDef := h.total_posDef
  refine ⟨?_,fun f hf =>
    F.transcript_identity K h.finite π h.integrable (u := L.score)
      (L.ae_projection π h.ae_projects) f hf⟩
  let tr := (Matrix.traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap
  have he : (∫ θ, (L.information θ).trace ∂π.law) + π.information.trace = J.trace := by
    rw [add_comm,show J.trace = _ from Matrix.trace_add _ _]
    exact congrArg (π.information.trace + ·) (tr.integral_comp_comm h.integrable_information)
  rw [he]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · simpa only [hp,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_div] using
      hJ.inv.posSemidef.trace_nonneg
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  simpa using inverseTrace_ray hJ (1 : Matrix (Fin p) (Fin p) ℝ) 1 hJ.trace_pos
    (by simp [traceQuadratic])

/-- B.1 when the entries of the error matrix exist as finite moments. -/
theorem error_matrix (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f)
    (hrisk : (∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖f y - ψ θ‖^2)
      ∂(Measure.pi (F.law θ)).bind K ∂π.law) ≠ ∞) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let R := Matrix.of fun i j => ∫ θ, ∫ y,
      (f y - ψ θ) i * (f y - ψ θ) j ∂(Measure.pi (F.law θ)).bind K ∂π.law
    (R - D * (π.information + ∫ θ, L.information θ ∂π.law)⁻¹ * Dᵀ).PosSemidef :=
  L.vanTrees h.finite π h.integrable h.ae_projects ψ hψ f hf hrisk

/-- The order on all projected second moments in B.1 allows an
unbounded estimator without requiring the full error to be in L². -/
theorem contrasts (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : V → E d) (hf : Measurable f) {r : ℕ} (T : E d →L[ℝ] E r) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let A := rectangularOperatorMatrix T
    ENNReal.ofReal (Matrix.trace
      (A * (D * (π.information + ∫ θ, L.information θ ∂π.law)⁻¹ * Dᵀ) * Aᵀ)) ≤
      ∫⁻ θ, ∫⁻ y, ENNReal.ofReal (‖T (f y - ψ θ)‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law :=
  L.vanTrees_contrast h.finite π h.integrable h.ae_projects ψ hψ f hf T

end AssumptionOne
end Likelihood

/-- The sufficient regularity established for the application models
gives the full list of hypotheses for one actual transcript likelihood. -/
theorem Regularity.assumptionOne (h : F.Regularity π K) :
    ∃ L : F.Likelihood K, L.AssumptionOne π := by
  obtain ⟨L,_,_,_,hl⟩ := h.observed
  exact ⟨L,h.regular,h.integrable,fun θ hθ => Filter.Eventually.of_forall (hl θ hθ).1,
    fun θ hθ => (hl θ hθ).2.1⟩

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

/-- III.3 in both forms for the supplied log-likelihood gradient,
including the exact whitened trace of each conditional contribution. -/
theorem likelihood_contraction {θ} (hθ : θ ∈ Θ) :
    let B := F.closedAllocation h.finite h.regular K θ
    L.information θ = ∑ i, F.contribution K θ i ∧
    L.information θ = ∑ i, CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
    ∀ i, let A := F.contribution K θ i
         let hj := F.info_posSemidef h.finite (h.regular θ hθ) i
         A.PosSemidef ∧ (F.info θ i - A).PosSemidef ∧
         (B i).PosSemidef ∧ (informationProjection hj - B i).PosSemidef ∧
         A = CFC.sqrt (F.info θ i) * B i * CFC.sqrt (F.info θ i) ∧
         Matrix.trace (rangeInverse hj.isHermitian * A) = (B i).trace ∧
         (B i).trace ≤ (Real.exp (2 * ρ i) - 1) * (n i : ℝ) := by
  classical
  intro B
  have hk := Q.direct_transcript O hs hp
  obtain ⟨he,ha⟩ := L.matrix_contraction h.finite (h.regular θ hθ) (h.projects θ hθ) hρ hk
  have hb (i) := F.closedAllocation_site h.finite h.regular K hρ hk hθ i
  exact ⟨he,he.trans (Finset.sum_congr rfl fun i _ => (hb i).2.2.1.symm),
    fun i => ⟨(ha i).1,(ha i).2.1,(hb i).1,(hb i).2.1,(hb i).2.2.1.symm,
      (hb i).2.2.2.1.symm,(hb i).2.2.2.2⟩⟩

/-- III.4 with the intermediate bound evaluated at the actual Fisher
matrix. The measurable allocation is fixed before the estimator. -/
theorem likelihood_matrix_van_trees :
    let B := F.allocation K h.finite π
    let J := π.information + ∫ θ, L.information θ ∂π.law
    let W := ⨅ A, ⨅ _ : IsAllocationOn Θ F.info n ρ A, extendedInverseLoss 1 (F.total π A)
    Integrable L.information π.law ∧ IsAllocationOn Θ F.info n ρ B ∧
    (∀ θ ∈ interior Θ, L.information θ = allocatedFisher F.info B θ) ∧
    F.total π B = J ∧ J.PosDef ∧ W = ENNReal.ofReal (⨆ Y : Mat, F.dual π ρ 1 Y) ∧
    W ≤ ENNReal.ofReal (Matrix.trace J⁻¹) ∧
    ∀ f : O.Output → E p, Measurable f → ENNReal.ofReal (Matrix.trace J⁻¹) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  classical
  intro B J W
  have hk := Q.direct_transcript O hs hp
  obtain ⟨hb,he⟩ := L.allocation h.finite π h.integrable h.ae_projects hρ hk
  have hJ : J.PosDef := h.total_posDef
  refine ⟨h.integrable_information,hb,fun θ hθ => ?_,he,hJ,
    (F.exact_matrix_dual h.finite π h.integrable hρ).1,?_,h.identity_risk.2⟩
  · have hs' := (L.projects_iff (interior_subset hθ)).mp (h.projects θ (interior_subset hθ))
    exact (F.allocation_apply K h.finite π hρ hk hθ hs').symm
  · refine iInf_le_of_le B (iInf_le_of_le hb ?_)
    rw [show F.total π B = J from he,extendedInverseLoss_eq_finite Matrix.PosSemidef.one hJ]
    simp only [finiteInverseLoss,Matrix.one_mul,le_refl]

/-- B.2 with the local rank caps in the manuscript. Both optimization
problems bound the functional loss at the given transcript likelihood. -/
theorem likelihood_functional_van_trees {d : ℕ} (ψ : E p → E d) (hψ : ContDiffOn ℝ 1 ψ Θ) :
    let D := rectangularOperatorMatrix (∫ θ, fderiv ℝ ψ θ ∂π.law)
    let J := π.information + ∫ θ, L.information θ ∂π.law
    let W := ⨅ B, ⨅ _ : IsAllocationOn Θ F.info n ρ B,
      ENNReal.ofReal (Matrix.trace (D * (F.total π B)⁻¹ * Dᵀ))
    W = ENNReal.ofReal (⨆ Y : Matrix (Fin p) (Fin d) ℝ,
      traceReward D π.information Y - ∫ θ, ∑ i,
        fractionalKyFan (min ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) (F.info θ i).rank)
          (F.testMatrix_psd Y θ i) ∂π.law) ∧
    W ≤ ENNReal.ofReal (Matrix.trace (D * J⁻¹ * Dᵀ)) ∧
    ∀ f : O.Output → E d, Measurable f → ENNReal.ofReal (Matrix.trace (D * J⁻¹ * Dᵀ)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal (‖f g - ψ θ‖^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  classical
  intro D J W
  obtain ⟨hb,he⟩ := L.allocation h.finite π h.integrable h.ae_projects hρ
    (Q.direct_transcript O hs hp)
  refine ⟨F.functional_dual_capped h.finite π h.integrable hρ D, ?_,
    fun f hf => L.vanTrees_trace h.finite π h.integrable h.ae_projects ψ hψ f hf⟩
  refine iInf_le_of_le (F.allocation K h.finite π) (iInf_le_of_le hb ?_)
  rw [show F.total π (F.allocation K h.finite π) = J from he]

/-- B.3 for a real-valued estimator on the actual public observation. -/
theorem likelihood_scalar_van_trees (ψ : E p → ℝ) (hψ : ContDiffOn ℝ 1 ψ Θ)
    (f : O.Output → ℝ) (hf : Measurable f) :
    let a := ∫ θ, gradient ψ θ ∂π.law
    let J := π.information + ∫ θ, ∑ i,
      min 1 ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) • F.info θ i ∂π.law
    ENNReal.ofReal ((fun i => a i) ⬝ᵥ (J⁻¹ *ᵥ fun i => a i)) ≤
      ∫⁻ θ, ∫⁻ g, ENNReal.ofReal ((f g - ψ θ)^2) ∂(Measure.pi (F.law θ)).bind K ∂π.law := by
  classical
  exact F.scalarVanTrees K h.finite π h.integrable hρ (Q.direct_transcript O hs hp) ψ hψ f hf

end IndexedProtocol
end FormalDP
end
