import FormalDP.Papers.FederatedVanTrees.Functional.CurveResolution
import FormalDP.Statistics.DensityModels.FisherDifferentiation

/-!
# Fisher information of an observed random curve

For each parameter, differentiate all bounded expectations of the actual
record, with the latent coefficients integrated out. The same score
works for both descriptions of the independent-design experiment. The
information bound for a common design needs no condition on the grid.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open Filter Topology
open CosinePrior RandomCurve

namespace Resolution
namespace Lift
variable {p : ℕ} {Y : Type*} [MeasurableSpace Y]
    {U : Set (E p)} {ν : E p → Measure Y} {b : ℝ} {θ : E p}
    (L : Lift U ν b)
include L

private theorem testScore (hθ : U ∈ 𝓝 θ) :
    HasTestScoreAt L.experiment.law θ (L.experiment.score θ) :=
  L.experiment.hasTestScoreAt_of_matrix_bound hθ (b • 1)
    (fun x hx => Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (L.bound x hx)))

private theorem observed_eq (hθ : U ∈ 𝓝 θ) :
    (fun x => Kernel.deterministic L.read L.measurable ∘ₘ L.experiment.law x) =ᶠ[𝓝 θ] ν := by
  filter_upwards [hθ] with x hx
  rw [Measure.deterministic_comp_eq_map, L.law _ hx]

/-- At every interior point the record admits a score, characterized
by bounded tests on the marginal observation space itself. -/
theorem exists_score [IsProbabilityMeasure (ν θ)] (hθ : U ∈ 𝓝 θ) :
    ∃ r : Score (ν θ) p, HasTestScoreAt ν θ r := by
  obtain ⟨r, hr, _⟩ := ((L.testScore hθ).kernel _).exists_congr (L.observed_eq hθ)
  exact ⟨r,hr⟩

/-- Every representation bounds the same observed Fisher matrix. -/
theorem fisher_le [IsProbabilityMeasure (ν θ)] (hθ : U ∈ 𝓝 θ)
    {r : Score (ν θ) p} (hr : HasTestScoreAt ν θ r) :
    operatorMatrix p (fisherInformation r) ≤
      operatorMatrix p (fisherInformation (L.experiment.score θ)) :=
  sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ((loewnerLE_iff_matrix _ _).mp
    ((L.testScore hθ).fisher_le _ hr (L.observed_eq hθ))))

theorem fisher_bound [IsProbabilityMeasure (ν θ)] (hθ : U ∈ 𝓝 θ)
    {r : Score (ν θ) p} (hr : HasTestScoreAt ν θ r) :
    operatorMatrix p (fisherInformation r) ≤ b • (1 : Matrix (Fin p) (Fin p) ℝ) :=
  (L.fisher_le hθ hr).trans (L.bound θ (mem_of_mem_nhds hθ))

end Lift
end Resolution

namespace CurveExperiments
variable {p : ℕ}
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

private theorem norm_trace_of_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (s : Score ν p) {C : ℝ} (hC : 0 ≤ C)
    (h : operatorMatrix p (fisherInformation s) ≤ C • (1 : Mat)) :
    ‖fisherInformation s‖ ≤ C ∧
      Matrix.trace (operatorMatrix p (fisherInformation s)) ≤ C * p := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  constructor
  · have hl : LoewnerLE (fisherInformation s) (C • ContinuousLinearMap.id ℝ (E p)) := by
      rw [loewnerLE_iff_matrix, map_smul]
      change (C • rectangularOperatorMatrix (ContinuousLinearMap.id ℝ (E p)) - _).PosSemidef
      rw [rectangularOperatorMatrix_id]
      exact hp
    apply selfAdjoint_norm_le_of_quadratic (fisherInformation_selfAdjoint s) hC
    intro x
    have hh := hl.2 x
    change 0 ≤ ⟪x, C • x - fisherInformation s x⟫ at hh
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg] at hh
    rwa [abs_of_nonneg ((fisherInformation_positiveSemidefinite s).2 x)]
  · have hh := hp.trace_nonneg
    rw [Matrix.trace_sub, sub_nonneg, Matrix.trace_smul, smul_eq_mul] at hh
    simpa using hh


variable {X : Type} [MeasurableSpace X] {μ : Measure X} {k : ℕ}
    (V : OrthonormalFeatures μ p) {a c : ℝ} (ha : 0 < a)
    (Q : Measure X) [IsProbabilityMeasure Q] (hc : 0 ≤ c) (hQ : Q ≤ ENNReal.ofReal c • μ)

/-- The random design matrix has one feature row per measurement. -/
def design (t : Fin k → X) : Matrix (Fin k) (Fin p) ℝ := Matrix.of fun i j => V.v (t i) j

include hQ in
theorem expected_gram (k : ℕ) :
    (∫ t, (design V t)ᵀ * design V t ∂iidLaw Q k) = (k : ℝ) • designMoment (Q.map V.v) := by
  let ψ (i j : Fin p) (x : X) := V.v x i * V.v x j
  have hi (i j : Fin p) : Integrable (ψ i j) Q := by
    have hl (i : Fin p) : MemLp (fun x => V.v x i) 2 Q := by
      simpa only [EuclideanSpace.inner_basisFun_real] using
        (V.design_memLp hQ).inner_const (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin p) ℝ i)
    exact integrable_product_of_memLp_two (hl i) (hl j)
  have he (i j : Fin p) (l : Fin k) :
      Integrable (fun t => ψ i j (t l)) (iidLaw Q k) :=
    (measurePreserving_eval (fun _ : Fin k => Q) l).integrable_comp_of_integrable (hi i j)
  have hg : Integrable (fun t => (design V t)ᵀ * design V t) (iidLaw Q k) := by
    apply Integrable.of_eval
    intro i
    apply Integrable.of_eval
    intro j
    exact integrable_finsetSum Finset.univ fun l _ => he i j l
  ext i j
  trans ∫ t, ((design V t)ᵀ * design V t) i j ∂iidLaw Q k
  · exact (congrArg (fun r => r j) (eval_integral (fun i => hg.eval i) i)).trans
      (eval_integral (fun j => (hg.eval i).eval j) j)
  have hm (l : Fin k) : ∫ t, ψ i j (t l) ∂iidLaw Q k = designMoment (Q.map V.v) i j := by
    have mp := measurePreserving_eval (fun _ : Fin k => Q) l
    have hv := integral_map V.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : E p => x i * x j) (Q.map V.v) from
        (by fun_prop : Measurable (fun x : E p => x i * x j)).aestronglyMeasurable)
    have h := integral_map mp.measurable.aemeasurable
      (show AEStronglyMeasurable (ψ i j) _ by rw [mp.map_eq]; exact (hi i j).aestronglyMeasurable)
    rw [mp.map_eq] at h
    exact h.symm.trans hv.symm
  change (∫ t, ∑ l, ψ i j (t l) ∂iidLaw Q k) = _
  rw [integral_finsetSum _ fun l _ => he i j l]
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Matrix.smul_apply, Nat.cast_smul_eq_nsmul]

/-- The common grid reveals at most the information in the perturbed
coefficient vector, even with repeated sites or an empty grid. -/
theorem common_information (t : Fin k → X) (θ : E p) :
    ∃ r : Score ((perturbed V ha θ).common t) p,
      HasTestScoreAt (fun x => (perturbed V ha x).common t) θ r ∧
        operatorMatrix p (fisherInformation r) ≤ information a • (1 : Mat) ∧
        ‖fisherInformation r‖ ≤ information a ∧
        Matrix.trace (operatorMatrix p (fisherInformation r)) ≤ information a * p := by
  let L := publicLocation V ha Set.univ t (le_refl (information a))
  obtain ⟨r, hr⟩ := L.exists_score (θ := θ) univ_mem
  have h := L.fisher_bound univ_mem hr
  exact ⟨r,hr,h,norm_trace_of_le r (information_pos ha).le h⟩


include hc hQ in
private theorem measurement_information (k : ℕ) (θ : E p) :
    operatorMatrix p (fisherInformation
      ((measurements V ha Set.univ Q hc hQ k (le_refl ((k : ℝ) * c))).experiment.score θ)) =
        (k : ℝ) • designMoment (Q.map V.v) := by
  let G := FeatureRegression.experiment zero_lt_one Q V.v V.measurable (V.design_memLp hQ) Set.univ
  letI := probability p ha
  change operatorMatrix p (fisherInformation
    (((RegularExperiment.independent (fun _ : Fin k => G)).withSeed (prior p a)).score θ)) = _
  rw [RegularExperiment.withSeed_fisher, RegularExperiment.independent_fisher, map_sum]
  simp only [G, FeatureRegression.fisher, inv_one, one_pow, one_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

include hc hQ in
/-- The same marginal score obeys both information inequalities in the
independent design, including the unrelaxed expected Gram matrix bound. -/
theorem independent_information (k : ℕ) (θ : E p) :
    ∃ r : Score ((perturbed V ha θ).independent Q k) p,
      HasTestScoreAt (fun x => (perturbed V ha x).independent Q k) θ r ∧
        operatorMatrix p (fisherInformation r) ≤
          (∫ t, (design V t)ᵀ * design V t ∂iidLaw Q k) ∧
        operatorMatrix p (fisherInformation r) ≤ information a • (1 : Mat) ∧
        operatorMatrix p (fisherInformation r) ≤ min (k * c) (information a) • (1 : Mat) ∧
        ‖fisherInformation r‖ ≤ min (k * c) (information a) ∧
        Matrix.trace (operatorMatrix p (fisherInformation r)) ≤ min (k * c) (information a) * p := by
  let L := privateLocation V ha Set.univ Q k (le_refl (information a))
  let G := measurements V ha Set.univ Q hc hQ k (le_refl ((k : ℝ) * c))
  obtain ⟨r, hr⟩ := L.exists_score (θ := θ) univ_mem
  have hw := L.fisher_bound univ_mem hr
  have hg := G.fisher_bound univ_mem hr
  have hm : operatorMatrix p (fisherInformation r) ≤ min (k * c) (information a) • (1 : Mat) := by
    rcases le_total (k * c) (information a) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  refine ⟨r,hr,?_,hw,hm,norm_trace_of_le r (le_min (by positivity) (information_pos ha).le) hm⟩
  rw [expected_gram V Q hQ, ← measurement_information V ha Q hc hQ k θ]
  exact G.fisher_le univ_mem hr

section Scales

open CurveRates
variable {B : ℝ} (hp : 0 < p) (hB : 0 < B)

include hp hB hc hQ in
/-- `eq:app-functional-independent-one-curve-information-bound`, with the
perturbation variance B²/p^(2α+1). The expected Gram bound and both
scalar bounds hold for the very same score of the observed record. -/
theorem independent_scaled (α : ℝ) (k : ℕ) (θ : E p) :
    let ha := Resolution.radius_pos hp (2*α) (sq_pos_of_pos hB)
    ∃ r : Score ((perturbed V ha θ).independent Q k) p,
      HasTestScoreAt (fun x => (perturbed V ha x).independent Q k) θ r ∧
        operatorMatrix p (fisherInformation r) ≤
          (∫ t, (design V t)ᵀ * design V t ∂iidLaw Q k) ∧
        operatorMatrix p (fisherInformation r) ≤
          (variation B * (p : ℝ)^(2*α+1)) • (1 : Mat) ∧
        ‖fisherInformation r‖ ≤ (c + variation B) * min (k : ℝ) ((p : ℝ)^(2*α+1)) ∧
        Matrix.trace (operatorMatrix p (fisherInformation r)) ≤
          (c + variation B) * min ((k : ℝ)*p) ((p : ℝ)^(2*α+2)) := by
  intro ha'
  obtain ⟨r,hr,hg,hw,_,hn,ht⟩ := independent_information V ha' Q hc hQ k θ
  have hp' : (0 : ℝ) < p := by positivity
  have hi := independent_info hp hB hc k (2*α)
  refine ⟨r,hr,hg,?_,?_,?_⟩
  · rw [noise_information hp hB] at hw
    rwa [Real.rpow_add_one hp'.ne']
  · rw [Real.rpow_add_one hp'.ne']
    exact hn.trans hi
  · refine (ht.trans (mul_le_mul_of_nonneg_right hi hp'.le)).trans_eq ?_
    rw [mul_assoc, min_mul_of_nonneg _ _ hp'.le,
      show 2*α+2 = 2*α+1+1 by ring, Real.rpow_add_one hp'.ne', Real.rpow_add_one hp'.ne']

include hp hB in
/-- `eq:app-functional-common-one-curve-information-bound`, with variance
B²/p. Both inequalities hold on every fixed public grid. -/
theorem common_scaled (t : Fin k → X) (θ : E p) :
    let ha := Resolution.radius_pos hp 0 (sq_pos_of_pos hB)
    ∃ r : Score ((perturbed V ha θ).common t) p,
      HasTestScoreAt (fun x => (perturbed V ha x).common t) θ r ∧
        operatorMatrix p (fisherInformation r) ≤
          (variation B * p) • (1 : Mat) ∧
        ‖fisherInformation r‖ ≤ variation B * p ∧
        Matrix.trace (operatorMatrix p (fisherInformation r)) ≤ variation B * (p : ℝ)^2 := by
  intro ha'
  obtain ⟨r,hr,hw,hn,ht⟩ := common_information V ha' t θ
  refine ⟨r,hr,?_⟩
  simpa only [noise_information hp hB,Real.rpow_zero,one_mul,mul_assoc,sq (p : ℝ)] using
    And.intro hw (And.intro hn ht)

end Scales

end CurveExperiments
end FormalDP
end
