import FormalDP.PrivateStatistics.FederatedMixture
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RoundRisk
import FormalDP.Statistics.VanTrees.CosineProduct
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.RawExperiment
import FormalDP.Papers.FederatedVanTrees.Allocation.TargetTrace

/-!
# Minimax lower bounds for the original interactive model

The cosine prior yields a Bayes bound for each original protocol and
a projected trace inequality. Taking worst cases and then the infimum
over the protocol class gives the corresponding minimax bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior

theorem rectangularOperatorMatrix_id (p : ℕ) :
    rectangularOperatorMatrix (ContinuousLinearMap.id ℝ (E p)) = 1 :=
  LinearMap.toMatrix_id _

namespace FederatedSample
variable {p d : ℕ} {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {n : ι → ℕ} {ρ : ι → ℝ} {U : Set (E p)}
    (F : FederatedSample U X n)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

omit [Fintype ι] in
theorem integrable_info_of_bound {a : ℝ} (ha : 0 < a) (i : ι) (C : Mat)
    (h : ∀ θ ∈ cube p a, (C - F.info θ i).PosSemidef) :
    Integrable (fun θ => F.info θ i) (prior p a) := by
  letI := probability p ha
  apply F.integrable_info_of_ae_bound _ i C
  filter_upwards [prior_ae_mem_of_tsupport_subset (density p a)
    (measurable_density p ha) (support p ha)] with θ hθ
  exact h θ hθ

variable {a : ℝ} (ha : 0 < a) (hρ : ∀ i, 0 ≤ ρ i)
    (hi : ∀ i, Integrable (fun θ => F.info θ i) (prior p a))

def cosineProblem : AllocationData (E p) ι p :=
  letI := probability p ha
  F.problem (density p a) (density_c1 p ha) (energy p ha) hρ hi

variable [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

section GeneralPrior
variable (q : E p → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity (fun θ => (q θ : ℝ≥0∞)))]
    (hc : ContDiff ℝ 1 (fun θ => (q θ : ℝ)))
    (hI : Integrable (fun θ => ‖gradient (fun x => (q x : ℝ)) θ‖^2 / (q θ : ℝ)) volume)
    (hj : ∀ i, Integrable (fun θ => F.info θ i)
      (volume.withDensity (fun θ => (q θ : ℝ≥0∞))))
    (hs : tsupport q ⊆ U) (L : E p →L[ℝ] E d)
local notation "πq" => volume.withDensity (fun θ => (q θ : ℝ≥0∞))

include hs in
/-- Linear targets under an arbitrary prior, including a prior with
nonzero information across the observed and unobserved directions. -/
theorem prior_bayes (P : InteractiveEstimator X n ρ (E d)) :
    let D := F.problem q hc hI hρ hj
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss (rectangularOperatorMatrix L) B)) ≤
      ∫⁻ θ, P.risk (F.law θ) (L θ) ∂πq := by
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have h := P.protocol.functionalVanTrees q hc hI hs hρ P.privacy F (F.integrable_operator q hj)
    L (fun _ _ => L.differentiableAt) L.continuous.measurable (by rw [he]; exact integrable_const _)
    P.read P.measurable
  simp only [he, integral_const, probReal_univ, one_smul] at h
  exact h

include hs in
theorem prior_minimax :
    let D := F.problem q hc hI hρ hj
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss (rectangularOperatorMatrix L) B)) ≤
      federatedMinimaxRisk n ρ U F.law L :=
  federatedMinimaxRisk_lower_of_bayes πq
    (prior_ae_mem_of_tsupport_subset q (measurable_coe_nnreal_real_iff.mp
      hc.continuous.measurable)
      ((closure_mono (by intro θ hθ; simpa using hθ)).trans hs))
    (F.prior_bayes hρ q hc hI hj hs L)

end GeneralPrior

/-- A common Bayes bound for every private readout on the original
history. It remains valid conditionally on ancillary observations. -/
theorem bayes (hs : cube p a ⊆ U) (L : E p →L[ℝ] E d)
    (P : InteractiveEstimator X n ρ (E d)) :
    let D := F.cosineProblem ha hρ hi
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss (rectangularOperatorMatrix L) B)) ≤
      ∫⁻ θ, P.risk (F.law θ) (L θ) ∂prior p a := by
  letI := probability p ha
  have hs' : tsupport (density p a) ⊆ U := by
    refine Set.Subset.trans (closure_mono ?_) ((support p ha).trans hs)
    intro θ hθ
    simpa using hθ
  exact F.prior_bayes hρ (density p a) (density_c1 p ha) (energy p ha) hi hs' L P

/-- For each admissible estimator the same allocation infimum bounds its
worst-case risk. Taking the infimum over estimators preserves this bound. -/
theorem minimax (hs : cube p a ⊆ U) (L : E p →L[ℝ] E d) :
    let D := F.cosineProblem ha hρ hi
    (⨅ B, ⨅ _ : B ∈ D.feasible, ENNReal.ofReal (D.loss (rectangularOperatorMatrix L) B)) ≤
      federatedMinimaxRisk n ρ U F.law L := by
  letI := probability p ha
  exact federatedMinimaxRisk_lower_of_bayes (prior p a)
    (prior_ae_mem_of_tsupport_subset (density p a) (measurable_density p ha)
      ((support p ha).trans hs)) (F.bayes ha hρ hi hs L)

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The prior matrix is scalar even if the data Fisher matrices change
rank, orientation or magnitude within the parameter set. -/
theorem cosine_prior_info :
    (F.cosineProblem ha hρ hi).J₀ = information a • (1 : Mat) := by
  letI := probability p ha
  exact fisher p ha

include ha hρ hi in
theorem projected_bayes (hs : cube p a ⊆ U) (L : E p →L[ℝ] E d) (W : Mat)
    (hw : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = W)
    (hu : (1 - W).PosSemidef) {r b : ℝ} (hd : W.trace = r) (hr : 0 < r)
    (hb : 0 ≤ b) (e : ι → ℝ) (he : ∑ i, e i ≤ r * b)
    (h : ∀ θ ∈ cube p a, ∀ i, Matrix.trace (W * F.info θ i) ≤ e i ∨
      ∃ c : ℝ, 0 ≤ c ∧ (c • (1 : Mat) - F.info θ i).PosSemidef ∧
        c * ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) ≤ e i)
    (P : InteractiveEstimator X n ρ (E d)) :
    ENNReal.ofReal (r / (information a + b)) ≤ ∫⁻ θ, P.risk (F.law θ) (L θ) ∂prior p a := by
  letI := probability p ha
  let D := F.cosineProblem ha hρ hi
  refine le_trans ?_ (F.bayes ha hρ hi hs L P)
  apply D.projected_trace (fisher_posDef p ha) _ W hw hu hd hr _
    (add_pos_of_pos_of_nonneg (information_pos ha) hb) e he
  · filter_upwards [prior_ae_mem_of_tsupport_subset (density p a)
      (measurable_density p ha) (support p ha)] with θ hθ
    exact h θ hθ
  · rw [show D.J₀ = _ from F.cosine_prior_info ha hρ hi, sub_self]
    exact Matrix.PosSemidef.zero

include ha hρ hi in
theorem projected_minimax (hs : cube p a ⊆ U) (L : E p →L[ℝ] E d) (W : Mat)
    (hw : (rectangularOperatorMatrix L)ᵀ * rectangularOperatorMatrix L = W)
    (hu : (1 - W).PosSemidef) {r b : ℝ} (hd : W.trace = r) (hr : 0 < r)
    (hb : 0 ≤ b) (e : ι → ℝ) (he : ∑ i, e i ≤ r * b)
    (h : ∀ θ ∈ cube p a, ∀ i, Matrix.trace (W * F.info θ i) ≤ e i ∨
      ∃ c : ℝ, 0 ≤ c ∧ (c • (1 : Mat) - F.info θ i).PosSemidef ∧
        c * ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) ≤ e i) :
    ENNReal.ofReal (r / (information a + b)) ≤ federatedMinimaxRisk n ρ U F.law L := by
  letI := probability p ha
  exact federatedMinimaxRisk_lower_of_bayes (prior p a)
    (prior_ae_mem_of_tsupport_subset (density p a) (measurable_density p ha)
      ((support p ha).trans hs))
    (F.projected_bayes ha hρ hi hs L W hw hu hd hr hb e he h)

include ha hρ in
/-- A bound on the raw Fisher operator on each site automatically gives
the smaller of the ordinary and privacy-limited trace budgets. The caps
may be zero, even when all sites are uninformative. -/
theorem trace_minimax (hp : 0 < p) (hs : cube p a ⊆ U)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ θ ∈ cube p a, ∀ i, (c i • (1 : Mat) - F.info θ i).PosSemidef)
    {b : ℝ} (hb : 0 ≤ b)
    (he : ∑ i, c i * min (p : ℝ) ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) ≤ p * b) :
    ENNReal.ofReal ((p : ℝ) / (information a + b)) ≤ federatedMinimaxRisk n ρ U F.law id := by
  have hi' := fun i => F.integrable_info_of_bound ha i (c i • (1 : Mat))
    (fun θ hθ => h θ hθ i)
  apply F.projected_minimax ha hρ hi' hs (ContinuousLinearMap.id ℝ (E p)) 1
    (by simp [rectangularOperatorMatrix_id]) (by rw [sub_self]; exact Matrix.PosSemidef.zero)
    (by simp) (by exact_mod_cast hp) hb _ he
  intro θ hθ i
  rw [Matrix.one_mul]
  rcases min_choice (p : ℝ) ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)) with ha | ha
  · left
    rw [ha]
    have ht := (h θ hθ i).trace_nonneg
    simpa only [Matrix.trace_sub, sub_nonneg, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
      Fintype.card_fin] using ht
  · right
    exact ⟨c i, hc i, h θ hθ i, by rw [ha]⟩

end FederatedSample
end FormalDP
end
