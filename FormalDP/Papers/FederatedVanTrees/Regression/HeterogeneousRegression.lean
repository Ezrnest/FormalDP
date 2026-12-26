import FormalDP.Papers.FederatedVanTrees.Allocation.ConstantDesign
import FormalDP.Papers.FederatedVanTrees.Regression.GaussianRates

/-!
# Heterogeneous regression and singular site designs

Only the second moments within a given client are shared. Sample sizes,
noise scales, design subspaces and privacy parameters may all differ.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior
namespace FedGaussian
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ}
variable (P : (i : ι) → Fin (n i) → Measure (E p)) [∀ i j, IsProbabilityMeasure (P i j)]
    (hP : ∀ i j, MemLp id 2 (P i j))
    (S : ι → Matrix (Fin p) (Fin p) ℝ)
    (hS : ∀ i, (S i).PosSemidef) (hcov : ∀ i j, designMoment (P i j) = S i)
    {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (hρ : ∀ i, 0 ≤ ρ i)
local notation "Mat" => Matrix (Fin p) (Fin p) ℝ

include hcov in
omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem client_info (U : Set (E p)) (θ : E p) (i : ι) :
    (regressionSample P hP hσ U).info θ i = ((n i : ℝ) * (σ i)⁻¹^2) • S i := by
  simp only [regression_info, hcov, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

include hP hcov hσ hρ in
/-- IV.4, `prop:app-heterogeneous-linear-regression`, with the explicit
universal prior constant π² and the projection onto each design range. -/
theorem heterogeneous :
    (⨅ A : ι → Mat, ⨅ _ : ∀ i, A i ∈ spectralAllocations (informationProjection (hS i))
        ((Real.exp (2 * ρ i) - 1) * (n i : ℝ)),
      ENNReal.ofReal (Matrix.trace ((Real.pi^2 • (1 : Mat) +
        ∑ i, ((n i : ℝ) * (σ i)⁻¹^2) • (CFC.sqrt (S i) * A i * CFC.sqrt (S i)))⁻¹))) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ (cube p 1) (regressionLaw P σ) id := by
  have ha : (0 : ℝ) < 1 := one_pos
  letI := probability p ha
  let F := regressionSample P hP hσ (cube p 1)
  let c (i : ι) := (n i : ℝ) * (σ i)⁻¹^2
  have hj (θ) (i : ι) : F.info θ i = c i • S i := client_info P hP S hcov hσ _ θ i
  have hi (i : ι) : Integrable (fun θ => F.info θ i) (prior p 1) := by
    simp_rw [hj]
    exact integrable_const _
  let D := F.cosineProblem ha hρ hi
  refine le_trans ?_ (F.minimax ha hρ hi (Set.Subset.refl _) (ContinuousLinearMap.id ℝ (E p)))
  refine le_iInf fun B => le_iInf fun hb => ?_
  have hset := D.constant_design S hS c (fun i => by unfold c; positivity)
    (Filter.Eventually.of_forall hj)
  have hm := hset.subset (Set.mem_image_of_mem D.total (show B ∈ D.feasible from hb))
  obtain ⟨A,hA,hM⟩ := hm
  refine iInf₂_le_of_le A hA ?_
  have h0 : D.J₀ = Real.pi^2 • (1 : Mat) := by
    simpa [information] using F.cosine_prior_info ha hρ hi
  change _ ≤ ENNReal.ofReal (D.loss (rectangularOperatorMatrix (ContinuousLinearMap.id ℝ (E p))) B)
  rw [AllocationData.loss, rectangularOperatorMatrix_id, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, ← hM, h0]

/-- A design direction in the null space is invisible pointwise almost
surely, with no density assumption on the design. -/
theorem design_null (Q : Measure (E p)) (hQ : MemLp id 2 Q) (v : E p)
    (hv : designMoment Q *ᵥ WithLp.ofLp v = 0) : ∀ᵐ z ∂Q, ⟪z,v⟫ = 0 := by
  have he : designMoment Q = operatorMatrix p (secondMoment id hQ) := by
    ext i j
    rw [secondMoment_matrix_apply]
    rfl
  rw [he, operatorMatrix_mulVec] at hv
  have hz : secondMoment id hQ v = 0 := WithLp.ofLp_injective 2 (hv.trans (WithLp.ofLp_zero 2).symm)
  have he' := secondMoment_quadratic id hQ v
  rw [hz, inner_zero_right] at he'
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hQ.inner_const (𝕜 := ℝ) v).integrable_sq).mp he'.symm
  filter_upwards [ha] with z h
  exact sq_eq_zero_iff.mp h

include hσ in
omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem regressionLaw_probability (θ : E p) (i : ι) :
    IsProbabilityMeasure (regressionLaw P σ θ i) := by
  letI : ∀ j, IsProbabilityMeasure (gaussianRegressionLaw (P i j) (σ i) θ) :=
    fun j => gaussianRegressionLaw_probability (hσ i) (P i j) θ
  unfold regressionLaw
  infer_instance

include hP hcov in
omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [∀ i j, IsProbabilityMeasure (P i j)] in
theorem regressionLaw_null_at (σ : ι → ℝ) (θ v : E p) (i : ι)
    (hv : S i *ᵥ WithLp.ofLp v = 0) :
    regressionLaw P σ (θ + v) i = regressionLaw P σ θ i := by
  unfold regressionLaw
  apply congrArg Measure.pi
  funext j
  apply withDensity_congr_ae
  have he := design_null (P i j) (hP i j) v (by rw [hcov]; exact hv)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := gaussianLocationReference 1)).ae he]
    with z hz
  have hz' : linearRegressionPredictor z.1 v = 0 := by
    rw [← norm_eq_zero, linearRegressionPredictor_norm, hz, abs_zero]
  simp only [gaussianRegressionDensity, map_add, hz', add_zero]

include hP hcov in
omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [∀ i j, IsProbabilityMeasure (P i j)] in
/-- IV.4. The law of all samples is constant along every common null
direction. This holds before imposing any privacy constraint. -/
theorem regressionLaw_null (σ : ι → ℝ) (θ v : E p)
    (hv : ∀ i, S i *ᵥ WithLp.ofLp v = 0) :
    regressionLaw P σ (θ + v) = regressionLaw P σ θ := by
  funext i
  exact regressionLaw_null_at P hP S hcov σ θ v i (hv i)

include hP hcov in
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [∀ i j, IsProbabilityMeasure (P i j)] in
/-- Every public transcript kernel has exactly the same output law at
these parameters, including arbitrary adaptive private protocols. -/
theorem regression_transcript_null (σ : ι → ℝ) (θ v : E p)
    (hv : ∀ i, S i *ᵥ WithLp.ofLp v = 0)
    {Y : Type*} [MeasurableSpace Y]
    (K : Kernel ((i : ι) → Dataset (E p × E 1) (n i)) Y) :
    (Measure.pi (regressionLaw P σ (θ + v))).bind K =
      (Measure.pi (regressionLaw P σ θ)).bind K := by
  rw [regressionLaw_null P hP S hcov σ θ v hv]

include hcov in
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Fisher operator of any output annihilates the common null
space of the designs, pointwise and for all privacy budgets. -/
theorem regression_information_null (θ v : E p)
    (hv : ∀ i, S i *ᵥ WithLp.ofLp v = 0)
    {Y : Type*} [MeasurableSpace Y]
    (K : Kernel ((i : ι) → Dataset (E p × E 1) (n i)) Y) [IsMarkovKernel K] :
    let F := regressionSample P hP hσ (cube p 1)
    fisherInformation (kernelScore (F.input.score θ) K) v = 0 := by
  intro F
  have he : operatorMatrix p (fisherInformation (F.input.score θ)) = ∑ i, F.info θ i := by
    rw [FederatedSample.input, RegularExperiment.independent_fisher, map_sum]
    rfl
  have hz : fisherInformation (F.input.score θ) v = 0 := by
    apply (WithLp.ofLp_eq_zero 2).mp
    rw [← operatorMatrix_mulVec, he, Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro i _
    rw [show F.info θ i = _ from client_info P hP S hcov hσ (cube p 1) θ i,
      Matrix.smul_mulVec, hv, smul_zero]
  have hi := fisherInformation_positiveSemidefinite (kernelScore (F.input.score θ) K)
  apply (positiveSemidefinite_quadratic_zero_iff hi v).mp
  have hh := (kernelScore_fisher_le (F.input.score θ) K).2 v
  change 0 ≤ ⟪v, fisherInformation (F.input.score θ) v -
    fisherInformation (kernelScore (F.input.score θ) K) v⟫ at hh
  rw [hz, zero_sub, inner_neg_right, neg_nonneg] at hh
  exact le_antisymm hh (hi.2 v)


include hP hcov hσ in
/-- The nonidentifiable component produces a privacy-independent risk
floor. For a common null vector inside the cube we can use both signs. -/
theorem regression_null_risk (v : E p) (hv : ∀ i, S i *ᵥ WithLp.ofLp v = 0)
    (hc : v ∈ cube p 1) :
    ENNReal.ofReal (‖v‖^2) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ (cube p 1) (regressionLaw P σ) id := by
  have hn : -v ∈ cube p 1 := by
    intro i
    simpa using hc i
  have he : regressionLaw P σ v = regressionLaw P σ (-v) := by
    have h := regressionLaw_null P hP S hcov σ 0 v hv
    have h' := regressionLaw_null P hP S hcov σ 0 (-v) (by
      intro i
      rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hv, neg_zero])
    simpa using h.trans h'.symm
  letI := regressionLaw_probability P hσ v
  refine le_trans ?_ (federatedMinimaxRisk_two_point id hc hn he)
  rw [id_eq, id_eq, sub_neg_eq_add, ← two_smul ℝ v, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

include hP hcov hσ hρ in
/-- A direction invisible to all active designs cannot change
the transcript even when other sites would detect it in the raw data. -/
theorem private_regression_null {Y : Type*} [MeasurableSpace Y]
    (T : InteractiveEstimator (fun _ => E p × E 1) n ρ Y) (θ v : E p)
    (hv : ∀ i, 0 < n i → 0 < ρ i → S i *ᵥ WithLp.ofLp v = 0) :
    (Measure.pi (regressionLaw P σ (θ + v))).bind (T.protocol.releaseKernel T.rounds) =
      (Measure.pi (regressionLaw P σ θ)).bind (T.protocol.releaseKernel T.rounds) := by
  letI := regressionLaw_probability P hσ
  exact T.equal_release_of_product hρ _ _
    (fun i hn hr => regressionLaw_null_at P hP S hcov σ θ v i (hv i hn hr))

include hP hcov hσ hρ in
/-- Two antipodal parameters, any linear readout, and any domain
containing both parameters. Only the designs at active sites enter. -/
theorem regression_active_null_lower {d : ℕ} (L : E p →L[ℝ] E d) {U : Set (E p)}
    (v : E p) (hv : ∀ i, 0 < n i → 0 < ρ i → S i *ᵥ WithLp.ofLp v = 0)
    (h₁ : v ∈ U) (h₂ : -v ∈ U) :
    ENNReal.ofReal (‖L v‖^2) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ U (regressionLaw P σ) L := by
  letI := regressionLaw_probability P hσ
  have he (T : InteractiveEstimator (fun _ => E p × E 1) n ρ (E d)) :=
    (private_regression_null P hP S hcov hσ hρ T 0 v hv).trans
      (private_regression_null P hP S hcov hσ hρ T 0 (-v) (by
        intro i hn hr
        rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hv i hn hr, neg_zero])).symm
  simp only [zero_add] at he
  refine le_trans ?_ (federatedMinimaxRisk_two_point_of_transcript L h₁ h₂ he)
  rw [map_neg, sub_neg_eq_add, ← two_smul ℝ (L v), norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end FedGaussian
end FormalDP
end
