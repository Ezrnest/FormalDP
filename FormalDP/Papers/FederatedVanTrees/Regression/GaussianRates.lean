import FormalDP.PrivateStatistics.FederatedTesting
import FormalDP.Statistics.Models.GaussianExperiment
import FormalDP.Papers.FederatedVanTrees.BayesianRisk.Rates

/-!
# Gaussian mean and linear regression on the unit cube

The observation law in the minimax problem is the original Gaussian law.
The lower bound for regression uses just the upper design inequality.
All clients may have different sample counts and budgets.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Elementwise
namespace FormalDP
open scoped AllocationData
open CosinePrior FedRate
namespace FedGaussian
variable {p : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ι → ℕ} {ρ : ι → ℝ}

/-- Gaussian mean lower bound on an arbitrary cube centered at zero. -/
theorem mean_cube {a : ℝ} (ha : 0 < a) {σ C : ℝ} (n : ι → ℕ) (hp : 0 < p) (hσ : 0 < σ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    ENNReal.ofReal (capped (p * a^2) (σ^2) (∑ i, precision p (n i) (ρ i)) /
      (Real.pi^2 + factor C)) ≤
      federatedMinimaxRisk (X := fun _ => E p) n ρ (cube p a)
        (fun θ i => Measure.pi (fun _ : Fin (n i) => gaussianLocationLaw θ σ)) id := by
  let F : FederatedSample (cube p a) (fun _ : ι => E p) n :=
    fun _ _ => RegularExperiment.gaussianLocation hσ _
  have h (θ : E p) (_ : θ ∈ cube p a) (i : ι) :
      ((1 * (σ^2)⁻¹ * (n i : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) - F.info θ i).PosSemidef := by
    rw [FederatedSample.info_eq_sum]
    simp only [F, RegularExperiment.gaussianLocation_fisher, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_mul, inv_pow]
    rw [mul_comm, sub_self]
    exact Matrix.PosSemidef.zero
  have H := F.isotropic_rate hp ha (pow_pos hσ 2) zero_le_one
    hρ hC (Set.Subset.refl _) h
  simp only [one_mul] at H
  exact H

/-- IV.1, `prop:app-gaussian-mean`. -/
theorem mean {σ C : ℝ} (n : ι → ℕ) (hp : 0 < p) (hσ : 0 < σ)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C) :
    ENNReal.ofReal (capped p (σ^2) (∑ i, precision p (n i) (ρ i)) /
      (Real.pi^2 + factor C)) ≤
      federatedMinimaxRisk (X := fun _ => E p) n ρ (cube p 1)
        (fun θ i => Measure.pi (fun _ : Fin (n i) => gaussianLocationLaw θ σ)) id := by
  simpa only [one_pow, mul_one] using mean_cube (by norm_num : (0:ℝ) < 1) n hp hσ hρ hC

variable (P : (i : ι) → Fin (n i) → Measure (E p)) [∀ i j, IsProbabilityMeasure (P i j)]
    (hP : ∀ i j, MemLp id 2 (P i j))

/-- The data law at each client, before any private protocol is run. -/
def regressionLaw (σ : ι → ℝ) (θ : E p) (i : ι) :
    Measure (Dataset (E p × E 1) (n i)) :=
  Measure.pi (fun j => gaussianRegressionLaw (P i j) (σ i) θ)

def regressionSample {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (U : Set (E p)) :
    FederatedSample U (fun _ : ι => E p × E 1) n :=
  fun i j => RegularExperiment.gaussianRegression (hσ i) (P i j) (hP i j) U

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem regression_info {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (U : Set (E p))
    (θ : E p) (i : ι) :
    (regressionSample P hP hσ U).info θ i =
      ∑ j, (σ i)⁻¹^2 • designMoment (P i j) := by
  simp only [FederatedSample.info_eq_sum, regressionSample, RegularExperiment.gaussianRegression_fisher]

include hP in
/-- Linear regression lower bound on an arbitrary cube centered at zero. -/
theorem regression_cube {a : ℝ} (ha : 0 < a) {σ c C : ℝ} (hp : 0 < p) (hσ : 0 < σ) (hc : 0 ≤ c)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (hcov : ∀ i j, (c • (1 : Matrix (Fin p) (Fin p) ℝ) - designMoment (P i j)).PosSemidef) :
    ENNReal.ofReal (capped (p * a^2) (σ^2) (∑ i, precision p (n i) (ρ i)) /
      (Real.pi^2 + c * factor C)) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ (cube p a)
        (regressionLaw P (fun _ => σ)) id := by
  let F := regressionSample P hP (fun _ => hσ) (cube p a)
  have h (θ : E p) (_ : θ ∈ cube p a) (i : ι) :
      ((c * (σ^2)⁻¹ * (n i : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) - F.info θ i).PosSemidef := by
    have hu := Matrix.posSemidef_sum Finset.univ fun j _ =>
      (hcov i j).smul (sq_nonneg σ⁻¹)
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hu
    unfold F
    rw [regression_info, ← inv_pow, show c * σ⁻¹^2 * (n i : ℝ) = n i * (σ⁻¹^2 * c) by ring]
    exact hu
  exact F.isotropic_rate hp ha (pow_pos hσ 2) hc hρ hC (Set.Subset.refl _) h

include hP in
/-- IV.2, `prop:app-homogeneous-linear-regression`. The bound holds
without requiring a positive lower eigenvalue of any design moment. -/
theorem regression {σ c C : ℝ} (hp : 0 < p) (hσ : 0 < σ) (hc : 0 ≤ c)
    (hρ : ∀ i, 0 ≤ ρ i) (hC : ∀ i, ρ i ≤ C)
    (hcov : ∀ i j, (c • (1 : Matrix (Fin p) (Fin p) ℝ) - designMoment (P i j)).PosSemidef) :
    ENNReal.ofReal (capped p (σ^2) (∑ i, precision p (n i) (ρ i)) /
      (Real.pi^2 + c * factor C)) ≤
      federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ (cube p 1)
        (regressionLaw P (fun _ => σ)) id := by
  simpa only [one_pow, mul_one] using regression_cube P hP (by norm_num : (0:ℝ) < 1) hp hσ hc hρ hC hcov

/-- The parameter set in IV.1 matters. For an unrestricted location
parameter in positive dimension, finite samples and finite privacy
budgets give infinite uniform squared risk. -/
theorem mean_unbounded (n : ι → ℕ) (hp : 0 < p) (σ : ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    federatedMinimaxRisk (X := fun _ => E p) n ρ Set.univ
      (fun θ i => Measure.pi (fun _ : Fin (n i) => gaussianLocationLaw θ σ)) id = ∞ := by
  letI : NeZero p := ⟨hp.ne'⟩
  apply federatedMinimaxRisk_unbounded n _ hρ
  simpa only [Set.image_id] using NormedSpace.unbounded_univ ℝ (E p)

/-- The same distinction applies to the regression parameter, with
no requirement on the design moment matrices. -/
theorem regression_unbounded (hp : 0 < p) (σ : ι → ℝ)
    (hσ : ∀ i, 0 < σ i) (hρ : ∀ i, 0 ≤ ρ i) :
    federatedMinimaxRisk (X := fun _ => E p × E 1) n ρ Set.univ (regressionLaw P σ) id = ∞ := by
  letI : NeZero p := ⟨hp.ne'⟩
  letI prob (θ : E p) (i : ι) : IsProbabilityMeasure (regressionLaw P σ θ i) := by
    letI h (j : Fin (n i)) := gaussianRegressionLaw_probability (hσ i) (P i j) θ
    unfold regressionLaw
    infer_instance
  apply federatedMinimaxRisk_unbounded n _ hρ
  simpa only [Set.image_id] using NormedSpace.unbounded_univ ℝ (E p)

section Endpoints
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : E p → (i : ι) → Measure (Dataset (X i) (n i))) [∀ θ i, IsProbabilityMeasure (μ θ i)]
    {a : ℝ} (ha : 0 ≤ a) (hρ : ∀ i, 0 ≤ ρ i)
private def corner (p : ℕ) (a : ℝ) : E p := WithLp.toLp 2 (fun _ => a)

include ha in
private theorem corner_mem (p : ℕ) : corner p a ∈ cube p a ∧ ‖corner p a‖^2 = p * a^2 := by
  constructor
  · intro j
    exact (abs_of_nonneg ha).le
  · simp [EuclideanSpace.real_norm_sq_eq,corner]

private theorem neg_mem {θ : E p} (hθ : θ ∈ cube p a) : -θ ∈ cube p a := by
  intro j
  simpa using hθ j

include ha hρ

/-- A second lower bound that remains positive on any nontrivial
cube as the noise scale decreases, uniformly over all data laws. -/
theorem cube_testing :
    ENNReal.ofReal (p * a^2) * testingMass (∑ i, n i * Real.sqrt (ρ i)) / 2 ≤
      federatedMinimaxRisk n ρ (cube p a) μ id := by
  obtain ⟨hx,he⟩ := corner_mem ha p
  have ht := federatedMinimaxRisk_testing (μ := μ) n id hρ hx (neg_mem hx)
  simp only [id_eq,sub_neg_eq_add,← two_smul ℝ (corner p a),norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    show (2 * ‖corner p a‖)^2 / 4 = ‖corner p a‖^2 by ring,he] at ht
  exact ht

/-- The direct two-corner bound applies to all sampling laws and agrees
with the exact minimax value when every active site has budget zero. -/
theorem cube_testing_exp :
    ENNReal.ofReal (p * a^2 * Real.exp (-((∑ i, n i * Real.sqrt (ρ i))^2))) ≤
      federatedMinimaxRisk n ρ (cube p a) μ id := by
  obtain ⟨hx,he⟩ := corner_mem ha p
  have ht := federatedMinimaxRisk_testing_exp (μ := μ) n id hρ hx (neg_mem hx)
  simp only [id_eq,sub_neg_eq_add,← two_smul ℝ (corner p a),norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    show (2 * ‖corner p a‖)^2 / 4 = ‖corner p a‖^2 by ring,he] at ht
  exact ht

/-- Exact minimax risk of the cube when every client has zero budget or
no records. A constant readout works even when p or the radius is zero. -/
theorem cube_zero (hz : ∀ i, n i = 0 ∨ ρ i = 0) :
    federatedMinimaxRisk n ρ (cube p a) μ id = ENNReal.ofReal (p * a^2) := by
  rw [federatedMinimaxRisk_symmetric_zero n id hρ hz (fun θ hθ => ⟨-θ,neg_mem hθ,rfl⟩)]
  obtain ⟨hx,he⟩ := corner_mem ha p
  refine le_antisymm (iSup₂_le fun θ hθ => ENNReal.ofReal_le_ofReal (norm_sq_le p a hθ))
    (le_iSup₂_of_le _ hx ?_)
  exact (congrArg ENNReal.ofReal he.symm).le

end Endpoints

end FedGaussian
end FormalDP
end
