import FormalDP.Papers.PreciseEfficiency.Contraction.Transition.Information
import FormalDP.Statistics.Models.Categorical.Regularity
import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.Configuration
import FormalDP.Statistics.DQM.Basic

/-!
# Papers / PreciseEfficiency / Contraction / Transition / GaussianRepresentation

A single Gaussian statistic realizes the finite-alphabet Gram comparison in the transition regime.
-/

section

/-! One-statistic Gaussian representation of finite-alphabet transition information. -/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace Matrix.Norms.Elementwise
namespace FormalDP
variable {d : ℕ}

/-- A feasible anchored Gram is realized by a globally bounded linear categorical statistic. -/
theorem categoricalGram_exists_linearStatistic {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) :
    ∃ U : E d →L[ℝ] E d, DiameterLE (fun a => U (categoricalIndicatorVector a)) 1 ∧
      operatorMatrix d (gram U) = J := by
  obtain ⟨φ, h0, hφ, hgram⟩ := categoricalGram_exists_realization hJ
  let U : E d →L[ℝ] E d :=
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ (fun i => φ (some i))).toContinuousLinearMap
  have hu (i : Fin d) : U (EuclideanSpace.basisFun (Fin d) ℝ i) = φ (some i) := by
    exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr_basis ℝ _ i
  have he (a : Option (Fin d)) : U (categoricalIndicatorVector a) = φ a := by
    cases a with
    | none =>
      have hz : (categoricalIndicatorVector none : E d) = 0 := by ext i; simp [categoricalIndicatorVector, categoricalIndicator]
      rw [hz, map_zero, h0]
    | some i =>
      have hb : categoricalIndicatorVector (some i) = EuclideanSpace.basisFun (Fin d) ℝ i := by
        ext j
        simp [categoricalIndicatorVector, categoricalIndicator, EuclideanSpace.basisFun_apply, eq_comm]
      rw [hb, hu]
  refine ⟨U, ?_, ?_⟩
  · intro a b
    simpa only [he] using hφ a b
  · rw [← hgram]
    ext i j
    rw [operatorMatrix_apply, gram_inner, hu, hu]
    simp only [h0, sub_zero]
    rfl

/-- Every feasible Gram has one actual diameter-one statistic realizing all positive-noise
Gaussian information formulas at every interior parameter. Singular Grams are included. -/
theorem categoricalGram_exists_gaussianStatistic {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) :
    ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d), ∀ q : CategoricalParameter d,
      ∀ lam : ℝ, 0 < lam →
        categoricalTransitionInformation q.val lam J =
          (statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
            (statisticCovarianceMatrix Φ (categoricalLaw q) + (2 * lam)⁻¹ • 1)⁻¹ *
              statisticScoreMatrix (categoricalProbabilityScore q) Φ := by
  obtain ⟨U, hU, hGram⟩ := categoricalGram_exists_linearStatistic hJ
  refine ⟨categoricalLinearStatistic U hU, ?_⟩
  intro q lam hlam
  rw [categoricalLinearStatistic_covariance, categoricalLinearStatistic_scoreMatrix]
  have hw := covariance_woodbury_information (categoricalCovariance q.val)
    (categoricalCovariance_posDef q.val q.property.1 q.property.2) (operatorMatrix d U)
    (show 0 < (2 * lam)⁻¹ by positivity)
  rw [categoricalCovariance_inv q.val (fun i => (q.property.1 i).ne')
    (sub_pos.mpr q.property.2).ne', inv_inv] at hw
  rw [operatorMatrix_gram] at hGram
  rw [hGram] at hw
  exact hw

/-- The very same statistic also realizes the information after any submodel congruence. -/
theorem categoricalGram_exists_gaussianStatistic_submodel {r : ℕ}
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : J ∈ categoricalGramRegion d) :
    ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d), ∀ q : CategoricalParameter d,
      ∀ lam : ℝ, 0 < lam → ∀ D : Matrix (Fin d) (Fin r) ℝ,
        categoricalSubmodelInformation q.val lam J D =
          (statisticScoreMatrix (categoricalProbabilityScore q) Φ * D).transpose *
            (statisticCovarianceMatrix Φ (categoricalLaw q) + (2 * lam)⁻¹ • 1)⁻¹ *
              (statisticScoreMatrix (categoricalProbabilityScore q) Φ * D) := by
  obtain ⟨Φ, hΦ⟩ := categoricalGram_exists_gaussianStatistic hJ
  refine ⟨Φ, ?_⟩
  intro q lam hlam D
  rw [categoricalSubmodelInformation, hΦ q lam hlam, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Uniform actual-output contraction with a single diameter-one statistic furnishing
both the derivative and covariance in the Gaussian information bound. -/
theorem categoricalCountOutput_gaussian_contraction {Y : Type*} [MeasurableSpace Y]
    (K : Set (CategoricalParameter d)) (hK : IsCompact K) (ρ : ℕ → ℝ)
    (hρ : Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0))) {lam : ℝ}
    (hlam : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ q ∈ K, ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d),
        ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
          (statisticCovarianceMatrix Φ (categoricalLaw q) + (2 * ((n : ℝ) * ρ n))⁻¹ • 1)⁻¹ *
            statisticScoreMatrix (categoricalProbabilityScore q) Φ + ε • 1 -
              (n : ℝ)⁻¹ • operatorMatrix d (fisherInformation (M.categoricalCountOutput.score q))).PosSemidef := by
  intro ε hε
  obtain ⟨N, hN⟩ := categoricalCountOutput_transition_contraction (Y := Y) K hK ρ hρ hlam ε hε
  have hp : ∀ᶠ n in Filter.atTop, 0 < ρ n := hρ.eventually self_mem_nhdsWithin
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1, hp] with n hn hn1 hp
  intro M hM q hq
  obtain ⟨J, hJ, h⟩ := hN n hn M hM q hq
  obtain ⟨Φ, hΦ⟩ := categoricalGram_exists_gaussianStatistic hJ
  refine ⟨Φ, ?_⟩
  have ht : 0 < (n : ℝ) * ρ n := mul_pos (by exact_mod_cast (show 0 < n by omega)) hp
  rw [← hΦ q ((n : ℝ) * ρ n) ht]
  exact h

end FormalDP
end

end

section

/-! Actual finite-alphabet submodel contraction, for `cor:trans-fin-alphabet-gauss`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise
namespace FormalDP
variable {d r : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- The reparameterized output remains exactly the original mechanism applied to iid data. -/
theorem Mechanism.categoricalSubmodel_law {n : ℕ}
    (M : Mechanism (Option (Fin d)) Y n)
    {U : Set (E r)} (hU : IsOpen U) (f : E r → E d)
    (hf : Set.MapsTo f U (openCategoricalSimplex d))
    (D : U → E r →L[ℝ] E d) (hD : ∀ θ : U, HasFDerivAt f (D θ) θ.val) (θ : U) :
    (((iidLaw (Measure.count : Measure (Option (Fin d))) n).toFinite ⊗ₘ
      M.symmetrize.kernel).map Prod.snd).withDensity
        (fun y => ((M.categoricalCountOutput.submodel f hf D hD hU).density θ.val y : ENNReal)) =
      M.kernel ∘ₘ iidLaw (categoricalLaw ⟨f θ.val, hf θ.property⟩) n :=
  M.categoricalCountOutput_law ⟨f θ.val, hf θ.property⟩

/-- The actual reparameterized mechanism output satisfies a mechanism-uniform transition
bound whenever the cell parameters stay in an interior compact set and derivatives are bounded. -/
theorem categoricalSubmodel_transition_contraction
    {U : Set (E r)} (hU : IsOpen U) (f : E r → E d)
    (hf : Set.MapsTo f U (openCategoricalSimplex d))
    (D : U → E r →L[ℝ] E d) (hD : ∀ θ : U, HasFDerivAt f (D θ) θ.val)
    (A : Set U) (K : Set (CategoricalParameter d)) (hK : IsCompact K)
    (hAK : ∀ θ ∈ A, (⟨f θ.val, hf θ.property⟩ : CategoricalParameter d) ∈ K)
    (B : ℝ) (hB : ∀ θ ∈ A, ‖D θ‖ ≤ B) (ρ : ℕ → ℝ)
    (hρ : Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0))) {lam : ℝ}
    (hlam : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ θ ∈ A, ∃ J ∈ categoricalGramRegion d,
        (categoricalSubmodelInformation (f θ.val) ((n : ℝ) * ρ n) J (rectangularOperatorMatrix (D θ)) +
          ε • 1 - (n : ℝ)⁻¹ • operatorMatrix r (fisherInformation
            ((M.categoricalCountOutput.submodel f hf D hD hU).score θ))).PosSemidef := by
  intro ε hε
  let C := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let η := ε / C ^ 2
  have hη : 0 < η := div_pos hε (sq_pos_of_pos hC)
  obtain ⟨N, hN⟩ := categoricalCountOutput_transition_contraction (Y := Y) K hK ρ hρ hlam η hη
  refine ⟨N, ?_⟩
  intro n hn M hM θ hθ
  obtain ⟨J, hJ, hj⟩ := hN n hn M hM ⟨f θ.val, hf θ.property⟩ (hAK θ hθ)
  refine ⟨J, hJ, ?_⟩
  have hnD : ‖D θ‖ ≤ C := (hB θ hθ).trans (by dsimp [C]; linarith [le_abs_self B])
  have hb : η * ‖D θ‖ ^ 2 ≤ ε := by
    have hsq : ‖D θ‖ ^ 2 ≤ C ^ 2 := by nlinarith [norm_nonneg (D θ)]
    calc
      η * ‖D θ‖ ^ 2 ≤ η * C ^ 2 := mul_le_mul_of_nonneg_left hsq hη.le
      _ = ε := div_mul_cancel₀ ε (ne_of_gt (sq_pos_of_pos hC))
  have he := rectangular_identity_error (D θ) hη.le hb
  have hc := hj.conjTranspose_mul_mul_same (rectangularOperatorMatrix (D θ))
  have h := hc.add he
  rw [DQMDensityModel.submodel_fisher, operatorMatrix_rectangular_congruence]
  convert! h using 1
  simp only [categoricalSubmodelInformation, categoricalTransitionInformation,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  abel

/-- `cor:trans-fin-alphabet-gauss`: one bounded statistic supplies the Gaussian bound
for actual submodel output information, uniformly over parameters and private mechanisms. -/
theorem categoricalSubmodel_gaussian_contraction
    {U : Set (E r)} (hU : IsOpen U) (f : E r → E d)
    (hf : Set.MapsTo f U (openCategoricalSimplex d))
    (D : U → E r →L[ℝ] E d) (hD : ∀ θ : U, HasFDerivAt f (D θ) θ.val)
    (A : Set U) (K : Set (CategoricalParameter d)) (hK : IsCompact K)
    (hAK : ∀ θ ∈ A, (⟨f θ.val, hf θ.property⟩ : CategoricalParameter d) ∈ K)
    (B : ℝ) (hB : ∀ θ ∈ A, ‖D θ‖ ≤ B) (ρ : ℕ → ℝ)
    (hρ : Filter.Tendsto ρ Filter.atTop (nhdsWithin 0 (Set.Ioi 0))) {lam : ℝ}
    (hlam : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ρ n) Filter.atTop (nhds lam)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ M : Mechanism (Option (Fin d)) Y n, IsZCDP M (ρ n) →
      ∀ θ ∈ A, ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d),
        let q : CategoricalParameter d := ⟨f θ.val, hf θ.property⟩
        let G := statisticScoreMatrix (categoricalProbabilityScore q) Φ * rectangularOperatorMatrix (D θ)
        (G.transpose * (statisticCovarianceMatrix Φ (categoricalLaw q) +
          (2 * ((n : ℝ) * ρ n))⁻¹ • 1)⁻¹ * G + ε • 1 -
            (n : ℝ)⁻¹ • operatorMatrix r (fisherInformation
              ((M.categoricalCountOutput.submodel f hf D hD hU).score θ))).PosSemidef := by
  intro ε hε
  obtain ⟨N, hN⟩ := categoricalSubmodel_transition_contraction (Y := Y)
    hU f hf D hD A K hK hAK B hB ρ hρ hlam ε hε
  have hp : ∀ᶠ n in Filter.atTop, 0 < ρ n := hρ.eventually self_mem_nhdsWithin
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1, hp] with n hn hn1 hp
  intro M hM θ hθ
  obtain ⟨J, hJ, hj⟩ := hN n hn M hM θ hθ
  obtain ⟨Φ, hΦ⟩ := categoricalGram_exists_gaussianStatistic_submodel (r := r) hJ
  refine ⟨Φ, ?_⟩
  dsimp only
  have ht : 0 < (n : ℝ) * ρ n := mul_pos (by exact_mod_cast (show 0 < n by omega)) hp
  rw [← hΦ ⟨f θ.val, hf θ.property⟩ ((n : ℝ) * ρ n) ht]
  exact hj

end FormalDP
end

end
