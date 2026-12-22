import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.CenteredGram

/-! # Actual finite-alphabet scores and centered configuration matrices -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace Matrix
namespace FormalDP
variable {m p d : ℕ} (μ : Measure (Fin m)) [IsProbabilityMeasure μ]

/-- Cell probabilities of the actual observation law. -/
def finiteAlphabetProbability (i : Fin m) : ℝ := μ.real {i}

/-- Rows π_i s(i), exactly the B matrix in the manuscript. -/
def finiteAlphabetScoreMatrix (s : Score μ p) : Matrix (Fin m) (Fin p) ℝ :=
  fun i j => finiteAlphabetProbability μ i * s.toFun i j

/-- Rows of a finite configuration in Euclidean coordinates. -/
def finiteAlphabetConfigurationMatrix (v : Fin m → E d) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => v i j

omit [IsProbabilityMeasure μ] in
theorem finiteAlphabetProbability_nonneg (i : Fin m) : 0 ≤ finiteAlphabetProbability μ i :=
  measureReal_nonneg

theorem finiteAlphabet_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (v : Fin m → H) : ∫ i, v i ∂μ = ∑ i, finiteAlphabetProbability μ i • v i := by
  exact integral_fintype Integrable.of_finite

theorem finiteAlphabetProbability_sum : ∑ i, finiteAlphabetProbability μ i = 1 := by
  have hh := finiteAlphabet_integral μ (fun _ : Fin m => (1 : ℝ))
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] using hh.symm

theorem finiteAlphabetConfigurationMatrix_gram (v : Fin m → E d) :
    finiteAlphabetConfigurationMatrix v * (finiteAlphabetConfigurationMatrix v).transpose = Matrix.gram ℝ v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, finiteAlphabetConfigurationMatrix, Matrix.gram_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The abstract score operator is exactly FᵀB, with no change of model. -/
theorem finiteAlphabet_statisticScoreMatrix (s : Score μ p) (Φ : UnitDiameterStatistic (Fin m) (E d)) :
    statisticScoreMatrix s Φ = (finiteAlphabetConfigurationMatrix Φ.toFun).transpose * finiteAlphabetScoreMatrix μ s := by
  ext i j
  simp only [statisticScoreMatrix, LinearMap.toMatrix_apply]
  change ((scoreOperator s Φ.toFun (Φ.memLp μ 2)) (EuclideanSpace.basisFun (Fin p) ℝ j)) i = _
  rw [scoreOperator_apply, finiteAlphabet_integral]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
    Matrix.mul_apply, Matrix.transpose_apply, finiteAlphabetConfigurationMatrix, finiteAlphabetScoreMatrix]
  apply Finset.sum_congr rfl
  intro k _
  ring


/-- The information Gram is the manuscript matrix Bᵀ G B. -/
theorem finiteAlphabet_statisticGram (s : Score μ p) (Φ : UnitDiameterStatistic (Fin m) (E d)) :
    operatorMatrix p (gram (scoreOperator s Φ.toFun (Φ.memLp μ 2))) =
      (finiteAlphabetScoreMatrix μ s).transpose * Matrix.gram ℝ Φ.toFun * finiteAlphabetScoreMatrix μ s := by
  rw [← statisticScoreMatrix_gram, Matrix.conjTranspose_eq_transpose_of_trivial,
    finiteAlphabet_statisticScoreMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (finiteAlphabetScoreMatrix μ s).transpose,
    finiteAlphabetConfigurationMatrix_gram]

/-- Centering does not change information and supplies the exact probability constraint. -/
theorem finiteAlphabet_centered_statistic (s : Score μ p) (Φ : UnitDiameterStatistic (Fin m) (E d)) :
    ∃ Ψ : UnitDiameterStatistic (Fin m) (E d),
      (∑ i, finiteAlphabetProbability μ i • Ψ.toFun i) = 0 ∧
      statisticScoreMatrix s Ψ = statisticScoreMatrix s Φ := by
  let Ψ := Φ.translate (-(∫ i, Φ.toFun i ∂μ))
  refine ⟨Ψ, ?_, statisticScoreMatrix_translate s Φ _⟩
  rw [← finiteAlphabet_integral]
  convert! centeredStatistic_integral (μ := μ) Φ using 1


/-- Categorical covariance Vπ = diag(π) − ππᵀ in the full alphabet coordinates. -/
def finiteAlphabetCovariance : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (finiteAlphabetProbability μ) - Matrix.vecMulVec (finiteAlphabetProbability μ) (finiteAlphabetProbability μ)

omit [IsProbabilityMeasure μ] in
/-- The probability-weighted column mean of F. -/
theorem finiteAlphabetConfigurationMatrix_mean (v : Fin m → E d) :
    (finiteAlphabetConfigurationMatrix v).transpose *ᵥ finiteAlphabetProbability μ =
      (∑ i, finiteAlphabetProbability μ i • v i).ofLp := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, finiteAlphabetConfigurationMatrix,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The covariance of a centered statistic is Fᵀ Vπ F. -/
theorem finiteAlphabet_statisticCovariance_centered (Φ : UnitDiameterStatistic (Fin m) (E d))
    (hc : ∑ i, finiteAlphabetProbability μ i • Φ.toFun i = 0) :
    statisticCovarianceMatrix Φ μ = (finiteAlphabetConfigurationMatrix Φ.toFun).transpose *
      finiteAlphabetCovariance μ * finiteAlphabetConfigurationMatrix Φ.toFun := by
  have hm : (∫ i, Φ.toFun i ∂μ) = 0 := by rw [finiteAlphabet_integral, hc]
  have hv : (finiteAlphabetConfigurationMatrix Φ.toFun).transpose *ᵥ finiteAlphabetProbability μ = 0 := by
    rw [finiteAlphabetConfigurationMatrix_mean, hc]
    rfl
  rw [finiteAlphabetCovariance, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_vecMulVec, hv, Matrix.zero_vecMulVec, Matrix.zero_mul, sub_zero]
  ext i j
  rw [statisticCovarianceMatrix_apply, finiteAlphabet_integral]
  simp only [centeredStatistic, hm, sub_zero, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, finiteAlphabetConfigurationMatrix]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.diagonal]
  ring


/-- Full-alphabet categorical covariance is PSD, including zero-probability cells. -/
theorem finiteAlphabetCovariance_posSemidef : (finiteAlphabetCovariance μ).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    by_cases hij : i = j <;> simp [finiteAlphabetCovariance, Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.vecMulVec_apply,
      mul_comm, eq_comm, hij]
  · intro x
    let π := finiteAlphabetProbability μ
    let c := ∑ i, π i*x i
    have hnon : 0 ≤ ∑ i, π i*(x i-c)^2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (finiteAlphabetProbability_nonneg μ i) (sq_nonneg _))
    have he : (∑ i, π i*(x i-c)^2) = (∑ i, π i*(x i)^2)-c^2 := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [show ∀ i, π i*(2*x i*c) = (π i*x i)*(2*c) by intro i; ring,
        ← Finset.sum_mul]
      rw [show ∑ i, π i = 1 from finiteAlphabetProbability_sum μ]
      dsimp [c]
      ring
    rw [he] at hnon
    convert! hnon using 1
    simp only [finiteAlphabetCovariance, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_sub, star_trivial, dotProduct_smul]
    dsimp [π, c]
    simp only [dotProduct]
    simp only [Matrix.mulVec_diagonal]
    have hs : (∑ i, x i*finiteAlphabetProbability μ i) = ∑ i, finiteAlphabetProbability μ i*x i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs, pow_two]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

end FormalDP
