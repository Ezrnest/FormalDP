import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.Configuration
import FormalDP.LinearAlgebra.InverseGeometry
import FormalDP.Papers.PreciseEfficiency.Geometry.MatrixInformation

/-!
# Papers / PreciseEfficiency / Reductions / FiniteAlphabet / EuclideanLoss

Explicit categorical Gram matrices give optimal configurations for Euclidean loss.
-/

section

/-! Exact optimal categorical Gram and privacy constant for full-probability
squared loss. Manuscript: `prop:categorical-prob`. -/
noncomputable section
open MeasureTheory
open scoped Matrix
namespace FormalDP
variable {d : ℕ}

/-- Explicit inverse of the baseline-coordinate full-probability loss weight. -/
theorem categoricalFullProbabilityWeight_inv (d : ℕ) :
    (categoricalFullProbabilityWeight d)⁻¹ =
      1 - ((d : ℝ) + 1)⁻¹ • Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
  apply Matrix.inv_eq_right_inv
  simp only [categoricalFullProbabilityWeight, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    dotProduct, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have he : ((d : ℝ) + 1)⁻¹ + ((d : ℝ) + 1)⁻¹ * (d : ℝ) = 1 := by
    field_simp
    ring
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.smul_apply, mul_one]
  linear_combination -he

/-- Restoring the baseline coordinate turns the inverse probability weight into
orthogonal projection onto the full zero-sum tangent space. -/
theorem categoricalBaselineMatrix_fullWeight_inv (d : ℕ) :
    categoricalBaselineMatrix d * (categoricalFullProbabilityWeight d)⁻¹ *
      (categoricalBaselineMatrix d).transpose =
    1 - ((d : ℝ) + 1)⁻¹ • Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
  rw [categoricalFullProbabilityWeight_inv]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, categoricalBaselineMatrix,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
      Finset.sum_sub_distrib]
  all_goals field_simp; ring

/-- Sum of the pairwise Gram constraints, with zero diagonal distances retained. -/
theorem categoricalGram_pairwise_trace_bound {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) :
    2 * (d : ℝ) * Matrix.trace J - 2 * (∑ i, ∑ j, J i j) ≤ (d : ℝ)^2 - d := by
  have hp : ∀ i j : Fin d, J i i + J j j - 2 * J i j ≤ 1 - (if i = j then 1 else 0 : ℝ) := by
    intro i j
    by_cases he : i = j
    · subst j; simp; ring_nf; rfl
    · simpa [he] using hJ.2.2 i j
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hp i j))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum] at hh
  change 2 * (d : ℝ) * (∑ i, J i i) - 2 * (∑ i, ∑ j, J i j) ≤ _
  nlinarith

/-- Every feasible Gram satisfies the supporting trace constraint for the regular simplex. -/
theorem categoricalGram_fullWeight_trace_bound {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) :
    Matrix.trace ((categoricalFullProbabilityWeight d)⁻¹ * J) ≤ (d : ℝ) / 2 := by
  have hp := categoricalGram_pairwise_trace_bound hJ
  have hd : Matrix.trace J ≤ (d : ℝ) := by
    simpa [Matrix.trace, Matrix.diag_apply] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hJ.2.1 i)
  have ho : Matrix.trace (Matrix.vecMulVec (fun _ : Fin d => (1 : ℝ)) (fun _ => 1) * J) =
      ∑ i, ∑ j, J i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul]
    exact Finset.sum_comm
  rw [categoricalFullProbabilityWeight_inv, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, ho, smul_eq_mul]
  have hpos : 0 < (d : ℝ) + 1 := by positivity
  have he : ((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1) = 1 := inv_mul_cancel₀ hpos.ne'
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [sub_mul, mul_right_comm ((d : ℝ) + 1)⁻¹ _ ((d : ℝ) + 1), he, one_mul]
  nlinarith

/-- The anchored regular-simplex configuration Gram. -/
def categoricalSimplexGram (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • categoricalFullProbabilityWeight d

/-- The regular simplex remains nonsingular in all parameter dimensions. -/
theorem categoricalSimplexGram_posDef (d : ℕ) : (categoricalSimplexGram d).PosDef :=
  (categoricalFullProbabilityWeight_posDef d).smul (by norm_num)

/-- The regular simplex saturates every distinct-observation diameter constraint. -/
theorem categoricalSimplexGram_mem (d : ℕ) : categoricalSimplexGram d ∈ categoricalGramRegion d := by
  refine ⟨(categoricalSimplexGram_posDef d).posSemidef, ?_, ?_⟩
  · intro i
    norm_num [categoricalSimplexGram, categoricalFullProbabilityWeight, Matrix.vecMulVec_apply]
  · intro i j
    by_cases he : i = j
    · subst j
      norm_num [categoricalSimplexGram, categoricalFullProbabilityWeight, Matrix.vecMulVec_apply]
    · norm_num [categoricalSimplexGram, categoricalFullProbabilityWeight, Matrix.vecMulVec_apply, he]

/-- Explicit inverse of the attaining Gram, used in both the upper and lower bounds. -/
theorem categoricalSimplexGram_inv (d : ℕ) :
    (categoricalSimplexGram d)⁻¹ = (2 : ℝ) • (categoricalFullProbabilityWeight d)⁻¹ := by
  letI := (categoricalFullProbabilityWeight_posDef d).isUnit.invertible
  apply Matrix.inv_eq_right_inv
  simp [categoricalSimplexGram]

/-- The attaining inverse loss is twice the parameter dimension. -/
theorem categoricalSimplexGram_loss (d : ℕ) :
    finiteInverseLoss (categoricalFullProbabilityWeight d) (categoricalSimplexGram d) = 2 * d := by
  letI := (categoricalFullProbabilityWeight_posDef d).isUnit.invertible
  simp [finiteInverseLoss, categoricalSimplexGram_inv, Matrix.trace_smul]

/-- The supporting inverse inequality proves the matching lower bound for every positive Gram. -/
theorem categoricalFullProbability_loss_lower {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d) (hp : J.PosDef) :
    2 * (d : ℝ) ≤ finiteInverseLoss (categoricalFullProbabilityWeight d) J := by
  let W := categoricalFullProbabilityWeight d
  have hW := categoricalFullProbabilityWeight_posDef d
  letI := hW.isUnit.invertible
  have ht := categoricalGram_fullWeight_trace_bound hJ
  have hh := trace_mul_nonneg hW.posSemidef
    (inverse_tangent_posSemidef (categoricalSimplexGram_posDef d) hp)
  rw [categoricalSimplexGram_inv] at hh
  have htr : Matrix.trace (W * (W⁻¹ * J * W⁻¹)) = Matrix.trace (W⁻¹ * J) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    exact Matrix.trace_mul_comm _ _
  change 0 ≤ Matrix.trace (W * (J⁻¹ - (2 : ℝ) • ((2 : ℝ) • W⁻¹) +
    ((2 : ℝ) • W⁻¹) * J * ((2 : ℝ) • W⁻¹))) at hh
  simp only [smul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_inv_of_invertible, Matrix.trace_one, Fintype.card_fin, htr] at hh
  change 2 * (d : ℝ) ≤ Matrix.trace (W * J⁻¹)
  change Matrix.trace (W⁻¹ * J) ≤ (d : ℝ) / 2 at ht
  nlinarith

/-- The extended-loss minimum includes singular Grams and is achieved by the regular simplex. -/
theorem categoricalFullProbability_gram_min :
    (⨅ J : categoricalGramRegion d, extendedInverseLoss (categoricalFullProbabilityWeight d) J) =
      ENNReal.ofReal (2 * (d : ℝ)) := by
  have hW := categoricalFullProbabilityWeight_posDef d
  apply le_antisymm
  · have hu := iInf_le (fun J : categoricalGramRegion d =>
      extendedInverseLoss (categoricalFullProbabilityWeight d) J.val)
      ⟨categoricalSimplexGram d, categoricalSimplexGram_mem d⟩
    rwa [extendedInverseLoss_eq_finite hW.posSemidef (categoricalSimplexGram_posDef d),
      categoricalSimplexGram_loss] at hu
  · apply le_iInf
    intro J
    by_cases hf : extendedInverseLoss (categoricalFullProbabilityWeight d) J.val = ⊤
    · rw [hf]; exact le_top
    · have hp := posDef_of_extendedInverseLoss_ne_top hW J.property.1 hf
      rw [extendedInverseLoss_eq_finite hW.posSemidef hp]
      exact ENNReal.ofReal_le_ofReal (categoricalFullProbability_loss_lower J.property hp)

/-- Exact privacy constant for squared error on the full probability vector. -/
theorem categoricalFullProbability_privacy_constant (q : CategoricalParameter d) :
    unifiedEfficiencyConstant (categoricalProbabilityScore q) (categoricalFullProbabilityWeight d)
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) = (d : ENNReal) := by
  rw [categorical_privacy_constant, categoricalFullProbability_gram_min,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤), one_mul]

/-- Full-probability squared-loss constant in every privacy regime, including both endpoints. -/
theorem categoricalFullProbability_unified_constant (q : CategoricalParameter d)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant (categoricalProbabilityScore q) (categoricalFullProbabilityWeight d) hβ =
      ENNReal.ofReal (β * (1 - ∑ a, (categoricalWeight q.val a)^2) + (1 - β) * d) := by
  rw [← ENNReal.ofReal_toReal (unifiedEfficiencyConstant_ne_top (categoricalProbabilityScore q)
    (categoricalFullProbabilityWeight_posDef d).posSemidef hβ (categoricalDQM_fisher_posDef q)),
    categorical_constant_interpolation_real q (categoricalFullProbabilityWeight_posDef d).posSemidef hβ,
    categoricalFullProbability_privacy_constant, categoricalFullProbabilityWeight_trace,
    ENNReal.toReal_natCast]

/-- The regular-simplex Gram is the unique minimizer for full-probability squared loss. -/
theorem categoricalSimplexGram_unique {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J ∈ categoricalGramRegion d)
    (he : extendedInverseLoss (categoricalFullProbabilityWeight d) J = ENNReal.ofReal (2 * (d : ℝ))) :
    J = categoricalSimplexGram d := by
  have hW := categoricalFullProbabilityWeight_posDef d
  have hp : J.PosDef := posDef_of_extendedInverseLoss_ne_top hW hJ.1
    (by rw [he]; exact ENNReal.ofReal_ne_top)
  have hl : finiteInverseLoss (categoricalFullProbabilityWeight d) J = 2 * d := by
    rw [extendedInverseLoss_eq_finite hW.posSemidef hp] at he
    have hh := congrArg ENNReal.toReal he
    simpa only [ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hp),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (d : ℝ))] using hh
  by_contra hn
  have hm := categoricalGramRegion_convex d hJ (categoricalSimplexGram_mem d)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmp := posDef_convexCombination hp (categoricalSimplexGram_posDef d)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hb := categoricalFullProbability_loss_lower hm hmp
  have hs := finiteInverseLoss_strict_convexCombination hW hp (categoricalSimplexGram_posDef d) hn
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hl, categoricalSimplexGram_loss] at hs
  linarith

/-- One actual regular-simplex configuration attains the constant simultaneously
at every interior parameter and every beta. Its Gram is specified explicitly. -/
theorem categoricalSimplexGram_exists_optimal_statistic (d : ℕ) :
    ∃ Φ : UnitDiameterStatistic (Option (Fin d)) (E d), ∀ (q : CategoricalParameter d),
      (statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
        statisticScoreMatrix (categoricalProbabilityScore q) Φ = categoricalSimplexGram d ∧
      ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1),
        extendedInverseLoss (categoricalFullProbabilityWeight d)
          (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) =
          unifiedEfficiencyConstant (categoricalProbabilityScore q) (categoricalFullProbabilityWeight d) hβ := by
  obtain ⟨Φ, hΦ⟩ := categoricalGram_exists_statistic (categoricalSimplexGram_mem d)
  refine ⟨Φ, fun q => ⟨hΦ q, fun β hβ => ?_⟩⟩
  have ha : (statisticScoreMatrix (categoricalProbabilityScore q) Φ).det ≠ 0 := by
    have hh := (categoricalSimplexGram_posDef d).det_pos.ne'
    rw [← hΦ q, Matrix.det_mul, Matrix.det_transpose] at hh
    exact (mul_ne_zero_iff.mp hh).1
  rw [extendedInverseLoss_eq_finite (categoricalFullProbabilityWeight_posDef d).posSemidef
    (categoricalStatistic_information_posDef q Φ ha hβ),
    categoricalStatistic_loss q Φ ha (categoricalFullProbabilityWeight d) hβ,
    hΦ q, categoricalSimplexGram_loss, categoricalFullProbability_unified_constant,
    categoricalFullProbabilityWeight_trace]
  congr 1
  ring

/-- Both finite-transition normalizations for full-probability squared loss. -/
theorem categoricalFullProbability_transition_constants (q : CategoricalParameter d)
    {lam β : ℝ} (hlam : 0 < lam) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (he : β = lam / (1 + lam)) :
    (unifiedEfficiencyConstant (categoricalProbabilityScore q) (categoricalFullProbabilityWeight d) hβ).toReal / β =
      1 - (∑ a, (categoricalWeight q.val a)^2) + d / lam ∧
    lam * ((unifiedEfficiencyConstant (categoricalProbabilityScore q) (categoricalFullProbabilityWeight d) hβ).toReal / β) =
      lam * (1 - ∑ a, (categoricalWeight q.val a)^2) + d := by
  have hh := categorical_transition_normalizations q (categoricalFullProbabilityWeight_posDef d).posSemidef
    hlam hβ he
  dsimp only at hh
  rwa [categoricalFullProbabilityWeight_trace, categoricalFullProbability_privacy_constant,
    ENNReal.toReal_natCast] at hh

end FormalDP
end

end

section

/-! Same-configuration categorical information and optimality in arbitrary finite
statistic dimension. The sampling covariance may be singular in that dimension. -/
noncomputable section
open MeasureTheory
open scoped Matrix
namespace FormalDP
variable {d r : ℕ}

/-- Exact information of any full-column-rank categorical configuration. -/
theorem categoricalRectangular_information (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r))
    (hJ : ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
      statisticScoreMatrix (categoricalProbabilityScore q) Φ).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ =
      (β • categoricalCovariance q.val + ((1 - β) / 2) •
        ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
          statisticScoreMatrix (categoricalProbabilityScore q) Φ)⁻¹)⁻¹ := by
  let A := statisticScoreMatrix (categoricalProbabilityScore q) Φ
  have hV := categoricalCovariance_posDef q.val q.property.1 q.property.2
  have ht : (A * categoricalCovariance q.val * A.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.posSemidef.mul_mul_conjTranspose_same A
  change unifiedMatrixInformation A (statisticCovarianceMatrix_posSemidef Φ) hβ = _
  rw [unifiedMatrixInformation_congr_covariance A (statisticCovarianceMatrix_posSemidef Φ) ht hβ
    (categoricalStatistic_covariance q Φ)]
  exact rectangularConfiguration_information A hV hJ hβ

/-- Positive column Gram gives positive information, including when r exceeds d. -/
theorem categoricalRectangular_information_posDef (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r))
    (hJ : ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
      statisticScoreMatrix (categoricalProbabilityScore q) Φ).PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ).PosDef := by
  rw [categoricalRectangular_information q Φ hJ hβ]
  exact (configurationInverseCovariance_posDef
    (categoricalCovariance_posDef q.val q.property.1 q.property.2) hJ hβ).inv

/-- Exact inverse loss for one actual configuration in arbitrary finite dimension. -/
theorem categoricalRectangular_loss (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r))
    (hJ : ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
      statisticScoreMatrix (categoricalProbabilityScore q) Φ).PosDef)
    (W : Matrix (Fin d) (Fin d) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    finiteInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) =
      β * Matrix.trace (W * categoricalCovariance q.val) + ((1 - β) / 2) *
        finiteInverseLoss W ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
          statisticScoreMatrix (categoricalProbabilityScore q) Φ) := by
  rw [finiteInverseLoss, categoricalRectangular_information q Φ hJ hβ]
  letI := (configurationInverseCovariance_posDef
    (categoricalCovariance_posDef q.val q.property.1 q.property.2) hJ hβ).isUnit.invertible
  simp only [Matrix.inv_inv_of_invertible, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, finiteInverseLoss]

/-- Finite positive-weight loss forces full column rank, without assuming a square score map. -/
theorem categoricalRectangular_finite_loss_iff (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r))
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) ≠ ⊤ ↔
      ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
        statisticScoreMatrix (categoricalProbabilityScore q) Φ).PosDef := by
  constructor
  · intro hf
    have hp := posDef_of_extendedInverseLoss_ne_top hW
      (unifiedStatisticInformation_posSemidef (categoricalProbabilityScore q) Φ hβ) hf
    have hinj : Function.Injective (statisticScoreMatrix (categoricalProbabilityScore q) Φ).mulVec := by
      intro x y hxy
      apply Matrix.mulVec_injective_of_isUnit hp.isUnit
      simp only [unifiedStatisticInformation, unifiedMatrixInformation, ← Matrix.mulVec_mulVec, hxy]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self _ hinj
  · intro hJ
    exact extendedInverseLoss_ne_top hW.posSemidef (categoricalRectangular_information_posDef q Φ hJ hβ)

/-- Same-configuration affine interpolation, with no change of output dimension or statistic. -/
theorem categoricalRectangular_loss_interpolation (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r))
    (hJ : ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
      statisticScoreMatrix (categoricalProbabilityScore q) Φ).PosDef)
    (W : Matrix (Fin d) (Fin d) ℝ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    finiteInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) =
      β * Matrix.trace (W * categoricalCovariance q.val) + (1 - β) *
        finiteInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ
          (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) := by
  rw [categoricalRectangular_loss q Φ hJ W hβ, categoricalRectangular_loss q Φ hJ W]
  ring

/-- Privacy and non-sampling optimality are equivalent for every original finite-dimensional
configuration, including singular configurations. No beta-dependent compression is substituted. -/
theorem categoricalRectangular_optimal_iff_privacy (q : CategoricalParameter d)
    (Φ : UnitDiameterStatistic (Option (Fin d)) (E r))
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : β < 1) :
    extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hβ) =
        unifiedEfficiencyConstant (categoricalProbabilityScore q) W hβ ↔
    extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)) =
        unifiedEfficiencyConstant (categoricalProbabilityScore q) W
          (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) := by
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hc b (hb : b ∈ Set.Icc (0 : ℝ) 1) :=
    unifiedEfficiencyConstant_ne_top (categoricalProbabilityScore q) hW.posSemidef hb
      (categoricalDQM_fisher_posDef q)
  by_cases hJ : ((statisticScoreMatrix (categoricalProbabilityScore q) Φ).transpose *
      statisticScoreMatrix (categoricalProbabilityScore q) Φ).PosDef
  · have hp := categoricalRectangular_information_posDef q Φ hJ hβ
    have hp0 := categoricalRectangular_information_posDef q Φ hJ hzero
    rw [← ENNReal.toReal_eq_toReal_iff' (extendedInverseLoss_ne_top hW.posSemidef hp) (hc β hβ),
      ← ENNReal.toReal_eq_toReal_iff' (extendedInverseLoss_ne_top hW.posSemidef hp0) (hc 0 hzero),
      extendedInverseLoss_eq_finite hW.posSemidef hp,
      extendedInverseLoss_eq_finite hW.posSemidef hp0,
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hp),
      ENNReal.toReal_ofReal (finiteInverseLoss_nonneg hW.posSemidef hp0),
      categoricalRectangular_loss_interpolation q Φ hJ W hβ,
      categorical_constant_interpolation_real q hW.posSemidef hβ]
    constructor <;> intro he
    · nlinarith
    · rw [he]
  · have hs b (hb : b ∈ Set.Icc (0 : ℝ) 1) :
        extendedInverseLoss W (unifiedStatisticInformation (categoricalProbabilityScore q) Φ hb) = ⊤ := by
      by_contra hn
      exact hJ ((categoricalRectangular_finite_loss_iff q Φ hW hb).mp hn)
    simp only [hs β hβ, hs 0 hzero, ne_comm.mp (hc β hβ), ne_comm.mp (hc 0 hzero)]

end FormalDP
end

end
