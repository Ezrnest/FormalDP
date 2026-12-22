import FormalDP.Papers.PreciseEfficiency.Reductions.FiniteAlphabet.Configuration
import FormalDP.Papers.PreciseEfficiency.Applications.Categorical.Efficiency
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Papers / PreciseEfficiency / Applications / Categorical / Constants

A Gram matrix formula gives categorical local risk and its specialization to Bernoulli data.
-/

section

/-! Explicit categorical local-risk formula and its Bernoulli specialization.
The two-category observation space is `Option (Fin 1)` with success `some 0`.
Manuscript: `prop:trans-categorical-constant`, `eq:trans-bernoulli-constant`. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal Matrix
namespace FormalDP
variable {d : ℕ}

/-- The Gram formula is the actual local minimax limit of the categorical experiment. -/
theorem categoricalLocal_minimax_gram_constant (q : CategoricalParameter d)
    (W : E d →L[ℝ] E d) (hW : PositiveSemidefinite W)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk categoricalLaw Subtype.val n (ρ n) W
        (categoricalLocalWindow q R ρ n)) atTop
      (𝓝 (ENNReal.ofReal (β * Matrix.trace (operatorMatrix d W * categoricalCovariance q.val) +
        (1 - β) * ((2 : ENNReal)⁻¹ * ⨅ J : categoricalGramRegion d,
          extendedInverseLoss (operatorMatrix d W) J).toReal))) := by
  have ht := categoricalLocal_minimax_tendsto q W R ρ hρ hR hbudget hradius hβ hshare hW
  change Tendsto _ _ (𝓝 (unifiedEfficiencyConstant (categoricalProbabilityScore q)
    (operatorMatrix d W) hβ)) at ht
  rwa [categorical_unified_constant q ((operatorMatrix_posSemidef_iff W).mpr hW) hβ] at ht

/-- Every usual Bernoulli parameter is represented in the one-dimensional simplex. -/
def bernoulliCategoricalParameter (q : Set.Ioo (0 : ℝ) 1) : CategoricalParameter 1 :=
  ⟨WithLp.toLp 2 (fun _ => q.val), (fun _ => q.property.1), by simpa using q.property.2⟩

/-- The statistical parameter remains the ordinary Bernoulli success probability. -/
theorem bernoulliCategoricalParameter_coordinate (q : Set.Ioo (0 : ℝ) 1) :
    (bernoulliCategoricalParameter q).val 0 = q.val := rfl

/-- The coordinate representation neither omits nor duplicates a model parameter. -/
theorem bernoulliCategoricalParameter_bijective : Function.Bijective bernoulliCategoricalParameter := by
  constructor
  · intro q r h
    apply Subtype.ext
    exact congrArg (fun x : CategoricalParameter 1 => x.val 0) h
  · intro q
    refine ⟨⟨q.val 0, q.property.1 0, by simpa using q.property.2⟩, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    rfl

/-- The binary categorical family is exactly the Bernoulli probability law on its two atoms. -/
theorem categoricalLaw_binary (q : CategoricalParameter 1) :
    categoricalLaw q = ProbabilityTheory.bernoulliMeasure (some (0 : Fin 1)) none
      ⟨q.val 0, (q.property.1 0).le, by simpa using q.property.2.le⟩ := by
  apply Measure.ext_of_singleton
  intro a
  rw [categoricalLaw_singleton, ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton a)]
  cases a with
  | none =>
    simp [categoricalWeight, unitInterval.toNNReal, unitInterval.symm]
    exact ENNReal.ofReal_eq_coe_nnreal (by simpa using sub_nonneg.mpr q.property.2.le)
  | some i =>
    fin_cases i
    simp [categoricalWeight, unitInterval.toNNReal]
    exact ENNReal.ofReal_eq_coe_nnreal (q.property.1 0).le

/-- The unit contrast is feasible for two observations. -/
theorem categoricalGram_one_binary : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ categoricalGramRegion 1 := by
  refine ⟨Matrix.PosSemidef.one, ?_, ?_⟩
  · intro i; simp
  · intro i j; have he : i = j := Subsingleton.elim _ _; subst j; simp

/-- Every binary feasible Gram is below the unit contrast, including zero information. -/
theorem categoricalGram_binary_le_one {J : Matrix (Fin 1) (Fin 1) ℝ}
    (hJ : J ∈ categoricalGramRegion 1) : (1 - J).PosSemidef := by
  have he : 1 - J = Matrix.diagonal (fun i => 1 - J i i) := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp
  rw [he]
  exact Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (hJ.2.1 i))

/-- The binary unit-loss Gram minimum equals one, without dropping singular configurations. -/
theorem categoricalGram_binary_unit_loss :
    (⨅ J : categoricalGramRegion 1, extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) J) = 1 := by
  have hval : extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 := by
    rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one Matrix.PosDef.one]
    norm_num [finiteInverseLoss, Matrix.trace]
  apply le_antisymm
  · rw [← hval]
    exact iInf_le (fun J : categoricalGramRegion 1 => extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) J.val)
      ⟨1, categoricalGram_one_binary⟩
  · apply le_iInf
    intro J
    rw [← hval]
    exact extendedInverseLoss_antitone Matrix.PosSemidef.one J.property.1 Matrix.PosSemidef.one
      (categoricalGram_binary_le_one J.property)

/-- Bernoulli mean constant on the common variance scale, at every beta endpoint. -/
theorem bernoulli_categorical_unified_constant (q : CategoricalParameter 1)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant (categoricalProbabilityScore q) 1 hβ =
      ENNReal.ofReal (β * (q.val 0 * (1 - q.val 0)) + (1 - β) / 2) := by
  rw [categorical_unified_constant q Matrix.PosSemidef.one hβ, categoricalGram_binary_unit_loss]
  congr 1
  simp [categoricalCovariance, Matrix.trace, Matrix.vecMulVec_apply]
  ring

/-- The actual Bernoulli experiment has the displayed local minimax constant.
This uses the full model regularity, not only a fixed-law score example. -/
theorem bernoulli_categoricalLocal_minimax_tendsto (q : CategoricalParameter 1)
    (R : ℕ → ℝ≥0) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hR : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (hbudget : Tendsto (fun n : ℕ => (n : ℝ)^2 * ρ n) atTop atTop)
    (hradius : Tendsto (fun n : ℕ => (R n : ℝ) *
      Real.sqrt (commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hshare : Tendsto (fun n : ℕ => (n : ℝ) * ρ n / (1 + (n : ℝ) * ρ n)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      ((commonVarianceScale (n : ℝ) ((n : ℝ)^2 * ρ n))⁻¹) *
      privateMinimaxRisk categoricalLaw Subtype.val n (ρ n) (ContinuousLinearMap.id ℝ (E 1))
        (categoricalLocalWindow q R ρ n)) atTop
      (𝓝 (ENNReal.ofReal (β * (q.val 0 * (1 - q.val 0)) + (1 - β) / 2))) := by
  have hw : PositiveSemidefinite (ContinuousLinearMap.id ℝ (E 1)) := by
    exact ⟨by simp, fun x => real_inner_self_nonneg⟩
  have ht := categoricalLocal_minimax_tendsto q (ContinuousLinearMap.id ℝ (E 1))
    R ρ hρ hR hbudget hradius hβ hshare hw
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 :=
    LinearMap.toMatrix_id _
  change Tendsto _ _ (𝓝 (unifiedEfficiencyConstant (categoricalProbabilityScore q)
    (operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1))) hβ)) at ht
  rwa [hid, bernoulli_categorical_unified_constant q hβ] at ht

/-- The success indicator has global diameter one on the two-category sample space. -/
def bernoulliCategoricalStatistic : UnitDiameterStatistic (Option (Fin 1)) (E 1) where
  toFun := categoricalIndicatorVector
  measurable_toFun := measurable_of_finite _
  diameter_le := by
    have hn : (none : Option (Fin 1)) ≠ some 0 := by intro h; cases h
    intro a b
    cases a with
    | none =>
      cases b with
      | none => simp
      | some i =>
        fin_cases i
        norm_num [EuclideanSpace.norm_eq, categoricalIndicatorVector, categoricalIndicator, hn]
    | some i =>
      fin_cases i
      cases b with
      | none => norm_num [EuclideanSpace.norm_eq, categoricalIndicatorVector, categoricalIndicator, hn]
      | some j => fin_cases j; simp

/-- The success indicator has derivative one under the actual Bernoulli model. -/
theorem bernoulliCategoricalStatistic_scoreMatrix (q : CategoricalParameter 1) :
    statisticScoreMatrix (categoricalProbabilityScore q) bernoulliCategoricalStatistic = 1 := by
  change operatorMatrix 1 (scoreOperator (categoricalProbabilityScore q) categoricalIndicatorVector (categoricalLaw_memLp q _ 2)) = 1
  rw [categoricalIndicator_scoreOperator]
  exact LinearMap.toMatrix_id _

/-- The actual binary statistic attains the explicit unified constant, including pure sampling. -/
theorem bernoulliCategoricalStatistic_optimal (q : CategoricalParameter 1)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation (categoricalProbabilityScore q) bernoulliCategoricalStatistic hβ) =
      unifiedEfficiencyConstant (categoricalProbabilityScore q) 1 hβ := by
  have ha : (statisticScoreMatrix (categoricalProbabilityScore q) bernoulliCategoricalStatistic).det ≠ 0 := by
    rw [bernoulliCategoricalStatistic_scoreMatrix]; simp
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one
    (categoricalStatistic_information_posDef q bernoulliCategoricalStatistic ha hβ),
    categoricalStatistic_loss q bernoulliCategoricalStatistic ha 1 hβ,
    bernoulliCategoricalStatistic_scoreMatrix, bernoulli_categorical_unified_constant]
  congr 1
  simp only [Matrix.transpose_one, Matrix.one_mul, finiteInverseLoss, inv_one,
    Matrix.mul_one, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, categoricalCovariance, Matrix.sub_apply,
    Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, Matrix.one_apply_eq]
  ring

/-- The two finite-transition Bernoulli constants, in n and privacy-information normalizations. -/
theorem bernoulli_categorical_transition_constants (q : CategoricalParameter 1)
    {lam β : ℝ} (hlam : 0 < lam) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (he : β = lam / (1 + lam)) :
    (unifiedEfficiencyConstant (categoricalProbabilityScore q) 1 hβ).toReal / β =
        q.val 0 * (1 - q.val 0) + 1 / (2 * lam) ∧
    lam * ((unifiedEfficiencyConstant (categoricalProbabilityScore q) 1 hβ).toReal / β) =
        1 / 2 + lam * (q.val 0 * (1 - q.val 0)) := by
  have hh := categorical_transition_normalizations q Matrix.PosSemidef.one hlam hβ he
  dsimp only at hh
  rw [bernoulli_categorical_unified_constant q (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)] at hh
  norm_num at hh
  simp only [categoricalCovariance, Matrix.trace_sub, Matrix.trace_diagonal,
    Matrix.trace_vecMulVec, dotProduct, Fin.sum_univ_one] at hh
  constructor
  · rw [hh.1]; ring
  · rw [hh.2]; ring

end FormalDP
end

end
