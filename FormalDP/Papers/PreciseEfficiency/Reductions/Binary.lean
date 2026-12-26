import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information
import FormalDP.Papers.PreciseEfficiency.Reductions.FixedStatistic
import Mathlib.Probability.Distributions.Bernoulli

/-! # Binary scores on an arbitrary measurable sample space
Manuscript: `lem:trans-binary-score`. The binary observation need not identify the sample.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A globally defined probability-coordinate indicator. -/
def binaryIndicator (B : X → Bool) (hB : Measurable B) : UnitDiameterStatistic X (E 1) where
  toFun x := if B x then EuclideanSpace.basisFun (Fin 1) ℝ 0 else 0
  measurable_toFun := (measurable_of_finite (fun b : Bool => if b then EuclideanSpace.basisFun (Fin 1) ℝ 0 else 0)).comp hB
  diameter_le := by
    intro x y
    cases hx : B x <;> cases hy : B y <;> simp [hx, hy]

omit [IsProbabilityMeasure μ] in
/-- Integration through a binary observation uses its actual pushforward law. -/
theorem integral_binary_observation (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] (g : Bool → F) :
    (∫ x, g (B x) ∂μ) = q.val • g true + (1-q.val) • g false := by
  rw [← integral_map hB.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    hlaw, ProbabilityTheory.integral_bernoulliMeasure]

omit [IsProbabilityMeasure μ] in
/-- The mean is the actual success probability. -/
theorem binaryIndicator_mean (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩) :
    (∫ x, (binaryIndicator B hB).toFun x ∂μ) = q.val • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  change (∫ x, (fun b : Bool => if b then EuclideanSpace.basisFun (Fin 1) ℝ 0 else 0) (B x) ∂μ) = _
  rw [integral_binary_observation B hB q hlaw
    (fun b : Bool => if b then EuclideanSpace.basisFun (Fin 1) ℝ 0 else 0)]
  simp

/-- Binary variance, on the original observation space. -/
theorem binaryIndicator_covariance (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩) :
    statisticCovarianceMatrix (binaryIndicator B hB) μ =
      (q.val * (1-q.val)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [statisticCovarianceMatrix_apply]
  simp only [centeredStatistic, binaryIndicator_mean B hB q hlaw]
  change (∫ x, (fun b : Bool =>
    ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0,
      (if b then EuclideanSpace.basisFun (Fin 1) ℝ 0 else 0) - q.val • EuclideanSpace.basisFun (Fin 1) ℝ 0⟫ *
    ⟪(if b then EuclideanSpace.basisFun (Fin 1) ℝ 0 else 0) - q.val • EuclideanSpace.basisFun (Fin 1) ℝ 0,
      EuclideanSpace.basisFun (Fin 1) ℝ 0⟫) (B x) ∂μ) = _
  rw [integral_binary_observation B hB q hlaw (fun b : Bool =>
    ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0,
      (if b then EuclideanSpace.basisFun (Fin 1) ℝ 0 else 0) - q.val • EuclideanSpace.basisFun (Fin 1) ℝ 0⟫ *
    ⟪(if b then EuclideanSpace.basisFun (Fin 1) ℝ 0 else 0) - q.val • EuclideanSpace.basisFun (Fin 1) ℝ 0,
      EuclideanSpace.basisFun (Fin 1) ℝ 0⟫)]
  simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  ring

/-- The score covariance a is retained on arbitrary observation spaces. -/
theorem binaryIndicator_scoreMatrix (s : Score μ 1) (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1) (a : ℝ)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩)
    (hs : ∀ᵐ x ∂μ, s.toFun x 0 = if B x then a/q.val else -a/(1-q.val)) :
    statisticScoreMatrix s (binaryIndicator B hB) = a • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [statisticScoreMatrix_apply]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  rw [integral_congr_ae (show (fun x => s.toFun x 0 * (binaryIndicator B hB).toFun x 0) =ᵐ[μ]
      (fun x => (if B x then a/q.val else -a/(1-q.val)) * (if B x then 1 else 0)) from by
    filter_upwards [hs] with x hx
    cases hb : B x <;> simp [hx, hb, binaryIndicator, EuclideanSpace.basisFun_apply])]
  rw [integral_binary_observation B hB q hlaw
    (fun b => (if b then a/q.val else -a/(1-q.val)) * (if b then 1 else 0))]
  simp [q.property.1.ne', mul_div_cancel₀]

omit [IsProbabilityMeasure μ] in
/-- Fisher information is a² divided by binary variance. -/
theorem binaryScore_fisher (s : Score μ 1) (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1) (a : ℝ)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩)
    (hs : ∀ᵐ x ∂μ, s.toFun x 0 = if B x then a/q.val else -a/(1-q.val)) :
    operatorMatrix 1 (fisherInformation s) =
      (a^2 / (q.val*(1-q.val))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [operatorMatrix_apply, fisherInformation_quadratic]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  rw [integral_congr_ae (show (fun x => (s.toFun x 0)^2) =ᵐ[μ]
    (fun x => (if B x then a/q.val else -a/(1-q.val))^2) from hs.mono (fun _ hx => congrArg (fun t : ℝ => t^2) hx))]
  rw [integral_binary_observation B hB q hlaw (fun b => (if b then a/q.val else -a/(1-q.val))^2)]
  simp only [Bool.false_eq_true, if_false, if_true, smul_eq_mul]
  field_simp [q.property.1.ne', (sub_pos.mpr q.property.2).ne']
  ring

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Centering makes the binary absolute score moment exactly twice |a|. -/
theorem binaryScore_absMean (s : Score μ 1) (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1) (a : ℝ)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩)
    (hs : ∀ᵐ x ∂μ, s.toFun x 0 = if B x then a/q.val else -a/(1-q.val)) :
    (∫ x, |s.toFun x 0| ∂μ) = 2 * |a| := by
  rw [integral_congr_ae (hs.mono (fun _ hx => congrArg abs hx))]
  rw [integral_binary_observation B hB q hlaw
    (fun b => |if b then a/q.val else -a/(1-q.val)|)]
  simp only [Bool.false_eq_true, if_false, if_true, smul_eq_mul, abs_div, abs_neg,
    abs_of_pos q.property.1, abs_of_pos (sub_pos.mpr q.property.2)]
  field_simp [q.property.1.ne', (sub_pos.mpr q.property.2).ne']
  ring


end FormalDP
end

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable (s : Score μ 1) (B : X → Bool) (hB : Measurable B) (q : Set.Ioo (0 : ℝ) 1) (a : ℝ)
variable (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
  ⟨q.val, q.property.1.le, q.property.2.le⟩)
variable (hs : ∀ᵐ x ∂μ, s.toFun x 0 = if B x then a/q.val else -a/(1-q.val))

include hB hlaw hs

/-- The actual indicator has the exact unified information at every beta. -/
theorem binaryIndicator_unifiedInformation {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedStatisticInformation s (binaryIndicator B hB) hβ =
      (a^2 / (β * q.val*(1-q.val) + (1-β)/2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  unfold unifiedStatisticInformation
  rw [binaryIndicator_scoreMatrix s B hB q a hlaw hs]
  have aux (V : Matrix (Fin 1) (Fin 1) ℝ) (hV : V.PosSemidef)
      (he : V = (q.val*(1-q.val)) • 1) :
      unifiedMatrixInformation (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hV hβ =
        (a^2 / (β * (q.val*(1-q.val)) + (1-β)/2)) • 1 := by
    subst V
    exact unifiedMatrixInformation_scalar a (mul_pos q.property.1 (sub_pos.mpr q.property.2)) hβ
  simpa only [mul_assoc] using aux _ _ (binaryIndicator_covariance B hB q hlaw)

/-- Its inverse information loss is finite when a is nonzero. -/
theorem binaryIndicator_unifiedLoss (ha : a ≠ 0) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation s (binaryIndicator B hB) hβ) =
      ENNReal.ofReal ((β * q.val*(1-q.val) + (1-β)/2) / a^2) := by
  rw [binaryIndicator_unifiedInformation s B hB q a hlaw hs hβ]
  let t := β * q.val*(1-q.val) + (1-β)/2
  have ht : 0 < t := by
    have hv := mul_pos q.property.1 (sub_pos.mpr q.property.2)
    rcases eq_or_lt_of_le hβ.1 with he | hb
    · simp [t, ← he]
    · have hm := mul_pos hb hv
      dsimp [t]
      nlinarith [hβ.2]
  have hp : ((a^2/t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (div_pos (sq_pos_of_ne_zero ha) ht)
  have hi : ((a^2/t) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (t/a^2) • 1 := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    have he : t/a^2 * (a^2/t) = 1 := by field_simp
    rw [he, one_smul]
  rw [extendedInverseLoss_eq_finite Matrix.PosSemidef.one hp]
  simp [finiteInverseLoss, hi, Matrix.trace_smul]
  rfl

/-- Binary-score constant on any sample space. The lower bound uses the two
endpoint optima and never assumes that all observations are binary. -/
theorem binaryScore_unifiedConstant (ha : a ≠ 0) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ =
      ENNReal.ofReal ((β * q.val*(1-q.val) + (1-β)/2) / a^2) := by
  have hF := binaryScore_fisher s B hB q a hlaw hs
  have hI : (operatorMatrix 1 (fisherInformation s)).PosDef := by
    rw [hF]
    exact Matrix.PosDef.one.smul (div_pos (sq_pos_of_ne_zero ha)
      (mul_pos q.property.1 (sub_pos.mpr q.property.2)))
  have h0 : unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (1/(2*a^2)) := by
    rw [unifiedEfficiencyConstant_zero]
    exact scalar_privateConstant_of_absMean s ha (binaryScore_absMean s B hB q a hlaw hs)
  have h1 : unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = ENNReal.ofReal (q.val*(1-q.val)/a^2) := by
    have he : unifiedStatisticInformation s (binaryIndicator B hB)
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = operatorMatrix 1 (fisherInformation s) := by
      rw [binaryIndicator_unifiedInformation s B hB q a hlaw hs, hF]
      simp
    rw [unifiedEfficiencyConstant_one_eq_fisher s Matrix.PosSemidef.one hI, ← he,
      binaryIndicator_unifiedLoss s B hB q a hlaw hs ha]
    simp
  apply le_antisymm
  · simpa only [binaryIndicator_unifiedLoss s B hB q a hlaw hs ha hβ] using
      unifiedEfficiencyConstant_le_statistic s (binaryIndicator B hB) (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ
  · have hl := unifiedEfficiencyConstant_toReal_ge_endpoints s Matrix.PosSemidef.one hI hβ
    have hv : 0 < q.val*(1-q.val) := mul_pos q.property.1 (sub_pos.mpr q.property.2)
    rw [h0, h1, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hl
    apply (ENNReal.ofReal_le_iff_le_toReal
      (unifiedEfficiencyConstant_ne_top s Matrix.PosSemidef.one hβ hI)).mpr
    convert hl using 1
    ring

/-- The same globally private-ready indicator optimizes every beta simultaneously. -/
theorem binaryIndicator_unified_optimal (ha : a ≠ 0) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    extendedInverseLoss (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (unifiedStatisticInformation s (binaryIndicator B hB) hβ) =
        unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) hβ := by
  rw [binaryIndicator_unifiedLoss s B hB q a hlaw hs ha,
    binaryScore_unifiedConstant s B hB q a hlaw hs ha]

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The original two score values automatically have the normalized form, by
centering. Thus a=pi(1-pi)(s1-s0), rather than an extra covariance assumption. -/
theorem binaryScore_normalized_of_values (s : Score μ 1) (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1) (s0 s1 : ℝ)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩)
    (hs : ∀ᵐ x ∂μ, s.toFun x 0 = if B x then s1 else s0) :
    ∀ᵐ x ∂μ, s.toFun x 0 =
      if B x then (q.val*(1-q.val)*(s1-s0))/q.val
      else -(q.val*(1-q.val)*(s1-s0))/(1-q.val) := by
  have hz : (∫ x, s.toFun x 0 ∂μ) = 0 := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul] using
      score_mean_inner s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  rw [integral_congr_ae hs, integral_binary_observation B hB q hlaw (fun b => if b then s1 else s0)] at hz
  simp only [Bool.false_eq_true, if_false, if_true, smul_eq_mul] at hz
  have h1 : q.val*(1-q.val)*(s1-s0) = q.val*s1 := by nlinarith [congrArg (fun z : ℝ => q.val*z) hz]
  have h0 : q.val*(1-q.val)*(s1-s0) = -(1-q.val)*s0 := by nlinarith [congrArg (fun z : ℝ => (1-q.val)*z) hz]
  filter_upwards [hs] with x hx
  rw [hx]
  cases hb : B x
  · simp only [Bool.false_eq_true, if_false]
    rw [h0]
    field_simp [(sub_pos.mpr q.property.2).ne']
  · simp only [if_true]
    rw [h1]
    field_simp [q.property.1.ne']

/-- The pulled-back scalar target weight d² multiplies the exact constant.
This is the variational target formula; nonlinear-target risk transfer is separate. -/
theorem binaryScore_targetConstant (s : Score μ 1) (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1) (a d : ℝ)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩)
    (hs : ∀ᵐ x ∂μ, s.toFun x 0 = if B x then a/q.val else -a/(1-q.val))
    (ha : a ≠ 0) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hβ =
      ENNReal.ofReal (d^2 * ((β*q.val*(1-q.val)+(1-β)/2)/a^2)) ∧
    extendedInverseLoss (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (unifiedStatisticInformation s (binaryIndicator B hB) hβ) =
      unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hβ := by
  constructor
  · rw [unifiedEfficiencyConstant_smul_weight s _ (sq_nonneg d),
      binaryScore_unifiedConstant s B hB q a hlaw hs ha,
      ← ENNReal.ofReal_mul (sq_nonneg d)]
  · rw [extendedInverseLoss_smul_weight _ _ (sq_nonneg d),
      unifiedEfficiencyConstant_smul_weight s _ (sq_nonneg d),
      binaryIndicator_unified_optimal s B hB q a hlaw hs ha]

/-- `eq:trans-binary-score` from the original two-valued score representation.
The score is only required to be binary almost everywhere; the indicator has
pointwise global diameter one. The target multiplier may even vanish. -/
theorem binaryScore_targetConstant_of_values (s : Score μ 1) (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1) (s0 s1 d : ℝ)
    (hlaw : μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩)
    (hs : ∀ᵐ x ∂μ, s.toFun x 0 = if B x then s1 else s0)
    (ha : q.val*(1-q.val)*(s1-s0) ≠ 0) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hβ =
      ENNReal.ofReal (d^2 * ((β*q.val*(1-q.val)+(1-β)/2)/(q.val*(1-q.val)*(s1-s0))^2)) ∧
    extendedInverseLoss (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (unifiedStatisticInformation s (binaryIndicator B hB) hβ) =
      unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hβ :=
  binaryScore_targetConstant s B hB q _ d hlaw
    (binaryScore_normalized_of_values s B hB q s0 s1 hlaw hs) ha hβ

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- For a binary observation, its success probability determines the full law. -/
theorem binaryObservation_law (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1)
    (hq : μ {x | B x = true} = ENNReal.ofReal q.val) :
    μ.map B = ProbabilityTheory.bernoulliMeasure true false
      ⟨q.val, q.property.1.le, q.property.2.le⟩ := by
  letI : IsProbabilityMeasure (μ.map B) := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  have ht : (μ.map B) {true} =
      ProbabilityTheory.bernoulliMeasure true false ⟨q.val, q.property.1.le, q.property.2.le⟩ {true} := by
    rw [Measure.map_apply hB (measurableSet_singleton true)]
    change μ {x | B x = true} = _
    rw [hq, ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
    simp only [Set.mem_singleton_iff, Bool.false_eq_true, if_false, if_true]
    change ENNReal.ofReal ((unitInterval.toNNReal ⟨q.val, q.property.1.le, q.property.2.le⟩ : ℝ≥0) : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have he : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [he, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton true) (measure_ne_top _ _), ht]
    rw [measure_univ, measure_univ]
  · exact ht

/-- The binary-score formula from exactly the success probability and two
almost-everywhere score values appearing in the manuscript. -/
theorem binaryScore_constant (s : Score μ 1) (B : X → Bool) (hB : Measurable B)
    (q : Set.Ioo (0 : ℝ) 1) (s0 s1 d : ℝ)
    (hq : μ {x | B x = true} = ENNReal.ofReal q.val)
    (hs : ∀ᵐ x ∂μ, s.toFun x 0 = if B x then s1 else s0)
    (ha : q.val*(1-q.val)*(s1-s0) ≠ 0) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hβ =
      ENNReal.ofReal (d^2 * ((β*q.val*(1-q.val)+(1-β)/2)/(q.val*(1-q.val)*(s1-s0))^2)) ∧
    extendedInverseLoss (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (unifiedStatisticInformation s (binaryIndicator B hB) hβ) =
      unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hβ :=
  binaryScore_targetConstant_of_values s B hB q s0 s1 d (binaryObservation_law B hB q hq) hs ha hβ

end FormalDP
end
