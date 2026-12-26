import FormalDP.Statistics.Scores.Spherical
import FormalDP.Analysis.Lp
import FormalDP.Statistics.DQM.Basic
import FormalDP.Statistics.Models.Categorical.Model
import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The actual Binomial(3, p) model and its four-cell center
The observation law, DQM representation, central score, and full finite
observation coordinates refer to the same model. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

def binomialThreeCenterLaw : Measure ℕ := binomial 3 ⟨1/2, by norm_num, by norm_num⟩

instance binomialThreeCenterLaw_isProbability : IsProbabilityMeasure binomialThreeCenterLaw := by
  unfold binomialThreeCenterLaw
  infer_instance

/-- Finite expectation under the actual binomial law, for arbitrary integrands. -/
theorem binomialThreeCenter_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℕ → F) :
    (∫ x, f x ∂binomialThreeCenterLaw) =
      (1/8 : ℝ) • f 0 + (3/8 : ℝ) • f 1 + (3/8 : ℝ) • f 2 + (1/8 : ℝ) • f 3 := by
  rw [binomialThreeCenterLaw, integral_binomial]
  norm_num [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]

/-- The score for estimating q at q=1/2, without changing the sample space. -/
def binomialThreeScoreValue (x : ℕ) : ℝ := 4*x-6

/-- The binomial mass polynomial, including zero masses outside the support. -/
def binomialThreeMass (q : ℝ) (x : ℕ) : ℝ := (Nat.choose 3 x : ℝ)*q^x*(1-q)^(3-x)

theorem binomialThreeMass_eq_probability (q : Set.Icc (0 : ℝ) 1) (x : ℕ) :
    (binomial 3 q).real {x} = binomialThreeMass q x := by
  rw [binomial_real_singleton]
  rfl

theorem binomialThreeMass_center_deriv {x : ℕ} (hx : x ≤ 3) :
    HasDerivAt (fun q => binomialThreeMass q x)
      (binomialThreeScoreValue x * binomialThreeMass (1/2) x) (1/2) := by
  have hh := (((hasDerivAt_id (1/2 : ℝ)).pow x).mul
    (((hasDerivAt_const (1/2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1/2 : ℝ))).pow (3-x))).const_mul
      (Nat.choose 3 x : ℝ)
  convert! hh using 1
  · funext q
    dsimp [binomialThreeMass]
    ring
  · interval_cases x <;> norm_num [binomialThreeScoreValue, binomialThreeMass]

theorem binomialThreeLogMass_center_deriv {x : ℕ} (hx : x ≤ 3) :
    HasDerivAt (fun q => Real.log (binomialThreeMass q x)) (binomialThreeScoreValue x) (1/2) := by
  have hm : binomialThreeMass (1/2) x ≠ 0 := by
    interval_cases x <;> norm_num [binomialThreeMass]
  simpa only [mul_div_cancel_right₀ _ hm] using (binomialThreeMass_center_deriv hx).log hm

theorem binomialThreeScoreValue_centered :
    (∫ x, binomialThreeScoreValue x ∂binomialThreeCenterLaw) = 0 := by
  rw [binomialThreeCenter_integral]
  norm_num [binomialThreeScoreValue]

theorem binomialThreeScoreValue_memLp : MemLp binomialThreeScoreValue 2 binomialThreeCenterLaw := by
  apply (memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)).mpr
  exact integrable_binomial _

def binomialThreeScore : Score binomialThreeCenterLaw 1 where
  toFun x := binomialThreeScoreValue x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := (memLp_two_iff_integrable_sq_norm Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_binomial _)
  centered := by
    rw [integral_smul_const, binomialThreeScoreValue_centered, zero_smul]

theorem binomialThreeScore_norm (x : ℕ) :
    ‖binomialThreeScore.toFun x‖ = |binomialThreeScoreValue x| := by
  simp [binomialThreeScore, norm_smul, Real.norm_eq_abs]

/-- The score radius has masses 3/4 and 1/4 at 2 and 6. -/
theorem binomialThreeScore_radial_integral (f : ℝ → ℝ) :
    (∫ x, f ‖binomialThreeScore.toFun x‖ ∂binomialThreeCenterLaw) = (3/4)*f 2+(1/4)*f 6 := by
  rw [binomialThreeCenter_integral]
  simp only [binomialThreeScore_norm, binomialThreeScoreValue, smul_eq_mul]
  norm_num
  ring

theorem binomialThreeScore_secondMoment :
    (∫ x, ‖binomialThreeScore.toFun x‖^2 ∂binomialThreeCenterLaw) = 12 := by
  rw [binomialThreeScore_radial_integral (fun r => r^2)]
  norm_num

theorem binomialThreeScore_normMean :
    (∫ x, ‖binomialThreeScore.toFun x‖ ∂binomialThreeCenterLaw) = 3 := by
  rw [binomialThreeScore_radial_integral (fun r => r)]
  norm_num

theorem binomialThreeScoreValue_symmetric :
    IdentDistrib binomialThreeScoreValue (fun x => -binomialThreeScoreValue x)
      binomialThreeCenterLaw binomialThreeCenterLaw := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  unfold binomialThreeCenterLaw
  rw [binomial_eq_sum_dirac, Measure.map_finset_sum Measurable.of_discrete.aemeasurable,
    Measure.map_finset_sum Measurable.of_discrete.aemeasurable]
  norm_num [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Measure.map_smul _ Measurable.of_discrete.aemeasurable, Measure.map_dirac, binomialThreeScoreValue]
  ac_rfl

/-- Central symmetry is spherical for this one-dimensional actual score. -/
theorem binomialThreeScore_isSpherical : binomialThreeScore.IsSpherical := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he (z : E 1) : z = z 0 • e := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [e, EuclideanSpace.basisFun_apply]
  intro G
  have hn : |G e 0| = 1 := by
    have hh := G.norm_map e
    conv_lhs at hh => rw [he (G e), norm_smul]
    simpa [e] using hh
  have hc : G e = e ∨ G e = -e := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with h | h
    · left
      rw [he (G e), h, one_smul]
    · right
      rw [he (G e), h, neg_one_smul]
  have hm : Measurable binomialThreeScoreValue := Measurable.of_discrete
  rcases hc with h | h
  · have heq : (fun x => G (binomialThreeScore.toFun x)) =
        binomialThreeScore.toFun := by
      funext x
      change G (binomialThreeScoreValue x • e) = binomialThreeScoreValue x • e
      rw [G.map_smul, h]
    rw [heq]
    exact ProbabilityTheory.IdentDistrib.refl ((hm.smul measurable_const).aemeasurable)
  · have hh := binomialThreeScoreValue_symmetric.comp
        (measurable_id.smul (measurable_const (a := e)))
    have heq : (fun x => G (binomialThreeScore.toFun x)) =
        (fun x => (-binomialThreeScoreValue x) • e) := by
      funext x
      change G (binomialThreeScoreValue x • e) = _
      rw [G.map_smul, h, smul_neg, neg_smul]
    rw [heq]
    exact hh

theorem binomialThreeScore_fisher :
    operatorMatrix 1 (fisherInformation binomialThreeScore) = (12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [binomialThreeScore_isSpherical.fisher_eq_scalar (by decide), binomialThreeScore_secondMoment, map_smul]
  simp only [Nat.cast_one, div_one]
  congr 1
  exact LinearMap.toMatrix_id _

/-- The full open parameter interval for estimating the success probability. -/
abbrev BinomialThreeParameter := Set.Ioo (0 : ℝ) 1

def binomialThreeLaw (q : BinomialThreeParameter) : Measure ℕ :=
  binomial 3 ⟨q.val, q.property.1.le, q.property.2.le⟩

instance binomialThreeLaw_isProbability (q : BinomialThreeParameter) : IsProbabilityMeasure (binomialThreeLaw q) := by
  unfold binomialThreeLaw
  infer_instance

theorem binomialThreeLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (q : BinomialThreeParameter) (f : ℕ → F) :
    (∫ x, f x ∂binomialThreeLaw q) =
      (1-q.val)^3 • f 0 + (3*q.val*(1-q.val)^2) • f 1 +
      (3*q.val^2*(1-q.val)) • f 2 + q.val^3 • f 3 := by
  rw [binomialThreeLaw, integral_binomial]
  norm_num [← Nat.range_succ_eq_Iic, Finset.sum_range_succ]

/-- Canonical scalar score on the full open interval. -/
def binomialThreeParametricScoreValue (q : ℝ) (x : ℕ) : ℝ := (x-3*q)/(q*(1-q))

theorem binomialThreeMass_pos (q : BinomialThreeParameter) {x : ℕ} (hx : x ≤ 3) :
    0 < binomialThreeMass q.val x := by
  have hq := q.property.1
  have hr : 0 < 1-q.val := sub_pos.mpr q.property.2
  interval_cases x <;> norm_num [binomialThreeMass] <;> positivity

theorem binomialThreeMass_deriv (q : BinomialThreeParameter) {x : ℕ} (hx : x ≤ 3) :
    HasDerivAt (fun t => binomialThreeMass t x)
      (binomialThreeParametricScoreValue q.val x * binomialThreeMass q.val x) q.val := by
  have hq : q.val ≠ 0 := q.property.1.ne'
  have hr : 1-q.val ≠ 0 := (sub_pos.mpr q.property.2).ne'
  have hh := (((hasDerivAt_id q.val).pow x).mul
    (((hasDerivAt_const q.val (1 : ℝ)).sub (hasDerivAt_id q.val)).pow (3-x))).const_mul
      (Nat.choose 3 x : ℝ)
  convert! hh using 1
  · funext t
    dsimp [binomialThreeMass]
    ring
  · interval_cases x <;> norm_num [binomialThreeParametricScoreValue, binomialThreeMass] <;>
      field_simp <;> ring

theorem binomialThreeLogMass_deriv (q : BinomialThreeParameter) {x : ℕ} (hx : x ≤ 3) :
    HasDerivAt (fun t => Real.log (binomialThreeMass t x)) (binomialThreeParametricScoreValue q.val x) q.val := by
  have hm := (binomialThreeMass_pos q hx).ne'
  simpa only [mul_div_cancel_right₀ _ hm] using (binomialThreeMass_deriv q hx).log hm

theorem binomialThreeLaw_mean (q : BinomialThreeParameter) :
    (∫ x, (x : ℝ) ∂binomialThreeLaw q) = 3*q.val := by
  rw [binomialThreeLaw_integral]
  norm_num
  ring

theorem binomialThreeLaw_variance (q : BinomialThreeParameter) :
    (∫ x, ((x : ℝ)-3*q.val)^2 ∂binomialThreeLaw q) = 3*q.val*(1-q.val) := by
  rw [binomialThreeLaw_integral]
  norm_num
  ring

theorem binomialThreeParametricScoreValue_centered (q : BinomialThreeParameter) :
    (∫ x, binomialThreeParametricScoreValue q.val x ∂binomialThreeLaw q) = 0 := by
  rw [binomialThreeLaw_integral]
  simp only [binomialThreeParametricScoreValue, smul_eq_mul]
  have hq : q.val ≠ 0 := q.property.1.ne'
  have hr : 1-q.val ≠ 0 := (sub_pos.mpr q.property.2).ne'
  norm_num
  field_simp
  ring

theorem binomialThreeParametricScoreValue_secondMoment (q : BinomialThreeParameter) :
    (∫ x, (binomialThreeParametricScoreValue q.val x)^2 ∂binomialThreeLaw q) = 3/(q.val*(1-q.val)) := by
  have he (x : ℕ) : (binomialThreeParametricScoreValue q.val x)^2 =
      ((x : ℝ)-3*q.val)^2/(q.val*(1-q.val))^2 := div_pow _ _ _
  simp_rw [he]
  rw [integral_div, binomialThreeLaw_variance]
  have hq : q.val ≠ 0 := q.property.1.ne'
  have hr : 1-q.val ≠ 0 := (sub_pos.mpr q.property.2).ne'
  field_simp

def binomialThreeParametricScore (q : BinomialThreeParameter) : Score (binomialThreeLaw q) 1 where
  toFun x := binomialThreeParametricScoreValue q.val x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := (memLp_two_iff_integrable_sq_norm Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_binomial _)
  centered := by
    rw [integral_smul_const, binomialThreeParametricScoreValue_centered, zero_smul]

theorem binomialThreeParametricScore_center (x : ℕ) :
    (binomialThreeParametricScore ⟨1/2, by norm_num, by norm_num⟩).toFun x = binomialThreeScore.toFun x := by
  simp only [binomialThreeParametricScore, binomialThreeScore, binomialThreeParametricScoreValue,
    binomialThreeScoreValue]
  congr 1
  ring

theorem binomialThreeLaw_injective : Function.Injective binomialThreeLaw := by
  intro q r he
  have hh := congrArg (fun μ : Measure ℕ => ∫ x, (x : ℝ) ∂μ) he
  rw [binomialThreeLaw_mean, binomialThreeLaw_mean] at hh
  apply Subtype.ext
  linarith

theorem binomialThreeParametricScore_fisher (q : BinomialThreeParameter) :
    fisherInformation (binomialThreeParametricScore q) =
      (3/(q.val*(1-q.val))) • ContinuousLinearMap.id ℝ (E 1) := by
  apply selfAdjoint_eq_of_quadratic_eq (fisherInformation_selfAdjoint _)
    (by simp only [map_smul, ContinuousLinearMap.adjoint_id])
  intro h
  rw [fisherInformation_quadratic]
  have he (x : ℕ) : ⟪(binomialThreeParametricScore q).toFun x, h⟫ =
      binomialThreeParametricScoreValue q.val x*h 0 := by
    simp [binomialThreeParametricScore, inner_smul_left, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  simp_rw [he, mul_pow]
  rw [integral_mul_const, binomialThreeParametricScoreValue_secondMoment]
  simp [PiLp.inner_apply, pow_two, mul_comm, mul_left_comm]

theorem binomialThreeParametricScore_fisher_posDef (q : BinomialThreeParameter) :
    (operatorMatrix 1 (fisherInformation (binomialThreeParametricScore q))).PosDef := by
  rw [binomialThreeParametricScore_fisher, map_smul]
  have hid : operatorMatrix 1 (ContinuousLinearMap.id ℝ (E 1)) = 1 := LinearMap.toMatrix_id _
  rw [hid]
  exact Matrix.PosDef.one.smul (div_pos (by norm_num) (mul_pos q.property.1 (sub_pos.mpr q.property.2)))

theorem binomialThreeParametricScore_fisher_continuous :
    Continuous (fun q : BinomialThreeParameter => fisherInformation (binomialThreeParametricScore q)) := by
  simp_rw [binomialThreeParametricScore_fisher]
  apply Continuous.fun_smul _ continuous_const
  apply Continuous.div continuous_const
    (continuous_subtypeVal.fun_mul (continuous_const.fun_sub continuous_subtypeVal))
  intro q
  exact mul_ne_zero q.property.1.ne' (sub_pos.mpr q.property.2).ne'

/-- Actual counting density, also zero beyond the four-point support. -/
def binomialThreeDensity (q : ℝ) (x : ℕ) : ℝ≥0 := Real.toNNReal (binomialThreeMass q x)

theorem binomialThreeMass_nonneg (q : BinomialThreeParameter) (x : ℕ) :
    0 ≤ binomialThreeMass q.val x := by
  unfold binomialThreeMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg q.property.1.le _))
    (pow_nonneg (sub_pos.mpr q.property.2).le _)

theorem binomialThreeDensity_coe (q : BinomialThreeParameter) (x : ℕ) :
    (binomialThreeDensity q.val x : ℝ) = binomialThreeMass q.val x :=
  Real.coe_toNNReal _ (binomialThreeMass_nonneg q x)

theorem binomialThreeLaw_eq_withDensity (q : BinomialThreeParameter) :
    binomialThreeLaw q = (Measure.count : Measure ℕ).withDensity
      (fun x => (binomialThreeDensity q.val x : ℝ≥0∞)) := by
  apply Measure.ext_of_singleton
  intro x
  rw [binomialThreeLaw, binomial_singleton, withDensity_apply _ (measurableSet_singleton x)]
  simp only [lintegral_singleton, Measure.count_singleton, mul_one]
  rfl

theorem binomialThreeMass_contDiff (x : ℕ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (fun q => binomialThreeMass q x) := by
  unfold binomialThreeMass
  fun_prop

/-- Pointwise square-root derivative, including all zero-mass sample points. -/
theorem binomialThreeSqrtMass_deriv (q : BinomialThreeParameter) (x : ℕ) :
    HasDerivAt (fun t => Real.sqrt (binomialThreeMass t x))
      ((1/2)*binomialThreeParametricScoreValue q.val x*Real.sqrt (binomialThreeMass q.val x)) q.val := by
  by_cases hx : x ≤ 3
  · have hm := binomialThreeMass_pos q hx
    have hr : Real.sqrt (binomialThreeMass q.val x) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    convert! (binomialThreeMass_deriv q hx).sqrt hm.ne' using 1
    field_simp
    rw [Real.sq_sqrt hm.le]
  · have he (t : ℝ) : binomialThreeMass t x = 0 := by
      simp [binomialThreeMass, Nat.choose_eq_zero_of_lt (lt_of_not_ge hx)]
    simp only [he, Real.sqrt_zero, mul_zero]
    exact hasDerivAt_const _ _

theorem binomialThreeSqrtMass_contDiff (x : ℕ) (r : WithTop ℕ∞) :
    ContDiffOn ℝ r (fun q => Real.sqrt (binomialThreeMass q x)) (Set.Ioo (0 : ℝ) 1) := by
  by_cases hx : x ≤ 3
  · apply (binomialThreeMass_contDiff x r).contDiffOn.sqrt
    intro q hq
    exact (binomialThreeMass_pos ⟨q, hq⟩ hx).ne'
  · have he (q : ℝ) : binomialThreeMass q x = 0 := by
      simp [binomialThreeMass, Nat.choose_eq_zero_of_lt (lt_of_not_ge hx)]
    simp only [he, Real.sqrt_zero]
    exact contDiffOn_const

/-- The same open probability interval in Euclidean parameter coordinates. -/
def binomialThreeDomain : Set (E 1) := {q | q 0 ∈ Set.Ioo (0 : ℝ) 1}

/-- The manuscript's central success probability in Euclidean coordinates. -/
def binomialThreeCenter : binomialThreeDomain :=
  ⟨WithLp.toLp 2 (fun _ => 1/2), by constructor <;> norm_num⟩

abbrev binomialThreeRealParameter (q : binomialThreeDomain) : BinomialThreeParameter :=
  ⟨q.val 0, q.property⟩

theorem binomialThreeDomain_isOpen : IsOpen binomialThreeDomain :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

theorem binomialThreeMass_extension (q : ℝ) :
    initialSegmentExtension (fun i : Fin 4 => binomialThreeMass q i.val) = binomialThreeMass q := by
  funext x
  unfold initialSegmentExtension
  split
  · rfl
  · simp [binomialThreeMass, Nat.choose_eq_zero_of_lt (by omega : 3 < x)]

def binomialThreeSqrtMap (q : E 1) : Lp ℝ 2 (Measure.count : Measure ℕ) :=
  initialSegmentCountingLp 4 2 (fun i => Real.sqrt (binomialThreeMass (q 0) i.val))

def binomialThreeSqrtDerivative (q : binomialThreeDomain) :
    E 1 →L[ℝ] Lp ℝ 2 (Measure.count : Measure ℕ) :=
  (initialSegmentCountingLp 4 2).comp (ContinuousLinearMap.pi (fun i =>
    ((1/2)*binomialThreeParametricScoreValue (q.val 0) i.val*Real.sqrt (binomialThreeMass (q.val 0) i.val)) •
      EuclideanSpace.proj 0))

theorem binomialThreeSqrtMap_hasFDerivAt (q : binomialThreeDomain) :
    HasFDerivAt binomialThreeSqrtMap (binomialThreeSqrtDerivative q) q.val := by
  apply (initialSegmentCountingLp 4 2).hasFDerivAt.comp
  apply hasFDerivAt_pi.mpr
  intro i
  convert! (binomialThreeSqrtMass_deriv (binomialThreeRealParameter q) i.val).comp_hasFDerivAt q.val
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt using 1

theorem binomialThreeSqrtMap_coe (q : binomialThreeDomain) :
    (binomialThreeSqrtMap q.val : ℕ → ℝ) =ᵐ[Measure.count]
      (fun x => Real.sqrt (binomialThreeDensity (q.val 0) x : ℝ)) := by
  filter_upwards [initialSegmentCountingLp_coe 2
    (fun i : Fin 4 => Real.sqrt (binomialThreeMass (q.val 0) i.val))] with x hx
  change initialSegmentCountingLp 4 2 _ x = _
  rw [hx, binomialThreeDensity_coe (binomialThreeRealParameter q)]
  unfold initialSegmentExtension
  split
  · rfl
  · simp [binomialThreeMass, Nat.choose_eq_zero_of_lt (by omega : 3 < x)]

def binomialThreeDensityScore (q : binomialThreeDomain) :
    Score ((Measure.count : Measure ℕ).withDensity (fun x => (binomialThreeDensity (q.val 0) x : ℝ≥0∞))) 1 where
  toFun := (binomialThreeParametricScore (binomialThreeRealParameter q)).toFun
  memLp := by
    rw [← binomialThreeLaw_eq_withDensity (binomialThreeRealParameter q)]
    exact (binomialThreeParametricScore (binomialThreeRealParameter q)).memLp
  centered := by
    rw [← binomialThreeLaw_eq_withDensity (binomialThreeRealParameter q)]
    exact (binomialThreeParametricScore (binomialThreeRealParameter q)).centered

theorem binomialThreeSqrtDerivative_coe (q : binomialThreeDomain) (h : E 1) :
    (binomialThreeSqrtDerivative q h : ℕ → ℝ) =ᵐ[Measure.count]
      (fun x => (1/2)*⟪(binomialThreeDensityScore q).toFun x, h⟫*
        Real.sqrt (binomialThreeDensity (q.val 0) x : ℝ)) := by
  have he := initialSegmentCountingLp_coe 2 (fun i : Fin 4 =>
    ((1/2)*binomialThreeParametricScoreValue (q.val 0) i.val*Real.sqrt (binomialThreeMass (q.val 0) i.val))*h 0)
  filter_upwards [he] with x hx
  change initialSegmentCountingLp 4 2 (fun i : Fin 4 =>
    ((1/2)*binomialThreeParametricScoreValue (q.val 0) i.val*Real.sqrt (binomialThreeMass (q.val 0) i.val))*h 0) x = _
  rw [hx, binomialThreeDensity_coe (binomialThreeRealParameter q)]
  have hi : ⟪(binomialThreeDensityScore q).toFun x, h⟫ = binomialThreeParametricScoreValue (q.val 0) x*h 0 := by
    simp [binomialThreeDensityScore, binomialThreeParametricScore, binomialThreeRealParameter,
      inner_smul_left, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hi]
  unfold initialSegmentExtension
  split
  · ring
  · simp [binomialThreeMass, Nat.choose_eq_zero_of_lt (by omega : 3 < x)]

def binomialThreeDQM : DQMDensityModel (Measure.count : Measure ℕ) binomialThreeDomain where
  open_domain := binomialThreeDomain_isOpen
  density q := binomialThreeDensity (q 0)
  measurable_density := fun _ => Measurable.of_discrete.aemeasurable
  probability := fun q => by
    rw [← binomialThreeLaw_eq_withDensity (binomialThreeRealParameter q)]
    infer_instance
  score := binomialThreeDensityScore
  sqrtDensityMap := binomialThreeSqrtMap
  sqrtDensityMap_eq := binomialThreeSqrtMap_coe
  derivative := binomialThreeSqrtDerivative
  dqm := binomialThreeSqrtMap_hasFDerivAt
  derivative_eq := binomialThreeSqrtDerivative_coe

theorem binomialThreeDQM_law (q : binomialThreeDomain) :
    (Measure.count : Measure ℕ).withDensity (fun x => (binomialThreeDQM.density q.val x : ℝ≥0∞)) =
      binomialThreeLaw (binomialThreeRealParameter q) :=
  (binomialThreeLaw_eq_withDensity (binomialThreeRealParameter q)).symm

theorem binomialThreeDQM_densityL1_eq (q : binomialThreeDomain) :
    binomialThreeDQM.densityL1Map q.val =
      initialSegmentCountingLp 4 1 (fun i => binomialThreeMass (q.val 0) i.val) := by
  apply Lp.ext
  filter_upwards [binomialThreeDQM.densityL1Map_coe q,
    initialSegmentCountingLp_coe 1 (fun i : Fin 4 => binomialThreeMass (q.val 0) i.val)] with x hx hy
  rw [hx, hy, binomialThreeMass_extension]
  exact binomialThreeDensity_coe (binomialThreeRealParameter q) x

theorem binomialThreeDQM_densityL1_contDiff (r : WithTop ℕ∞) :
    ContDiffOn ℝ r binomialThreeDQM.densityL1Map binomialThreeDomain := by
  have hh : ContDiff ℝ r (fun q : E 1 => initialSegmentCountingLp 4 1
      (fun i => binomialThreeMass (q 0) i.val)) := by
    apply (initialSegmentCountingLp 4 1).contDiff.comp
    apply contDiff_pi.mpr
    intro i
    convert! (binomialThreeMass_contDiff i.val r).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff using 1
  exact hh.contDiffOn.congr (fun q hq => binomialThreeDQM_densityL1_eq ⟨q, hq⟩)

theorem binomialThreeDQM_score (q : binomialThreeDomain) :
    (binomialThreeDQM.score q).toFun = (binomialThreeParametricScore (binomialThreeRealParameter q)).toFun := rfl

theorem binomialThreeDQM_fisher (q : binomialThreeDomain) :
    fisherInformation (binomialThreeDQM.score q) =
      fisherInformation (binomialThreeParametricScore (binomialThreeRealParameter q)) := by
  apply ContinuousLinearMap.ext
  intro h
  change (∫ x, ⟪(binomialThreeParametricScore (binomialThreeRealParameter q)).toFun x, h⟫ •
    (binomialThreeParametricScore (binomialThreeRealParameter q)).toFun x
      ∂(Measure.count : Measure ℕ).withDensity (fun x => (binomialThreeDensity (q.val 0) x : ℝ≥0∞))) = _
  rw [← binomialThreeLaw_eq_withDensity (binomialThreeRealParameter q)]
  rfl

theorem binomialThreeDQM_fisher_posDef (q : binomialThreeDomain) :
    (operatorMatrix 1 (fisherInformation (binomialThreeDQM.score q))).PosDef := by
  rw [binomialThreeDQM_fisher]
  exact binomialThreeParametricScore_fisher_posDef _

theorem binomialThreeDQM_fisher_continuous :
    Continuous (fun q : binomialThreeDomain => operatorMatrix 1 (fisherInformation (binomialThreeDQM.score q))) := by
  simp_rw [binomialThreeDQM_fisher]
  apply (operatorMatrix 1).continuous.comp
  apply binomialThreeParametricScore_fisher_continuous.comp
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtypeVal).subtype_mk _

theorem binomialThreeDQM_injOn :
    Set.InjOn (fun θ : E 1 => (Measure.count : Measure ℕ).withDensity
      (fun x => (binomialThreeDQM.density θ x : ℝ≥0∞))) binomialThreeDomain := by
  intro q hq r hr he
  have hh : binomialThreeLaw (binomialThreeRealParameter ⟨q, hq⟩) =
      binomialThreeLaw (binomialThreeRealParameter ⟨r, hr⟩) := by
    rw [← binomialThreeDQM_law ⟨q, hq⟩, ← binomialThreeDQM_law ⟨r, hr⟩]
    exact he
  have hv := congrArg Subtype.val (binomialThreeLaw_injective hh)
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact hv

/-- A probability law at every real input, obtained by clipping q to [0,1]. -/
def binomialThreeExtendedLaw (q : ℝ) : Measure ℕ :=
  binomial 3 (Set.projIcc 0 1 (by norm_num) q)

instance binomialThreeExtendedLaw_isProbability (q : ℝ) : IsProbabilityMeasure (binomialThreeExtendedLaw q) := by
  unfold binomialThreeExtendedLaw
  infer_instance

theorem binomialThreeExtendedLaw_eq (q : BinomialThreeParameter) :
    binomialThreeExtendedLaw q.val = binomialThreeLaw q := by
  unfold binomialThreeExtendedLaw binomialThreeLaw
  rw [Set.projIcc_of_mem _ ⟨q.property.1.le, q.property.2.le⟩]

theorem binomialThreeDQM_extendedLaw (q : binomialThreeDomain) :
    (Measure.count : Measure ℕ).withDensity (fun x => (binomialThreeDQM.density q.val x : ℝ≥0∞)) =
      binomialThreeExtendedLaw (q.val 0) := by
  rw [binomialThreeDQM_law, binomialThreeExtendedLaw_eq (binomialThreeRealParameter q)]

/-- Almost-everywhere properties hold at every one of the four positive-mass central atoms. -/
theorem binomialThreeCenter_ae_iff (P : ℕ → Prop) :
    (∀ᵐ x ∂binomialThreeCenterLaw, P x) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  unfold binomialThreeCenterLaw
  rw [binomial_eq_sum_dirac]
  norm_num [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, ae_add_measure_iff]
  tauto

/-- The four observation cells, with zero as the baseline. Values outside the
actual binomial support are merged into that baseline cell. -/
def binomialThreeCell : ℕ → Option (Fin 3)
  | 0 => none
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | _ => none

theorem binomialThreeCell_measurable : Measurable binomialThreeCell := .of_discrete

/-- Recover the actual observation from its full four-cell label. -/
def binomialThreeCellDecode (a : Option (Fin 3)) : ℕ := a.elim 0 (fun i => i.val + 1)

theorem binomialThreeCellDecode_ae :
    ∀ᵐ x ∂binomialThreeCenterLaw, binomialThreeCellDecode (binomialThreeCell x) = x := by
  rw [binomialThreeCenter_ae_iff]
  norm_num [binomialThreeCell, binomialThreeCellDecode]

/-- Center probabilities in nonbaseline coordinates; the omitted mass is 1/8. -/
def binomialThreeCategoricalCenter : CategoricalParameter 3 :=
  ⟨WithLp.toLp 2 ![3/8, 3/8, 1/8], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

/-- The four-cell law is the actual central Binomial law pushed forward, not a
separate Gaussian approximation or an assumed categorical experiment. -/
theorem binomialThreeCell_centerLaw :
    binomialThreeCenterLaw.map binomialThreeCell = categoricalLaw binomialThreeCategoricalCenter := by
  apply Measure.ext_of_singleton
  intro a
  rw [categoricalLaw_singleton, binomialThreeCenterLaw, binomial_eq_sum_dirac,
    Measure.map_finset_sum binomialThreeCell_measurable.aemeasurable]
  simp only [Measure.map_smul _ Measurable.of_discrete.aemeasurable, Measure.map_dirac]
  cases a with
  | none =>
      norm_num [binomialThreeCell, binomialThreeCategoricalCenter, categoricalWeight,
        ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Fin.sum_univ_succ, Pi.single_apply]
  | some i => fin_cases i <;>
      norm_num [binomialThreeCell, binomialThreeCategoricalCenter, categoricalWeight,
        ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Fin.sum_univ_succ, Pi.single_apply] <;>
        simp [Fin.ext_iff]

/-- The derivative of the three nonbaseline probabilities at one half. -/
def binomialThreeCountDerivative : E 1 →L[ℝ] E 3 :=
  (EuclideanSpace.proj 0).smulRight (WithLp.toLp 2 ![-3/4, 3/4, 3/4])

theorem binomialThreeCountDerivative_apply (h : E 1) :
    binomialThreeCountDerivative h = h 0 • WithLp.toLp 2 ![-3/4, 3/4, 3/4] := rfl

end FormalDP
