import FormalDP.Probability.Gamma
import FormalDP.Statistics.Scores.Basic

/-!
# Scores of the Gamma family with known shape

Actual rate, scale and mean log-density derivatives, centered L² scores, Fisher
information and absolute score moments. These fixed-law results do not
assert the L² differentiability of the whole density family; that model
regularity is proved separately in `Gamma/Regularity`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP

def gammaRateScoreValue (a r x : ℝ) : ℝ := a/r-x

def gammaScaleScoreValue (a b x : ℝ) : ℝ := (x-a*b)/b^2

/-- The actual density derivative with respect to rate, including observations
outside the support where both sides vanish. -/
theorem gammaPDFReal_hasDerivAt_rate {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t => gammaPDFReal a t x)
      (gammaPDFReal a r x * gammaRateScoreValue a r x) r := by
  by_cases hx : 0 ≤ x
  · have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl hr.ne')
    have he := (((hasDerivAt_id r).mul_const x).neg).exp
    have hd := ((hp.div_const (Real.Gamma a)).mul_const (x^(a-1))).mul he
    convert! hd using 1
    · ext t; simp [gammaPDFReal, hx]
    · simp only [gammaPDFReal, ite_eq_left hx, gammaRateScoreValue, id_eq, Pi.neg_apply]
      rw [Real.rpow_sub_one hr.ne']
      field_simp
      ring
  · simpa only [gammaPDFReal, ite_eq_right hx, zero_mul] using hasDerivAt_const r (0 : ℝ)

theorem gammaLogDensity_hasDerivAt_rate {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (gammaPDFReal a t x)) (gammaRateScoreValue a r x) r := by
  have hp := gammaPDFReal_pos ha hr hx
  convert! (gammaPDFReal_hasDerivAt_rate ha hr x).log hp.ne' using 1
  rw [mul_div_cancel_left₀ _ hp.ne']

/-- Scale is the reciprocal of rate, with the original observation law. -/
theorem gammaPDFReal_hasDerivAt_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun t => gammaPDFReal a t⁻¹ x)
      (gammaPDFReal a b⁻¹ x * gammaScaleScoreValue a b x) b := by
  have hd := (gammaPDFReal_hasDerivAt_rate ha (inv_pos.mpr hb) x).comp b
    (hasDerivAt_inv hb.ne')
  convert! hd using 1
  simp only [gammaRateScoreValue, gammaScaleScoreValue]
  field_simp
  ring

theorem gammaLogDensity_hasDerivAt_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (gammaPDFReal a t⁻¹ x))
      (gammaScaleScoreValue a b x) b := by
  have hp := gammaPDFReal_pos ha (inv_pos.mpr hb) hx
  convert! (gammaPDFReal_hasDerivAt_scale ha hb x).log hp.ne' using 1
  rw [mul_div_cancel_left₀ _ hp.ne']

theorem gammaRateScoreValue_memLp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MemLp (gammaRateScoreValue a r) 2 (gammaMeasure a r) := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  exact (memLp_const (a/r)).sub (gamma_memLp_two ha hr)

theorem gammaRateScoreValue_centered {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, gammaRateScoreValue a r x ∂gammaMeasure a r) = 0 := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  simp only [gammaRateScoreValue]
  rw [integral_sub (integrable_const _) (gamma_integrable_id ha hr),
    gamma_integral_id ha hr]
  simp

theorem gammaRateScoreValue_secondMoment {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, (gammaRateScoreValue a r x)^2 ∂gammaMeasure a r) = a/r^2 := by
  calc
    _ = ∫ x, (x-a/r)^2 ∂gammaMeasure a r := integral_congr_ae
      (Filter.Eventually.of_forall fun x => by dsimp [gammaRateScoreValue]; ring)
    _ = _ := gamma_integral_centered_sq ha hr

theorem gammaRateScoreValue_absMean {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, |gammaRateScoreValue a r x| ∂gammaMeasure a r) =
      2*a^a * Real.exp (-a)/(r*Real.Gamma a) := by
  simp only [gammaRateScoreValue, abs_sub_comm (a/r)]
  exact gamma_integral_centered_abs ha hr

def gammaRateScore (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Score (gammaMeasure a r) 1 where
  toFun x := gammaRateScoreValue a r x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := (gammaRateScoreValue_memLp ha hr).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
  centered := by rw [integral_smul_const, gammaRateScoreValue_centered ha hr, zero_smul]

theorem gammaRateScore_apply {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    (gammaRateScore a r ha hr).toFun x 0 = gammaRateScoreValue a r x := by
  simp [gammaRateScore, EuclideanSpace.basisFun_apply]

theorem gammaScaleScoreValue_memLp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MemLp (gammaScaleScoreValue a b) 2 (gammaMeasure a b⁻¹) := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
  have h : MemLp (fun x : ℝ => (b^2)⁻¹ * (x-a*b)) 2 (gammaMeasure a b⁻¹) :=
    ((gamma_memLp_two ha (inv_pos.mpr hb)).sub (memLp_const (a*b))).const_mul ((b^2)⁻¹)
  exact (memLp_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp [gammaScaleScoreValue]; ring)).mp h

theorem gammaScaleScoreValue_centered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, gammaScaleScoreValue a b x ∂gammaMeasure a b⁻¹) = 0 := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
  simp only [gammaScaleScoreValue]
  rw [integral_div, integral_sub (gamma_integrable_id ha (inv_pos.mpr hb)) (integrable_const _),
    gamma_integral_id ha (inv_pos.mpr hb)]
  simp

theorem gammaScaleScoreValue_secondMoment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, (gammaScaleScoreValue a b x)^2 ∂gammaMeasure a b⁻¹) = a/b^2 := by
  have he : a/b⁻¹ = a*b := by simp
  simp only [gammaScaleScoreValue, div_pow]
  rw [integral_div, ← he, gamma_integral_centered_sq ha (inv_pos.mpr hb)]
  field_simp

theorem gammaScaleScoreValue_absMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, |gammaScaleScoreValue a b x| ∂gammaMeasure a b⁻¹) =
      2*a^a * Real.exp (-a)/(b*Real.Gamma a) := by
  have he : a/b⁻¹ = a*b := by simp
  simp only [gammaScaleScoreValue, abs_div, abs_of_nonneg (sq_nonneg b)]
  rw [integral_div, ← he, gamma_integral_centered_abs ha (inv_pos.mpr hb)]
  field_simp

def gammaScaleScore (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Score (gammaMeasure a b⁻¹) 1 where
  toFun x := gammaScaleScoreValue a b x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := (gammaScaleScoreValue_memLp ha hb).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
  centered := by rw [integral_smul_const, gammaScaleScoreValue_centered ha hb, zero_smul]

theorem gammaScaleScore_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (gammaScaleScore a b ha hb).toFun x 0 = gammaScaleScoreValue a b x := by
  simp [gammaScaleScore, EuclideanSpace.basisFun_apply]

theorem gammaRateScore_fisher {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    operatorMatrix 1 (fisherInformation (gammaRateScore a r ha hr)) =
      (a/r^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [operatorMatrix_apply, fisherInformation_quadratic]
  simp only [gammaRateScore, inner_smul_left, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.single_apply, if_true,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  exact gammaRateScoreValue_secondMoment ha hr

theorem gammaScaleScore_fisher {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    operatorMatrix 1 (fisherInformation (gammaScaleScore a b ha hb)) =
      (a/b^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  letI := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [operatorMatrix_apply, fisherInformation_quadratic]
  simp only [gammaScaleScore, inner_smul_left, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.single_apply, if_true,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  exact gammaScaleScoreValue_secondMoment ha hb

theorem gammaRateScore_fisher_posDef {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (operatorMatrix 1 (fisherInformation (gammaRateScore a r ha hr))).PosDef := by
  rw [gammaRateScore_fisher ha hr]
  exact Matrix.PosDef.one.smul (by positivity)

theorem gammaScaleScore_fisher_posDef {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (operatorMatrix 1 (fisherInformation (gammaScaleScore a b ha hb))).PosDef := by
  rw [gammaScaleScore_fisher ha hb]
  exact Matrix.PosDef.one.smul (by positivity)

/-- Mean parameter μ, with known shape a and actual rate a/μ. -/
def gammaMeanScoreValue (a m x : ℝ) : ℝ := a*(x-m)/m^2

theorem gammaPDFReal_hasDerivAt_mean {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun t => gammaPDFReal a (a/t) x)
      (gammaPDFReal a (a/m) x * gammaMeanScoreValue a m x) m := by
  have hd := (gammaPDFReal_hasDerivAt_rate ha (div_pos ha hm) x).comp m
    ((hasDerivAt_inv hm.ne').const_mul a)
  convert! hd using 1
  simp only [gammaRateScoreValue, gammaMeanScoreValue]
  field_simp
  ring

theorem gammaLogDensity_hasDerivAt_mean {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.log (gammaPDFReal a (a/t) x))
      (gammaMeanScoreValue a m x) m := by
  have hp := gammaPDFReal_pos ha (div_pos ha hm) hx
  convert! (gammaPDFReal_hasDerivAt_mean ha hm x).log hp.ne' using 1
  rw [mul_div_cancel_left₀ _ hp.ne']

theorem gammaMeanScoreValue_memLp {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    MemLp (gammaMeanScoreValue a m) 2 (gammaMeasure a (a/m)) := by
  letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha hm)
  have h : MemLp (fun x : ℝ => (a/m^2) * (x-m)) 2 (gammaMeasure a (a/m)) :=
    ((gamma_memLp_two ha (div_pos ha hm)).sub (memLp_const m)).const_mul (a/m^2)
  exact (memLp_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp [gammaMeanScoreValue]; ring)).mp h

theorem gammaMeanScoreValue_centered {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    (∫ x, gammaMeanScoreValue a m x ∂gammaMeasure a (a/m)) = 0 := by
  letI := isProbabilityMeasure_gammaMeasure ha (div_pos ha hm)
  simp only [gammaMeanScoreValue]
  rw [integral_div, integral_const_mul,
    integral_sub (gamma_integrable_id ha (div_pos ha hm)) (integrable_const _),
    gamma_integral_id ha (div_pos ha hm)]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  ring

theorem gammaMeanScoreValue_secondMoment {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    (∫ x, (gammaMeanScoreValue a m x)^2 ∂gammaMeasure a (a/m)) = a/m^2 := by
  have he : a/(a/m) = m := by field_simp
  have hc := gamma_integral_centered_sq ha (div_pos ha hm)
  rw [he] at hc
  simp only [gammaMeanScoreValue, div_pow, mul_pow]
  rw [integral_div, integral_const_mul, hc]
  field_simp

theorem gammaMeanScoreValue_absMean {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    (∫ x, |gammaMeanScoreValue a m x| ∂gammaMeasure a (a/m)) =
      2*a^a * Real.exp (-a)/(m*Real.Gamma a) := by
  have he : a/(a/m) = m := by field_simp
  have hc := gamma_integral_centered_abs ha (div_pos ha hm)
  rw [he] at hc
  simp only [gammaMeanScoreValue, abs_div, abs_of_nonneg (sq_nonneg m), abs_mul, abs_of_pos ha]
  rw [integral_div, integral_const_mul, hc]
  field_simp

def gammaMeanScore (a m : ℝ) (ha : 0 < a) (hm : 0 < m) :
    Score (gammaMeasure a (a/m)) 1 where
  toFun x := gammaMeanScoreValue a m x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := (gammaMeanScoreValue_memLp ha hm).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
  centered := by rw [integral_smul_const, gammaMeanScoreValue_centered ha hm, zero_smul]

theorem gammaMeanScore_apply {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (x : ℝ) :
    (gammaMeanScore a m ha hm).toFun x 0 = gammaMeanScoreValue a m x := by
  simp [gammaMeanScore, EuclideanSpace.basisFun_apply]

theorem gammaMeanScore_fisher {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    operatorMatrix 1 (fisherInformation (gammaMeanScore a m ha hm)) =
      (a/m^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [operatorMatrix_apply, fisherInformation_quadratic]
  simp only [gammaMeanScore, inner_smul_left, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.single_apply, if_true,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  exact gammaMeanScoreValue_secondMoment ha hm

theorem gammaMeanScore_fisher_posDef {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    (operatorMatrix 1 (fisherInformation (gammaMeanScore a m ha hm))).PosDef := by
  rw [gammaMeanScore_fisher ha hm]
  exact Matrix.PosDef.one.smul (by positivity)


/-- The actual exponential rate law is the shape-one Gamma law. -/
def exponentialRateScore (r : ℝ) (hr : 0 < r) : Score (expMeasure r) 1 :=
  gammaRateScore 1 r zero_lt_one hr

/-- Exponential mean m is the Gamma scale parameter when the shape is one. -/
def exponentialMeanScore (m : ℝ) (hm : 0 < m) : Score (expMeasure m⁻¹) 1 :=
  gammaScaleScore 1 m zero_lt_one hm

theorem exponentialRateScore_apply {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (exponentialRateScore r hr).toFun x 0 = 1/r-x := by
  simpa [exponentialRateScore, gammaRateScoreValue] using
    gammaRateScore_apply (a := 1) zero_lt_one hr x

theorem exponentialMeanScore_apply {m : ℝ} (hm : 0 < m) (x : ℝ) :
    (exponentialMeanScore m hm).toFun x 0 = (x-m)/m^2 := by
  simpa [exponentialMeanScore, gammaScaleScoreValue] using
    gammaScaleScore_apply (a := 1) zero_lt_one hm x

theorem exponentialPDFReal_hasDerivAt_rate {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t => exponentialPDFReal t x)
      (exponentialPDFReal r x * (1/r-x)) r :=
  gammaPDFReal_hasDerivAt_rate zero_lt_one hr x

theorem exponentialPDFReal_hasDerivAt_mean {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun t => exponentialPDFReal t⁻¹ x)
      (exponentialPDFReal m⁻¹ x * ((x-m)/m^2)) m := by
  simpa only [exponentialPDFReal, gammaScaleScoreValue, one_mul] using
    gammaPDFReal_hasDerivAt_scale zero_lt_one hm x

theorem exponentialRateScore_absMean {r : ℝ} (hr : 0 < r) :
    (∫ x, |(exponentialRateScore r hr).toFun x 0| ∂expMeasure r) =
      2*Real.exp (-1)/r := by
  simp_rw [exponentialRateScore_apply, expMeasure]
  simpa only [gammaRateScoreValue, Real.one_rpow, Real.Gamma_one, mul_one] using
    gammaRateScoreValue_absMean zero_lt_one hr

theorem exponentialMeanScore_absMean {m : ℝ} (hm : 0 < m) :
    (∫ x, |(exponentialMeanScore m hm).toFun x 0| ∂expMeasure m⁻¹) =
      2*Real.exp (-1)/m := by
  simp_rw [exponentialMeanScore_apply, expMeasure]
  simpa only [gammaScaleScoreValue, Real.one_rpow, Real.Gamma_one, mul_one, one_mul] using
    gammaScaleScoreValue_absMean zero_lt_one hm

theorem exponentialRateScore_fisher {r : ℝ} (hr : 0 < r) :
    operatorMatrix 1 (fisherInformation (exponentialRateScore r hr)) =
      (1/r^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  gammaRateScore_fisher zero_lt_one hr

theorem exponentialMeanScore_fisher {m : ℝ} (hm : 0 < m) :
    operatorMatrix 1 (fisherInformation (exponentialMeanScore m hm)) =
      (1/m^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  gammaScaleScore_fisher zero_lt_one hm

end FormalDP
