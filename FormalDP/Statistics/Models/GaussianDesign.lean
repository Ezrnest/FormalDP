import FormalDP.Statistics.Models.GaussianLocation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.MGFAnalytic
/-!
# Gaussian-design product scores

The actual independent law of a standard Gaussian design and an arbitrary
response factor. The score `A(Y) • X` is centered even without centering `A`.
Its spherical law, radial moments and Fisher operator are proved from the
product measure. Canonical regression likelihood ratios identify the null law
and its pointwise parameter score (`eq:gauss-design-glm`, `eq:glm-absolute-score`).
Response normalization yields cumulant analyticity, L² amplitude and the null
Fisher formula. Under DQM, the actual model score is identified at zero.
Constructing DQM / L¹-C¹ for specific response families remains separate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {p : ℕ} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Independent standard Gaussian design and response law. -/
def gaussianDesignLaw (p : ℕ) (ν : Measure Y) : Measure (E p × Y) := (stdGaussian (E p)).prod ν
instance gaussianDesignLaw_probability : IsProbabilityMeasure (gaussianDesignLaw p ν) := by
  unfold gaussianDesignLaw
  infer_instance

/-- Product score at the independent center of a regression model. -/
def gaussianDesignScoreValue (A : Y → ℝ) (z : E p × Y) : E p := A z.2 • z.1

theorem gaussianDesignScoreValue_measurable {A : Y → ℝ} (hA : Measurable A) :
    Measurable (gaussianDesignScoreValue (p := p) A) :=
  (hA.comp measurable_snd).smul measurable_fst

omit [IsProbabilityMeasure ν] in
theorem gaussianDesignScoreValue_memLp {A : Y → ℝ} (hA : Measurable A) (hL : MemLp A 2 ν) :
    MemLp (gaussianDesignScoreValue (p := p) A) 2 (gaussianDesignLaw p ν) := by
  apply (memLp_two_iff_integrable_sq_norm (gaussianDesignScoreValue_measurable hA).aestronglyMeasurable).mpr
  have hx : Integrable (fun x : E p => ‖x‖^2) (stdGaussian (E p)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (E p))).norm.integrable_sq
  have hi := hx.mul_prod hL.integrable_sq
  simpa [gaussianDesignLaw, gaussianDesignScoreValue, norm_smul, mul_pow, sq_abs, mul_comm] using hi

theorem gaussianDesignScoreValue_centered {A : Y → ℝ} (hA : Measurable A) (hL : MemLp A 2 ν) :
    (∫ z, gaussianDesignScoreValue (p := p) A z ∂gaussianDesignLaw p ν) = 0 := by
  have hi := (gaussianDesignScoreValue_memLp hA hL (p := p)).integrable (by norm_num)
  unfold gaussianDesignLaw at hi ⊢
  rw [integral_prod _ hi]
  simp only [gaussianDesignScoreValue, integral_smul_const]
  rw [integral_smul, integral_id_stdGaussian, smul_zero]

/-- Centered L² product score; the response amplitude need not be centered. -/
def gaussianDesignScore {A : Y → ℝ} (hA : Measurable A) (hL : MemLp A 2 ν) :
    Score (gaussianDesignLaw p ν) p where
  toFun := gaussianDesignScoreValue A
  memLp := gaussianDesignScoreValue_memLp hA hL
  centered := gaussianDesignScoreValue_centered hA hL

theorem gaussianDesignScore_isSpherical {A : Y → ℝ} (hA : Measurable A) (hL : MemLp A 2 ν) :
    (gaussianDesignScore (p := p) hA hL).IsSpherical := by
  intro G
  have hG : MeasurePreserving G (stdGaussian (E p)) (stdGaussian (E p)) :=
    ⟨G.continuous.measurable, stdGaussian_map G⟩
  have hm := hG.prod (MeasurePreserving.id ν)
  have hd : IdentDistrib (fun z : E p × Y => z) (fun z : E p × Y => (G z.1,z.2))
      (gaussianDesignLaw p ν) (gaussianDesignLaw p ν) := by
    refine ⟨measurable_id.aemeasurable, hm.measurable.aemeasurable, ?_⟩
    exact Measure.map_id.trans hm.map_eq.symm
  have hh := hd.comp (gaussianDesignScoreValue_measurable hA)
  change IdentDistrib (fun z : E p × Y => A z.2 • z.1)
    (fun z : E p × Y => G (A z.2 • z.1)) _ _
  simpa only [Function.comp_def, gaussianDesignScoreValue, map_smul] using hh

theorem gaussianDesignScore_norm_mean {A : Y → ℝ} (hA : Measurable A) (hL : MemLp A 2 ν) :
    (∫ z, ‖(gaussianDesignScore (p := p) hA hL).toFun z‖ ∂gaussianDesignLaw p ν) =
      (∫ x : E p, ‖x‖ ∂stdGaussian (E p)) * (∫ y, |A y| ∂ν) := by
  simp only [gaussianDesignScore, gaussianDesignScoreValue, norm_smul, Real.norm_eq_abs]
  simpa only [gaussianDesignLaw, mul_comm] using integral_prod_mul
    (μ := stdGaussian (E p)) (ν := ν) (fun x : E p => ‖x‖) (fun y => |A y|)

theorem gaussianDesignScore_secondMoment {A : Y → ℝ} (hA : Measurable A) (hL : MemLp A 2 ν) :
    (∫ z, ‖(gaussianDesignScore (p := p) hA hL).toFun z‖^2 ∂gaussianDesignLaw p ν) =
      (p : ℝ) * (∫ y, (A y)^2 ∂ν) := by
  simp only [gaussianDesignScore, gaussianDesignScoreValue, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have he := integral_prod_mul (μ := stdGaussian (E p)) (ν := ν)
    (fun x : E p => ‖x‖^2) (fun y => (A y)^2)
  rw [standardGaussian_norm_secondMoment] at he
  simpa only [gaussianDesignLaw, mul_comm] using he

theorem gaussianDesignScore_fisher (hp : 0 < p) {A : Y → ℝ} (hA : Measurable A) (hL : MemLp A 2 ν) :
    fisherInformation (gaussianDesignScore (p := p) hA hL) =
      (∫ y, (A y)^2 ∂ν) • ContinuousLinearMap.id ℝ (E p) := by
  rw [(gaussianDesignScore_isSpherical hA hL).fisher_eq_scalar hp, gaussianDesignScore_secondMoment]
  congr 1
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  field_simp
theorem gaussianDesignScore_norm {A : Y → ℝ} (hA : Measurable A) (hL : MemLp A 2 ν) (z : E p × Y) :
    ‖(gaussianDesignScore hA hL).toFun z‖ = |A z.2| * ‖z.1‖ := by
  simp only [gaussianDesignScore, gaussianDesignScoreValue, norm_smul, Real.norm_eq_abs]

theorem gaussianDesignScore_secondMoment_pos (hp : 0 < p) {A : Y → ℝ}
    (hA : Measurable A) (hL : MemLp A 2 ν) (hsecond : 0 < ∫ y, (A y)^2 ∂ν) :
    0 < ∫ z, ‖(gaussianDesignScore (p := p) hA hL).toFun z‖^2 ∂gaussianDesignLaw p ν := by
  rw [gaussianDesignScore_secondMoment]
  exact mul_pos (Nat.cast_pos.mpr hp) hsecond

theorem gaussianDesignScore_norm_mean_pos (hp : 0 < p) {A : Y → ℝ}
    (hA : Measurable A) (hL : MemLp A 2 ν) (hsecond : 0 < ∫ y, (A y)^2 ∂ν) :
    0 < (∫ x : E p, ‖x‖ ∂stdGaussian (E p)) * (∫ y, |A y| ∂ν) := by
  rw [← gaussianDesignScore_norm_mean hA hL]
  exact (gaussianDesignScore hA hL).norm_mean_pos_of_secondMoment
    (gaussianDesignScore_secondMoment_pos hp hA hL hsecond)

/-- Likelihood ratio of a canonical response family relative to its law at zero. -/
def canonicalResponseWeight (T : Y → ℝ) (B : ℝ → ℝ) (κ η : ℝ) (y : Y) : ℝ :=
  Real.exp ((T y*η-(B η-B 0))/κ)

/-- Joint likelihood ratio under standard Gaussian design. -/
def canonicalGaussianWeight (T : Y → ℝ) (B : ℝ → ℝ) (κ : ℝ) (θ : E p) (z : E p × Y) : ℝ :=
  canonicalResponseWeight T B κ ⟪z.1,θ⟫ z.2

theorem canonicalGaussianWeight_measurable {T : Y → ℝ} {B : ℝ → ℝ}
    (hT : Measurable T) (hB : Measurable B) (κ : ℝ) (θ : E p) :
    Measurable (canonicalGaussianWeight T B κ θ) := by
  have hin : Measurable (fun z : E p × Y => ⟪z.1,θ⟫) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ θ).continuous.measurable.comp measurable_fst
  exact (((hT.comp measurable_snd).mul hin).sub ((hB.comp hin).sub_const (B 0))).div_const κ |>.exp

omit [MeasurableSpace Y] in
theorem canonicalGaussianWeight_zero (T : Y → ℝ) (B : ℝ → ℝ) (κ : ℝ) :
    canonicalGaussianWeight T B κ (0 : E p) = fun _ => 1 := by
  funext z
  simp [canonicalGaussianWeight, canonicalResponseWeight]

/-- Canonical regression law relative to the independent null distribution. -/
def canonicalGaussianLaw (ν : Measure Y) (T : Y → ℝ) (B : ℝ → ℝ) (κ : ℝ) (θ : E p) : Measure (E p × Y) :=
  (gaussianDesignLaw p ν).withDensity (fun z => ENNReal.ofReal (canonicalGaussianWeight T B κ θ z))

omit [IsProbabilityMeasure ν] in
theorem canonicalGaussianLaw_zero (T : Y → ℝ) (B : ℝ → ℝ) (κ : ℝ) :
    canonicalGaussianLaw ν T B κ (0 : E p) = gaussianDesignLaw p ν := by
  simp only [canonicalGaussianLaw, canonicalGaussianWeight_zero, ENNReal.ofReal_one]
  exact withDensity_one

instance canonicalGaussianNullLaw_probability (T : Y → ℝ) (B : ℝ → ℝ) (κ : ℝ) :
    IsProbabilityMeasure (canonicalGaussianLaw ν T B κ (0 : E p)) := by
  rw [canonicalGaussianLaw_zero]
  infer_instance

theorem canonicalGaussianLaw_probability {T : Y → ℝ} {B : ℝ → ℝ}
    (hT : Measurable T) (hB : Measurable B) (κ : ℝ)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) (θ : E p) :
    IsProbabilityMeasure (canonicalGaussianLaw ν T B κ θ) := by
  have hi (η : ℝ) : Integrable (canonicalResponseWeight T B κ η) ν := by
    by_contra hn
    have hh := hnorm η
    rw [integral_undef hn] at hh
    norm_num at hh
  have he (η : ℝ) : (∫⁻ y, ENNReal.ofReal (canonicalResponseWeight T B κ η y) ∂ν) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi η) (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le), hnorm]
    norm_num
  constructor
  rw [canonicalGaussianLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  change (∫⁻ z, ENNReal.ofReal (canonicalGaussianWeight T B κ θ z) ∂(stdGaussian (E p)).prod ν) = 1
  rw [lintegral_prod _ (canonicalGaussianWeight_measurable hT hB κ θ).ennreal_ofReal.aemeasurable]
  simp only [canonicalGaussianWeight, he, lintegral_const, measure_univ, mul_one]

omit [MeasurableSpace Y] in
theorem canonicalGaussian_logWeight (T : Y → ℝ) (B : ℝ → ℝ) (κ : ℝ) (θ : E p) (z : E p × Y) :
    Real.log (canonicalGaussianWeight T B κ θ z) = (T z.2*⟪z.1,θ⟫-(B ⟪z.1,θ⟫-B 0))/κ :=
  Real.log_exp _

omit [MeasurableSpace Y] in
theorem canonicalGaussian_logWeight_hasFDerivAt (T : Y → ℝ) {B : ℝ → ℝ} (κ : ℝ)
    (θ : E p) (z : E p × Y) {c : ℝ} (hB : HasDerivAt B c ⟪z.1,θ⟫) :
    HasFDerivAt (fun t => Real.log (canonicalGaussianWeight T B κ t z))
      (innerSL ℝ (((T z.2-c)/κ) • z.1)) θ := by
  have hi : HasFDerivAt (fun t : E p => ⟪z.1,t⟫) (innerSL ℝ z.1) θ := (innerSL ℝ z.1).hasFDerivAt
  have h := ((hi.const_mul (T z.2)).sub ((hB.comp_hasFDerivAt θ hi).sub_const (B 0))).const_smul κ⁻¹
  simp_rw [canonicalGaussian_logWeight]
  convert! h using 1
  · funext t
    simp [div_eq_mul_inv, mul_comm]
  · ext v
    simp [div_eq_mul_inv]
    ring

omit [MeasurableSpace Y] in
theorem canonicalGaussianWeight_hasFDerivAt (T : Y → ℝ) {B : ℝ → ℝ} (κ : ℝ)
    (θ : E p) (z : E p × Y) {c : ℝ} (hB : HasDerivAt B c ⟪z.1,θ⟫) :
    HasFDerivAt (fun t => canonicalGaussianWeight T B κ t z)
      (canonicalGaussianWeight T B κ θ z • innerSL ℝ (((T z.2-c)/κ) • z.1)) θ := by
  have hh := (canonicalGaussian_logWeight_hasFDerivAt T κ θ z hB).exp
  have hp (t : E p) : 0 < canonicalGaussianWeight T B κ t z := Real.exp_pos _
  simpa only [Real.exp_log (hp _)] using hh

/-- Null L² score candidate; its parameter derivative is identified below when `B′(0) = c`. -/
def canonicalGaussianNullScore (T : Y → ℝ) (B : ℝ → ℝ) (κ c : ℝ)
    (hT : Measurable T) (hL : MemLp (fun y => (T y-c)/κ) 2 ν) :
    Score (canonicalGaussianLaw ν T B κ (0 : E p)) p where
  toFun z := ((T z.2-c)/κ) • z.1
  memLp := by
    rw [canonicalGaussianLaw_zero]
    exact gaussianDesignScoreValue_memLp ((hT.sub_const c).div_const κ) hL
  centered := by
    rw [canonicalGaussianLaw_zero]
    exact gaussianDesignScoreValue_centered ((hT.sub_const c).div_const κ) hL

theorem canonicalGaussianNullScore_logDerivative (T : Y → ℝ) {B : ℝ → ℝ} (κ c : ℝ)
    (hT : Measurable T) (hL : MemLp (fun y => (T y-c)/κ) 2 ν) (hB : HasDerivAt B c 0) (z : E p × Y) :
    HasFDerivAt (fun t => Real.log (canonicalGaussianWeight T B κ t z))
      (innerSL ℝ ((canonicalGaussianNullScore T B κ c hT hL).toFun z)) 0 := by
  exact canonicalGaussian_logWeight_hasFDerivAt T κ 0 z (by simpa using hB)

theorem canonicalGaussianNullScore_fisher (hp : 0 < p) (T : Y → ℝ) (B : ℝ → ℝ) (κ c : ℝ)
    (hT : Measurable T) (hL : MemLp (fun y => (T y-c)/κ) 2 ν) :
    fisherInformation (canonicalGaussianNullScore (p := p) T B κ c hT hL) =
      (∫ y, ((T y-c)/κ)^2 ∂ν) • ContinuousLinearMap.id ℝ (E p) := by
  have he : fisherInformation (canonicalGaussianNullScore (p := p) T B κ c hT hL) =
      fisherInformation (gaussianDesignScore ((hT.sub_const c).div_const κ) hL) := by
    ext1 h
    change (∫ z, ⟪((T z.2-c)/κ) • z.1,h⟫ • (((T z.2-c)/κ) • z.1) ∂canonicalGaussianLaw ν T B κ 0) = _
    rw [canonicalGaussianLaw_zero]
    rfl
  rw [he, gaussianDesignScore_fisher hp]
theorem canonicalGaussianNullScore_isSpherical (T : Y → ℝ) (B : ℝ → ℝ) (κ c : ℝ)
    (hT : Measurable T) (hL : MemLp (fun y => (T y-c)/κ) 2 ν) :
    (canonicalGaussianNullScore (p := p) T B κ c hT hL).IsSpherical := by
  intro G
  change IdentDistrib (fun z : E p × Y => ((T z.2-c)/κ) • z.1)
    (fun z : E p × Y => G (((T z.2-c)/κ) • z.1))
    (canonicalGaussianLaw ν T B κ 0) (canonicalGaussianLaw ν T B κ 0)
  rw [canonicalGaussianLaw_zero]
  exact gaussianDesignScore_isSpherical ((hT.sub_const c).div_const κ) hL G

theorem canonicalGaussianNullScore_norm_mean (T : Y → ℝ) (B : ℝ → ℝ) (κ c : ℝ)
    (hT : Measurable T) (hL : MemLp (fun y => (T y-c)/κ) 2 ν) :
    (∫ z, ‖(canonicalGaussianNullScore (p := p) T B κ c hT hL).toFun z‖ ∂canonicalGaussianLaw ν T B κ 0) =
      (∫ x : E p, ‖x‖ ∂stdGaussian (E p)) * (∫ y, |(T y-c)/κ| ∂ν) := by
  change (∫ z : E p × Y, ‖((T z.2-c)/κ) • z.1‖ ∂canonicalGaussianLaw ν T B κ 0) = _
  rw [canonicalGaussianLaw_zero]
  exact gaussianDesignScore_norm_mean ((hT.sub_const c).div_const κ) hL

theorem canonicalGaussianNullScore_secondMoment (T : Y → ℝ) (B : ℝ → ℝ) (κ c : ℝ)
    (hT : Measurable T) (hL : MemLp (fun y => (T y-c)/κ) 2 ν) :
    (∫ z, ‖(canonicalGaussianNullScore (p := p) T B κ c hT hL).toFun z‖^2
      ∂canonicalGaussianLaw ν T B κ 0) = (p : ℝ) * (∫ y, ((T y-c)/κ)^2 ∂ν) := by
  change (∫ z : E p × Y, ‖((T z.2-c)/κ) • z.1‖^2 ∂canonicalGaussianLaw ν T B κ 0) = _
  rw [canonicalGaussianLaw_zero]
  exact gaussianDesignScore_secondMoment ((hT.sub_const c).div_const κ) hL

section CanonicalMoments
variable {T : Y → ℝ} {B : ℝ → ℝ} {κ : ℝ}

omit [IsProbabilityMeasure ν] in
theorem canonicalResponse_mgf
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) (η : ℝ) :
    mgf (fun y => T y / κ) ν η = Real.exp ((B η-B 0)/κ) := by
  have he (y : Y) : Real.exp (η*(T y/κ)) =
      Real.exp ((B η-B 0)/κ) * canonicalResponseWeight T B κ η y := by
    rw [canonicalResponseWeight, ← Real.exp_add]
    congr 1
    ring
  simp only [mgf, he, integral_const_mul, hnorm, mul_one]

omit [IsProbabilityMeasure ν] in
theorem canonicalResponse_integrableExpSet
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) :
    integrableExpSet (fun y => T y / κ) ν = Set.univ := by
  apply Set.eq_univ_of_forall
  intro η
  by_contra hn
  have he := canonicalResponse_mgf hnorm η
  have hi : ¬Integrable (fun y => Real.exp (η*(T y/κ))) ν := hn
  rw [mgf, integral_undef hi] at he
  exact (Real.exp_pos _).ne' he.symm

omit [IsProbabilityMeasure ν] in
theorem canonicalResponse_cgf
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) :
    cgf (fun y => T y / κ) ν = fun η => (B η-B 0)/κ := by
  funext η
  rw [cgf, canonicalResponse_mgf hnorm, Real.log_exp]


theorem canonicalResponse_amplitude_memLp
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) (c : ℝ) :
    MemLp (fun y => (T y-c)/κ) 2 ν := by
  have hi : (0 : ℝ) ∈ interior (integrableExpSet (fun y => T y / κ) ν) := by
    rw [canonicalResponse_integrableExpSet hnorm, interior_univ]
    trivial
  have h := (memLp_of_mem_interior_integrableExpSet hi 2).sub (memLp_const (c/κ))
  convert! h using 1
  simp [sub_div]
  rfl

theorem canonicalResponse_amplitude_secondMoment
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) :
    (∫ y, ((T y-deriv B 0)/κ)^2 ∂ν) = iteratedDeriv 2 B 0 / κ := by
  have hi : (0 : ℝ) ∈ interior (integrableExpSet (fun y => T y / κ) ν) := by
    rw [canonicalResponse_integrableExpSet hnorm, interior_univ]
    trivial
  have hd (η : ℝ) : deriv (cgf (fun y => T y / κ) ν) η = deriv B η / κ := by
    rw [canonicalResponse_cgf hnorm, deriv_div_const, deriv_sub_const]
  have hdd : iteratedDeriv 2 (cgf (fun y => T y / κ) ν) 0 = iteratedDeriv 2 B 0 / κ := by
    rw [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [show deriv (cgf (fun y => T y / κ) ν) = (fun η => deriv B η / κ) from funext hd]
    rw [deriv_div_const]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have he := iteratedDeriv_two_cgf_eq_integral hi
  simp only [zero_mul, Real.exp_zero, mul_one, mgf_zero, div_one, hd] at he
  rw [hdd] at he
  simpa only [sub_div] using he.symm

omit [IsProbabilityMeasure ν] in
theorem canonicalResponse_cumulant_analytic (hκ : κ ≠ 0)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) (η : ℝ) :
    AnalyticAt ℝ B η := by
  have hi : η ∈ interior (integrableExpSet (fun y => T y / κ) ν) := by
    rw [canonicalResponse_integrableExpSet hnorm, interior_univ]
    trivial
  have he : B = fun η => κ * cgf (fun y => T y / κ) ν η + B 0 := by
    rw [canonicalResponse_cgf hnorm]
    funext t
    field_simp
    ring
  rw [he]
  exact (analyticAt_const.mul (analyticAt_cgf hi)).add analyticAt_const

theorem canonicalGaussianNullScore_fisher_cumulant {p : ℕ} (hp : 0 < p)
    (hT : Measurable T)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) :
    fisherInformation (canonicalGaussianNullScore (p := p) T B κ (deriv B 0) hT
      (canonicalResponse_amplitude_memLp hnorm (deriv B 0))) =
      (iteratedDeriv 2 B 0 / κ) • ContinuousLinearMap.id ℝ (E p) := by
  rw [canonicalGaussianNullScore_fisher hp, canonicalResponse_amplitude_secondMoment hnorm]

theorem canonicalGaussianNullScore_logDerivative_of_normalized {p : ℕ} (hκ : κ ≠ 0)
    (hT : Measurable T)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) (z : E p × Y) :
    HasFDerivAt (fun t => Real.log (canonicalGaussianWeight T B κ t z))
      (innerSL ℝ ((canonicalGaussianNullScore T B κ (deriv B 0) hT
        (canonicalResponse_amplitude_memLp hnorm (deriv B 0))).toFun z)) 0 := by
  exact canonicalGaussianNullScore_logDerivative T κ (deriv B 0) hT
    (canonicalResponse_amplitude_memLp hnorm (deriv B 0))
    (canonicalResponse_cumulant_analytic hκ hnorm 0).differentiableAt.hasDerivAt z
end CanonicalMoments

section DQMIdentification
variable {T : Y → ℝ} {B : ℝ → ℝ} {κ : ℝ}
/-- Under the original DQM assumption, the actual canonical null score is forced
by the density, rather than postulated as an extra model field. -/
theorem canonicalGaussianDQM_score_ae
    (M : DQMDensityModel (gaussianDesignLaw p ν) (Set.univ : Set (E p)))
    (hden : ∀ θ z, (M.density θ z : ℝ) = canonicalGaussianWeight T B κ θ z)
    (hκ : κ ≠ 0)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) :
    (M.score ⟨0, Set.mem_univ _⟩).toFun =ᵐ[gaussianDesignLaw p ν]
      fun z => ((T z.2-deriv B 0)/κ) • z.1 := by
  have hd : ∀ᵐ z ∂gaussianDesignLaw p ν,
      HasFDerivAt (fun θ => (M.density θ z : ℝ))
        (innerSL ℝ (((T z.2-deriv B 0)/κ) • z.1)) 0 := by
    apply Filter.Eventually.of_forall
    intro z
    simp_rw [hden]
    have hB : HasDerivAt B (deriv B 0) ⟪z.1,(0 : E p)⟫ := by
      simpa using (canonicalResponse_cumulant_analytic hκ hnorm 0).differentiableAt.hasDerivAt
    simpa only [canonicalGaussianWeight_zero, one_smul] using
      canonicalGaussianWeight_hasFDerivAt T κ (0 : E p) z hB
  have he (i : Fin p) := M.densityDerivative_pointwise 0
    (fun z => ((T z.2-deriv B 0)/κ) • z.1) hd (EuclideanSpace.basisFun (Fin p) ℝ i)
  filter_upwards [ae_all_iff.mpr he] with z hz
  ext i
  have hh := hz i
  simpa only [hden, canonicalGaussianWeight_zero, one_mul, EuclideanSpace.inner_basisFun_real] using hh
omit [IsProbabilityMeasure ν] in
theorem canonicalGaussianDQM_law
    (M : DQMDensityModel (gaussianDesignLaw p ν) (Set.univ : Set (E p)))
    (hden : ∀ θ z, (M.density θ z : ℝ) = canonicalGaussianWeight T B κ θ z) (θ : E p) :
    (gaussianDesignLaw p ν).withDensity (fun z => (M.density θ z : ENNReal)) =
      canonicalGaussianLaw ν T B κ θ := by
  apply withDensity_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change (M.density θ z : ENNReal) = ENNReal.ofReal (canonicalGaussianWeight T B κ θ z)
  rw [← hden]
  simp

theorem canonicalGaussianDQM_fisher
    (M : DQMDensityModel (gaussianDesignLaw p ν) (Set.univ : Set (E p)))
    (hden : ∀ θ z, (M.density θ z : ℝ) = canonicalGaussianWeight T B κ θ z)
    (hT : Measurable T) (hp : 0 < p) (hκ : κ ≠ 0)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1) :
    fisherInformation (M.score ⟨0, Set.mem_univ _⟩) =
      (iteratedDeriv 2 B 0 / κ) • ContinuousLinearMap.id ℝ (E p) := by
  have hzero : (gaussianDesignLaw p ν).withDensity (fun z => (M.density 0 z : ENNReal)) =
      gaussianDesignLaw p ν := (canonicalGaussianDQM_law M hden 0).trans
        (canonicalGaussianLaw_zero T B κ)
  have he := canonicalGaussianDQM_score_ae M hden hκ hnorm
  have hf : fisherInformation (M.score ⟨0, Set.mem_univ _⟩) =
      fisherInformation (gaussianDesignScore ((hT.sub_const (deriv B 0)).div_const κ)
        (canonicalResponse_amplitude_memLp hnorm (deriv B 0)) (p := p)) := by
    ext1 h
    change (∫ z, ⟪(M.score ⟨0, Set.mem_univ _⟩).toFun z,h⟫ •
      (M.score ⟨0, Set.mem_univ _⟩).toFun z ∂(gaussianDesignLaw p ν).withDensity
        (fun z => (M.density 0 z : ENNReal))) = _
    calc
      _ = ∫ z, ⟪(M.score ⟨0, Set.mem_univ _⟩).toFun z,h⟫ •
          (M.score ⟨0, Set.mem_univ _⟩).toFun z ∂gaussianDesignLaw p ν :=
        congrArg (fun μ => ∫ z, ⟪(M.score ⟨0, Set.mem_univ _⟩).toFun z,h⟫ •
          (M.score ⟨0, Set.mem_univ _⟩).toFun z ∂μ) hzero
      _ = _ := integral_congr_ae (he.mono fun z hz => by simp only [hz]; rfl)
  rw [hf, gaussianDesignScore_fisher hp, canonicalResponse_amplitude_secondMoment hnorm]


theorem canonicalGaussianDQM_fisher_posDef
    (M : DQMDensityModel (gaussianDesignLaw p ν) (Set.univ : Set (E p)))
    (hden : ∀ θ z, (M.density θ z : ℝ) = canonicalGaussianWeight T B κ θ z)
    (hT : Measurable T) (hp : 0 < p) (hκ : 0 < κ)
    (hnorm : ∀ η : ℝ, ∫ y, canonicalResponseWeight T B κ η y ∂ν = 1)
    (hB : 0 < iteratedDeriv 2 B 0) :
    (operatorMatrix p (fisherInformation (M.score ⟨0, Set.mem_univ _⟩))).PosDef := by
  rw [canonicalGaussianDQM_fisher M hden hT hp hκ.ne' hnorm, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) =
      (1 : Matrix (Fin p) (Fin p) ℝ) := LinearMap.toMatrix_id _
  rw [hid]
  exact Matrix.PosDef.one.smul (div_pos hB hκ)

end DQMIdentification
end FormalDP
