import Mathlib.Analysis.Calculus.MeanValue
import FormalDP.Statistics.Models.GaussianDesign
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Gaussian-design logistic regression

Actual normalized Bernoulli response law, canonical derivatives and null score
for `tab:glm-regime-constants`. The actual square-root family is C¹ in L²
and the density family is C¹ in L¹. The actual centered L² score and complete
DQM / L¹-C¹ model interfaces are constructed at every parameter.
The logistic location model is a distinct statistical family.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace NNReal ENNReal
namespace FormalDP
/-- Numeric 0/1 response on the Bernoulli sample space. -/
def binaryResponse (y : Bool) : ℝ := if y then 1 else 0

/-- Bernoulli canonical log-partition function. -/
def logisticCumulant (η : ℝ) : ℝ := Real.log (1+Real.exp η)

/-- Actual Bernoulli(1/2) response law at the null center. -/
def logisticNullResponse : Measure Bool := bernoulliMeasure true false ⟨1/2, by norm_num, by norm_num⟩
instance logisticNullResponse_probability : IsProbabilityMeasure logisticNullResponse := by
  unfold logisticNullResponse
  infer_instance

theorem logisticCumulant_hasDerivAt (η : ℝ) :
    HasDerivAt logisticCumulant (Real.exp η/(1+Real.exp η)) η := by
  exact ((Real.hasDerivAt_exp η).const_add 1).log (by positivity)

theorem logisticCumulant_deriv (η : ℝ) :
    deriv logisticCumulant η = Real.exp η/(1+Real.exp η) :=
  (logisticCumulant_hasDerivAt η).deriv

theorem logisticCumulant_deriv_zero : deriv logisticCumulant 0 = 1/2 := by
  rw [logisticCumulant_deriv]
  norm_num

theorem logisticCumulant_secondDeriv_zero : iteratedDeriv 2 logisticCumulant 0 = 1/4 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv logisticCumulant = (fun η => Real.exp η/(1+Real.exp η)) from funext logisticCumulant_deriv]
  have h := (Real.hasDerivAt_exp (0 : ℝ)).div ((Real.hasDerivAt_exp (0 : ℝ)).const_add 1) (by positivity)
  convert! h.deriv using 1
  norm_num

theorem logisticResponse_weight (η : ℝ) (y : Bool) :
    canonicalResponseWeight binaryResponse logisticCumulant 1 η y =
      if y then 2*Real.exp η/(1+Real.exp η) else 2/(1+Real.exp η) := by
  have hp : 0 < 1+Real.exp η := by positivity
  cases y <;> simp only [canonicalResponseWeight, binaryResponse, logisticCumulant,
    Bool.false_eq_true, ↓reduceIte, Real.exp_zero, zero_mul, one_mul, div_one]
  · rw [show 0-(Real.log (1+Real.exp η)-Real.log (1+1)) =
        Real.log (1+1)-Real.log (1+Real.exp η) by ring,
      Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log hp]
    norm_num
  · rw [show η-(Real.log (1+Real.exp η)-Real.log (1+1)) =
        η+Real.log (1+1)-Real.log (1+Real.exp η) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hp]
    ring

theorem logisticResponse_normalized (η : ℝ) :
    (∫ y, canonicalResponseWeight binaryResponse logisticCumulant 1 η y ∂logisticNullResponse) = 1 := by
  rw [logisticNullResponse, integral_bernoulliMeasure]
  simp only [logisticResponse_weight, ↓reduceIte, smul_eq_mul]
  dsimp
  have hp : 1+Real.exp η ≠ 0 := by positivity
  field_simp
  ring

theorem logisticResponse_abs_amplitude (y : Bool) :
    |(binaryResponse y-deriv logisticCumulant 0)/1| = 1/2 := by
  rw [logisticCumulant_deriv_zero]
  cases y <;> norm_num [binaryResponse]

theorem logisticResponse_abs_mean :
    (∫ y, |(binaryResponse y-deriv logisticCumulant 0)/1| ∂logisticNullResponse) = 1/2 := by
  simp only [logisticResponse_abs_amplitude, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem logisticResponse_weight_le_two (η : ℝ) (y : Bool) :
    canonicalResponseWeight binaryResponse logisticCumulant 1 η y ≤ 2 := by
  rw [logisticResponse_weight]
  have hp : 0 < 1+Real.exp η := by positivity
  cases y <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    apply (div_le_iff₀ hp).mpr <;> nlinarith [Real.exp_pos η]

/-- Response law at natural parameter η, relative to the null law. -/
def logisticResponseLaw (η : ℝ) : Measure Bool := logisticNullResponse.withDensity
  (fun y => ENNReal.ofReal (canonicalResponseWeight binaryResponse logisticCumulant 1 η y))

instance logisticResponseLaw_probability (η : ℝ) : IsProbabilityMeasure (logisticResponseLaw η) := by
  constructor
  rw [logisticResponseLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hi : Integrable (canonicalResponseWeight binaryResponse logisticCumulant 1 η) logisticNullResponse := by
    exact integrable_bernoulliMeasure _ _ _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le), logisticResponse_normalized]
  norm_num

theorem logisticResponse_successProbability (η : ℝ) :
    logisticResponseLaw η {true} = ENNReal.ofReal (Real.exp η/(1+Real.exp η)) := by
  rw [logisticResponseLaw, withDensity_apply _ (MeasurableSet.singleton _), lintegral_singleton]
  rw [logisticResponse_weight]
  simp only [↓reduceIte]
  have hm : logisticNullResponse {true} = ENNReal.ofReal (1/2) := by
    norm_num [logisticNullResponse, bernoulliMeasure_apply, unitInterval.toNNReal]
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [hm, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Gaussian-design logistic regression with unit dispersion. -/
def logisticRegressionLaw (θ : E p) : Measure (E p × Bool) :=
  canonicalGaussianLaw logisticNullResponse binaryResponse logisticCumulant 1 θ

instance logisticRegressionLaw_probability (θ : E p) : IsProbabilityMeasure (logisticRegressionLaw θ) := by
  apply canonicalGaussianLaw_probability (measurable_of_finite binaryResponse)
    (by exact (show Continuous logisticCumulant from
      continuous_iff_continuousAt.mpr fun η => (logisticCumulant_hasDerivAt η).continuousAt).measurable) 1 logisticResponse_normalized

/-- Actual centered Gaussian-design logistic score at zero. -/
def logisticRegressionNullScore (p : ℕ) : Score (logisticRegressionLaw (0 : E p)) p :=
  canonicalGaussianNullScore binaryResponse logisticCumulant 1 (deriv logisticCumulant 0)
    (measurable_of_finite binaryResponse)
    (canonicalResponse_amplitude_memLp logisticResponse_normalized (deriv logisticCumulant 0))

theorem logisticRegressionNullScore_norm (z : E p × Bool) :
    ‖(logisticRegressionNullScore p).toFun z‖ = ‖z.1‖/2 := by
  simp only [logisticRegressionNullScore, canonicalGaussianNullScore, norm_smul, Real.norm_eq_abs,
    logisticResponse_abs_amplitude]
  ring

theorem logisticRegressionNullScore_fisher (hp : 0 < p) :
    fisherInformation (logisticRegressionNullScore p) = (1/4 : ℝ) • ContinuousLinearMap.id ℝ (E p) := by
  have hh := canonicalGaussianNullScore_fisher_cumulant hp
    (measurable_of_finite binaryResponse) logisticResponse_normalized
  rw [logisticCumulant_secondDeriv_zero, div_one] at hh
  exact hh

theorem logisticRegression_radius_integral (f : ℝ → ℝ) :
    (∫ z, f ‖(logisticRegressionNullScore p).toFun z‖ ∂logisticRegressionLaw (0 : E p)) =
      ∫ x : E p, f (‖x‖/2) ∂stdGaussian (E p) := by
  simp only [logisticRegressionNullScore_norm]
  change (∫ z, f (‖z.1‖/2) ∂canonicalGaussianLaw logisticNullResponse binaryResponse logisticCumulant 1 (0 : E p)) = _
  rw [canonicalGaussianLaw_zero]
  change (∫ z, f (‖z.1‖/2) ∂(stdGaussian (E p)).prod logisticNullResponse) = _
  simpa only [probReal_univ, one_smul] using
    integral_fun_fst (μ := stdGaussian (E p)) (ν := logisticNullResponse) (fun x : E p => f (‖x‖/2))


/-- Conditional Bernoulli success mean at natural parameter η. -/
def logisticMean (η : ℝ) : ℝ := Real.exp η/(1+Real.exp η)

/-- Positive square root of the response likelihood ratio. -/
def logisticRootWeight (η : ℝ) (y : Bool) : ℝ :=
  Real.exp ((binaryResponse y*η-(logisticCumulant η-logisticCumulant 0))/2)

/-- Scalar derivative of the square-root response likelihood ratio. -/
def logisticRootDerivative (η : ℝ) (y : Bool) : ℝ :=
  ((binaryResponse y-logisticMean η)/2)*logisticRootWeight η y

theorem logisticMean_mem_Icc (η : ℝ) : logisticMean η ∈ Set.Icc 0 1 := by
  constructor
  · exact (div_pos (Real.exp_pos _) (by positivity)).le
  · apply (div_le_one (by positivity : 0 < 1+Real.exp η)).mpr
    linarith

theorem logisticRootWeight_sq (η : ℝ) (y : Bool) :
    logisticRootWeight η y ^ 2 = canonicalResponseWeight binaryResponse logisticCumulant 1 η y := by
  rw [logisticRootWeight, pow_two, ← Real.exp_add, canonicalResponseWeight]
  congr 1
  ring

theorem logisticRootWeight_eq_sqrt (η : ℝ) (y : Bool) :
    logisticRootWeight η y = Real.sqrt (canonicalResponseWeight binaryResponse logisticCumulant 1 η y) := by
  rw [← logisticRootWeight_sq, Real.sqrt_sq (show 0 ≤ logisticRootWeight η y from (Real.exp_pos _).le)]

theorem logisticRootWeight_le_two (η : ℝ) (y : Bool) : logisticRootWeight η y ≤ 2 := by
  have h := logisticResponse_weight_le_two η y
  rw [← logisticRootWeight_sq] at h
  nlinarith [sq_nonneg (logisticRootWeight η y-1)]

theorem logisticRootWeight_hasDerivAt (η : ℝ) (y : Bool) :
    HasDerivAt (fun t => logisticRootWeight t y) (logisticRootDerivative η y) η := by
  have h := ((((hasDerivAt_id η).const_mul (binaryResponse y)).sub
    ((logisticCumulant_hasDerivAt η).sub_const (logisticCumulant 0))).div_const 2).exp
  convert! h using 1
  change ((binaryResponse y-logisticMean η)/2)*logisticRootWeight η y =
    logisticRootWeight η y * ((binaryResponse y*1-logisticMean η)/2)
  ring

theorem logisticRootDerivative_abs_le_one (η : ℝ) (y : Bool) : |logisticRootDerivative η y| ≤ 1 := by
  have hq := logisticMean_mem_Icc η
  have ha : |binaryResponse y-logisticMean η| ≤ 1 := by
    apply abs_le.mpr
    cases y <;> simp only [binaryResponse, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith [hq.1,hq.2]
  rw [logisticRootDerivative, abs_mul, abs_div, abs_of_nonneg (show 0 ≤ logisticRootWeight η y from (Real.exp_pos _).le)]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := mul_le_mul (div_le_div_of_nonneg_right ha (by norm_num : (0 : ℝ) ≤ 2))
    (logisticRootWeight_le_two η y) (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1/2)
  norm_num at h
  exact h

theorem logisticRootWeight_lipschitz (y : Bool) : LipschitzWith 1 (fun η => logisticRootWeight η y) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun η => (logisticRootWeight_hasDerivAt η y).differentiableAt)
  intro η
  rw [(logisticRootWeight_hasDerivAt η y).deriv]
  exact_mod_cast logisticRootDerivative_abs_le_one η y

theorem logisticMean_continuous : Continuous logisticMean :=
  Real.continuous_exp.div (continuous_const.add Real.continuous_exp) (fun η => by positivity)

theorem logisticRootWeight_continuous (y : Bool) : Continuous (fun η => logisticRootWeight η y) :=
  continuous_iff_continuousAt.mpr fun η => (logisticRootWeight_hasDerivAt η y).continuousAt

theorem logisticRootDerivative_continuous (y : Bool) : Continuous (fun η => logisticRootDerivative η y) :=
  ((continuous_const.sub logisticMean_continuous).div_const 2).mul (logisticRootWeight_continuous y)

variable {p : ℕ}
/-- Actual square-root density under the fixed null product reference. -/
def logisticSqrtDensity (θ : E p) (z : E p × Bool) : ℝ := logisticRootWeight ⟪z.1,θ⟫ z.2

/-- Pointwise directional square-root tangent. -/
def logisticSqrtTangent (θ h : E p) (z : E p × Bool) : ℝ :=
  logisticRootDerivative ⟪z.1,θ⟫ z.2 * ⟪z.1,h⟫

theorem logisticSqrtDensity_measurable (θ : E p) : Measurable (logisticSqrtDensity θ) := by
  apply measurable_from_prod_countable_left
  intro y
  have hi : Continuous (fun x : E p => ⟪x,θ⟫) := by
    convert! (innerSL ℝ θ).continuous using 1
    funext x
    exact real_inner_comm _ _
  exact ((logisticRootWeight_continuous y).comp hi).measurable

theorem logisticSqrtTangent_measurable (θ h : E p) : Measurable (logisticSqrtTangent θ h) := by
  apply measurable_from_prod_countable_left
  intro y
  have hi (t : E p) : Continuous (fun x : E p => ⟪x,t⟫) := by
    convert! (innerSL ℝ t).continuous using 1
    funext x
    exact real_inner_comm _ _
  exact (((logisticRootDerivative_continuous y).comp (hi θ)).mul (hi h)).measurable

theorem logisticSqrtDensity_hasFDerivAt (θ : E p) (z : E p × Bool) :
    HasFDerivAt (fun t => logisticSqrtDensity t z)
      (logisticRootDerivative ⟪z.1,θ⟫ z.2 • innerSL ℝ z.1) θ := by
  exact (logisticRootWeight_hasDerivAt ⟪z.1,θ⟫ z.2).comp_hasFDerivAt θ
    (innerSL ℝ z.1).hasFDerivAt

theorem logisticSqrtTangent_bound (θ h : E p) (z : E p × Bool) :
    |logisticSqrtTangent θ h z| ≤ ‖z.1‖*‖h‖ := by
  rw [logisticSqrtTangent, abs_mul]
  calc
    _ ≤ 1*|⟪z.1,h⟫| := mul_le_mul_of_nonneg_right (logisticRootDerivative_abs_le_one _ _) (abs_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using abs_real_inner_le_norm z.1 h

theorem logisticSqrtDensity_increment_bound (θ h : E p) (z : E p × Bool) :
    |logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z| ≤ ‖z.1‖*‖h‖ := by
  have hh := (logisticRootWeight_lipschitz z.2).norm_sub_le ⟪z.1,θ+h⟫ ⟪z.1,θ⟫
  have he : |logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z| ≤ |⟪z.1,h⟫| := by
    simpa only [logisticSqrtDensity, inner_add_right, add_sub_cancel_left, NNReal.coe_one,
      one_mul, Real.norm_eq_abs] using hh
  exact he.trans (abs_real_inner_le_norm z.1 h)

theorem logisticSqrtDensity_error_bound (θ h : E p) (z : E p × Bool) :
    |(logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z-logisticSqrtTangent θ h z)/‖h‖| ≤ 2*‖z.1‖ := by
  by_cases hh : h = 0
  · simp only [hh, norm_zero, div_zero, abs_zero]
    positivity
  have hp : 0 < ‖h‖ := norm_pos_iff.mpr hh
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have h1 := logisticSqrtDensity_increment_bound θ h z
  have h2 := logisticSqrtTangent_bound θ h z
  have h3 := abs_sub (logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z) (logisticSqrtTangent θ h z)
  nlinarith

/-- The squared normalized remainder converges in integral over all vector increments. -/
theorem logisticSqrtDensity_error_tendsto (θ : E p) :
    Tendsto (fun h : E p => ∫ z,
      ((logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z-logisticSqrtTangent θ h z)/‖h‖)^2
      ∂gaussianDesignLaw p logisticNullResponse) (𝓝 0) (𝓝 0) := by
  have hm (h : E p) : AEStronglyMeasurable (fun z =>
      ((logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z-logisticSqrtTangent θ h z)/‖h‖)^2)
      (gaussianDesignLaw p logisticNullResponse) := by
    exact (((((logisticSqrtDensity_measurable (θ+h)).sub (logisticSqrtDensity_measurable θ)).sub
      (logisticSqrtTangent_measurable θ h)).div_const ‖h‖).pow_const 2).aestronglyMeasurable
  have hi : Integrable (fun z : E p × Bool => 4*‖z.1‖^2) (gaussianDesignLaw p logisticNullResponse) :=
    (((IsGaussian.memLp_two_id (μ := stdGaussian (E p))).norm.integrable_sq).comp_fst logisticNullResponse).const_mul 4
  have hb : ∀ᶠ h : E p in 𝓝 0, ∀ᵐ z ∂gaussianDesignLaw p logisticNullResponse,
      ‖((logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z-logisticSqrtTangent θ h z)/‖h‖)^2‖ ≤ 4*‖z.1‖^2 := by
    apply Eventually.of_forall
    intro h
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have he := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*‖z.1‖)).mpr
      (logisticSqrtDensity_error_bound θ h z)
    simpa only [sq_abs, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using he
  have hl : ∀ᵐ z ∂gaussianDesignLaw p logisticNullResponse, Tendsto (fun h : E p =>
      ((logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z-logisticSqrtTangent θ h z)/‖h‖)^2)
      (𝓝 0) (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro z
    have he := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (logisticSqrtDensity_hasFDerivAt θ z)).norm_right.tendsto_div_nhds_zero.pow 2
    simpa only [logisticSqrtTangent, smul_apply, innerSL_apply_apply, smul_eq_mul,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using he
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hb hi hl
  simpa only [integral_zero] using hh

theorem logisticSqrtDensity_memLp (θ : E p) :
    MemLp (logisticSqrtDensity θ) 2 (gaussianDesignLaw p logisticNullResponse) := by
  apply (memLp_const (2 : ℝ)).mono' (logisticSqrtDensity_measurable θ).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < logisticSqrtDensity θ z from Real.exp_pos _)]
  exact logisticRootWeight_le_two _ _

theorem logisticSqrtTangent_memLp (θ h : E p) :
    MemLp (logisticSqrtTangent θ h) 2 (gaussianDesignLaw p logisticNullResponse) := by
  have hx : MemLp (fun z : E p × Bool => ‖z.1‖) 2 (gaussianDesignLaw p logisticNullResponse) := by
    simpa only [gaussianDesignScoreValue, one_smul] using
      (gaussianDesignScoreValue_memLp (measurable_const : Measurable (fun _ : Bool => (1 : ℝ)))
        (memLp_const (1 : ℝ)) (ν := logisticNullResponse) (p := p)).norm
  apply (hx.const_mul ‖h‖).mono' (logisticSqrtTangent_measurable θ h).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  simpa only [Real.norm_eq_abs, mul_comm] using logisticSqrtTangent_bound θ h z

/-- Square-root likelihood family as an actual L² map. -/
def logisticSqrtMap (θ : E p) : Lp ℝ 2 (gaussianDesignLaw p logisticNullResponse) :=
  (logisticSqrtDensity_memLp θ).toLp _

theorem logisticSqrtMap_coe (θ : E p) :
    logisticSqrtMap θ =ᵐ[gaussianDesignLaw p logisticNullResponse] logisticSqrtDensity θ :=
  (logisticSqrtDensity_memLp θ).coeFn_toLp

/-- Linear square-root tangent in the reference L² space. -/
def logisticSqrtDerivative (θ : E p) : E p →L[ℝ] Lp ℝ 2 (gaussianDesignLaw p logisticNullResponse) :=
  LinearMap.toContinuousLinearMap {
    toFun h := (logisticSqrtTangent_memLp θ h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(logisticSqrtTangent_memLp θ (h+k)).coeFn_toLp,
        (logisticSqrtTangent_memLp θ h).coeFn_toLp, (logisticSqrtTangent_memLp θ k).coeFn_toLp,
        Lp.coeFn_add ((logisticSqrtTangent_memLp θ h).toLp _)
          ((logisticSqrtTangent_memLp θ k).toLp _)] with z hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk]
      simp only [logisticSqrtTangent, inner_add_right, mul_add]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(logisticSqrtTangent_memLp θ (c • h)).coeFn_toLp,
        (logisticSqrtTangent_memLp θ h).coeFn_toLp,
        Lp.coeFn_smul c ((logisticSqrtTangent_memLp θ h).toLp _)] with z hch hh hsmul
      simp only [Pi.smul_apply] at hsmul
      simp only [RingHom.id_apply]
      rw [hsmul, hch, hh]
      simp only [logisticSqrtTangent, inner_smul_right, smul_eq_mul]
      ring }

theorem logisticSqrtDerivative_coe (θ h : E p) :
    logisticSqrtDerivative θ h =ᵐ[gaussianDesignLaw p logisticNullResponse] logisticSqrtTangent θ h :=
  (logisticSqrtTangent_memLp θ h).coeFn_toLp

/-- Full L² Fréchet derivative, not merely fixed-direction differentiability. -/
theorem logisticSqrtMap_hasFDerivAt (θ : E p) :
    HasFDerivAt logisticSqrtMap (logisticSqrtDerivative θ) θ := by
  rw [hasFDerivAt_iff_integral_squared_remainder]
  have he (h : E p) : (∫ z, (logisticSqrtMap (θ+h) z-logisticSqrtMap θ z-logisticSqrtDerivative θ h z)^2
      ∂gaussianDesignLaw p logisticNullResponse) =
      ∫ z, (logisticSqrtDensity (θ+h) z-logisticSqrtDensity θ z-logisticSqrtTangent θ h z)^2
        ∂gaussianDesignLaw p logisticNullResponse := by
    apply integral_congr_ae
    filter_upwards [logisticSqrtMap_coe (θ+h), logisticSqrtMap_coe θ, logisticSqrtDerivative_coe θ h]
      with z hx hy hz
    rw [hx, hy, hz]
  simp_rw [he]
  apply Asymptotics.isLittleO_of_tendsto
  · intro h hh
    have hz : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    simp [hz, logisticSqrtTangent]
  · simpa only [div_pow, integral_div] using logisticSqrtDensity_error_tendsto θ

theorem logisticSqrtDerivative_apply_continuous (h : E p) :
    Continuous (fun θ => logisticSqrtDerivative θ h) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  let T := fun t z => logisticSqrtTangent t h z
  have hm (t : E p) : AEStronglyMeasurable (fun z => (T t z-T θ z)^2)
      (gaussianDesignLaw p logisticNullResponse) :=
    ((logisticSqrtTangent_measurable t h).sub (logisticSqrtTangent_measurable θ h)).pow_const 2 |>.aestronglyMeasurable
  have hi : Integrable (fun z : E p × Bool => 4*‖z.1‖^2*‖h‖^2) (gaussianDesignLaw p logisticNullResponse) :=
    ((((IsGaussian.memLp_two_id (μ := stdGaussian (E p))).norm.integrable_sq).comp_fst logisticNullResponse).const_mul 4).mul_const _
  have hb : ∀ᶠ t : E p in 𝓝 θ, ∀ᵐ z ∂gaussianDesignLaw p logisticNullResponse,
      ‖(T t z-T θ z)^2‖ ≤ 4*‖z.1‖^2*‖h‖^2 := by
    apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro z
    have h1 := logisticSqrtTangent_bound t h z
    have h2 := logisticSqrtTangent_bound θ h z
    have he : |T t z-T θ z| ≤ 2*(‖z.1‖*‖h‖) := by
      have hh := abs_sub (T t z) (T θ z)
      change |T t z| ≤ ‖z.1‖*‖h‖ at h1
      change |T θ z| ≤ ‖z.1‖*‖h‖ at h2
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*(‖z.1‖*‖h‖))).mpr he
    simpa only [sq_abs, mul_pow, show (2 : ℝ)^2 = 4 by norm_num, mul_assoc] using hh
  have hl : ∀ᵐ z ∂gaussianDesignLaw p logisticNullResponse, Tendsto (fun t : E p => (T t z-T θ z)^2)
      (𝓝 θ) (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro z
    have hc : Continuous (fun t : E p => T t z) := by
      exact ((logisticRootDerivative_continuous z.2).comp (innerSL ℝ z.1).continuous).mul continuous_const
    simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      ((hc.continuousAt (x := θ)).tendsto.sub_const (T θ z)).pow 2
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hb hi hl
  simp only [integral_zero] at hh
  have he (t : E p) : ‖logisticSqrtDerivative t h-logisticSqrtDerivative θ h‖^2 =
      ∫ z, (T t z-T θ z)^2 ∂gaussianDesignLaw p logisticNullResponse := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (logisticSqrtDerivative t h) (logisticSqrtDerivative θ h),
      logisticSqrtDerivative_coe t h, logisticSqrtDerivative_coe θ h] with z h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1,h2,h3]
  simp_rw [← he] at hh
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

theorem logisticSqrtMap_contDiff : ContDiff ℝ 1 (logisticSqrtMap (p := p)) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨logisticSqrtDerivative, ?_, logisticSqrtMap_hasFDerivAt⟩
  exact continuous_clm_apply.mpr logisticSqrtDerivative_apply_continuous

/-- Actual density map obtained by squaring the L² square-root family. -/
def logisticDensityL1Map (θ : E p) : Lp ℝ 1 (gaussianDesignLaw p logisticNullResponse) :=
  l2MultiplyL1 (logisticSqrtMap θ) (logisticSqrtMap θ)

theorem logisticDensityL1Map_coe (θ : E p) :
    logisticDensityL1Map θ =ᵐ[gaussianDesignLaw p logisticNullResponse]
      fun z => canonicalGaussianWeight binaryResponse logisticCumulant 1 θ z := by
  filter_upwards [l2MultiplyL1_coe (logisticSqrtMap θ) (logisticSqrtMap θ), logisticSqrtMap_coe θ]
    with z hm hr
  change l2MultiplyL1 (logisticSqrtMap θ) (logisticSqrtMap θ) z = _
  rw [hm,hr,← pow_two]
  exact logisticRootWeight_sq _ _

theorem logisticDensityL1Map_contDiff : ContDiff ℝ 1 (logisticDensityL1Map (p := p)) :=
  (l2MultiplyL1 (μ := gaussianDesignLaw p logisticNullResponse)).isBoundedBilinearMap.contDiff.comp
    (logisticSqrtMap_contDiff.prodMk logisticSqrtMap_contDiff)

/-- Nonnegative density of the actual logistic regression law under the null reference. -/
def logisticRegressionDensity (θ : E p) (z : E p × Bool) : ℝ≥0 :=
  ⟨canonicalGaussianWeight binaryResponse logisticCumulant 1 θ z, (Real.exp_pos _).le⟩

theorem logisticRegressionDensity_measurable (θ : E p) : Measurable (logisticRegressionDensity θ) := by
  apply measurable_coe_nnreal_real_iff.mp
  exact canonicalGaussianWeight_measurable (measurable_of_finite binaryResponse)
    (continuous_iff_continuousAt.mpr fun η => (logisticCumulant_hasDerivAt η).continuousAt).measurable 1 θ

theorem logisticRegressionDensity_law (θ : E p) :
    (gaussianDesignLaw p logisticNullResponse).withDensity (fun z => (logisticRegressionDensity θ z : ℝ≥0∞)) =
      logisticRegressionLaw θ := by
  apply withDensity_congr_ae
  apply Eventually.of_forall
  intro z
  exact ENNReal.ofReal_coe_nnreal.symm

theorem logisticRegressionLaw_le (θ : E p) :
    logisticRegressionLaw θ ≤ (2 : ℝ≥0∞) • gaussianDesignLaw p logisticNullResponse := by
  rw [← withDensity_const]
  apply withDensity_mono
  apply Eventually.of_forall
  intro z
  exact (ENNReal.ofReal_le_ofReal (logisticResponse_weight_le_two ⟪z.1,θ⟫ z.2)).trans_eq (by norm_num)

/-- Canonical logistic regression score at an arbitrary parameter. -/
def logisticRegressionScoreValue (θ : E p) (z : E p × Bool) : E p :=
  (binaryResponse z.2-logisticMean ⟪z.1,θ⟫) • z.1

theorem logisticRegressionScoreValue_measurable (θ : E p) : Measurable (logisticRegressionScoreValue θ) := by
  apply measurable_from_prod_countable_left
  intro y
  have hi : Continuous (fun x : E p => ⟪x,θ⟫) := by
    convert! (innerSL ℝ θ).continuous using 1
    funext x
    exact real_inner_comm _ _
  change Measurable (fun x : E p => (binaryResponse y-logisticMean ⟪x,θ⟫) • x)
  exact ((continuous_const.sub (logisticMean_continuous.comp hi)).smul continuous_id).measurable

theorem logisticRegressionScoreValue_bound (θ : E p) (z : E p × Bool) :
    ‖logisticRegressionScoreValue θ z‖ ≤ ‖z.1‖ := by
  have hq := logisticMean_mem_Icc ⟪z.1,θ⟫
  have ha : |binaryResponse z.2-logisticMean ⟪z.1,θ⟫| ≤ 1 := by
    apply abs_le.mpr
    cases z.2 <;> simp only [binaryResponse, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith [hq.1,hq.2]
  rw [logisticRegressionScoreValue, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _)

theorem logisticRegressionScoreValue_memLp (θ : E p) :
    MemLp (logisticRegressionScoreValue θ) 2 (logisticRegressionLaw θ) := by
  have hx : MemLp (fun z : E p × Bool => ‖z.1‖) 2 (gaussianDesignLaw p logisticNullResponse) := by
    simpa only [gaussianDesignScoreValue, one_smul] using
      (gaussianDesignScoreValue_memLp (measurable_const : Measurable (fun _ : Bool => (1 : ℝ)))
        (memLp_const (1 : ℝ)) (ν := logisticNullResponse) (p := p)).norm
  have hs : MemLp (logisticRegressionScoreValue θ) 2 (gaussianDesignLaw p logisticNullResponse) :=
    hx.mono' (logisticRegressionScoreValue_measurable θ).aestronglyMeasurable
      (Eventually.of_forall fun z => logisticRegressionScoreValue_bound θ z)
  exact MemLp.mono_measure (logisticRegressionLaw_le θ) (hs.smul_measure (by norm_num))

theorem logisticResponse_centered (η : ℝ) :
    (∫ y, canonicalResponseWeight binaryResponse logisticCumulant 1 η y *
      (binaryResponse y-logisticMean η) ∂logisticNullResponse) = 0 := by
  rw [logisticNullResponse, integral_bernoulliMeasure]
  simp only [logisticResponse_weight, binaryResponse, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
  dsimp [logisticMean]
  have hp : 1+Real.exp η ≠ 0 := by positivity
  field_simp
  ring

theorem logisticRegressionScoreValue_centered (θ : E p) :
    (∫ z, logisticRegressionScoreValue θ z ∂logisticRegressionLaw θ) = 0 := by
  have hi := (logisticRegressionScoreValue_memLp θ).integrable (by norm_num)
  rw [← logisticRegressionDensity_law θ] at hi ⊢
  rw [integrable_withDensity_iff_integrable_smul (logisticRegressionDensity_measurable θ)] at hi
  rw [integral_withDensity_eq_integral_smul (logisticRegressionDensity_measurable θ)]
  change (∫ z, logisticRegressionDensity θ z • logisticRegressionScoreValue θ z
    ∂(stdGaussian (E p)).prod logisticNullResponse) = 0
  rw [integral_prod _ hi]
  have he (x : E p) : (∫ y, logisticRegressionDensity θ (x,y) •
      logisticRegressionScoreValue θ (x,y) ∂logisticNullResponse) = 0 := by
    change (∫ y, canonicalResponseWeight binaryResponse logisticCumulant 1 ⟪x,θ⟫ y •
      ((binaryResponse y-logisticMean ⟪x,θ⟫) • x) ∂logisticNullResponse) = 0
    simp only [smul_smul]
    rw [integral_smul_const, logisticResponse_centered, zero_smul]
  simp only [he, integral_zero]

/-- Centered L² score under the actual law at every parameter. -/
def logisticRegressionScore (θ : E p) : Score (logisticRegressionLaw θ) p where
  toFun := logisticRegressionScoreValue θ
  memLp := logisticRegressionScoreValue_memLp θ
  centered := logisticRegressionScoreValue_centered θ

theorem logisticRegressionScore_logDerivative (θ : E p) (z : E p × Bool) :
    HasFDerivAt (fun t => Real.log (canonicalGaussianWeight binaryResponse logisticCumulant 1 t z))
      (innerSL ℝ ((logisticRegressionScore θ).toFun z)) θ := by
  convert! canonicalGaussian_logWeight_hasFDerivAt binaryResponse 1 θ z
    (logisticCumulant_hasDerivAt ⟪z.1,θ⟫) using 1
  simp only [div_one]
  rfl

/-- Full dominated DQM model, with the actual density and logistic score. -/
def logisticRegressionDQM (p : ℕ) : DQMDensityModel (gaussianDesignLaw p logisticNullResponse) (Set.univ : Set (E p)) where
  open_domain := isOpen_univ
  density := logisticRegressionDensity
  measurable_density θ := (logisticRegressionDensity_measurable θ.val).aemeasurable
  probability θ := by rw [logisticRegressionDensity_law]; infer_instance
  score θ := {
    toFun := logisticRegressionScoreValue θ.val
    memLp := by rw [logisticRegressionDensity_law]; exact logisticRegressionScoreValue_memLp θ.val
    centered := by rw [logisticRegressionDensity_law]; exact logisticRegressionScoreValue_centered θ.val }
  sqrtDensityMap := logisticSqrtMap
  sqrtDensityMap_eq θ := by
    filter_upwards [logisticSqrtMap_coe θ.val] with z hz
    rw [hz]
    exact logisticRootWeight_eq_sqrt _ _
  derivative θ := logisticSqrtDerivative θ.val
  dqm θ := logisticSqrtMap_hasFDerivAt θ.val
  derivative_eq θ h := by
    filter_upwards [logisticSqrtDerivative_coe θ.val h] with z hz
    rw [hz]
    change logisticSqrtTangent θ.val h z = (1/2 : ℝ) *
      ⟪logisticRegressionScoreValue θ.val z,h⟫ * Real.sqrt
        (canonicalResponseWeight binaryResponse logisticCumulant 1 ⟪z.1,θ.val⟫ z.2)
    rw [← logisticRootWeight_eq_sqrt]
    simp only [logisticSqrtTangent, logisticRootDerivative, logisticRegressionScoreValue, real_inner_smul_left]
    ring

theorem logisticRegressionDQM_density (θ : E p) (z : E p × Bool) :
    ((logisticRegressionDQM p).density θ z : ℝ) = canonicalGaussianWeight binaryResponse logisticCumulant 1 θ z := rfl

theorem logisticRegressionDQM_densityL1_contDiff :
    ContDiff ℝ 1 (logisticRegressionDQM p).densityL1Map := logisticDensityL1Map_contDiff

/-- Actual logistic regression density and score with L¹-C¹ regularity. -/
def logisticRegressionC1Model (p : ℕ) : C1DensityScoreModel (gaussianDesignLaw p logisticNullResponse) (Set.univ : Set (E p)) :=
  (logisticRegressionDQM p).toC1DensityScoreModel logisticRegressionDQM_densityL1_contDiff.contDiffOn

/-- `tab:glm-regime-constants`: Exact Logistic radius law, including zero-dimensional design. -/
theorem logisticRegression_radius_law {p : ℕ} :
    (logisticRegressionLaw (0 : E p)).map (fun z => ‖(logisticRegressionNullScore p).toFun z‖) =
      (stdGaussian (E p)).map (fun x => ‖x‖/2) := by
  simp_rw [logisticRegressionNullScore_norm]
  change (canonicalGaussianLaw logisticNullResponse binaryResponse logisticCumulant 1 (0 : E p)).map
    (fun z => ‖z.1‖/2) = _
  rw [canonicalGaussianLaw_zero]
  change Measure.map ((fun x : E p => ‖x‖/2) ∘ Prod.fst)
    ((stdGaussian (E p)).prod logisticNullResponse) = _
  rw [← Measure.map_map (by fun_prop : Measurable (fun x : E p => ‖x‖/2)) measurable_fst]
  rw [Measure.map_fst_prod, measure_univ, one_smul]

end FormalDP
