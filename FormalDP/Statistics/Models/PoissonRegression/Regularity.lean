import FormalDP.Statistics.Models.PoissonRegression
import FormalDP.Statistics.Models.PoissonMean

/-!
# Regularity of the actual Poisson regression experiment

The reference measure is standard Gaussian design times counting measure.
Conditional square-root densities are differentiated before integrating over
the design, so no nonintegrable exponential-of-exponential envelope is used.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace NNReal ENNReal
namespace FormalDP
variable {p : ℕ}

/-- Fixed, sigma-finite reference for the joint regression observation. -/
def poissonRegressionReference (p : ℕ) : Measure (E p × ℕ) :=
  (stdGaussian (E p)).prod Measure.count

instance poissonRegressionReference_sigmaFinite (p : ℕ) :
    SigmaFinite (poissonRegressionReference p) := by
  unfold poissonRegressionReference
  infer_instance

/-- The square-root rate at a design point. -/
def poissonRegressionRootRate (θ x : E p) : ℝ≥0 :=
  ⟨Real.exp (⟪x,θ⟫/2), (Real.exp_pos _).le⟩

theorem poissonRegressionRootRate_pos (θ x : E p) : 0 < poissonRegressionRootRate θ x :=
  Real.exp_pos _

/-- Conditional square-root mass, represented under counting measure. -/
def poissonRegressionRoot (θ : E p) (z : E p × ℕ) : ℝ :=
  Real.sqrt (poissonMeanDensity (↑((poissonRegressionRootRate θ z.1)^2)) z.2)

theorem poissonRegressionRoot_measurable (θ : E p) : Measurable (poissonRegressionRoot θ) := by
  apply measurable_from_prod_countable_left
  intro n
  unfold poissonRegressionRoot poissonRegressionRootRate poissonMeanDensity
  simp only [NNReal.coe_pow]
  fun_prop

/-- Conditional derivative with respect to the regression vector. -/
def poissonRegressionRootTangent (θ h : E p) (z : E p × ℕ) : ℝ :=
  (poissonRegressionRootRate θ z.1 : ℝ)/2 * ⟪z.1,h⟫ *
    poissonSqrtMeanTangent (poissonRegressionRootRate θ z.1) z.2

theorem poissonRegressionRootTangent_measurable (θ h : E p) :
    Measurable (poissonRegressionRootTangent θ h) := by
  apply measurable_from_prod_countable_left
  intro n
  unfold poissonRegressionRootTangent poissonSqrtMeanTangent poissonMeanScoreValue
    poissonRegressionRootRate poissonMeanDensity
  simp only [NNReal.coe_pow]
  fun_prop

/-- Exact conditional normalization holds for every design, not just almost everywhere. -/
theorem poissonRegressionRoot_fiber_sq (θ x : E p) :
    (∫ n, poissonRegressionRoot θ (x,n)^2 ∂Measure.count) = 1 :=
  poissonMeanSqrtDensity_integral_sq ((poissonRegressionRootRate θ x)^2)

theorem poissonRegressionRoot_memLp (θ : E p) :
    MemLp (poissonRegressionRoot θ) 2 (poissonRegressionReference p) := by
  change MemLp _ 2 ((stdGaussian (E p)).prod Measure.count)
  apply memLp_two_prod_of_fibers (μ := stdGaussian (E p)) (ν := Measure.count) _ (poissonRegressionRoot_measurable θ).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => poissonMeanSqrtDensity_memLp ((poissonRegressionRootRate θ x)^2))
  · simp only [poissonRegressionRoot_fiber_sq]
    exact integrable_const _

/-- Exact conditional squared tangent norm. -/
theorem poissonRegressionRootTangent_fiber_sq (θ h x : E p) :
    (∫ n, poissonRegressionRootTangent θ h (x,n)^2 ∂Measure.count) =
      ((poissonRegressionRootRate θ x : ℝ)/2 * ⟪x,h⟫)^2 := by
  simp only [poissonRegressionRootTangent, mul_pow]
  rw [integral_const_mul, poissonSqrtMeanTangent_integral_sq (poissonRegressionRootRate_pos θ x), mul_one]

theorem poissonRegressionRootTangent_memLp (θ h : E p) :
    MemLp (poissonRegressionRootTangent θ h) 2 (poissonRegressionReference p) := by
  change MemLp _ 2 ((stdGaussian (E p)).prod Measure.count)
  apply memLp_two_prod_of_fibers (μ := stdGaussian (E p)) (ν := Measure.count) _ (poissonRegressionRootTangent_measurable θ h).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => (poissonSqrtMeanTangent_memLp (poissonRegressionRootRate θ x)).const_mul ((poissonRegressionRootRate θ x : ℝ)/2*⟪x,h⟫))
  · simp only [poissonRegressionRootTangent_fiber_sq]
    apply ((gaussian_integrable_pow_mul_exp_norm (stdGaussian (E p)) 2 ‖θ‖).mul_const (‖h‖^2)).mono' (by
      unfold poissonRegressionRootRate
      fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx := abs_real_inner_le_norm x θ
    have hh := abs_real_inner_le_norm x h
    have ht : (poissonRegressionRootRate θ x : ℝ)^2 = Real.exp ⟪x,θ⟫ := by
      change Real.exp (⟪x,θ⟫/2)^2 = _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [mul_pow, div_pow, ht]
    have hi : ⟪x,h⟫^2 ≤ ‖x‖^2 * ‖h‖^2 := by
      simpa only [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
    have he : Real.exp ⟪x,θ⟫ ≤ Real.exp (‖θ‖*‖x‖) :=
      Real.exp_le_exp.mpr (by nlinarith [le_abs_self ⟪x,θ⟫])
    calc
      _ ≤ (Real.exp (‖θ‖*‖x‖)/2^2) * (‖x‖^2*‖h‖^2) := by gcongr
      _ ≤ ‖x‖^2 * Real.exp (‖θ‖*‖x‖) * ‖h‖^2 := by
        nlinarith [mul_nonneg (Real.exp_pos (‖θ‖*‖x‖)).le (mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖h‖))]

/-- Joint square-root map in the fixed L² space. -/
def poissonRegressionSqrtMap (θ : E p) : Lp ℝ 2 (poissonRegressionReference p) :=
  (poissonRegressionRoot_memLp θ).toLp _

theorem poissonRegressionSqrtMap_coe (θ : E p) :
    poissonRegressionSqrtMap θ =ᵐ[poissonRegressionReference p] poissonRegressionRoot θ :=
  (poissonRegressionRoot_memLp θ).coeFn_toLp

/-- Linear square-root tangent in the reference L² space. -/
def poissonRegressionSqrtDerivative (θ : E p) : E p →L[ℝ] Lp ℝ 2 (poissonRegressionReference p) :=
  LinearMap.toContinuousLinearMap {
    toFun h := (poissonRegressionRootTangent_memLp θ h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(poissonRegressionRootTangent_memLp θ (h+k)).coeFn_toLp,
        (poissonRegressionRootTangent_memLp θ h).coeFn_toLp, (poissonRegressionRootTangent_memLp θ k).coeFn_toLp,
        Lp.coeFn_add ((poissonRegressionRootTangent_memLp θ h).toLp _)
          ((poissonRegressionRootTangent_memLp θ k).toLp _)] with z hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk]
      simp only [poissonRegressionRootTangent, inner_add_right, mul_add, add_mul]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(poissonRegressionRootTangent_memLp θ (c • h)).coeFn_toLp,
        (poissonRegressionRootTangent_memLp θ h).coeFn_toLp,
        Lp.coeFn_smul c ((poissonRegressionRootTangent_memLp θ h).toLp _)] with z hch hh hsmul
      simp only [Pi.smul_apply] at hsmul
      simp only [RingHom.id_apply]
      rw [hsmul, hch, hh]
      simp only [poissonRegressionRootTangent, inner_smul_right, smul_eq_mul]
      ring }

theorem poissonRegressionSqrtDerivative_coe (θ h : E p) :
    poissonRegressionSqrtDerivative θ h =ᵐ[poissonRegressionReference p] poissonRegressionRootTangent θ h :=
  (poissonRegressionRootTangent_memLp θ h).coeFn_toLp


/-- Conditional square-root map in square-root-mean coordinates. -/
def poissonRegressionFiber (θ x : E p) : Lp ℝ 2 (Measure.count : Measure ℕ) :=
  poissonSqrtMeanMap (poissonRegressionRootRate θ x)

/-- Conditional derivative into counting L². -/
def poissonRegressionFiberDerivative (θ x : E p) :
    E p →L[ℝ] Lp ℝ 2 (Measure.count : Measure ℕ) :=
  (((poissonRegressionRootRate θ x : ℝ)/2) • innerSL ℝ x).smulRight
    (poissonSqrtMeanTangentMap (poissonRegressionRootRate θ x))

theorem poissonRegressionFiber_eq (θ x : E p) :
    poissonRegressionFiber θ x = poissonMeanSqrtMap ((poissonRegressionRootRate θ x)^2) := by
  simp only [poissonRegressionFiber, poissonSqrtMeanMap, Real.toNNReal_coe]

theorem poissonRegressionFiber_coe (θ x : E p) :
    poissonRegressionFiber θ x =ᵐ[Measure.count] fun n => poissonRegressionRoot θ (x,n) := by
  rw [poissonRegressionFiber_eq]
  exact poissonMeanSqrtMap_coe _

theorem poissonRegressionFiberDerivative_coe (θ x h : E p) :
    poissonRegressionFiberDerivative θ x h =ᵐ[Measure.count] fun n => poissonRegressionRootTangent θ h (x,n) := by
  change (((poissonRegressionRootRate θ x : ℝ)/2*⟪x,h⟫) •
    poissonSqrtMeanTangentMap (poissonRegressionRootRate θ x) : Lp ℝ 2 Measure.count) =ᵐ[Measure.count] _
  filter_upwards [Lp.coeFn_smul ((poissonRegressionRootRate θ x : ℝ)/2*⟪x,h⟫)
    (poissonSqrtMeanTangentMap (poissonRegressionRootRate θ x)),
    poissonSqrtMeanTangentMap_coe (poissonRegressionRootRate θ x)] with n hn ht
  simp only [Pi.smul_apply, smul_eq_mul, ht] at hn
  exact hn

theorem poissonRegressionFiber_hasFDerivAt (θ x : E p) :
    HasFDerivAt (fun t => poissonRegressionFiber t x) (poissonRegressionFiberDerivative θ x) θ := by
  have hd : HasFDerivAt (fun t : E p => Real.exp (⟪x,t⟫/2))
      (((poissonRegressionRootRate θ x : ℝ)/2) • innerSL ℝ x) θ := by
    change HasFDerivAt (fun t : E p => Real.exp (⟪x,t⟫/2))
      ((Real.exp (⟪x,θ⟫/2)/2) • innerSL ℝ x) θ
    convert! ((((innerSL ℝ x).hasFDerivAt.const_mul (1/2 : ℝ))).exp) using 1 <;>
      simp [div_eq_mul_inv, smul_smul, mul_comm]
  have hp := poissonSqrtMeanMap_hasDerivAt (poissonRegressionRootRate_pos θ x)
  change HasDerivAt poissonSqrtMeanMap _ (Real.exp (⟪x,θ⟫/2)) at hp
  have hh := hp.hasFDerivAt.comp θ hd
  convert! hh using 1

theorem poissonRegressionFiberDerivative_norm (θ x : E p) :
    ‖poissonRegressionFiberDerivative θ x‖ ≤
      (poissonRegressionRootRate θ x : ℝ)/2 * ‖x‖ := by
  have hn : ‖poissonSqrtMeanTangentMap (poissonRegressionRootRate θ x)‖ = 1 := by
    have hs := poissonSqrtMeanTangentMap_norm_sq (poissonRegressionRootRate_pos θ x)
    nlinarith [norm_nonneg (poissonSqrtMeanTangentMap (poissonRegressionRootRate θ x))]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  change ‖(((poissonRegressionRootRate θ x : ℝ)/2)*⟪x,h⟫) •
    poissonSqrtMeanTangentMap (poissonRegressionRootRate θ x)‖ ≤ _
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (poissonRegressionRootRate θ x : ℝ)/2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x h) (by positivity)

/-- One Gaussian-integrable exponential controls all parameters in a unit ball. -/
theorem poissonRegressionFiberDerivative_local_bound (θ x t : E p)
    (ht : t ∈ Metric.ball θ 1) :
    ‖poissonRegressionFiberDerivative t x‖ ≤ Real.exp ((‖θ‖+2)*‖x‖) := by
  have hnorm : ‖t‖ ≤ ‖θ‖+1 := by
    have hh := norm_add_le (t-θ) θ
    rw [sub_add_cancel] at hh
    have hd : ‖t-θ‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
    linarith
  have hx : ‖x‖ ≤ Real.exp ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
  have hip : ⟪x,t⟫/2+‖x‖ ≤ (‖θ‖+2)*‖x‖ := by
    have hi := real_inner_le_norm x t
    nlinarith [mul_le_mul_of_nonneg_left hnorm (norm_nonneg x), norm_nonneg θ, norm_nonneg x]
  apply (poissonRegressionFiberDerivative_norm t x).trans
  change Real.exp (⟪x,t⟫/2)/2*‖x‖ ≤ _
  calc
    _ ≤ Real.exp (⟪x,t⟫/2)*Real.exp ‖x‖ := by
      gcongr
      · nlinarith [Real.exp_pos (⟪x,t⟫/2)]
    _ = Real.exp (⟪x,t⟫/2+‖x‖) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hip

/-- Squared conditional remainder in its original scalar representatives. -/
theorem poissonRegressionFiber_remainder_sq (θ h x : E p) :
    ‖poissonRegressionFiber (θ+h) x-poissonRegressionFiber θ x-
      poissonRegressionFiberDerivative θ x h‖^2 =
    ∫ n, (poissonRegressionRoot (θ+h) (x,n)-poissonRegressionRoot θ (x,n)-
      poissonRegressionRootTangent θ h (x,n))^2 ∂Measure.count := by
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (poissonRegressionFiber (θ+h) x-poissonRegressionFiber θ x)
    (poissonRegressionFiberDerivative θ x h),
    Lp.coeFn_sub (poissonRegressionFiber (θ+h) x) (poissonRegressionFiber θ x),
    poissonRegressionFiber_coe (θ+h) x, poissonRegressionFiber_coe θ x,
    poissonRegressionFiberDerivative_coe θ x h] with n h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at h1 h2
  rw [h1,h2,h3,h4,h5]

/-- Fubini identifies the full vector-increment remainder with its conditional norms. -/
theorem poissonRegressionSqrtMap_remainder_sq (θ h : E p) :
    ‖poissonRegressionSqrtMap (θ+h)-poissonRegressionSqrtMap θ-
      poissonRegressionSqrtDerivative θ h‖^2 =
    ∫ x, ‖poissonRegressionFiber (θ+h) x-poissonRegressionFiber θ x-
      poissonRegressionFiberDerivative θ x h‖^2 ∂stdGaussian (E p) := by
  have he : (poissonRegressionSqrtMap (θ+h)-poissonRegressionSqrtMap θ-
      poissonRegressionSqrtDerivative θ h : Lp ℝ 2 (poissonRegressionReference p)) =ᵐ[poissonRegressionReference p]
      fun z => poissonRegressionRoot (θ+h) z-poissonRegressionRoot θ z-poissonRegressionRootTangent θ h z := by
    filter_upwards [Lp.coeFn_sub (poissonRegressionSqrtMap (θ+h)-poissonRegressionSqrtMap θ)
      (poissonRegressionSqrtDerivative θ h), Lp.coeFn_sub (poissonRegressionSqrtMap (θ+h)) (poissonRegressionSqrtMap θ),
      poissonRegressionSqrtMap_coe (θ+h), poissonRegressionSqrtMap_coe θ,
      poissonRegressionSqrtDerivative_coe θ h] with z h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1 h2
    rw [h1,h2,h3,h4,h5]
  simp only [poissonRegressionFiber_remainder_sq]
  convert! l2_norm_sq_prod (μ := stdGaussian (E p)) (ν := Measure.count) _ _ he using 1

/-- The joint square-root density is Fréchet differentiable at every regression parameter. -/
theorem poissonRegressionSqrtMap_hasFDerivAt (θ : E p) :
    HasFDerivAt poissonRegressionSqrtMap (poissonRegressionSqrtDerivative θ) θ := by
  let C : E p → ℝ := fun x => Real.exp ((‖θ‖+2)*‖x‖)
  refine hasFDerivAt_l2_of_fiber_remainders (μ := stdGaussian (E p)) (ν := Measure.count)
    _ _ θ poissonRegressionFiber (poissonRegressionFiberDerivative θ)
    (Eventually.of_forall (poissonRegressionFiber_hasFDerivAt θ))
    (poissonRegressionSqrtMap_remainder_sq θ) ?_ (fun x => 4*C x^2) ?_ ?_
  · intro h
    simp only [poissonRegressionFiber_remainder_sq]
    exact ((((poissonRegressionRoot_measurable (θ+h)).sub (poissonRegressionRoot_measurable θ)).sub
      (poissonRegressionRootTangent_measurable θ h)).pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · have hi := (gaussian_integrable_exp_norm (stdGaussian (E p)) (2*(‖θ‖+2))).const_mul 4
    convert! hi using 1
    funext x
    dsimp [C]
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  · filter_upwards [Metric.ball_mem_nhds (0 : E p) (by norm_num : (0 : ℝ)<1)] with h hh
    apply Eventually.of_forall
    intro x
    have hθ : θ ∈ Metric.ball θ 1 := Metric.mem_ball_self (by norm_num)
    have hθh : θ+h ∈ Metric.ball θ 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hh
    have hb : ‖poissonRegressionFiber (θ+h) x-poissonRegressionFiber θ x‖ ≤ C x*‖h‖ := by
      have H := (convex_ball θ 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun t _ => (poissonRegressionFiber_hasFDerivAt t x).hasFDerivWithinAt)
        (fun t ht => poissonRegressionFiberDerivative_local_bound θ x t ht) hθ hθh
      simpa only [add_sub_cancel_left] using H
    have hd : ‖poissonRegressionFiberDerivative θ x h‖ ≤ C x*‖h‖ :=
      (poissonRegressionFiberDerivative θ x).le_of_opNorm_le
        (poissonRegressionFiberDerivative_local_bound θ x θ hθ) h
    have hrem := norm_sub_le (poissonRegressionFiber (θ+h) x-poissonRegressionFiber θ x)
      (poissonRegressionFiberDerivative θ x h)
    by_cases hz : h = 0
    · simp only [hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), div_zero]
      positivity
    have hn : 0 < ‖h‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    apply (div_le_iff₀ hn).mpr
    have hs : ‖poissonRegressionFiber (θ+h) x-poissonRegressionFiber θ x-
        poissonRegressionFiberDerivative θ x h‖ ≤ 2*C x*‖h‖ := by linarith
    have hc : 0 ≤ C x := (Real.exp_pos _).le
    nlinarith [sq_nonneg (2*C x*‖h‖-‖poissonRegressionFiber (θ+h) x-poissonRegressionFiber θ x-
      poissonRegressionFiberDerivative θ x h‖), norm_nonneg (poissonRegressionFiber (θ+h) x-poissonRegressionFiber θ x-
      poissonRegressionFiberDerivative θ x h)]

theorem poissonRegressionFiberDerivative_apply_continuous (x h : E p) :
    Continuous (fun θ => poissonRegressionFiberDerivative θ x h) := by
  have hc : Continuous (fun θ : E p => Real.exp (⟪x,θ⟫/2)) := by fun_prop
  have ht := poissonSqrtMeanTangentMap_continuousOn.comp_continuous hc
    (fun θ => Real.exp_pos (⟪x,θ⟫/2))
  have he (θ : E p) : Real.toNNReal (Real.exp (⟪x,θ⟫/2)) = poissonRegressionRootRate θ x := by
    apply NNReal.eq
    exact Real.coe_toNNReal _ (Real.exp_pos _).le
  simp only [Function.comp_def, he] at ht
  exact ((hc.div_const 2).fun_mul continuous_const).fun_smul ht

theorem poissonRegressionFiberDerivative_sub_sq (θ t h x : E p) :
    ‖poissonRegressionFiberDerivative t x h-poissonRegressionFiberDerivative θ x h‖^2 =
      ∫ n, (poissonRegressionRootTangent t h (x,n)-poissonRegressionRootTangent θ h (x,n))^2 ∂Measure.count := by
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (poissonRegressionFiberDerivative t x h) (poissonRegressionFiberDerivative θ x h),
    poissonRegressionFiberDerivative_coe t x h, poissonRegressionFiberDerivative_coe θ x h]
    with n h1 h2 h3
  simp only [Pi.sub_apply] at h1
  rw [h1,h2,h3]

theorem poissonRegressionSqrtDerivative_sub_sq (θ t h : E p) :
    ‖poissonRegressionSqrtDerivative t h-poissonRegressionSqrtDerivative θ h‖^2 =
      ∫ x, ‖poissonRegressionFiberDerivative t x h-poissonRegressionFiberDerivative θ x h‖^2 ∂stdGaussian (E p) := by
  have he : (poissonRegressionSqrtDerivative t h-poissonRegressionSqrtDerivative θ h :
      Lp ℝ 2 (poissonRegressionReference p)) =ᵐ[poissonRegressionReference p]
      fun z => poissonRegressionRootTangent t h z-poissonRegressionRootTangent θ h z := by
    filter_upwards [Lp.coeFn_sub (poissonRegressionSqrtDerivative t h) (poissonRegressionSqrtDerivative θ h),
      poissonRegressionSqrtDerivative_coe t h, poissonRegressionSqrtDerivative_coe θ h] with z h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1,h2,h3]
  simp only [poissonRegressionFiberDerivative_sub_sq]
  convert! l2_norm_sq_prod (μ := stdGaussian (E p)) (ν := Measure.count) _ _ he using 1

theorem poissonRegressionSqrtDerivative_apply_continuous (h : E p) :
    Continuous (fun θ => poissonRegressionSqrtDerivative θ h) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  let C : E p → ℝ := fun x => Real.exp ((‖θ‖+2)*‖x‖)
  have hm (t : E p) : AEStronglyMeasurable (fun x =>
      ‖poissonRegressionFiberDerivative t x h-poissonRegressionFiberDerivative θ x h‖^2) (stdGaussian (E p)) := by
    simp only [poissonRegressionFiberDerivative_sub_sq]
    exact (((poissonRegressionRootTangent_measurable t h).sub
      (poissonRegressionRootTangent_measurable θ h)).pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hi : Integrable (fun x => 4*C x^2*‖h‖^2) (stdGaussian (E p)) := by
    have hh := ((gaussian_integrable_exp_norm (stdGaussian (E p)) (2*(‖θ‖+2))).const_mul 4).mul_const (‖h‖^2)
    convert! hh using 1
    funext x
    dsimp [C]
    rw [← Real.exp_nat_mul]
    congr 3
    ring
  have hb : ∀ᶠ t : E p in 𝓝 θ, ∀ᵐ x ∂stdGaussian (E p),
      ‖‖poissonRegressionFiberDerivative t x h-poissonRegressionFiberDerivative θ x h‖^2‖ ≤ 4*C x^2*‖h‖^2 := by
    filter_upwards [Metric.ball_mem_nhds θ (by norm_num : (0 : ℝ)<1)] with t ht
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ha := (poissonRegressionFiberDerivative t x).le_of_opNorm_le
      (poissonRegressionFiberDerivative_local_bound θ x t ht) h
    have hb := (poissonRegressionFiberDerivative θ x).le_of_opNorm_le
      (poissonRegressionFiberDerivative_local_bound θ x θ (Metric.mem_ball_self (by norm_num))) h
    have hsub := norm_sub_le (poissonRegressionFiberDerivative t x h) (poissonRegressionFiberDerivative θ x h)
    have hle : ‖poissonRegressionFiberDerivative t x h-poissonRegressionFiberDerivative θ x h‖ ≤ 2*C x*‖h‖ := by
      change _ ≤ C x*‖h‖ at ha hb
      linarith
    have hs := (sq_le_sq₀ (norm_nonneg _) (by dsimp [C]; positivity)).mpr hle
    nlinarith only [hs]
  have hl : ∀ᵐ x ∂stdGaussian (E p), Tendsto (fun t : E p =>
      ‖poissonRegressionFiberDerivative t x h-poissonRegressionFiberDerivative θ x h‖^2) (𝓝 θ) (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro x
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (((poissonRegressionFiberDerivative_apply_continuous x h).continuousAt (x := θ)).sub_const
        (poissonRegressionFiberDerivative θ x h)).norm.pow 2
  have ht := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hb hi hl
  simp only [integral_zero, ← poissonRegressionSqrtDerivative_sub_sq] at ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

/-- C¹ regularity in L², hence also of the squared density in L¹. -/
theorem poissonRegressionSqrtMap_contDiff : ContDiff ℝ 1 (poissonRegressionSqrtMap (p := p)) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨poissonRegressionSqrtDerivative, continuous_clm_apply.mpr poissonRegressionSqrtDerivative_apply_continuous,
    poissonRegressionSqrtMap_hasFDerivAt⟩

/-- Actual Poisson joint density under Gaussian design times counting measure. -/
def poissonRegressionDensity (θ : E p) (z : E p × ℕ) : ℝ≥0 :=
  poissonMeanNNRealDensity ((poissonRegressionRootRate θ z.1)^2) z.2

theorem poissonRegressionDensity_measurable (θ : E p) : Measurable (poissonRegressionDensity θ) := by
  apply measurable_from_prod_countable_left
  intro n
  apply measurable_coe_nnreal_real_iff.mp
  change Measurable (fun x : E p => poissonMeanDensity (Real.exp (⟪x,θ⟫/2)^2) n)
  unfold poissonMeanDensity
  fun_prop

theorem poissonRegressionRootRate_sq (θ x : E p) :
    (poissonRegressionRootRate θ x)^2 = poissonLogRate ⟪x,θ⟫ := by
  apply NNReal.eq
  change Real.exp (⟪x,θ⟫/2)^2 = Real.exp ⟪x,θ⟫
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem poissonRegressionDensity_law (θ : E p) :
    (poissonRegressionReference p).withDensity (fun z => (poissonRegressionDensity θ z : ℝ≥0∞)) =
      poissonRegressionLaw θ := by
  unfold poissonRegressionLaw canonicalGaussianLaw gaussianDesignLaw
  rw [← poissonMeanNNRealDensity_law 1, prod_withDensity_right (measurable_of_countable _),
    ← withDensity_mul _ (show Measurable (fun z : E p × ℕ => (poissonMeanNNRealDensity 1 z.2 : ℝ≥0∞)) from
      (measurable_of_countable (fun n : ℕ => (poissonMeanNNRealDensity 1 n : ℝ≥0∞))).comp measurable_snd)
      ((canonicalGaussianWeight_measurable (measurable_of_countable (fun n : ℕ => (n : ℝ))) Real.continuous_exp.measurable 1 θ).ennreal_ofReal)]
  congr 1
  funext z
  change (poissonRegressionDensity θ z : ℝ≥0∞) =
    (poissonMeanNNRealDensity 1 z.2 : ℝ≥0∞)*ENNReal.ofReal (canonicalGaussianWeight (fun n : ℕ => (n : ℝ)) Real.exp 1 θ z)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg (poissonMeanNNRealDensity 1 z.2))]
  congr 1
  change poissonMeanDensity (↑((poissonRegressionRootRate θ z.1)^2)) z.2 =
    poissonMeanDensity (1 : ℝ≥0) z.2 * canonicalResponseWeight (fun n : ℕ => (n : ℝ)) Real.exp 1 ⟪z.1,θ⟫ z.2
  rw [poissonRegressionRootRate_sq, poissonMeanDensity_eq_mass, poissonMeanDensity_eq_mass]
  simp only [poissonMeasure_real_singleton]
  exact (poissonLogResponse_mass ⟪z.1,θ⟫ z.2).symm.trans (mul_comm _ _)

instance poissonRegressionDensity_probability (θ : E p) :
    IsProbabilityMeasure ((poissonRegressionReference p).withDensity (fun z => (poissonRegressionDensity θ z : ℝ≥0∞))) := by
  rw [poissonRegressionDensity_law]
  infer_instance

/-- The likelihood score of the actual joint Poisson regression law. -/
def poissonRegressionScoreValue (θ : E p) (z : E p × ℕ) : E p :=
  ((z.2 : ℝ)-(poissonRegressionRootRate θ z.1 : ℝ)^2) • z.1

theorem poissonRegressionScoreValue_measurable (θ : E p) : Measurable (poissonRegressionScoreValue θ) := by
  apply measurable_from_prod_countable_left
  intro n
  unfold poissonRegressionScoreValue poissonRegressionRootRate
  fun_prop

theorem poissonRegressionRootTangent_score (θ h : E p) (z : E p × ℕ) :
    poissonRegressionRootTangent θ h z =
      (1/2 : ℝ)*⟪poissonRegressionScoreValue θ z,h⟫*poissonRegressionRoot θ z := by
  unfold poissonRegressionRootTangent poissonRegressionScoreValue poissonRegressionRoot
    poissonSqrtMeanTangent poissonMeanScoreValue
  rw [real_inner_smul_left]
  simp only [NNReal.coe_pow]
  have hr : (poissonRegressionRootRate θ z.1 : ℝ) ≠ 0 :=
    ne_of_gt (poissonRegressionRootRate_pos θ z.1)
  field_simp

theorem poissonRegressionScoreValue_memLp (θ : E p) :
    MemLp (poissonRegressionScoreValue θ) 2
      ((poissonRegressionReference p).withDensity (fun z => (poissonRegressionDensity θ z : ℝ≥0∞))) := by
  apply (memLp_norm_iff (poissonRegressionScoreValue_measurable θ).aestronglyMeasurable).mp
  apply (memLp_two_iff_integrable_sq (poissonRegressionScoreValue_measurable θ).norm.aestronglyMeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul (poissonRegressionDensity_measurable θ)).mpr
  have hi := integrable_finsetSum Finset.univ (fun i _ =>
    ((poissonRegressionRootTangent_memLp θ (EuclideanSpace.basisFun (Fin p) ℝ i)).integrable_sq).const_mul 4)
  apply hi.congr
  apply Eventually.of_forall
  intro z
  simp only [poissonRegressionRootTangent_score]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, NNReal.smul_def, smul_eq_mul]
  change (∑ i : Fin p, 4*((1/2 : ℝ)*(poissonRegressionScoreValue θ z) i*poissonRegressionRoot θ z)^2) =
    (poissonRegressionDensity θ z : ℝ)*‖poissonRegressionScoreValue θ z‖^2
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : poissonRegressionRoot θ z^2 = (poissonRegressionDensity θ z : ℝ) :=
    Real.sq_sqrt (poissonMeanDensity_nonneg _ _)
  nlinarith only [congrArg (fun a : ℝ => a*((poissonRegressionScoreValue θ z) i)^2) hs]

theorem poissonRegressionScoreValue_centered (θ : E p) :
    (∫ z, poissonRegressionScoreValue θ z ∂(poissonRegressionReference p).withDensity
      (fun z => (poissonRegressionDensity θ z : ℝ≥0∞))) = 0 := by
  have hi := (poissonRegressionScoreValue_memLp θ).integrable (by norm_num)
  have hw := (integrable_withDensity_iff_integrable_smul (poissonRegressionDensity_measurable θ)).mp hi
  rw [integral_withDensity_eq_integral_smul₀ (poissonRegressionDensity_measurable θ).aemeasurable]
  change (∫ z : E p × ℕ, poissonRegressionDensity θ z • poissonRegressionScoreValue θ z
    ∂(stdGaussian (E p)).prod Measure.count) = 0
  rw [integral_prod _ hw]
  have he (x : E p) : (∫ n : ℕ, poissonRegressionDensity θ (x,n) • poissonRegressionScoreValue θ (x,n)
      ∂Measure.count) = 0 := by
    change (∫ n : ℕ, poissonMeanNNRealDensity ((poissonRegressionRootRate θ x)^2) n •
      (((n : ℝ)-(poissonRegressionRootRate θ x : ℝ)^2) • x) ∂Measure.count) = 0
    simp only [NNReal.smul_def, smul_smul]
    rw [integral_smul_const]
    change (∫ n : ℕ, poissonMeanDensity (↑((poissonRegressionRootRate θ x)^2)) n *
      ((n : ℝ)-(poissonRegressionRootRate θ x : ℝ)^2) ∂Measure.count) • x = 0
    rw [poissonMeanDensity_integral_mul,
      integral_sub (poisson_integrable_id _) (integrable_const _), poisson_integral_id]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, NNReal.coe_pow, sub_self, zero_smul]
  simp only [he, integral_zero]

/-- Full dominated DQM model of Poisson log-linear regression. -/
def poissonRegressionDQM (p : ℕ) :
    DQMDensityModel (poissonRegressionReference p) (Set.univ : Set (E p)) where
  open_domain := isOpen_univ
  density := poissonRegressionDensity
  measurable_density θ := (poissonRegressionDensity_measurable θ.val).aemeasurable
  probability θ := poissonRegressionDensity_probability θ.val
  score θ := {
    toFun := poissonRegressionScoreValue θ.val
    memLp := poissonRegressionScoreValue_memLp θ.val
    centered := poissonRegressionScoreValue_centered θ.val }
  sqrtDensityMap := poissonRegressionSqrtMap
  sqrtDensityMap_eq θ := poissonRegressionSqrtMap_coe θ.val
  derivative θ := poissonRegressionSqrtDerivative θ.val
  dqm θ := poissonRegressionSqrtMap_hasFDerivAt θ.val
  derivative_eq θ h := by
    filter_upwards [poissonRegressionSqrtDerivative_coe θ.val h] with z hz
    rw [hz, poissonRegressionRootTangent_score]
    rfl

theorem poissonRegressionDQM_law (θ : (Set.univ : Set (E p))) :
    (poissonRegressionReference p).withDensity (fun z => (poissonRegressionDQM p).density θ.val z) =
      poissonRegressionLaw θ.val := poissonRegressionDensity_law θ.val

theorem poissonRegressionDQM_score (θ : (Set.univ : Set (E p))) (z : E p × ℕ) :
    ((poissonRegressionDQM p).score θ).toFun z =
      ((z.2 : ℝ)-Real.exp ⟪z.1,θ.val⟫) • z.1 := by
  change ((z.2 : ℝ)-(poissonRegressionRootRate θ.val z.1 : ℝ)^2) • z.1 = _
  have hh := congrArg (fun r : ℝ≥0 => (r : ℝ)) (poissonRegressionRootRate_sq θ.val z.1)
  rw [show (poissonRegressionRootRate θ.val z.1 : ℝ)^2 = Real.exp ⟪z.1,θ.val⟫ from hh]

/-- L¹-C¹ regularity follows from the established L²-C¹ square-root map. -/
theorem poissonRegressionDQM_densityL1_contDiff :
    ContDiff ℝ 1 (poissonRegressionDQM p).densityL1Map :=
  (l2MultiplyL1 (μ := poissonRegressionReference p)).isBoundedBilinearMap.contDiff.comp
    (poissonRegressionSqrtMap_contDiff.prodMk poissonRegressionSqrtMap_contDiff)

theorem poissonRegressionDQM_fisher_zero (hp : 0 < p) :
    fisherInformation ((poissonRegressionDQM p).score ⟨0, Set.mem_univ _⟩) =
      ContinuousLinearMap.id ℝ (E p) := by
  have htransport {μ₁ μ₂ : Measure (E p × ℕ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (s : Score μ₁ p) (t : Score μ₂ p) (hl : μ₁ = μ₂) (he : s.toFun = t.toFun) :
      fisherInformation s = fisherInformation t := by
    subst μ₂
    cases s
    cases t
    cases he
    rfl
  apply (htransport _ (poissonRegressionNullScore p) (poissonRegressionDQM_law ⟨0, Set.mem_univ _⟩) ?_).trans
    (poissonRegressionNullScore_fisher hp)
  funext z
  rw [poissonRegressionDQM_score, poissonRegressionNullScore_value]
  simp only [inner_zero_right, Real.exp_zero]

end FormalDP
