import FormalDP.Statistics.Models.GaussianDesign

/-!
# Gaussian linear regression

The design distribution is arbitrary with finite second moment. The response
is a one-coordinate Euclidean Gaussian with mean ⟨x,θ⟩ and known variance σ².
This representation retains the scalar response through its sole coordinate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace NNReal ENNReal
namespace FormalDP
variable {p : ℕ}

/-- Linear prediction represented as a one-dimensional Euclidean response mean. -/
def linearRegressionPredictor (x : E p) : E p →L[ℝ] E 1 :=
  (innerSL ℝ x).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0)

theorem linearRegressionPredictor_apply (x θ : E p) :
    linearRegressionPredictor x θ 0 = ⟪x,θ⟫ := by
  simp [linearRegressionPredictor, EuclideanSpace.basisFun_apply]

theorem linearRegressionPredictor_norm (x h : E p) :
    ‖linearRegressionPredictor x h‖ = |⟪x,h⟫| := by
  simp [linearRegressionPredictor, norm_smul]

/-- Fixed reference measure for the actual joint experiment. -/
def gaussianRegressionReference (P : Measure (E p)) : Measure (E p × E 1) :=
  P.prod (gaussianLocationReference 1)

instance gaussianRegressionReference_sigmaFinite (P : Measure (E p)) [SigmaFinite P] :
    SigmaFinite (gaussianRegressionReference P) := by
  unfold gaussianRegressionReference
  infer_instance

def gaussianRegressionDensity (σ : ℝ) (θ : E p) (z : E p × E 1) : ℝ≥0 :=
  gaussianLocationDensity (linearRegressionPredictor z.1 θ) σ z.2

def gaussianRegressionLaw (P : Measure (E p)) (σ : ℝ) (θ : E p) : Measure (E p × E 1) :=
  (gaussianRegressionReference P).withDensity (fun z => (gaussianRegressionDensity σ θ z : ℝ≥0∞))

def gaussianRegressionRoot (σ : ℝ) (θ : E p) (z : E p × E 1) : ℝ :=
  Real.sqrt (gaussianLocationPDF (linearRegressionPredictor z.1 θ) σ z.2)

def gaussianRegressionScoreValue (σ : ℝ) (θ : E p) (z : E p × E 1) : E p :=
  ((z.2 0-⟪z.1,θ⟫)/σ^2) • z.1

def gaussianRegressionRootTangent (σ : ℝ) (θ h : E p) (z : E p × E 1) : ℝ :=
  (1/2 : ℝ)*⟪gaussianRegressionScoreValue σ θ z,h⟫*gaussianRegressionRoot σ θ z

theorem gaussianRegressionRoot_measurable (σ : ℝ) (θ : E p) :
    Measurable (gaussianRegressionRoot σ θ) := by
  unfold gaussianRegressionRoot gaussianLocationPDF
  simp only [Fin.prod_univ_one, linearRegressionPredictor_apply]
  unfold gaussianPDFReal
  fun_prop

theorem gaussianRegressionDensity_measurable (σ : ℝ) (θ : E p) :
    Measurable (gaussianRegressionDensity σ θ) := by
  change Measurable (fun z : E p × E 1 => (⟨gaussianLocationPDF (linearRegressionPredictor z.1 θ) σ z.2, _⟩ : ℝ≥0))
  apply Measurable.subtype_mk
  unfold gaussianLocationPDF
  simp only [Fin.prod_univ_one, linearRegressionPredictor_apply]
  unfold gaussianPDFReal
  fun_prop

theorem gaussianRegressionScoreValue_measurable (σ : ℝ) (θ : E p) :
    Measurable (gaussianRegressionScoreValue σ θ) := by
  unfold gaussianRegressionScoreValue
  fun_prop

theorem gaussianRegressionRootTangent_measurable (σ : ℝ) (θ h : E p) :
    Measurable (gaussianRegressionRootTangent σ θ h) := by
  exact (((continuous_inner.measurable.comp ((gaussianRegressionScoreValue_measurable σ θ).prodMk measurable_const))).const_mul _).mul
    (gaussianRegressionRoot_measurable σ θ)

variable {σ : ℝ} (hσ : 0 < σ)

def gaussianRegressionFiber (θ x : E p) : Lp ℝ 2 (gaussianLocationReference 1) :=
  gaussianLocationSqrtMap σ hσ (linearRegressionPredictor x θ)

def gaussianRegressionFiberDerivative (θ x : E p) : E p →L[ℝ] Lp ℝ 2 (gaussianLocationReference 1) :=
  (gaussianLocationSqrtDerivative (linearRegressionPredictor x θ) σ hσ).comp (linearRegressionPredictor x)

theorem gaussianRegressionFiber_coe (θ x : E p) :
    gaussianRegressionFiber hσ θ x =ᵐ[gaussianLocationReference 1] fun y => gaussianRegressionRoot σ θ (x,y) :=
  gaussianLocationSqrtMap_coe _ hσ

theorem gaussianRegressionRootTangent_location (θ h x : E p) (y : E 1) :
    gaussianRegressionRootTangent σ θ h (x,y) =
      gaussianLocationSqrtTangent (linearRegressionPredictor x θ) σ hσ (linearRegressionPredictor x h) y := by
  unfold gaussianRegressionRootTangent gaussianRegressionScoreValue gaussianRegressionRoot gaussianLocationSqrtTangent
    gaussianLocationScore
  rw [real_inner_smul_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_one, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, RCLike.inner_apply, conj_trivial, linearRegressionPredictor_apply]
  field_simp

theorem gaussianRegressionFiberDerivative_coe (θ x h : E p) :
    gaussianRegressionFiberDerivative hσ θ x h =ᵐ[gaussianLocationReference 1]
      fun y => gaussianRegressionRootTangent σ θ h (x,y) := by
  simp only [gaussianRegressionRootTangent_location hσ]
  exact gaussianLocationSqrtDerivative_coe _ hσ _

theorem gaussianRegressionFiber_hasFDerivAt (θ x : E p) :
    HasFDerivAt (fun t => gaussianRegressionFiber hσ t x) (gaussianRegressionFiberDerivative hσ θ x) θ :=
  (gaussianLocationSqrtMap_hasFDerivAt _ hσ).comp θ (linearRegressionPredictor x).hasFDerivAt

theorem gaussianRegressionFiberDerivative_norm (θ x : E p) :
    ‖gaussianRegressionFiberDerivative hσ θ x‖ ≤ ‖x‖/(2*σ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have hh := gaussianLocationSqrtDerivative_norm_sq (linearRegressionPredictor x θ) hσ (linearRegressionPredictor x h)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖x‖/(2*σ)*‖h‖)).mp
  change ‖gaussianLocationSqrtDerivative (linearRegressionPredictor x θ) σ hσ (linearRegressionPredictor x h)‖^2 ≤ _
  rw [hh, linearRegressionPredictor_norm, sq_abs]
  have hb := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_real_inner_le_norm x h)
  rw [sq_abs, mul_pow] at hb
  calc
    _ ≤ (‖x‖^2*‖h‖^2)/(4*σ^2) := by gcongr
    _ = _ := by ring


variable (P : Measure (E p)) [IsProbabilityMeasure P] (hP : MemLp id 2 P)

include hσ in
theorem gaussianRegressionRoot_memLp (θ : E p) :
    MemLp (gaussianRegressionRoot σ θ) 2 (gaussianRegressionReference P) := by
  apply memLp_two_prod_of_fibers (μ := P) (ν := gaussianLocationReference 1) _
    (gaussianRegressionRoot_measurable σ θ).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => gaussianLocationSqrtPDF_memLp (linearRegressionPredictor x θ) hσ)
  · change Integrable (fun x => ∫ y, Real.sqrt (gaussianLocationPDF (linearRegressionPredictor x θ) σ y)^2 ∂gaussianLocationReference 1) P
    simp only [gaussianLocationSqrtPDF_integral_sq _ hσ]
    exact integrable_const _

include hσ in
theorem gaussianRegressionRootTangent_fiber_sq (θ h x : E p) :
    (∫ y, gaussianRegressionRootTangent σ θ h (x,y)^2 ∂gaussianLocationReference 1) =
      ⟪x,h⟫^2/(4*σ^2) := by
  simp only [gaussianRegressionRootTangent_location hσ,
    gaussianLocationSqrtTangent_integral_sq _ hσ, linearRegressionPredictor_norm, sq_abs]

omit [IsProbabilityMeasure P] in
include hσ hP in
theorem gaussianRegressionRootTangent_memLp (θ h : E p) :
    MemLp (gaussianRegressionRootTangent σ θ h) 2 (gaussianRegressionReference P) := by
  apply memLp_two_prod_of_fibers (μ := P) (ν := gaussianLocationReference 1) _
    (gaussianRegressionRootTangent_measurable σ θ h).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    simp only [gaussianRegressionRootTangent_location hσ]
    exact gaussianLocationSqrtTangent_memLp _ hσ _
  · simp only [gaussianRegressionRootTangent_fiber_sq hσ]
    exact (hP.inner_const h).integrable_sq.div_const _

/-- Joint square-root map in the fixed L² space. -/
def gaussianRegressionSqrtMap (θ : E p) : Lp ℝ 2 (gaussianRegressionReference P) :=
  (gaussianRegressionRoot_memLp hσ P θ).toLp _

theorem gaussianRegressionSqrtMap_coe (θ : E p) :
    gaussianRegressionSqrtMap hσ P θ =ᵐ[gaussianRegressionReference P] gaussianRegressionRoot σ θ :=
  (gaussianRegressionRoot_memLp hσ P θ).coeFn_toLp

/-- Linear square-root tangent in the reference L² space. -/
def gaussianRegressionSqrtDerivative (θ : E p) : E p →L[ℝ] Lp ℝ 2 (gaussianRegressionReference P) :=
  LinearMap.toContinuousLinearMap {
    toFun h := (gaussianRegressionRootTangent_memLp hσ P hP θ h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(gaussianRegressionRootTangent_memLp hσ P hP θ (h+k)).coeFn_toLp,
        (gaussianRegressionRootTangent_memLp hσ P hP θ h).coeFn_toLp, (gaussianRegressionRootTangent_memLp hσ P hP θ k).coeFn_toLp,
        Lp.coeFn_add ((gaussianRegressionRootTangent_memLp hσ P hP θ h).toLp _)
          ((gaussianRegressionRootTangent_memLp hσ P hP θ k).toLp _)] with z hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk]
      simp only [gaussianRegressionRootTangent, inner_add_right, mul_add, add_mul]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(gaussianRegressionRootTangent_memLp hσ P hP θ (c • h)).coeFn_toLp,
        (gaussianRegressionRootTangent_memLp hσ P hP θ h).coeFn_toLp,
        Lp.coeFn_smul c ((gaussianRegressionRootTangent_memLp hσ P hP θ h).toLp _)] with z hch hh hsmul
      simp only [Pi.smul_apply] at hsmul
      simp only [RingHom.id_apply]
      rw [hsmul, hch, hh]
      simp only [gaussianRegressionRootTangent, inner_smul_right, smul_eq_mul]
      ring }

omit [IsProbabilityMeasure P] in
theorem gaussianRegressionSqrtDerivative_coe (θ h : E p) :
    gaussianRegressionSqrtDerivative hσ P hP θ h =ᵐ[gaussianRegressionReference P] gaussianRegressionRootTangent σ θ h :=
  (gaussianRegressionRootTangent_memLp hσ P hP θ h).coeFn_toLp



/-- Squared conditional remainder in its original scalar representatives. -/
theorem gaussianRegressionFiber_remainder_sq (θ h x : E p) :
    ‖gaussianRegressionFiber hσ (θ+h) x-gaussianRegressionFiber hσ θ x-
      gaussianRegressionFiberDerivative hσ θ x h‖^2 =
    ∫ n, (gaussianRegressionRoot σ (θ+h) (x,n)-gaussianRegressionRoot σ θ (x,n)-
      gaussianRegressionRootTangent σ θ h (x,n))^2 ∂gaussianLocationReference 1 := by
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (gaussianRegressionFiber hσ (θ+h) x-gaussianRegressionFiber hσ θ x)
    (gaussianRegressionFiberDerivative hσ θ x h),
    Lp.coeFn_sub (gaussianRegressionFiber hσ (θ+h) x) (gaussianRegressionFiber hσ θ x),
    gaussianRegressionFiber_coe hσ (θ+h) x, gaussianRegressionFiber_coe hσ θ x,
    gaussianRegressionFiberDerivative_coe hσ θ x h] with n h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at h1 h2
  rw [h1,h2,h3,h4,h5]

/-- Fubini identifies the full vector-increment remainder with its conditional norms. -/
theorem gaussianRegressionSqrtMap_remainder_sq (θ h : E p) :
    ‖gaussianRegressionSqrtMap hσ P (θ+h)-gaussianRegressionSqrtMap hσ P θ-
      gaussianRegressionSqrtDerivative hσ P hP θ h‖^2 =
    ∫ x, ‖gaussianRegressionFiber hσ (θ+h) x-gaussianRegressionFiber hσ θ x-
      gaussianRegressionFiberDerivative hσ θ x h‖^2 ∂P := by
  have he : (gaussianRegressionSqrtMap hσ P (θ+h)-gaussianRegressionSqrtMap hσ P θ-
      gaussianRegressionSqrtDerivative hσ P hP θ h : Lp ℝ 2 (gaussianRegressionReference P)) =ᵐ[gaussianRegressionReference P]
      fun z => gaussianRegressionRoot σ (θ+h) z-gaussianRegressionRoot σ θ z-gaussianRegressionRootTangent σ θ h z := by
    filter_upwards [Lp.coeFn_sub (gaussianRegressionSqrtMap hσ P (θ+h)-gaussianRegressionSqrtMap hσ P θ)
      (gaussianRegressionSqrtDerivative hσ P hP θ h), Lp.coeFn_sub (gaussianRegressionSqrtMap hσ P (θ+h)) (gaussianRegressionSqrtMap hσ P θ),
      gaussianRegressionSqrtMap_coe hσ P (θ+h), gaussianRegressionSqrtMap_coe hσ P θ,
      gaussianRegressionSqrtDerivative_coe hσ P hP θ h] with z h1 h2 h3 h4 h5
    simp only [Pi.sub_apply] at h1 h2
    rw [h1,h2,h3,h4,h5]
  simp only [gaussianRegressionFiber_remainder_sq hσ]
  convert! l2_norm_sq_prod (μ := P) (ν := gaussianLocationReference 1) _ _ he using 1

/-- The joint square-root density is Fréchet differentiable at every regression parameter. -/
theorem gaussianRegressionSqrtMap_hasFDerivAt (θ : E p) :
    HasFDerivAt (gaussianRegressionSqrtMap hσ P) (gaussianRegressionSqrtDerivative hσ P hP θ) θ := by
  let C : E p → ℝ := fun x => ‖x‖/(2*σ)
  refine hasFDerivAt_l2_of_fiber_remainders (μ := P) (ν := gaussianLocationReference 1)
    _ _ θ (gaussianRegressionFiber hσ) (gaussianRegressionFiberDerivative hσ θ)
    (Eventually.of_forall (gaussianRegressionFiber_hasFDerivAt hσ θ))
    (gaussianRegressionSqrtMap_remainder_sq hσ P hP θ) ?_ (fun x => 4*C x^2) ?_ ?_
  · intro h
    simp only [gaussianRegressionFiber_remainder_sq hσ]
    exact ((((gaussianRegressionRoot_measurable σ (θ+h)).sub (gaussianRegressionRoot_measurable σ θ)).sub
      (gaussianRegressionRootTangent_measurable σ θ h)).pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · have hi := hP.norm.integrable_sq.div_const (σ^2)
    convert! hi using 1
    funext x
    dsimp [C]
    ring
  · filter_upwards [Metric.ball_mem_nhds (0 : E p) (by norm_num : (0 : ℝ)<1)] with h hh
    apply Eventually.of_forall
    intro x
    have hθ : θ ∈ Metric.ball θ 1 := Metric.mem_ball_self (by norm_num)
    have hθh : θ+h ∈ Metric.ball θ 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hh
    have hb : ‖gaussianRegressionFiber hσ (θ+h) x-gaussianRegressionFiber hσ θ x‖ ≤ C x*‖h‖ := by
      have H := (convex_ball θ 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun t _ => (gaussianRegressionFiber_hasFDerivAt hσ t x).hasFDerivWithinAt)
        (fun t ht => gaussianRegressionFiberDerivative_norm hσ t x) hθ hθh
      simpa only [add_sub_cancel_left] using H
    have hd : ‖gaussianRegressionFiberDerivative hσ θ x h‖ ≤ C x*‖h‖ :=
      (gaussianRegressionFiberDerivative hσ θ x).le_of_opNorm_le
        (gaussianRegressionFiberDerivative_norm hσ θ x) h
    have hrem := norm_sub_le (gaussianRegressionFiber hσ (θ+h) x-gaussianRegressionFiber hσ θ x)
      (gaussianRegressionFiberDerivative hσ θ x h)
    by_cases hz : h = 0
    · simp only [hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), div_zero]
      positivity
    have hn : 0 < ‖h‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    apply (div_le_iff₀ hn).mpr
    have hs : ‖gaussianRegressionFiber hσ (θ+h) x-gaussianRegressionFiber hσ θ x-
        gaussianRegressionFiberDerivative hσ θ x h‖ ≤ 2*C x*‖h‖ := by linarith
    have hc : 0 ≤ C x := by dsimp [C]; positivity
    nlinarith [sq_nonneg (2*C x*‖h‖-‖gaussianRegressionFiber hσ (θ+h) x-gaussianRegressionFiber hσ θ x-
      gaussianRegressionFiberDerivative hσ θ x h‖), norm_nonneg (gaussianRegressionFiber hσ (θ+h) x-gaussianRegressionFiber hσ θ x-
      gaussianRegressionFiberDerivative hσ θ x h)]

theorem gaussianRegressionFiberDerivative_apply_continuous (x h : E p) :
    Continuous (fun θ => gaussianRegressionFiberDerivative hσ θ x h) := by
  exact ((gaussianLocationSqrtDerivative_continuous (p := 1) hσ).comp
    (linearRegressionPredictor x).continuous).clm_apply continuous_const

theorem gaussianRegressionFiberDerivative_sub_sq (θ t h x : E p) :
    ‖gaussianRegressionFiberDerivative hσ t x h-gaussianRegressionFiberDerivative hσ θ x h‖^2 =
      ∫ n, (gaussianRegressionRootTangent σ t h (x,n)-gaussianRegressionRootTangent σ θ h (x,n))^2 ∂gaussianLocationReference 1 := by
  rw [real_l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (gaussianRegressionFiberDerivative hσ t x h) (gaussianRegressionFiberDerivative hσ θ x h),
    gaussianRegressionFiberDerivative_coe hσ t x h, gaussianRegressionFiberDerivative_coe hσ θ x h]
    with n h1 h2 h3
  simp only [Pi.sub_apply] at h1
  rw [h1,h2,h3]

theorem gaussianRegressionSqrtDerivative_sub_sq (θ t h : E p) :
    ‖gaussianRegressionSqrtDerivative hσ P hP t h-gaussianRegressionSqrtDerivative hσ P hP θ h‖^2 =
      ∫ x, ‖gaussianRegressionFiberDerivative hσ t x h-gaussianRegressionFiberDerivative hσ θ x h‖^2 ∂P := by
  have he : (gaussianRegressionSqrtDerivative hσ P hP t h-gaussianRegressionSqrtDerivative hσ P hP θ h :
      Lp ℝ 2 (gaussianRegressionReference P)) =ᵐ[gaussianRegressionReference P]
      fun z => gaussianRegressionRootTangent σ t h z-gaussianRegressionRootTangent σ θ h z := by
    filter_upwards [Lp.coeFn_sub (gaussianRegressionSqrtDerivative hσ P hP t h) (gaussianRegressionSqrtDerivative hσ P hP θ h),
      gaussianRegressionSqrtDerivative_coe hσ P hP t h, gaussianRegressionSqrtDerivative_coe hσ P hP θ h] with z h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1,h2,h3]
  simp only [gaussianRegressionFiberDerivative_sub_sq hσ]
  convert! l2_norm_sq_prod (μ := P) (ν := gaussianLocationReference 1) _ _ he using 1

theorem gaussianRegressionSqrtDerivative_apply_continuous (h : E p) :
    Continuous (fun θ => gaussianRegressionSqrtDerivative hσ P hP θ h) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  let C : E p → ℝ := fun x => ‖x‖/(2*σ)
  have hm (t : E p) : AEStronglyMeasurable (fun x =>
      ‖gaussianRegressionFiberDerivative hσ t x h-gaussianRegressionFiberDerivative hσ θ x h‖^2) (P) := by
    simp only [gaussianRegressionFiberDerivative_sub_sq hσ]
    exact (((gaussianRegressionRootTangent_measurable σ t h).sub
      (gaussianRegressionRootTangent_measurable σ θ h)).pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hi : Integrable (fun x => 4*C x^2*‖h‖^2) (P) := by
    have hi := (hP.norm.integrable_sq.div_const (σ^2)).mul_const (‖h‖^2)
    convert! hi using 1
    funext x
    dsimp [C]
    ring
  have hb : ∀ᶠ t : E p in 𝓝 θ, ∀ᵐ x ∂P,
      ‖‖gaussianRegressionFiberDerivative hσ t x h-gaussianRegressionFiberDerivative hσ θ x h‖^2‖ ≤ 4*C x^2*‖h‖^2 := by
    filter_upwards [Metric.ball_mem_nhds θ (by norm_num : (0 : ℝ)<1)] with t ht
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ha := (gaussianRegressionFiberDerivative hσ t x).le_of_opNorm_le
      (gaussianRegressionFiberDerivative_norm hσ t x) h
    have hb := (gaussianRegressionFiberDerivative hσ θ x).le_of_opNorm_le
      (gaussianRegressionFiberDerivative_norm hσ θ x) h
    have hsub := norm_sub_le (gaussianRegressionFiberDerivative hσ t x h) (gaussianRegressionFiberDerivative hσ θ x h)
    have hle : ‖gaussianRegressionFiberDerivative hσ t x h-gaussianRegressionFiberDerivative hσ θ x h‖ ≤ 2*C x*‖h‖ := by
      change _ ≤ C x*‖h‖ at ha hb
      linarith
    have hs := (sq_le_sq₀ (norm_nonneg _) (by dsimp [C]; positivity)).mpr hle
    nlinarith only [hs]
  have hl : ∀ᵐ x ∂P, Tendsto (fun t : E p =>
      ‖gaussianRegressionFiberDerivative hσ t x h-gaussianRegressionFiberDerivative hσ θ x h‖^2) (𝓝 θ) (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro x
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (((gaussianRegressionFiberDerivative_apply_continuous hσ x h).continuousAt (x := θ)).sub_const
        (gaussianRegressionFiberDerivative hσ θ x h)).norm.pow 2
  have ht := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hb hi hl
  simp only [integral_zero, ← gaussianRegressionSqrtDerivative_sub_sq hσ P hP] at ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

include hP in
/-- C¹ regularity in L², hence also of the squared density in L¹. -/
theorem gaussianRegressionSqrtMap_contDiff : ContDiff ℝ 1 (gaussianRegressionSqrtMap hσ P (p := p)) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  exact ⟨gaussianRegressionSqrtDerivative hσ P hP, continuous_clm_apply.mpr (gaussianRegressionSqrtDerivative_apply_continuous hσ P hP),
    gaussianRegressionSqrtMap_hasFDerivAt hσ P hP⟩



include hσ in
theorem gaussianRegressionLaw_probability (θ : E p) :
    IsProbabilityMeasure (gaussianRegressionLaw P σ θ) := by
  constructor
  unfold gaussianRegressionLaw gaussianRegressionReference
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_prod _ (gaussianRegressionDensity_measurable σ θ).coe_nnreal_ennreal.aemeasurable]
  have he (x : E p) : (∫⁻ y, (gaussianRegressionDensity σ θ (x,y) : ℝ≥0∞) ∂gaussianLocationReference 1) = 1 := by
    change (∫⁻ y, (gaussianLocationDensity (linearRegressionPredictor x θ) σ y : ℝ≥0∞) ∂gaussianLocationReference 1) = 1
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      gaussianLocationDensity_law _ hσ, measure_univ]
  simp only [he, lintegral_one, measure_univ]

omit [IsProbabilityMeasure P] in
include hσ hP in
theorem gaussianRegressionScoreValue_memLp (θ : E p) :
    MemLp (gaussianRegressionScoreValue σ θ) 2
      ((gaussianRegressionReference P).withDensity (fun z => (gaussianRegressionDensity σ θ z : ℝ≥0∞))) := by
  apply (memLp_norm_iff (gaussianRegressionScoreValue_measurable σ θ).aestronglyMeasurable).mp
  apply (memLp_two_iff_integrable_sq (gaussianRegressionScoreValue_measurable σ θ).norm.aestronglyMeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul (gaussianRegressionDensity_measurable σ θ)).mpr
  have hi := integrable_finsetSum Finset.univ (fun i _ =>
    ((gaussianRegressionRootTangent_memLp hσ P hP θ (EuclideanSpace.basisFun (Fin p) ℝ i)).integrable_sq).const_mul 4)
  apply hi.congr
  apply Eventually.of_forall
  intro z
  simp only [gaussianRegressionRootTangent]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, NNReal.smul_def, smul_eq_mul]
  change (∑ i : Fin p, 4*((1/2 : ℝ)*(gaussianRegressionScoreValue σ θ z) i*gaussianRegressionRoot σ θ z)^2) =
    (gaussianRegressionDensity σ θ z : ℝ)*‖gaussianRegressionScoreValue σ θ z‖^2
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : gaussianRegressionRoot σ θ z^2 = (gaussianRegressionDensity σ θ z : ℝ) :=
    Real.sq_sqrt (gaussianLocationPDF_nonneg _ _ _)
  nlinarith only [congrArg (fun a : ℝ => a*((gaussianRegressionScoreValue σ θ z) i)^2) hs]


theorem gaussianRegressionScoreValue_coordinate (θ x : E p) (y : E 1) :
    gaussianRegressionScoreValue σ θ (x,y) =
      ((gaussianLocationScore (linearRegressionPredictor x θ) σ hσ).toFun y) 0 • x := by
  unfold gaussianRegressionScoreValue gaussianLocationScore
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, linearRegressionPredictor_apply]
  congr 1
  ring

include hσ hP in
theorem gaussianRegressionScoreValue_centered (θ : E p) :
    (∫ z, gaussianRegressionScoreValue σ θ z ∂gaussianRegressionLaw P σ θ) = 0 := by
  letI := gaussianRegressionLaw_probability hσ P θ
  have hm : MemLp (gaussianRegressionScoreValue σ θ) 2 (gaussianRegressionLaw P σ θ) := gaussianRegressionScoreValue_memLp hσ P hP θ
  have hi := hm.integrable (by norm_num)
  have hw := (integrable_withDensity_iff_integrable_smul (gaussianRegressionDensity_measurable σ θ)).mp hi
  rw [gaussianRegressionLaw, integral_withDensity_eq_integral_smul₀ (gaussianRegressionDensity_measurable σ θ).aemeasurable]
  change (∫ z : E p × E 1, gaussianRegressionDensity σ θ z • gaussianRegressionScoreValue σ θ z
    ∂P.prod (gaussianLocationReference 1)) = 0
  rw [integral_prod _ hw]
  have he (x : E p) : (∫ y, gaussianRegressionDensity σ θ (x,y) • gaussianRegressionScoreValue σ θ (x,y)
      ∂gaussianLocationReference 1) = 0 := by
    simp only [gaussianRegressionDensity]
    rw [← integral_withDensity_eq_integral_smul₀ ((gaussianLocationDensity_measurable (linearRegressionPredictor x θ) σ).aemeasurable),
      gaussianLocationDensity_law _ hσ]
    simp only [gaussianRegressionScoreValue_coordinate hσ, integral_smul_const]
    have hc := congrArg (fun v : E 1 => ⟪v,EuclideanSpace.basisFun (Fin 1) ℝ 0⟫)
      (gaussianLocationScore (linearRegressionPredictor x θ) σ hσ).centered
    rw [real_inner_comm, ← integral_inner ((gaussianLocationScore (linearRegressionPredictor x θ) σ hσ).memLp.integrable (by norm_num))] at hc
    simp only [EuclideanSpace.basisFun_apply,
      starRingEnd_apply, star_trivial, one_mul, inner_zero_left,
      EuclideanSpace.inner_single_left] at hc
    rw [hc, zero_smul]
  simp only [he, integral_zero]


/-- Dominated Gaussian regression, at every center and for every finite-second-moment design. -/
def gaussianRegressionDQM :
    DQMDensityModel (gaussianRegressionReference P) (Set.univ : Set (E p)) where
  open_domain := isOpen_univ
  density := gaussianRegressionDensity σ
  measurable_density θ := (gaussianRegressionDensity_measurable σ θ.val).aemeasurable
  probability θ := gaussianRegressionLaw_probability hσ P θ.val
  score θ := {
    toFun := gaussianRegressionScoreValue σ θ.val
    memLp := gaussianRegressionScoreValue_memLp hσ P hP θ.val
    centered := gaussianRegressionScoreValue_centered hσ P hP θ.val }
  sqrtDensityMap := gaussianRegressionSqrtMap hσ P
  sqrtDensityMap_eq θ := gaussianRegressionSqrtMap_coe hσ P θ.val
  derivative θ := gaussianRegressionSqrtDerivative hσ P hP θ.val
  dqm θ := gaussianRegressionSqrtMap_hasFDerivAt hσ P hP θ.val
  derivative_eq θ h := by
    filter_upwards [gaussianRegressionSqrtDerivative_coe hσ P hP θ.val h] with z hz
    exact hz

theorem gaussianRegressionDQM_law (θ : (Set.univ : Set (E p))) :
    (gaussianRegressionReference P).withDensity (fun z => (gaussianRegressionDQM hσ P hP).density θ.val z) =
      gaussianRegressionLaw P σ θ.val := rfl

theorem gaussianRegressionDQM_score (θ : (Set.univ : Set (E p))) (z : E p × E 1) :
    ((gaussianRegressionDQM hσ P hP).score θ).toFun z =
      ((z.2 0-⟪z.1,θ.val⟫)/σ^2) • z.1 := rfl

/-- L¹-C¹ follows from the verified L²-C¹ square-root density. -/
theorem gaussianRegressionDQM_densityL1_contDiff :
    ContDiff ℝ 1 (gaussianRegressionDQM hσ P hP).densityL1Map :=
  (l2MultiplyL1 (μ := gaussianRegressionReference P)).isBoundedBilinearMap.contDiff.comp
    ((gaussianRegressionSqrtMap_contDiff hσ P hP).prodMk (gaussianRegressionSqrtMap_contDiff hσ P hP))


/-- Adding the conditional mean transports independent noise to the response law. -/
theorem gaussianLocationLaw_shift (a : E 1) (σ : ℝ) :
    (gaussianLocationLaw 0 σ).map (fun y => a+y) = gaussianLocationLaw a σ := by
  unfold gaussianLocationLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, zero_add]

omit [IsProbabilityMeasure P] in
include hσ in
/-- Exact conditional-law disintegration of the dominated joint experiment. -/
theorem gaussianRegressionLaw_apply (θ : E p) {s : Set (E p × E 1)} (hs : MeasurableSet s) :
    gaussianRegressionLaw P σ θ s =
      ∫⁻ x, gaussianLocationLaw (linearRegressionPredictor x θ) σ (Prod.mk x ⁻¹' s) ∂P := by
  rw [gaussianRegressionLaw, withDensity_apply _ hs]
  change (∫⁻ z in s, (gaussianRegressionDensity σ θ z : ℝ≥0∞) ∂P.prod (gaussianLocationReference 1)) = _
  rw [← lintegral_indicator hs,
    lintegral_prod _ (((gaussianRegressionDensity_measurable σ θ).coe_nnreal_ennreal).indicator hs).aemeasurable]
  apply lintegral_congr
  intro x
  rw [← gaussianLocationDensity_law _ hσ, withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

omit [IsProbabilityMeasure P] in
include hσ in
/-- The regression observation is exactly an independent design and Gaussian noise,
followed by adding the design-dependent linear mean. -/
theorem gaussianRegressionLaw_eq_map (θ : E p) :
    gaussianRegressionLaw P σ θ =
      (P.prod (gaussianLocationLaw 0 σ)).map
        (fun z => (z.1, linearRegressionPredictor z.1 θ+z.2)) := by
  have hm : Measurable (fun z : E p × E 1 => (z.1, linearRegressionPredictor z.1 θ+z.2)) := by
    simp only [linearRegressionPredictor, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    fun_prop
  apply Measure.ext
  intro s hs
  rw [gaussianRegressionLaw_apply hσ P θ hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  apply lintegral_congr
  intro x
  rw [← gaussianLocationLaw_shift, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl


omit [IsProbabilityMeasure P] in
include hσ in
/-- At every parameter, the actual score has the independent residual-score law. -/
theorem gaussianRegressionScoreValue_identDistrib (θ : E p) :
    IdentDistrib (gaussianRegressionScoreValue σ θ)
      (fun z : E p × E 1 => (z.2 0/σ^2) • z.1)
      (gaussianRegressionLaw P σ θ) (P.prod (gaussianLocationLaw 0 σ)) := by
  refine ⟨(gaussianRegressionScoreValue_measurable σ θ).aemeasurable, by fun_prop, ?_⟩
  rw [gaussianRegressionLaw_eq_map hσ P θ, Measure.map_map
    (gaussianRegressionScoreValue_measurable σ θ) (by
      simp only [linearRegressionPredictor, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_def, gaussianRegressionScoreValue, PiLp.add_apply,
    linearRegressionPredictor_apply, add_sub_cancel_left]

/-- Scalar Gaussian response score at the independent center. -/
def gaussianRegressionAmplitude (σ : ℝ) (y : E 1) : ℝ := y 0/σ^2

theorem gaussianRegressionAmplitude_measurable (σ : ℝ) : Measurable (gaussianRegressionAmplitude σ) := by
  unfold gaussianRegressionAmplitude
  fun_prop

include hσ in
theorem gaussianRegressionAmplitude_memLp :
    MemLp (gaussianRegressionAmplitude σ) 2 (gaussianLocationLaw 0 σ) := by
  have hh := (gaussianLocationScore (0 : E 1) σ hσ).memLp.inner_const (𝕜 := ℝ)
    (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  convert! hh using 1
  funext y
  simp only [gaussianLocationScore, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
    PiLp.smul_apply, smul_eq_mul, sub_zero,
    starRingEnd_apply, star_trivial, one_mul, gaussianRegressionAmplitude]
  ring

/-- Under standard Gaussian design the actual regression score is spherical at every center. -/
theorem gaussianRegressionDQM_isSpherical (θ : (Set.univ : Set (E p))) :
    ((gaussianRegressionDQM hσ (stdGaussian (E p)) IsGaussian.memLp_two_id).score θ).IsSpherical := by
  have hd := gaussianRegressionScoreValue_identDistrib hσ (stdGaussian (E p)) θ.val
  have hs := gaussianDesignScore_isSpherical (p := p) (gaussianRegressionAmplitude_measurable σ)
    (gaussianRegressionAmplitude_memLp hσ)
  intro G
  exact hd.trans ((hs G).trans (hd.comp G.continuous.measurable).symm)


/-- The scalar response amplitude is the norm of the one-dimensional location score. -/
theorem gaussianRegressionAmplitude_abs (y : E 1) :
    |gaussianRegressionAmplitude σ y| = ‖(gaussianLocationScore 0 σ hσ).toFun y‖ := by
  have hn (z : E 1) : ‖z‖ = |z 0| := by
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hn]
  unfold gaussianRegressionAmplitude gaussianLocationScore
  simp only [PiLp.smul_apply, smul_eq_mul, sub_zero]
  congr 1
  ring

include hσ in
theorem gaussianRegressionAmplitude_secondMoment :
    (∫ y, (gaussianRegressionAmplitude σ y)^2 ∂gaussianLocationLaw 0 σ) = σ⁻¹^2 := by
  have hh := gaussianLocationScore_secondMoment (0 : E 1) hσ
  simp only [← gaussianRegressionAmplitude_abs hσ, sq_abs, Nat.cast_one, mul_one] at hh
  exact hh

include hσ in
theorem gaussianRegressionAmplitude_abs_mean :
    (∫ y, |gaussianRegressionAmplitude σ y| ∂gaussianLocationLaw 0 σ) =
      σ⁻¹*(∫ x : ℝ, |x| ∂gaussianReal 0 1) := by
  simp only [gaussianRegressionAmplitude_abs hσ]
  have hh := gaussianLocationScore_radius_integral (0 : E 1) hσ id measurable_id
  simp only [id_eq, integral_const_mul] at hh
  rw [hh]
  exact congrArg (fun r : ℝ => σ⁻¹*r) (standardGaussian_one_radius_integral id measurable_id)

theorem gaussianRegressionDQM_secondMoment (θ : (Set.univ : Set (E p))) :
    (∫ z, ‖((gaussianRegressionDQM hσ (stdGaussian (E p)) IsGaussian.memLp_two_id).score θ).toFun z‖^2
      ∂gaussianRegressionLaw (stdGaussian (E p)) σ θ.val) = (p : ℝ)*σ⁻¹^2 := by
  have hd := (gaussianRegressionScoreValue_identDistrib hσ (stdGaussian (E p)) θ.val).comp
    ((continuous_norm.pow 2).measurable : Measurable (fun x : E p => ‖x‖^2))
  have hh := gaussianDesignScore_secondMoment (p := p) (gaussianRegressionAmplitude_measurable σ)
    (gaussianRegressionAmplitude_memLp hσ)
  rw [gaussianRegressionAmplitude_secondMoment hσ] at hh
  exact hd.integral_eq.trans hh

theorem gaussianRegressionDQM_norm_mean (θ : (Set.univ : Set (E p))) :
    (∫ z, ‖((gaussianRegressionDQM hσ (stdGaussian (E p)) IsGaussian.memLp_two_id).score θ).toFun z‖
      ∂gaussianRegressionLaw (stdGaussian (E p)) σ θ.val) =
      (∫ x : E p, ‖x‖ ∂stdGaussian (E p)) *
        (σ⁻¹*(∫ x : ℝ, |x| ∂gaussianReal 0 1)) := by
  have hd := (gaussianRegressionScoreValue_identDistrib hσ (stdGaussian (E p)) θ.val).comp
    (continuous_norm.measurable : Measurable (fun x : E p => ‖x‖))
  have hh := gaussianDesignScore_norm_mean (p := p) (gaussianRegressionAmplitude_measurable σ)
    (gaussianRegressionAmplitude_memLp hσ)
  rw [gaussianRegressionAmplitude_abs_mean hσ] at hh
  exact hd.integral_eq.trans hh

theorem gaussianRegressionDQM_fisher (hp : 0 < p) (θ : (Set.univ : Set (E p))) :
    fisherInformation ((gaussianRegressionDQM hσ (stdGaussian (E p)) IsGaussian.memLp_two_id).score θ) =
      σ⁻¹^2 • ContinuousLinearMap.id ℝ (E p) := by
  rw [(gaussianRegressionDQM_isSpherical hσ θ).fisher_eq_scalar hp]
  congr 1
  change (∫ z, ‖((gaussianRegressionDQM hσ (stdGaussian (E p)) IsGaussian.memLp_two_id).score θ).toFun z‖^2
    ∂gaussianRegressionLaw (stdGaussian (E p)) σ θ.val)/(p : ℝ) = σ⁻¹^2
  rw [gaussianRegressionDQM_secondMoment hσ θ]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hp).ne'


include hσ in
/-- The Gaussian entry d₀ = σ⁻¹√(2/π), with the positive square root. -/
theorem gaussianRegressionAmplitude_abs_mean_explicit :
    (∫ y, |gaussianRegressionAmplitude σ y| ∂gaussianLocationLaw 0 σ) =
      σ⁻¹*Real.sqrt (2/Real.pi) := by
  rw [gaussianRegressionAmplitude_abs_mean hσ]
  congr 1
  have hn : 0 ≤ ∫ x : ℝ, |x| ∂gaussianReal 0 1 := integral_nonneg fun x => abs_nonneg x
  have hs := standardNormal_abs_mean_sq
  have hr := Real.sq_sqrt (by positivity : 0 ≤ 2/Real.pi)
  nlinarith [Real.sqrt_nonneg (2/Real.pi)]

/-- `tab:glm-regime-constants`: The actual Gaussian-regression score radius has the independent χ₁χₚ/σ law. -/
theorem gaussianRegressionScoreValue_radius_law {p : ℕ} {σ : ℝ} (hσ : 0 < σ) (θ : E p) :
    (gaussianRegressionLaw (stdGaussian (E p)) σ θ).map
      (fun z => ‖gaussianRegressionScoreValue σ θ z‖) =
    ((stdGaussian (E p)).prod (stdGaussian (E 1))).map
      (fun z => ‖z.2‖*‖z.1‖/σ) := by
  have hd := (gaussianRegressionScoreValue_identDistrib hσ (stdGaussian (E p)) θ).comp
    (continuous_norm.measurable : Measurable (fun x : E p => ‖x‖))
  have hm : MeasurePreserving (fun z : E 1 => σ • z) (stdGaussian (E 1))
      (gaussianLocationLaw 0 σ) := ⟨by fun_prop, by simp [gaussianLocationLaw]⟩
  have hp := (MeasurePreserving.id (stdGaussian (E p))).prod hm
  have he := hd.map_eq
  simp only [Function.comp_def] at he
  rw [he, ← hp.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  change ‖(((σ • z.2) 0)/σ^2) • z.1‖ = ‖z.2‖*‖z.1‖/σ
  have hn : ‖z.2‖ = |z.2 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  simp only [PiLp.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hσ, abs_pow, hn]
  field_simp

end FormalDP
