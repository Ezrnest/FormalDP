import FormalDP.Probability.Logistic
import FormalDP.Statistics.DQM.Basic
import FormalDP.Statistics.Scores.Spherical
import FormalDP.Analysis.Lp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Logistic location score and Fisher information
The actual log-density derivative, for a fixed positive scale.
Includes the fixed-reference L2 derivative and full DQM/C1 density interfaces.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP

def logisticLocationScoreValue (θ s x : ℝ) : ℝ := (2*logisticLocationCDF θ s x-1)/s

/-- The actual score law is the affine image of the uniform CDF coordinate. -/
theorem logisticLocationScoreValue_law (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (logisticLocationLaw θ s).map (logisticLocationScoreValue θ s) =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun u => (2*u-1)/s) := by
  rw [← logisticLocationCDF_map θ hs, Measure.map_map (by fun_prop) (by
    unfold logisticLocationCDF
    fun_prop)]
  rfl

theorem logisticLocationScoreValue_abs_le (θ x : ℝ) {s : ℝ} (hs : 0 < s) :
    |logisticLocationScoreValue θ s x| ≤ s⁻¹ := by
  rw [logisticLocationScoreValue, abs_div, abs_of_pos hs, ← one_div]
  apply (div_le_div_iff_of_pos_right hs).mpr
  have h0 := Real.sigmoid_nonneg ((x-θ)/s)
  have h1 := Real.sigmoid_le_one ((x-θ)/s)
  rw [abs_le]
  dsimp [logisticLocationCDF]
  constructor <;> linarith

theorem logisticLocationScoreValue_memLp (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    MemLp (logisticLocationScoreValue θ s) 2 (logisticLocationLaw θ s) := by
  letI : Fact (0 < s) := ⟨hs⟩
  apply MemLp.of_bound (by
    apply Measurable.aestronglyMeasurable
    unfold logisticLocationScoreValue logisticLocationCDF
    fun_prop) s⁻¹
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact logisticLocationScoreValue_abs_le θ x hs

theorem logisticLocationCDF_integrable (θ : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Integrable (fun x => (logisticLocationCDF θ s x)^k) (logisticLocationLaw θ s) := by
  letI : Fact (0 < s) := ⟨hs⟩
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · apply Measurable.aestronglyMeasurable
    unfold logisticLocationCDF
    fun_prop
  · exact Eventually.of_forall fun x => by
      unfold logisticLocationCDF
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sigmoid_nonneg _) _)]
      exact pow_le_one₀ (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)

theorem logisticLocationScoreValue_centered (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, logisticLocationScoreValue θ s x ∂logisticLocationLaw θ s) = 0 := by
  letI : Fact (0 < s) := ⟨hs⟩
  have hi : Integrable (logisticLocationCDF θ s) (logisticLocationLaw θ s) := by
    simpa only [pow_one] using logisticLocationCDF_integrable θ hs 1
  unfold logisticLocationScoreValue
  rw [integral_div, integral_sub (hi.const_mul 2) (integrable_const 1), integral_const_mul]
  have hh := logisticLocationCDF_moment θ hs 1
  simp only [pow_one] at hh
  rw [hh]
  norm_num

theorem logisticLocationScoreValue_secondMoment (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, (logisticLocationScoreValue θ s x)^2 ∂logisticLocationLaw θ s) = 1/(3*s^2) := by
  letI : Fact (0 < s) := ⟨hs⟩
  have hi : Integrable (logisticLocationCDF θ s) (logisticLocationLaw θ s) := by
    simpa only [pow_one] using logisticLocationCDF_integrable θ hs 1
  have hi2 := logisticLocationCDF_integrable θ hs 2
  have he (x : ℝ) : (logisticLocationScoreValue θ s x)^2 =
      (4*(logisticLocationCDF θ s x)^2-4*logisticLocationCDF θ s x+1)/s^2 := by
    unfold logisticLocationScoreValue
    ring
  simp_rw [he]
  have hisub : Integrable (fun x => 4*(logisticLocationCDF θ s x)^2-4*logisticLocationCDF θ s x)
      (logisticLocationLaw θ s) := by
    convert! (hi2.const_mul 4).sub (hi.const_mul 4) using 1
  rw [integral_div, integral_add hisub (integrable_const 1),
    integral_sub (hi2.const_mul 4) (hi.const_mul 4), integral_const_mul, integral_const_mul]
  have hh := logisticLocationCDF_moment θ hs 1
  simp only [pow_one] at hh
  rw [hh, logisticLocationCDF_moment θ hs 2]
  norm_num
  ring

/-- The genuine centered L2 location score on the actual observation law. -/
def logisticLocationScore (θ s : ℝ) (hs : 0 < s) : Score (logisticLocationLaw θ s) 1 where
  toFun x := logisticLocationScoreValue θ s x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := (logisticLocationScoreValue_memLp θ hs).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
  centered := by rw [integral_smul_const, logisticLocationScoreValue_centered θ hs, zero_smul]

theorem logisticLocationScore_fisher (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    operatorMatrix 1 (fisherInformation (logisticLocationScore θ s hs)) =
      (1/(3*s^2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [operatorMatrix_apply, fisherInformation_quadratic]
  simp only [logisticLocationScore, inner_smul_left, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.single_apply, if_true, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  exact logisticLocationScoreValue_secondMoment θ hs

theorem logisticLocationScore_fisher_posDef (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (operatorMatrix 1 (fisherInformation (logisticLocationScore θ s hs))).PosDef := by
  rw [logisticLocationScore_fisher θ hs]
  exact Matrix.PosDef.one.smul (by positivity)

/-- Nonnegative density for the fixed Lebesgue-reference interfaces. -/
def logisticLocationDensity (θ s : ℝ) (hs : 0 < s) (x : ℝ) : ℝ≥0 :=
  ⟨logisticLocationPDF θ s x, (logisticLocationPDF_pos θ x hs).le⟩

theorem logisticLocationDensity_law (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    volume.withDensity (fun x => (logisticLocationDensity θ s hs x : ℝ≥0∞)) =
      logisticLocationLaw θ s := by
  unfold logisticLocationLaw
  congr 1
  funext x
  exact ENNReal.ofReal_coe_nnreal.symm

/-- Square-root weighting transports L2 functions from the actual law to the reference. -/
theorem logisticLocation_sqrt_mul_memLp (θ : ℝ) {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} (hf : Measurable f) (hLp : MemLp f 2 (logisticLocationLaw θ s)) :
    MemLp (fun x => Real.sqrt (logisticLocationPDF θ s x)*f x) 2 volume := by
  have hm : Measurable (logisticLocationDensity θ s hs) := by
    unfold logisticLocationDensity logisticLocationPDF logisticLocationCDF
    fun_prop
  apply (memLp_two_iff_integrable_sq (by
    apply Measurable.aestronglyMeasurable
    unfold logisticLocationPDF logisticLocationCDF
    fun_prop)).mpr
  have hi : Integrable (fun x => f x^2)
      (volume.withDensity (fun x => (logisticLocationDensity θ s hs x : ℝ≥0∞))) := by
    rw [logisticLocationDensity_law θ hs]
    exact hLp.integrable_sq
  have hh := (integrable_withDensity_iff_integrable_smul hm).mp hi
  convert! hh using 1
  funext x
  simp only [mul_pow, Real.sq_sqrt (logisticLocationPDF_pos θ x hs).le,
    NNReal.smul_def, smul_eq_mul]
  rfl

theorem logisticLocationSqrtPDF_memLp (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    MemLp (fun x => Real.sqrt (logisticLocationPDF θ s x)) 2 volume := by
  letI : Fact (0 < s) := ⟨hs⟩
  simpa only [mul_one] using logisticLocation_sqrt_mul_memLp θ hs measurable_const (memLp_const (1 : ℝ))

theorem logisticLocationSqrtTangent_memLp (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    MemLp (fun x => (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*
      logisticLocationScoreValue θ s x) 2 volume := by
  have hm : Measurable (logisticLocationScoreValue θ s) := by
    unfold logisticLocationScoreValue logisticLocationCDF
    fun_prop
  simpa only [mul_assoc] using (logisticLocation_sqrt_mul_memLp θ hs hm
    (logisticLocationScoreValue_memLp θ hs)).const_mul (1/2 : ℝ)

/-- The pointwise square-root derivative is exactly the half-score tangent. -/
theorem logisticLocationSqrtPDF_hasDerivAt (θ x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => Real.sqrt (logisticLocationPDF t s x))
      ((1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x) θ := by
  have hp := logisticLocationPDF_pos θ x hs
  have hh := (logisticLocationPDF_hasDerivAt_location θ x s).sqrt hp.ne'
  change HasDerivAt _ ((logisticLocationPDF θ s x*logisticLocationScoreValue θ s x)/
    (2*Real.sqrt (logisticLocationPDF θ s x))) θ at hh
  convert! hh using 1
  have hsq := Real.sq_sqrt hp.le
  have hz := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  nlinarith only [congrArg (fun y : ℝ => y*logisticLocationScoreValue θ s x) hsq]

def logisticLocationSqrtMap (s : ℝ) (hs : 0 < s) (θ : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (logisticLocationSqrtPDF_memLp θ hs).toLp _

theorem logisticLocationSqrtMap_coe (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    logisticLocationSqrtMap s hs θ =ᵐ[volume] fun x => Real.sqrt (logisticLocationPDF θ s x) :=
  (logisticLocationSqrtPDF_memLp θ hs).coeFn_toLp

def logisticLocationSqrtTangentMap (θ s : ℝ) (hs : 0 < s) : Lp ℝ 2 (volume : Measure ℝ) :=
  (logisticLocationSqrtTangent_memLp θ hs).toLp _

theorem logisticLocationSqrtTangentMap_coe (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    logisticLocationSqrtTangentMap θ s hs =ᵐ[volume] fun x =>
      (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x :=
  (logisticLocationSqrtTangent_memLp θ hs).coeFn_toLp

theorem logisticLocationSqrtPDF_integral_sq (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, Real.sqrt (logisticLocationPDF θ s x)^2) = 1 := by
  simp_rw [Real.sq_sqrt (logisticLocationPDF_pos θ _ hs).le]
  exact logisticLocationPDF_integral θ hs

theorem logisticLocationSqrtTangent_integral_sq (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, ((1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)^2) =
      1/(12*s^2) := by
  have hm : Measurable (logisticLocationDensity θ s hs) := by
    unfold logisticLocationDensity logisticLocationPDF logisticLocationCDF
    fun_prop
  have he := integral_withDensity_eq_integral_smul₀ (μ := volume) hm.aemeasurable
    (fun x => (logisticLocationScoreValue θ s x)^2)
  rw [logisticLocationDensity_law θ hs, logisticLocationScoreValue_secondMoment θ hs] at he
  have heq (x : ℝ) : ((1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)^2 =
      (logisticLocationPDF θ s x*(logisticLocationScoreValue θ s x)^2)/4 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (logisticLocationPDF_pos θ x hs).le]
    ring
  simp_rw [heq]
  rw [integral_div]
  change 1/(3*s^2) = ∫ x, logisticLocationPDF θ s x*(logisticLocationScoreValue θ s x)^2 at he
  rw [← he]
  ring

/-- A fixed Laplace envelope controls logistic densities on any bounded location neighborhood. -/
theorem logisticLocationPDF_local_bound (θ R : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => 2*Real.exp (R/s)*laplaceLocationPDF θ s x) ∧
    ∀ t, |t-θ| ≤ R → ∀ x,
      logisticLocationPDF t s x ≤ 2*Real.exp (R/s)*laplaceLocationPDF θ s x := by
  refine ⟨(laplaceLocationPDF_integrable θ hs).const_mul _, ?_⟩
  intro t ht x
  apply (logisticLocationPDF_le_laplace t x hs).trans
  have hh : laplaceLocationPDF t s x ≤ Real.exp (R/s)*laplaceLocationPDF θ s x := by
    simp_rw [laplaceLocationPDF_eq_exp _ _ hs]
    rw [← mul_div_assoc, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hx := abs_sub_le x t θ
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right hs).mpr
    linarith
  nlinarith

/-- The squared half-score tangent has a locally uniform integrable bound. -/
theorem logisticLocationSqrtTangent_local_bound (θ R : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => Real.exp (R/s)*laplaceLocationPDF θ s x/(2*s^2)) ∧
    ∀ t, |t-θ| ≤ R → ∀ x,
      ((1/2 : ℝ)*Real.sqrt (logisticLocationPDF t s x)*logisticLocationScoreValue t s x)^2 ≤
        Real.exp (R/s)*laplaceLocationPDF θ s x/(2*s^2) := by
  refine ⟨((laplaceLocationPDF_integrable θ hs).const_mul _).div_const _, ?_⟩
  intro t ht x
  have hb := logisticLocationScoreValue_abs_le t x hs
  have hb2 := (sq_le_sq₀ (abs_nonneg _) (inv_nonneg.mpr hs.le)).mpr hb
  rw [sq_abs] at hb2
  have hp := logisticLocationPDF_pos t x hs
  have hd := (logisticLocationPDF_local_bound θ R hs).2 t ht x
  rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
  calc
    _ ≤ (1/2 : ℝ)^2*logisticLocationPDF t s x*(s⁻¹)^2 :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ ≤ (1/2 : ℝ)^2*(2*Real.exp (R/s)*laplaceLocationPDF θ s x)*(s⁻¹)^2 := by
      gcongr
    _ = _ := by ring

/-- The mean value theorem supplies one bound for all small nonzero difference quotients. -/
theorem logisticLocationSqrtPDF_slope_bound (θ x h : ℝ) {s : ℝ} (hs : 0 < s)
    (hh : |h| ≤ 1) (hne : h ≠ 0) :
    |(Real.sqrt (logisticLocationPDF (θ+h) s x)-Real.sqrt (logisticLocationPDF θ s x))/h| ≤
      Real.sqrt (Real.exp (1/s)*laplaceLocationPDF θ s x/(2*s^2)) := by
  let C := Real.exp (1/s)*laplaceLocationPDF θ s x/(2*s^2)
  have hb (t : ℝ) (ht : t ∈ Set.Icc (θ-1) (θ+1)) :
      ‖(1/2 : ℝ)*Real.sqrt (logisticLocationPDF t s x)*logisticLocationScoreValue t s x‖ ≤ Real.sqrt C := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact (logisticLocationSqrtTangent_local_bound θ 1 hs).2 t (by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) x
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Set.Icc (θ-1) (θ+1)) => (logisticLocationSqrtPDF_hasDerivAt t x hs).hasDerivWithinAt)
    hb (convex_Icc (θ-1) (θ+1))
    (show θ ∈ Set.Icc (θ-1) (θ+1) from ⟨by linarith, by linarith⟩)
    (show θ+h ∈ Set.Icc (θ-1) (θ+1) from by
      rw [abs_le] at hh
      constructor <;> linarith [hh.1, hh.2])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  have he : θ+h-θ = h := by ring
  rw [he] at hm
  rw [abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hne)).mpr hm

/-- Squared slope errors are dominated by an integrable function independent of the increment. -/
theorem logisticLocationSqrtPDF_slope_error_bound (θ x h : ℝ) {s : ℝ} (hs : 0 < s)
    (hh : |h| ≤ 1) (hne : h ≠ 0) :
    ((Real.sqrt (logisticLocationPDF (θ+h) s x)-Real.sqrt (logisticLocationPDF θ s x))/h-
      (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)^2 ≤
      4*(Real.exp (1/s)*laplaceLocationPDF θ s x/(2*s^2)) := by
  have hq := logisticLocationSqrtPDF_slope_bound θ x h hs hh hne
  have hq2 := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hq
  have hC : 0 ≤ Real.exp (1/s)*laplaceLocationPDF θ s x/(2*s^2) := by
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (laplaceLocationPDF_nonneg θ x hs)) (by positivity)
  rw [sq_abs, Real.sq_sqrt hC] at hq2
  have ht := (logisticLocationSqrtTangent_local_bound θ 1 hs).2 θ (by simp) x
  nlinarith [sq_nonneg ((Real.sqrt (logisticLocationPDF (θ+h) s x)-Real.sqrt (logisticLocationPDF θ s x))/h+
    (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)]

/-- L2 convergence of the actual square-root difference quotient. -/
theorem logisticLocationSqrtPDF_slope_error_tendsto (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun h : ℝ => ∫ x,
      ((Real.sqrt (logisticLocationPDF (θ+h) s x)-Real.sqrt (logisticLocationPDF θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)^2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hm (h : ℝ) : AEStronglyMeasurable (fun x =>
      ((Real.sqrt (logisticLocationPDF (θ+h) s x)-Real.sqrt (logisticLocationPDF θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)^2) volume := by
    apply Measurable.aestronglyMeasurable
    unfold logisticLocationPDF logisticLocationScoreValue logisticLocationCDF
    fun_prop
  have hi := (logisticLocationSqrtTangent_local_bound θ 1 hs).1.const_mul 4
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 := by
    have hh : ∀ᶠ h : ℝ in 𝓝 0, h ∈ Metric.ball 0 1 := Metric.ball_mem_nhds (0 : ℝ) (ε := 1) (by norm_num)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with h hh
    exact (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh : |h| < 1).le
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂volume,
      ‖((Real.sqrt (logisticLocationPDF (θ+h) s x)-Real.sqrt (logisticLocationPDF θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)^2‖ ≤
          4*(Real.exp (1/s)*laplaceLocationPDF θ s x/(2*s^2)) := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with h hh hn
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact logisticLocationSqrtPDF_slope_error_bound θ x h hs hh hn
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun h : ℝ =>
      ((Real.sqrt (logisticLocationPDF (θ+h) s x)-Real.sqrt (logisticLocationPDF θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)^2)
      (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall fun x => by
      have hh := ((logisticLocationSqrtPDF_hasDerivAt θ x hs).tendsto_slope_zero.sub_const
        ((1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)).pow 2
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hh
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simpa only [integral_zero] using hh

/-- Actual L2 differentiation of the logistic square-root density family. -/
theorem logisticLocationSqrtMap_hasDerivAt (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (logisticLocationSqrtMap s hs) (logisticLocationSqrtTangentMap θ s hs) θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have he (h : ℝ) : ‖h⁻¹ • (logisticLocationSqrtMap s hs (θ+h)-logisticLocationSqrtMap s hs θ)-
      logisticLocationSqrtTangentMap θ s hs‖^2 = ∫ x,
      ((Real.sqrt (logisticLocationPDF (θ+h) s x)-Real.sqrt (logisticLocationPDF θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (logisticLocationPDF θ s x)*logisticLocationScoreValue θ s x)^2 := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (logisticLocationSqrtMap s hs (θ+h)-logisticLocationSqrtMap s hs θ))
        (logisticLocationSqrtTangentMap θ s hs),
      Lp.coeFn_smul h⁻¹ (logisticLocationSqrtMap s hs (θ+h)-logisticLocationSqrtMap s hs θ),
      Lp.coeFn_sub (logisticLocationSqrtMap s hs (θ+h)) (logisticLocationSqrtMap s hs θ),
      logisticLocationSqrtMap_coe (θ+h) hs, logisticLocationSqrtMap_coe θ hs,
      logisticLocationSqrtTangentMap_coe θ hs] with x h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3, h4, h5, h6]
    ring
  have hh := logisticLocationSqrtPDF_slope_error_tendsto θ hs
  simp_rw [← he] at hh
  have hn := hh.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn

/-- The actual L2 derivative is continuous on the whole parameter line. -/
theorem logisticLocationSqrtTangentMap_continuous {s : ℝ} (hs : 0 < s) :
    Continuous (fun θ => logisticLocationSqrtTangentMap θ s hs) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  let T := fun t x : ℝ => (1/2 : ℝ)*Real.sqrt (logisticLocationPDF t s x)*logisticLocationScoreValue t s x
  let C := fun x => Real.exp (1/s)*laplaceLocationPDF θ s x/(2*s^2)
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => (T t x-T θ x)^2) volume := by
    apply Measurable.aestronglyMeasurable
    dsimp [T]
    unfold logisticLocationPDF logisticLocationScoreValue logisticLocationCDF
    fun_prop
  have hi : Integrable (fun x => 4*C x) := (logisticLocationSqrtTangent_local_bound θ 1 hs).1.const_mul 4
  have hnear : ∀ᶠ t : ℝ in 𝓝 θ, |t-θ| ≤ 1 := by
    have hh : ∀ᶠ t : ℝ in 𝓝 θ, t ∈ Metric.ball θ 1 := Metric.ball_mem_nhds θ (ε := 1) (by norm_num)
    filter_upwards [hh] with t ht
    exact (by simpa only [Metric.mem_ball, Real.dist_eq] using ht : |t-θ| < 1).le
  have hbound : ∀ᶠ t in 𝓝 θ, ∀ᵐ x ∂volume, ‖(T t x-T θ x)^2‖ ≤ 4*C x := by
    filter_upwards [hnear] with t ht
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := (logisticLocationSqrtTangent_local_bound θ 1 hs).2 t ht x
      have h2 := (logisticLocationSqrtTangent_local_bound θ 1 hs).2 θ (by simp) x
      change T t x^2 ≤ C x at h1
      change T θ x^2 ≤ C x at h2
      nlinarith [sq_nonneg (T t x+T θ x)]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun t => (T t x-T θ x)^2) (𝓝 θ) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall fun x => by
      have hs : ContinuousAt (fun t => Real.sqrt (logisticLocationPDF t s x)) θ := by
        unfold logisticLocationPDF logisticLocationCDF
        fun_prop
      have hc : ContinuousAt (fun t => T t x) θ :=
        (continuousAt_const.mul hs).mul (by
          unfold logisticLocationScoreValue logisticLocationCDF
          fun_prop)
      simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using (hc.tendsto.sub_const (T θ x)).pow 2
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simp only [integral_zero] at hh
  have he (t : ℝ) : ‖logisticLocationSqrtTangentMap t s hs-logisticLocationSqrtTangentMap θ s hs‖^2 =
      ∫ x, (T t x-T θ x)^2 := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (logisticLocationSqrtTangentMap t s hs) (logisticLocationSqrtTangentMap θ s hs),
      logisticLocationSqrtTangentMap_coe t hs, logisticLocationSqrtTangentMap_coe θ hs] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, h3]
  simp_rw [← he] at hh
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

/-- Continuous differentiability in the fixed-reference L2 space. -/
theorem logisticLocationSqrtMap_contDiff {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 1 (logisticLocationSqrtMap s hs) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun θ => (1 : ℝ →L[ℝ] ℝ).smulRight (logisticLocationSqrtTangentMap θ s hs), ?_, ?_⟩
  · apply continuous_clm_apply.mpr
    intro v
    change Continuous (fun θ => v • logisticLocationSqrtTangentMap θ s hs)
    exact continuous_const.fun_smul (logisticLocationSqrtTangentMap_continuous hs)
  · intro θ
    exact (logisticLocationSqrtMap_hasDerivAt θ hs).hasFDerivAt

/-- The actual-law score transported to the Lebesgue density interface. -/
def logisticLocationDensityScore (θ s : ℝ) (hs : 0 < s) :
    Score (volume.withDensity (fun x => (logisticLocationDensity θ s hs x : ℝ≥0∞))) 1 where
  toFun := (logisticLocationScore θ s hs).toFun
  memLp := by rw [logisticLocationDensity_law θ hs]; exact (logisticLocationScore θ s hs).memLp
  centered := by rw [logisticLocationDensity_law θ hs]; exact (logisticLocationScore θ s hs).centered

/-- Full dominated DQM for every location at fixed positive scale. -/
def logisticLocationDQM (s : ℝ) (hs : 0 < s) :
    DQMDensityModel (volume : Measure ℝ) (Set.univ : Set (E 1)) where
  open_domain := isOpen_univ
  density θ := logisticLocationDensity (θ 0) s hs
  measurable_density θ := by
    apply Measurable.aemeasurable
    apply measurable_coe_nnreal_real_iff.mp
    change Measurable (logisticLocationPDF (θ.val 0) s)
    unfold logisticLocationPDF logisticLocationCDF
    fun_prop
  probability θ := by
    letI : Fact (0 < s) := ⟨hs⟩
    rw [logisticLocationDensity_law (θ.val 0) hs]
    infer_instance
  score θ := logisticLocationDensityScore (θ.val 0) s hs
  sqrtDensityMap θ := logisticLocationSqrtMap s hs (θ 0)
  sqrtDensityMap_eq θ := logisticLocationSqrtMap_coe (θ.val 0) hs
  derivative θ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
    (logisticLocationSqrtTangentMap (θ.val 0) s hs)
  dqm θ := by
    have hp : HasFDerivAt (fun x : E 1 => x 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) θ.val :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    convert! (logisticLocationSqrtMap_hasDerivAt (θ.val 0) hs).hasFDerivAt.comp θ.val hp using 1
  derivative_eq θ h := by
    change (h 0 • logisticLocationSqrtTangentMap (θ.val 0) s hs) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (h 0) (logisticLocationSqrtTangentMap (θ.val 0) s hs),
      logisticLocationSqrtTangentMap_coe (θ.val 0) hs] with x hx ht
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ht]
    change _ = (1/2 : ℝ)*⟪(logisticLocationScore (θ.val 0) s hs).toFun x,h⟫*
      Real.sqrt (logisticLocationPDF (θ.val 0) s x)
    simp only [logisticLocationScore, inner_smul_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply, starRingEnd_apply, star_trivial]
    ring

theorem logisticLocationDQM_law (θ : Set.univ (α := E 1)) {s : ℝ} (hs : 0 < s) :
    volume.withDensity (fun x => ((logisticLocationDQM s hs).density θ.val x : ℝ≥0∞)) =
      logisticLocationLaw (θ.val 0) s := logisticLocationDensity_law (θ.val 0) hs

theorem logisticLocationDQM_score (θ : Set.univ (α := E 1)) {s : ℝ} (hs : 0 < s) :
    ((logisticLocationDQM s hs).score θ).toFun =
      (logisticLocationScore (θ.val 0) s hs).toFun := rfl

theorem logisticLocationDQM_sqrt_contDiff {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 1 (logisticLocationDQM s hs).sqrtDensityMap := by
  exact (logisticLocationSqrtMap_contDiff hs).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- C1 in L1 for the actual density, obtained by the continuous bilinear square. -/
theorem logisticLocationDQM_densityL1_contDiff {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 1 (logisticLocationDQM s hs).densityL1Map := by
  exact (l2MultiplyL1 (μ := (volume : Measure ℝ))).isBoundedBilinearMap.contDiff.comp
    ((logisticLocationDQM_sqrt_contDiff hs).prodMk (logisticLocationDQM_sqrt_contDiff hs))

def logisticLocationC1Model (s : ℝ) (hs : 0 < s) :
    C1DensityScoreModel (volume : Measure ℝ) (Set.univ : Set (E 1)) :=
  (logisticLocationDQM s hs).toC1DensityScoreModel
    (logisticLocationDQM_densityL1_contDiff hs).contDiffOn


/-- Fisher information of the DQM package is the actual constant location-score matrix. -/
theorem logisticLocationDQM_fisher (θ : Set.univ (α := E 1)) {s : ℝ} (hs : 0 < s) :
    operatorMatrix 1 (fisherInformation ((logisticLocationDQM s hs).score θ)) =
      (1/(3*s^2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have he : fisherInformation ((logisticLocationDQM s hs).score θ) =
      fisherInformation (logisticLocationScore (θ.val 0) s hs) := by
    apply ContinuousLinearMap.ext
    intro h
    change (∫ x, ⟪(logisticLocationScore (θ.val 0) s hs).toFun x,h⟫ •
      (logisticLocationScore (θ.val 0) s hs).toFun x
      ∂volume.withDensity (fun x => (logisticLocationDensity (θ.val 0) s hs x : ℝ≥0∞))) = _
    rw [logisticLocationDensity_law (θ.val 0) hs]
    rfl
  rw [he, logisticLocationScore_fisher (θ.val 0) hs]

theorem logisticLocationDQM_fisher_posDef (θ : Set.univ (α := E 1)) {s : ℝ} (hs : 0 < s) :
    (operatorMatrix 1 (fisherInformation ((logisticLocationDQM s hs).score θ))).PosDef := by
  rw [logisticLocationDQM_fisher θ hs]
  exact Matrix.PosDef.one.smul (by positivity)

/-- The norm of the actual vector score is the standardized radius divided by scale. -/
theorem logisticLocationScore_norm (θ x : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖(logisticLocationScore θ s hs).toFun x‖ = logisticStandardRadius θ s x/s := by
  simp only [logisticLocationScore, norm_smul, Real.norm_eq_abs]
  have hn : ‖EuclideanSpace.basisFun (Fin 1) ℝ 0‖ = 1 := by simp
  rw [hn, mul_one]
  rw [logisticLocationScoreValue, abs_div, abs_of_pos hs]
  rfl

/-- The exact tail equation in the units of the actual score. -/
theorem logisticLocationScore_tail (θ : ℝ) {s a : ℝ} (hs : 0 < s)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x, max (‖(logisticLocationScore θ s hs).toFun x‖/(a/s)-1) 0 ∂logisticLocationLaw θ s) =
      (1-a)^2/(2*a) := by
  have he (x : ℝ) : ‖(logisticLocationScore θ s hs).toFun x‖/(a/s) = logisticStandardRadius θ s x/a := by
    rw [logisticLocationScore_norm θ x hs]
    field_simp
  simp_rw [he]
  exact logisticStandardRadius_tail θ hs ha

/-- The actual score denominator has both the scale and clipping dependence. -/
theorem logisticLocationScore_denominator (θ : ℝ) {s a : ℝ} (hs : 0 < s)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x, ‖(logisticLocationScore θ s hs).toFun x‖*min ‖(logisticLocationScore θ s hs).toFun x‖ (a/s)
      ∂logisticLocationLaw θ s) = a*(3-a^2)/(6*s^2) := by
  have he (x : ℝ) : ‖(logisticLocationScore θ s hs).toFun x‖*min ‖(logisticLocationScore θ s hs).toFun x‖ (a/s) =
      (logisticStandardRadius θ s x*min (logisticStandardRadius θ s x) a)/s^2 := by
    rw [logisticLocationScore_norm θ x hs, min_div_div_right hs.le]
    ring
  simp_rw [he]
  rw [integral_div, logisticStandardRadius_denominator θ hs ha]
  ring

/-- Reflection of the CDF coordinate proves central symmetry of the actual scalar score law. -/
theorem logisticLocationScoreValue_symmetric (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    ProbabilityTheory.IdentDistrib (logisticLocationScoreValue θ s)
      (fun x => -logisticLocationScoreValue θ s x) (logisticLocationLaw θ s) (logisticLocationLaw θ s) := by
  have hm : Measurable (logisticLocationScoreValue θ s) := by
    unfold logisticLocationScoreValue logisticLocationCDF
    fun_prop
  refine ⟨hm.aemeasurable, hm.neg.aemeasurable, ?_⟩
  have hneg : (logisticLocationLaw θ s).map (fun x => -logisticLocationScoreValue θ s x) =
      (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun u => -((2*u-1)/s)) := by
    change (logisticLocationLaw θ s).map (Neg.neg ∘ logisticLocationScoreValue θ s) = _
    rw [← Measure.map_map measurable_neg hm, logisticLocationScoreValue_law θ hs,
      Measure.map_map measurable_neg (by fun_prop)]
    rfl
  rw [logisticLocationScoreValue_law θ hs, hneg]
  have he := congrArg (fun μ : Measure ℝ => μ.map (fun u => (2*u-1)/s)) logisticCDFUniform_reflection
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at he
  rw [← he]
  congr 1
  funext u
  dsimp only [Function.comp_apply]
  ring

/-- In one dimension, every orthogonal map acts by a sign, so central symmetry is spherical. -/
theorem logisticLocationScore_isSpherical (θ s : ℝ) [Fact (0 < s)] :
    (logisticLocationScore θ s Fact.out).IsSpherical := by
  have hs : 0 < s := Fact.out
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
  have hm : Measurable (logisticLocationScoreValue θ s) := by
    unfold logisticLocationScoreValue logisticLocationCDF
    fun_prop
  rcases hc with h | h
  · have heq : (fun x => G ((logisticLocationScore θ s hs).toFun x)) =
        (logisticLocationScore θ s hs).toFun := by
      funext x
      change G (logisticLocationScoreValue θ s x • e) = logisticLocationScoreValue θ s x • e
      rw [G.map_smul, h]
    rw [heq]
    exact ProbabilityTheory.IdentDistrib.refl ((hm.smul measurable_const).aemeasurable)
  · have hh := (logisticLocationScoreValue_symmetric θ hs).comp
        (measurable_id.smul (measurable_const (a := e)))
    have heq : (fun x => G ((logisticLocationScore θ s hs).toFun x)) =
        (fun x => (-logisticLocationScoreValue θ s x) • e) := by
      funext x
      change G (logisticLocationScoreValue θ s x • e) = _
      rw [G.map_smul, h, smul_neg, neg_smul]
    rw [heq]
    exact hh

theorem logisticLocationScore_secondMoment (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, ‖(logisticLocationScore θ s hs).toFun x‖^2 ∂logisticLocationLaw θ s) = 1/(3*s^2) := by
  have he (x : ℝ) : ‖(logisticLocationScore θ s hs).toFun x‖^2 = (logisticLocationScoreValue θ s x)^2 := by
    simp [logisticLocationScore, norm_smul, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  exact logisticLocationScoreValue_secondMoment θ hs

theorem logisticLocationScore_normMean (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, ‖(logisticLocationScore θ s hs).toFun x‖ ∂logisticLocationLaw θ s) = 1/(2*s) := by
  simp_rw [logisticLocationScore_norm θ _ hs]
  rw [integral_div]
  have hh := logisticStandardRadius_integral θ hs (f := fun u : ℝ => u) measurable_id
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id] at hh
  rw [hh]
  norm_num
  ring

theorem logisticLocationDQM_fisher_continuous {s : ℝ} (hs : 0 < s) :
    Continuous (fun θ : Set.univ (α := E 1) =>
      operatorMatrix 1 (fisherInformation ((logisticLocationDQM s hs).score θ))) := by
  simp_rw [logisticLocationDQM_fisher]
  exact continuous_const

/-- The canonical scalar coordinate retains identifiability of the actual law. -/
theorem logisticLocationDQM_injOn {s : ℝ} (hs : 0 < s) : Set.InjOn
    (fun θ : E 1 => volume.withDensity
      (fun x => ((logisticLocationDQM s hs).density θ x : ℝ≥0∞))) Set.univ := by
  intro θ _ t _ he
  have hlaw (v : E 1) : volume.withDensity
      (fun x => ((logisticLocationDQM s hs).density v x : ℝ≥0∞)) =
        logisticLocationLaw (v 0) s := logisticLocationDensity_law _ hs
  simp only [hlaw] at he
  have hc := logisticLocationLaw_injective hs he
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact hc


end FormalDP
