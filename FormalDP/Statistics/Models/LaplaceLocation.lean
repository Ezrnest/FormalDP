import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import FormalDP.Analysis.Lp
import FormalDP.Probability.Laplace
import FormalDP.Probability.BoundedStatistics
import FormalDP.Statistics.DQM.Basic

/-! # Laplace location score
The centered L2 sign score on the actual affine Laplace law.
Fixed-reference L2 differentiation handles the moving density cusp.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP

/-- Threshold observation, defined on every real input. -/
def laplaceUpperIndicator (θ x : ℝ) : Bool := if θ ≤ x then true else false

theorem laplaceUpperIndicator_measurable (θ : ℝ) : Measurable (laplaceUpperIndicator θ) := by
  exact measurable_const.ite measurableSet_Ici measurable_const

theorem laplaceUpperIndicator_probability (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationLaw θ b {x | laplaceUpperIndicator θ x = true} = ENNReal.ofReal (1/2 : ℝ) := by
  have he : {x | laplaceUpperIndicator θ x = true} = Set.Ici θ := by
    ext x
    simp [laplaceUpperIndicator]
  rw [he, laplaceLocationLaw_upperHalf θ hb]

/-- DP supplement S7: the mean of the prescribed half-sign statistic under
an actual shifted Laplace law, including the center and the moving cusp. -/
theorem laplaceLocation_halfSign_mean (θ t : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x, halfSign (x - θ) ∂laplaceLocationLaw (θ + t) b) =
      Real.sign t * (1 - Real.exp (-|t| / b)) / 2 := by
  let μ := laplaceLocationLaw (θ + t) b
  have hne : ∀ᵐ x ∂μ, x ≠ θ := by
    simpa only [ae_iff, not_not, Set.setOf_eq_eq_singleton] using
      laplaceLocationLaw_singleton (θ + t) θ hb
  have he : (fun x => halfSign (x - θ)) =ᵐ[μ]
      (Set.Ici θ).piecewise (fun _ => (1/2 : ℝ)) (fun _ => -1/2) := by
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [Set.piecewise, not_le.mpr h, halfSign, Real.sign_of_neg (sub_neg.mpr h)]
    · simp [Set.piecewise, h.le, halfSign, Real.sign_of_pos (sub_pos.mpr h)]
  have hupper : μ (Set.Ici θ) = ENNReal.ofReal
      (if t ≤ 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
    dsimp [μ]
    rw [laplaceLocationLaw_Ici _ _ hb]
    congr 1
    have hh : θ + t ≤ θ ↔ t ≤ 0 := by constructor <;> intro h <;> linarith
    simp only [hh, show θ - (θ+t) = -t by ring, neg_neg]
  have hprob : μ (Set.Iio θ) = 1 - μ (Set.Ici θ) := by
    rw [← Set.compl_Ici, measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ]
  rw [integral_congr_ae he, integral_piecewise measurableSet_Ici
    (integrable_const _).integrableOn (integrable_const _).integrableOn]
  simp only [Set.compl_Ici, integral_const, Measure.real, Measure.restrict_apply_univ,
    hprob, ENNReal.toReal_sub_of_le (show μ (Set.Ici θ) ≤ 1 from prob_le_one)
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_one, smul_eq_mul]
  rw [hupper]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_left ht.le, ENNReal.toReal_ofReal (by positivity), Real.sign_of_neg ht,
      abs_of_neg ht, neg_neg]
    ring
  · norm_num
  · have hexp : Real.exp (-t / b) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hb.le)
    rw [ite_eq_right (not_le.mpr ht), ENNReal.toReal_ofReal (by linarith),
      Real.sign_of_pos ht, abs_of_pos ht]
    ring

def laplaceLocationScoreValue (θ b x : ℝ) : ℝ := if θ ≤ x then b⁻¹ else -b⁻¹

theorem laplaceLocationScoreValue_memLp (θ b : ℝ) :
    MemLp (laplaceLocationScoreValue θ b) 2 (laplaceLocationLaw θ b) := by
  apply MemLp.of_bound (by exact (measurable_const.ite measurableSet_Ici measurable_const).aestronglyMeasurable) |b⁻¹|
  exact Eventually.of_forall fun x => by
    unfold laplaceLocationScoreValue
    split_ifs <;> simp

theorem laplaceLocationScoreValue_centered (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x, laplaceLocationScoreValue θ b x ∂laplaceLocationLaw θ b) = 0 := by
  change (∫ x, (Set.Ici θ).piecewise (fun _ => b⁻¹) (fun _ => -b⁻¹) x ∂laplaceLocationLaw θ b) = 0
  rw [integral_piecewise measurableSet_Ici (integrable_const _).integrableOn (integrable_const _).integrableOn]
  simp [integral_const, Measure.real, laplaceLocationLaw_upperHalf θ hb,
    laplaceLocationLaw_lowerHalf θ hb]

/-- The actual centered L2 sign score, with the threshold value chosen on all inputs. -/
def laplaceLocationScore (θ b : ℝ) (hb : 0 < b) : Score (laplaceLocationLaw θ b) 1 where
  toFun x := laplaceLocationScoreValue θ b x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := (laplaceLocationScoreValue_memLp θ b).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
  centered := by rw [integral_smul_const, laplaceLocationScoreValue_centered θ hb, zero_smul]

theorem laplaceLocationScore_apply (θ b : ℝ) (hb : 0 < b) (x : ℝ) :
    (laplaceLocationScore θ b hb).toFun x 0 =
      if laplaceUpperIndicator θ x then b⁻¹ else -b⁻¹ := by
  by_cases h : θ ≤ x <;>
    simp [laplaceLocationScore, laplaceLocationScoreValue, laplaceUpperIndicator,
      EuclideanSpace.basisFun_apply, h]

/-- The one-dimensional Fisher matrix of the actual sign score. -/
theorem laplaceLocationScore_fisher (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    operatorMatrix 1 (fisherInformation (laplaceLocationScore θ b hb)) =
      b⁻¹^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [operatorMatrix_apply, fisherInformation_quadratic]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, laplaceLocationScore_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq, mul_one]
  have he (x : ℝ) : (if laplaceUpperIndicator θ x then b⁻¹ else -b⁻¹)^2 = b⁻¹^2 := by
    cases laplaceUpperIndicator θ x <;> simp
  simp_rw [he]
  simp

theorem laplaceLocationScore_fisher_posDef (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    (operatorMatrix 1 (fisherInformation (laplaceLocationScore θ b hb))).PosDef := by
  rw [laplaceLocationScore_fisher θ hb]
  exact Matrix.PosDef.one.smul (sq_pos_of_pos (inv_pos.mpr hb))

/-- The absolute displacement is differentiable in the location away from its cusp. -/
theorem laplaceDisplacement_hasDerivAt (θ x : ℝ) (hx : x ≠ θ) :
    HasDerivAt (fun t : ℝ => |x-t|) (if θ ≤ x then -1 else 1) θ := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hh := (hasDerivAt_abs_neg (sub_neg.mpr h)).comp θ ((hasDerivAt_id θ).const_sub x)
    simp only [ite_eq_right (not_le.mpr h)]
    convert! hh using 1; simp
  · have hh := (hasDerivAt_abs_pos (sub_pos.mpr h)).comp θ ((hasDerivAt_id θ).const_sub x)
    simp only [ite_eq_left h.le]
    convert! hh using 1; simp

/-- The fixed-law sign score is the actual density derivative divided by density,
except at the single moving cusp. -/
theorem laplaceLocationPDF_hasDerivAt (θ x : ℝ) {b : ℝ} (hb : 0 < b) (hx : x ≠ θ) :
    HasDerivAt (fun t => laplaceLocationPDF t b x)
      (laplaceLocationPDF θ b x*laplaceLocationScoreValue θ b x) θ := by
  have hh := (((laplaceDisplacement_hasDerivAt θ x hx).neg.div_const b).exp).div_const (2*b)
  simp_rw [laplaceLocationPDF_eq_exp _ _ hb]
  convert! hh using 1
  unfold laplaceLocationScoreValue
  simp only [Pi.neg_apply]
  split_ifs <;> ring

/-- A nonnegative density for the fixed-reference Lp interfaces. -/
def laplaceLocationDensity (θ b : ℝ) (hb : 0 < b) (x : ℝ) : ℝ≥0 :=
  ⟨laplaceLocationPDF θ b x, (laplaceLocationPDF_pos θ x hb).le⟩

theorem laplaceLocationDensity_law (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    volume.withDensity (fun x => (laplaceLocationDensity θ b hb x : ℝ≥0∞)) =
      laplaceLocationLaw θ b := by
  convert laplaceLocationPDF_law θ hb using 1
  congr 1
  funext x
  exact ENNReal.ofReal_coe_nnreal.symm

/-- Square-root reweighting transfers actual-law L2 functions to the reference. -/
theorem laplaceLocation_sqrt_mul_memLp (θ : ℝ) {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Measurable f) (hLp : MemLp f 2 (laplaceLocationLaw θ b)) :
    MemLp (fun x => Real.sqrt (laplaceLocationPDF θ b x)*f x) 2 volume := by
  have hm : Measurable (laplaceLocationDensity θ b hb) := by
    unfold laplaceLocationDensity laplaceLocationPDF standardLaplacePDF
    fun_prop
  apply (memLp_two_iff_integrable_sq (by
    unfold laplaceLocationPDF standardLaplacePDF
    exact (by fun_prop : Measurable (fun x => Real.sqrt (Real.exp (-|(x-θ)/b|)/2/b)*f x)).aestronglyMeasurable)).mpr
  have hi : Integrable (fun x => f x^2)
      (volume.withDensity (fun x => (laplaceLocationDensity θ b hb x : ℝ≥0∞))) := by
    rw [laplaceLocationDensity_law θ hb]
    exact hLp.integrable_sq
  have hh := (integrable_withDensity_iff_integrable_smul hm).mp hi
  convert! hh using 1
  funext x
  simp only [mul_pow, Real.sq_sqrt (laplaceLocationPDF_pos θ x hb).le,
    NNReal.smul_def, smul_eq_mul]
  rfl

theorem laplaceLocationSqrtPDF_memLp (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    MemLp (fun x => Real.sqrt (laplaceLocationPDF θ b x)) 2 volume := by
  simpa only [mul_one] using laplaceLocation_sqrt_mul_memLp θ hb measurable_const (memLp_const (1 : ℝ))

theorem laplaceLocationSqrtTangent_memLp (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    MemLp (fun x => (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*
      laplaceLocationScoreValue θ b x) 2 volume := by
  have hm : Measurable (laplaceLocationScoreValue θ b) :=
    measurable_const.ite measurableSet_Ici measurable_const
  simpa only [mul_assoc] using (laplaceLocation_sqrt_mul_memLp θ hb hm
    (laplaceLocationScoreValue_memLp θ b)).const_mul (1/2 : ℝ)

/-- The square-root density has the prescribed half-score derivative away from the cusp. -/
theorem laplaceLocationSqrtPDF_hasDerivAt (θ x : ℝ) {b : ℝ} (hb : 0 < b) (hx : x ≠ θ) :
    HasDerivAt (fun t => Real.sqrt (laplaceLocationPDF t b x))
      ((1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x) θ := by
  have hp := laplaceLocationPDF_pos θ x hb
  have hh := (laplaceLocationPDF_hasDerivAt θ x hb hx).sqrt hp.ne'
  convert! hh using 1
  have hs := Real.sq_sqrt hp.le
  have hz := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  nlinarith only [congrArg (fun y : ℝ => y*laplaceLocationScoreValue θ b x) hs]

/-- For each location, the only excluded point has zero reference measure. -/
theorem laplaceLocationSqrtPDF_hasDerivAt_ae (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂volume, HasDerivAt (fun t => Real.sqrt (laplaceLocationPDF t b x))
      ((1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x) θ := by
  have he : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ θ := by
    simp only [ae_iff, not_not]
    exact measure_singleton θ
  filter_upwards [he] with x hx
  exact laplaceLocationSqrtPDF_hasDerivAt θ x hb hx

theorem laplaceLocationSqrtPDF_integral_sq (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x, Real.sqrt (laplaceLocationPDF θ b x)^2) = 1 := by
  have hm : Measurable (laplaceLocationDensity θ b hb) := by
    unfold laplaceLocationDensity laplaceLocationPDF standardLaplacePDF
    fun_prop
  have he := integral_withDensity_eq_integral_smul₀ (μ := volume) hm.aemeasurable (fun _ : ℝ => (1 : ℝ))
  rw [laplaceLocationDensity_law θ hb] at he
  simp only [integral_const, probReal_univ, smul_eq_mul, NNReal.smul_def, mul_one] at he
  simp_rw [Real.sq_sqrt (laplaceLocationPDF_pos θ _ hb).le]
  exact he.symm

/-- An actual L2 map, with no assertion of L2 differentiability from pointwise derivatives alone. -/
def laplaceLocationSqrtMap (b : ℝ) (hb : 0 < b) (θ : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (laplaceLocationSqrtPDF_memLp θ hb).toLp _

theorem laplaceLocationSqrtMap_coe (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationSqrtMap b hb θ =ᵐ[volume] fun x => Real.sqrt (laplaceLocationPDF θ b x) :=
  (laplaceLocationSqrtPDF_memLp θ hb).coeFn_toLp

/-- Local shifts are dominated by a fixed integrable density times an exponential constant. -/
theorem laplaceLocationPDF_shift_le (θ t x : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationPDF t b x ≤ Real.exp (|t-θ|/b)*laplaceLocationPDF θ b x := by
  simp_rw [laplaceLocationPDF_eq_exp _ _ hb]
  rw [← mul_div_assoc, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have ht : |x-θ| ≤ |x-t|+|t-θ| := abs_sub_le x t θ
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right hb).mpr
  linarith

theorem laplaceLocationSqrtTangent_sq (θ x : ℝ) {b : ℝ} (hb : 0 < b) :
    ((1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)^2 =
      laplaceLocationPDF θ b x/(4*b^2) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (laplaceLocationPDF_pos θ x hb).le]
  unfold laplaceLocationScoreValue
  split_ifs <;> ring

theorem laplaceLocationSqrtTangent_integral_sq (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x, ((1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)^2) =
      1/(4*b^2) := by
  have hp := laplaceLocationSqrtPDF_integral_sq θ hb
  simp_rw [Real.sq_sqrt (laplaceLocationPDF_pos θ _ hb).le] at hp
  simp_rw [laplaceLocationSqrtTangent_sq θ _ hb]
  rw [integral_div, hp]

/-- On every bounded location neighborhood the squared tangent has a single integrable envelope. -/
theorem laplaceLocationSqrtTangent_local_bound (θ R : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x => Real.exp (R/b)*laplaceLocationPDF θ b x/(4*b^2)) ∧
    ∀ t, |t-θ| ≤ R → ∀ x,
      ((1/2 : ℝ)*Real.sqrt (laplaceLocationPDF t b x)*laplaceLocationScoreValue t b x)^2 ≤
        Real.exp (R/b)*laplaceLocationPDF θ b x/(4*b^2) := by
  refine ⟨((laplaceLocationPDF_integrable θ hb).const_mul _).div_const _, ?_⟩
  intro t ht x
  rw [laplaceLocationSqrtTangent_sq t x hb]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (laplaceLocationPDF_shift_le θ t x hb).trans
  apply mul_le_mul_of_nonneg_right _ (laplaceLocationPDF_nonneg θ x hb)
  exact Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hb).mpr ht)

/-- Exponential form of the square-root density, valid on both sides of the cusp. -/
theorem laplaceLocationSqrtPDF_eq_exp (θ x : ℝ) {b : ℝ} (hb : 0 < b) :
    Real.sqrt (laplaceLocationPDF θ b x) =
      Real.exp (-|x-θ|/(2*b))/Real.sqrt (2*b) := by
  rw [laplaceLocationPDF_eq_exp θ x hb, Real.sqrt_div (by positivity), ← Real.exp_half]
  congr 2
  ring

/-- A local difference-quotient bound that remains valid across the moving cusp. -/
theorem laplaceLocationSqrtPDF_slope_bound (θ x h : ℝ) {b : ℝ} (hb : 0 < b)
    (hh : |h| ≤ 2*b) (hne : h ≠ 0) :
    |(Real.sqrt (laplaceLocationPDF (θ+h) b x)-Real.sqrt (laplaceLocationPDF θ b x))/h| ≤
      Real.sqrt (laplaceLocationPDF θ b x)/b := by
  let d := (|x-θ|-|x-(θ+h)|)/(2*b)
  have hd : |d| ≤ |h|/(2*b) := by
    dsimp [d]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*b)]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2*b)).mpr
    have ht := abs_abs_sub_abs_le_abs_sub (x-θ) (x-(θ+h))
    have he : (x-θ)-(x-(θ+h)) = h := by ring
    rwa [he] at ht
  have hd1 : |d| ≤ 1 := hd.trans ((div_le_one (by positivity)).mpr hh)
  have he : Real.sqrt (laplaceLocationPDF (θ+h) b x) =
      Real.exp d*Real.sqrt (laplaceLocationPDF θ b x) := by
    simp_rw [laplaceLocationSqrtPDF_eq_exp _ _ hb]
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    dsimp [d]
    ring
  rw [he, ← sub_one_mul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (abs_pos.mpr hne)).mpr
  have ht := mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_le hd1).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))) (Real.sqrt_nonneg (laplaceLocationPDF θ b x))
  convert! ht using 1; ring

/-- The squared slope error has a fixed integrable envelope on a neighborhood of zero. -/
theorem laplaceLocationSqrtPDF_slope_error_bound (θ x h : ℝ) {b : ℝ} (hb : 0 < b)
    (hh : |h| ≤ 2*b) (hne : h ≠ 0) :
    ((Real.sqrt (laplaceLocationPDF (θ+h) b x)-Real.sqrt (laplaceLocationPDF θ b x))/h-
      (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)^2 ≤
        4*laplaceLocationPDF θ b x/b^2 := by
  have hq := laplaceLocationSqrtPDF_slope_bound θ x h hb hh hne
  have hq2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hq
  simp only [sq_abs, div_pow, Real.sq_sqrt (laplaceLocationPDF_pos θ x hb).le] at hq2
  rw [← div_pow] at hq2
  have ht := laplaceLocationSqrtTangent_sq θ x hb
  have hp := laplaceLocationPDF_nonneg θ x hb
  have hs := sq_nonneg ((Real.sqrt (laplaceLocationPDF (θ+h) b x)-Real.sqrt (laplaceLocationPDF θ b x))/h+
    (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)
  have hscale : laplaceLocationPDF θ b x/(4*b^2) = (laplaceLocationPDF θ b x/b^2)/4 := by ring
  rw [hscale] at ht
  have hn : 0 ≤ laplaceLocationPDF θ b x/b^2 := by positivity
  have he : 4*laplaceLocationPDF θ b x/b^2 = 4*(laplaceLocationPDF θ b x/b^2) := by ring
  rw [he]
  nlinarith

/-- Dominated convergence of the actual squared difference-quotient error. -/
theorem laplaceLocationSqrtPDF_slope_error_tendsto (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun h : ℝ => ∫ x,
      ((Real.sqrt (laplaceLocationPDF (θ+h) b x)-Real.sqrt (laplaceLocationPDF θ b x))/h-
        (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)^2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hm (h : ℝ) : AEStronglyMeasurable (fun x =>
      ((Real.sqrt (laplaceLocationPDF (θ+h) b x)-Real.sqrt (laplaceLocationPDF θ b x))/h-
        (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)^2) volume := by
    have hS : Measurable (laplaceLocationScoreValue θ b) :=
      measurable_const.ite measurableSet_Ici measurable_const
    apply Measurable.aestronglyMeasurable
    unfold laplaceLocationPDF standardLaplacePDF
    fun_prop
  have hi : Integrable (fun x => 4*laplaceLocationPDF θ b x/b^2) :=
    ((laplaceLocationPDF_integrable θ hb).const_mul 4).div_const _
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 2*b := by
    have hh : ∀ᶠ h : ℝ in 𝓝 0, h ∈ Metric.ball 0 (2*b) :=
      Metric.ball_mem_nhds (0 : ℝ) (ε := 2*b) (by positivity)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with h hh
    exact (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh : |h| < 2*b).le
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂volume,
      ‖((Real.sqrt (laplaceLocationPDF (θ+h) b x)-Real.sqrt (laplaceLocationPDF θ b x))/h-
        (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)^2‖ ≤
          4*laplaceLocationPDF θ b x/b^2 := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with h hh hn
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact laplaceLocationSqrtPDF_slope_error_bound θ x h hb hh hn
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun h : ℝ =>
      ((Real.sqrt (laplaceLocationPDF (θ+h) b x)-Real.sqrt (laplaceLocationPDF θ b x))/h-
        (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)^2)
      (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [laplaceLocationSqrtPDF_hasDerivAt_ae θ hb] with x hx
    have hh := (hx.tendsto_slope_zero.sub_const
      ((1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)).pow 2
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hh
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simpa only [integral_zero] using hh

/-- The half-score tangent as an element of the reference L2 space. -/
def laplaceLocationSqrtTangentMap (θ b : ℝ) (hb : 0 < b) : Lp ℝ 2 (volume : Measure ℝ) :=
  (laplaceLocationSqrtTangent_memLp θ hb).toLp _

theorem laplaceLocationSqrtTangentMap_coe (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    laplaceLocationSqrtTangentMap θ b hb =ᵐ[volume] fun x =>
      (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x :=
  (laplaceLocationSqrtTangent_memLp θ hb).coeFn_toLp

/-- Actual L2 differentiation across the moving Laplace density cusp. -/
theorem laplaceLocationSqrtMap_hasDerivAt (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (laplaceLocationSqrtMap b hb) (laplaceLocationSqrtTangentMap θ b hb) θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have he (h : ℝ) : ‖h⁻¹ • (laplaceLocationSqrtMap b hb (θ+h)-laplaceLocationSqrtMap b hb θ)-
      laplaceLocationSqrtTangentMap θ b hb‖^2 = ∫ x,
      ((Real.sqrt (laplaceLocationPDF (θ+h) b x)-Real.sqrt (laplaceLocationPDF θ b x))/h-
        (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF θ b x)*laplaceLocationScoreValue θ b x)^2 := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (laplaceLocationSqrtMap b hb (θ+h)-laplaceLocationSqrtMap b hb θ))
        (laplaceLocationSqrtTangentMap θ b hb),
      Lp.coeFn_smul h⁻¹ (laplaceLocationSqrtMap b hb (θ+h)-laplaceLocationSqrtMap b hb θ),
      Lp.coeFn_sub (laplaceLocationSqrtMap b hb (θ+h)) (laplaceLocationSqrtMap b hb θ),
      laplaceLocationSqrtMap_coe (θ+h) hb, laplaceLocationSqrtMap_coe θ hb,
      laplaceLocationSqrtTangentMap_coe θ hb] with x h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3, h4, h5, h6]
    ring
  have hh := laplaceLocationSqrtPDF_slope_error_tendsto θ hb
  simp_rw [← he] at hh
  have hn := hh.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn

theorem laplaceLocationScoreValue_continuousAt (θ x b : ℝ) (hx : x ≠ θ) :
    ContinuousAt (fun t => laplaceLocationScoreValue t b x) θ := by
  rcases lt_or_gt_of_ne hx with h | h
  · have he : (fun t => laplaceLocationScoreValue t b x) =ᶠ[𝓝 θ] fun _ => -b⁻¹ := by
      filter_upwards [lt_mem_nhds h] with t ht
      simp only [laplaceLocationScoreValue, ite_eq_right (not_le.mpr ht)]
    exact (continuousAt_congr he).mpr continuousAt_const
  · have he : (fun t => laplaceLocationScoreValue t b x) =ᶠ[𝓝 θ] fun _ => b⁻¹ := by
      filter_upwards [gt_mem_nhds h] with t ht
      simp only [laplaceLocationScoreValue, ite_eq_left ht.le]
    exact (continuousAt_congr he).mpr continuousAt_const

/-- The actual L2 derivative is continuous despite the moving pointwise jump. -/
theorem laplaceLocationSqrtTangentMap_continuous {b : ℝ} (hb : 0 < b) :
    Continuous (fun θ => laplaceLocationSqrtTangentMap θ b hb) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  let T := fun t x : ℝ => (1/2 : ℝ)*Real.sqrt (laplaceLocationPDF t b x)*laplaceLocationScoreValue t b x
  let C := fun x => Real.exp (1/b)*laplaceLocationPDF θ b x/(4*b^2)
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => (T t x-T θ x)^2) volume := by
    have hs t : Measurable (laplaceLocationScoreValue t b) :=
      measurable_const.ite measurableSet_Ici measurable_const
    apply Measurable.aestronglyMeasurable
    dsimp [T]
    unfold laplaceLocationPDF standardLaplacePDF
    fun_prop
  have hi : Integrable (fun x => 4*C x) := (laplaceLocationSqrtTangent_local_bound θ 1 hb).1.const_mul 4
  have hnear : ∀ᶠ t : ℝ in 𝓝 θ, |t-θ| ≤ 1 := by
    have hh : ∀ᶠ t : ℝ in 𝓝 θ, t ∈ Metric.ball θ 1 := Metric.ball_mem_nhds θ (ε := 1) (by norm_num)
    filter_upwards [hh] with t ht
    exact (by simpa only [Metric.mem_ball, Real.dist_eq] using ht : |t-θ| < 1).le
  have hbound : ∀ᶠ t in 𝓝 θ, ∀ᵐ x ∂volume, ‖(T t x-T θ x)^2‖ ≤ 4*C x := by
    filter_upwards [hnear] with t ht
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := (laplaceLocationSqrtTangent_local_bound θ 1 hb).2 t ht x
      have h2 := (laplaceLocationSqrtTangent_local_bound θ 1 hb).2 θ (by simp) x
      change T t x^2 ≤ C x at h1
      change T θ x^2 ≤ C x at h2
      nlinarith [sq_nonneg (T t x+T θ x)]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun t => (T t x-T θ x)^2) (𝓝 θ) (𝓝 (0 : ℝ)) := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ θ := by
      simp only [ae_iff, not_not]
      exact measure_singleton θ
    filter_upwards [hne] with x hx
    have hs : ContinuousAt (fun t => Real.sqrt (laplaceLocationPDF t b x)) θ := by
      unfold laplaceLocationPDF standardLaplacePDF
      fun_prop
    have hc : ContinuousAt (fun t => T t x) θ :=
      (continuousAt_const.mul hs).mul (laplaceLocationScoreValue_continuousAt θ x b hx)
    simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using (hc.tendsto.sub_const (T θ x)).pow 2
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simp only [integral_zero] at hh
  have he (t : ℝ) : ‖laplaceLocationSqrtTangentMap t b hb-laplaceLocationSqrtTangentMap θ b hb‖^2 =
      ∫ x, (T t x-T θ x)^2 := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (laplaceLocationSqrtTangentMap t b hb) (laplaceLocationSqrtTangentMap θ b hb),
      laplaceLocationSqrtTangentMap_coe t hb, laplaceLocationSqrtTangentMap_coe θ hb] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, h3]
  simp_rw [← he] at hh
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

/-- Continuous differentiability in the fixed-reference L2 space. -/
theorem laplaceLocationSqrtMap_contDiff {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 1 (laplaceLocationSqrtMap b hb) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun θ => (1 : ℝ →L[ℝ] ℝ).smulRight (laplaceLocationSqrtTangentMap θ b hb), ?_, ?_⟩
  · apply continuous_clm_apply.mpr
    intro v
    change Continuous (fun θ => v • laplaceLocationSqrtTangentMap θ b hb)
    exact continuous_const.fun_smul (laplaceLocationSqrtTangentMap_continuous hb)
  · intro θ
    exact (laplaceLocationSqrtMap_hasDerivAt θ hb).hasFDerivAt

/-- The actual-law score transported to the Lebesgue density interface. -/
def laplaceLocationDensityScore (θ b : ℝ) (hb : 0 < b) :
    Score (volume.withDensity (fun x => (laplaceLocationDensity θ b hb x : ℝ≥0∞))) 1 where
  toFun := (laplaceLocationScore θ b hb).toFun
  memLp := by rw [laplaceLocationDensity_law θ hb]; exact (laplaceLocationScore θ b hb).memLp
  centered := by rw [laplaceLocationDensity_law θ hb]; exact (laplaceLocationScore θ b hb).centered

/-- Full dominated DQM for every location at fixed positive scale. -/
def laplaceLocationDQM (b : ℝ) (hb : 0 < b) :
    DQMDensityModel (volume : Measure ℝ) (Set.univ : Set (E 1)) where
  open_domain := isOpen_univ
  density θ := laplaceLocationDensity (θ 0) b hb
  measurable_density θ := by
    apply Measurable.aemeasurable
    apply measurable_coe_nnreal_real_iff.mp
    change Measurable (laplaceLocationPDF (θ.val 0) b)
    unfold laplaceLocationPDF standardLaplacePDF
    fun_prop
  probability θ := by rw [laplaceLocationDensity_law (θ.val 0) hb]; infer_instance
  score θ := laplaceLocationDensityScore (θ.val 0) b hb
  sqrtDensityMap θ := laplaceLocationSqrtMap b hb (θ 0)
  sqrtDensityMap_eq θ := laplaceLocationSqrtMap_coe (θ.val 0) hb
  derivative θ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
    (laplaceLocationSqrtTangentMap (θ.val 0) b hb)
  dqm θ := by
    have hp : HasFDerivAt (fun x : E 1 => x 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) θ.val :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    convert! (laplaceLocationSqrtMap_hasDerivAt (θ.val 0) hb).hasFDerivAt.comp θ.val hp using 1
  derivative_eq θ h := by
    change (h 0 • laplaceLocationSqrtTangentMap (θ.val 0) b hb) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (h 0) (laplaceLocationSqrtTangentMap (θ.val 0) b hb),
      laplaceLocationSqrtTangentMap_coe (θ.val 0) hb] with x hx ht
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ht]
    change _ = (1/2 : ℝ)*⟪(laplaceLocationScore (θ.val 0) b hb).toFun x,h⟫*
      Real.sqrt (laplaceLocationPDF (θ.val 0) b x)
    simp only [laplaceLocationScore, inner_smul_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply, starRingEnd_apply, star_trivial]
    ring

theorem laplaceLocationDQM_law (θ : Set.univ (α := E 1)) {b : ℝ} (hb : 0 < b) :
    volume.withDensity (fun x => ((laplaceLocationDQM b hb).density θ.val x : ℝ≥0∞)) =
      laplaceLocationLaw (θ.val 0) b := laplaceLocationDensity_law (θ.val 0) hb

theorem laplaceLocationDQM_score (θ : Set.univ (α := E 1)) {b : ℝ} (hb : 0 < b) :
    ((laplaceLocationDQM b hb).score θ).toFun =
      (laplaceLocationScore (θ.val 0) b hb).toFun := rfl

theorem laplaceLocationDQM_sqrt_contDiff {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 1 (laplaceLocationDQM b hb).sqrtDensityMap := by
  exact (laplaceLocationSqrtMap_contDiff hb).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- C1 in L1 for the actual density, obtained by the continuous bilinear square. -/
theorem laplaceLocationDQM_densityL1_contDiff {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 1 (laplaceLocationDQM b hb).densityL1Map := by
  exact (l2MultiplyL1 (μ := (volume : Measure ℝ))).isBoundedBilinearMap.contDiff.comp
    ((laplaceLocationDQM_sqrt_contDiff hb).prodMk (laplaceLocationDQM_sqrt_contDiff hb))

def laplaceLocationC1Model (b : ℝ) (hb : 0 < b) :
    C1DensityScoreModel (volume : Measure ℝ) (Set.univ : Set (E 1)) :=
  (laplaceLocationDQM b hb).toC1DensityScoreModel
    (laplaceLocationDQM_densityL1_contDiff hb).contDiffOn

/-- Fisher information of the DQM package is the actual constant sign-score matrix. -/
theorem laplaceLocationDQM_fisher (θ : Set.univ (α := E 1)) {b : ℝ} (hb : 0 < b) :
    operatorMatrix 1 (fisherInformation ((laplaceLocationDQM b hb).score θ)) =
      b⁻¹^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have he : fisherInformation ((laplaceLocationDQM b hb).score θ) =
      fisherInformation (laplaceLocationScore (θ.val 0) b hb) := by
    apply ContinuousLinearMap.ext
    intro h
    change (∫ x, ⟪(laplaceLocationScore (θ.val 0) b hb).toFun x,h⟫ •
      (laplaceLocationScore (θ.val 0) b hb).toFun x
      ∂volume.withDensity (fun x => (laplaceLocationDensity (θ.val 0) b hb x : ℝ≥0∞))) = _
    rw [laplaceLocationDensity_law (θ.val 0) hb]
    rfl
  rw [he, laplaceLocationScore_fisher (θ.val 0) hb]

theorem laplaceLocationDQM_fisher_posDef (θ : Set.univ (α := E 1)) {b : ℝ} (hb : 0 < b) :
    (operatorMatrix 1 (fisherInformation ((laplaceLocationDQM b hb).score θ))).PosDef := by
  rw [laplaceLocationDQM_fisher θ hb]
  exact Matrix.PosDef.one.smul (sq_pos_of_pos (inv_pos.mpr hb))

theorem laplaceLocationDQM_fisher_continuous {b : ℝ} (hb : 0 < b) :
    Continuous (fun θ : Set.univ (α := E 1) =>
      operatorMatrix 1 (fisherInformation ((laplaceLocationDQM b hb).score θ))) := by
  simp_rw [laplaceLocationDQM_fisher]
  exact continuous_const

/-- The canonical scalar coordinate retains identifiability of the actual law. -/
theorem laplaceLocationDQM_injOn {b : ℝ} (hb : 0 < b) : Set.InjOn
    (fun θ : E 1 => volume.withDensity
      (fun x => ((laplaceLocationDQM b hb).density θ x : ℝ≥0∞))) Set.univ := by
  intro θ _ t _ he
  have hlaw (v : E 1) : volume.withDensity
      (fun x => ((laplaceLocationDQM b hb).density v x : ℝ≥0∞)) =
        laplaceLocationLaw (v 0) b := laplaceLocationDensity_law _ hb
  simp only [hlaw] at he
  have hc := laplaceLocationLaw_injective hb he
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact hc

end FormalDP
