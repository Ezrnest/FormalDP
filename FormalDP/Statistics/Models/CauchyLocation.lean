import Mathlib.Probability.Distributions.Cauchy
import FormalDP.Statistics.Models.UnimodalLocation
import FormalDP.Statistics.DQM.Basic
import FormalDP.Statistics.Scores.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cauchy location model

The actual Mathlib Cauchy law, its location score, and its regularity at every
location for a fixed positive scale. The absolute score moment supplies the
Cauchy row of the manuscript's `tab:exact-constants`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace FormalDP
set_option maxHeartbeats 800000

private theorem cauchy_den_pos (x : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    0 < x ^ 2 + (γ : ℝ) ^ 2 := by positivity

/-- Location score in the original observation and scale units. -/
def cauchyLocationScoreValue (θ : ℝ) (γ : ℝ≥0) (x : ℝ) : ℝ :=
  2 * (x - θ) / ((x - θ) ^ 2 + (γ : ℝ) ^ 2)

theorem cauchyPDFReal_hasDerivAt_observation (θ x : ℝ) {γ : ℝ≥0}
    (hγ : 0 < (γ : ℝ)) :
    HasDerivAt (cauchyPDFReal θ γ)
      (-(cauchyPDFReal θ γ x * cauchyLocationScoreValue θ γ x)) x := by
  have hd := ((((hasDerivAt_id x).sub_const θ).pow 2).add_const
    ((γ : ℝ)^2)).inv (cauchy_den_pos (x-θ) hγ).ne'
  convert! hd.const_mul (Real.pi⁻¹ * (γ : ℝ)) using 1
  dsimp [cauchyPDFReal, cauchyLocationScoreValue]
  field_simp [(cauchy_den_pos (x-θ) hγ).ne']

theorem cauchyPDFReal_hasDerivAt_location (θ x : ℝ) {γ : ℝ≥0}
    (hγ : 0 < (γ : ℝ)) :
    HasDerivAt (fun t => cauchyPDFReal t γ x)
      (cauchyPDFReal θ γ x * cauchyLocationScoreValue θ γ x) θ := by
  have hd := ((((hasDerivAt_id θ).const_sub x).pow 2).add_const
    ((γ : ℝ)^2)).inv (cauchy_den_pos (x-θ) hγ).ne'
  convert! hd.const_mul (Real.pi⁻¹ * (γ : ℝ)) using 1
  dsimp [cauchyPDFReal, cauchyLocationScoreValue]
  field_simp [(cauchy_den_pos (x-θ) hγ).ne']

theorem cauchyPDFReal_contDiff (θ : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    ContDiff ℝ 1 (cauchyPDFReal θ γ) := by
  unfold cauchyPDFReal
  exact contDiff_const.mul (((contDiff_id.sub contDiff_const).pow 2).add
    contDiff_const |>.inv (fun x => (cauchy_den_pos (x-θ) hγ).ne'))

theorem cauchyPDFReal_tendsto_atTop {γ : ℝ≥0} (_hγ : 0 < (γ : ℝ)) :
    Tendsto (cauchyPDFReal 0 γ) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x^2 + (γ : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ (tendsto_pow_atTop (by decide : 2 ≠ 0))
  change Tendsto (fun x : ℝ => Real.pi⁻¹ * (γ : ℝ) * ((x-0)^2+(γ : ℝ)^2)⁻¹) atTop (𝓝 0)
  simpa using ht.inv_tendsto_atTop.const_mul (Real.pi⁻¹ * (γ : ℝ))

theorem cauchyPDFReal_tendsto_atBot {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    Tendsto (cauchyPDFReal 0 γ) atBot (𝓝 0) := by
  have ht := (cauchyPDFReal_tendsto_atTop hγ).comp tendsto_neg_atBot_atTop
  change Tendsto (fun x : ℝ => Real.pi⁻¹ * (γ : ℝ) * ((x-0)^2+(γ : ℝ)^2)⁻¹) atBot (𝓝 0)
  simpa [Function.comp_def, cauchyPDFReal] using ht

/-- The normalized Cauchy density satisfies the full unimodal location interface. -/
def cauchyUnimodalDensity (γ : ℝ≥0) (hγ : 0 < (γ : ℝ)) :
    UnimodalLocationDensity where
  density := cauchyPDFReal 0 γ
  nonneg x := (cauchyPDF_pos 0 (by exact_mod_cast hγ.ne') x).le
  integral_one := integral_cauchyPDFReal_eq_one 0 (by exact_mod_cast hγ.ne')
  locallyAC a b := (cauchyPDFReal_contDiff 0 hγ).contDiffOn.absolutelyContinuousOnInterval
  monotone_left := by
    intro x hx y hy hxy
    simp only [mem_Iic] at hx hy
    unfold cauchyPDFReal
    simp only [sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (inv_le_inv₀ (cauchy_den_pos x hγ) (cauchy_den_pos y hγ)).mpr
    nlinarith
  antitone_right := by
    intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    unfold cauchyPDFReal
    simp only [sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (inv_le_inv₀ (cauchy_den_pos y hγ) (cauchy_den_pos x hγ)).mpr
    nlinarith
  tail_left := cauchyPDFReal_tendsto_atBot hγ
  tail_right := cauchyPDFReal_tendsto_atTop hγ

theorem cauchyUnimodalDensity_law (θ : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    (cauchyUnimodalDensity γ hγ).law θ = cauchyMeasure θ γ := by
  rw [cauchyMeasure_of_scale_ne_zero θ (by exact_mod_cast hγ.ne')]
  change volume.withDensity (fun x => ENNReal.ofReal (cauchyPDFReal 0 γ (x-θ))) = _
  congr 1
  funext x
  simp only [cauchyPDF, cauchyPDFReal, sub_zero]

theorem cauchyUnimodalDensity_score (θ x : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    (cauchyUnimodalDensity γ hγ).score θ x = cauchyLocationScoreValue θ γ x := by
  unfold UnimodalLocationDensity.score
  change -deriv (cauchyPDFReal 0 γ) (x-θ) / cauchyPDFReal 0 γ (x-θ) = _
  rw [(cauchyPDFReal_hasDerivAt_observation 0 (x-θ) hγ).deriv, neg_neg,
    mul_div_cancel_left₀ _ (cauchyPDF_pos 0 (by exact_mod_cast hγ.ne') (x-θ)).ne']
  simp [cauchyLocationScoreValue]

theorem cauchyLocationScoreValue_abs_le (θ x : ℝ) {γ : ℝ≥0}
    (hγ : 0 < (γ : ℝ)) : |cauchyLocationScoreValue θ γ x| ≤ (γ : ℝ)⁻¹ := by
  rw [cauchyLocationScoreValue, abs_div, abs_of_pos (cauchy_den_pos (x-θ) hγ),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← one_div,
    div_le_div_iff₀ (cauchy_den_pos (x-θ) hγ) hγ]
  nlinarith [sq_nonneg (|x-θ| - (γ : ℝ)), sq_abs (x-θ)]

theorem cauchyLocationScoreValue_memLp (θ : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    MemLp (cauchyLocationScoreValue θ γ) 2 (cauchyMeasure θ γ) := by
  apply MemLp.of_bound (by
    apply Measurable.aestronglyMeasurable
    unfold cauchyLocationScoreValue
    fun_prop) (γ : ℝ)⁻¹
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact cauchyLocationScoreValue_abs_le θ x hγ

theorem cauchyLocationScoreValue_centered (θ : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    (∫ x, cauchyLocationScoreValue θ γ x ∂cauchyMeasure θ γ) = 0 := by
  simpa only [cauchyUnimodalDensity_law, cauchyUnimodalDensity_score] using
    (cauchyUnimodalDensity γ hγ).score_mean θ

/-- The actual absolute score moment, with no supplied integral certificate. -/
theorem cauchyLocationScoreValue_absMean (θ : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    (∫ x, |cauchyLocationScoreValue θ γ x| ∂cauchyMeasure θ γ) =
      2 / (Real.pi * (γ : ℝ)) := by
  have he := (cauchyUnimodalDensity γ hγ).score_abs_mean θ
  simp only [cauchyUnimodalDensity_law, cauchyUnimodalDensity_score] at he
  rw [he]
  dsimp [cauchyUnimodalDensity, cauchyPDFReal]
  field_simp
  ring

/-- The centered square-integrable score on the genuine Cauchy observation law. -/
def cauchyLocationScore (θ : ℝ) (γ : ℝ≥0) (hγ : 0 < (γ : ℝ)) :
    Score (cauchyMeasure θ γ) 1 where
  toFun x := cauchyLocationScoreValue θ γ x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := (cauchyLocationScoreValue_memLp θ hγ).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
  centered := by rw [integral_smul_const, cauchyLocationScoreValue_centered θ hγ, zero_smul]

theorem cauchyLocationScore_apply (θ x : ℝ) {γ : ℝ≥0} (hγ : 0 < (γ : ℝ)) :
    (cauchyLocationScore θ γ hγ).toFun x 0 = cauchyLocationScoreValue θ γ x := by
  simp [cauchyLocationScore, EuclideanSpace.basisFun_apply]



private theorem cauchyLocationPDF_pos (θ x : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    0 < cauchyPDFReal θ s x := cauchyPDF_pos θ (by exact_mod_cast hs.ne') x

private theorem cauchyLocationPDF_integral (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    (∫ x, cauchyPDFReal θ s x) = 1 :=
  integral_cauchyPDFReal_eq_one θ (by exact_mod_cast hs.ne')

/-- Nonnegative density for the fixed Lebesgue-reference interfaces. -/
def cauchyLocationDensity (θ : ℝ) (s : ℝ≥0) (hs : 0 < (s : ℝ)) (x : ℝ) : ℝ≥0 :=
  ⟨cauchyPDFReal θ s x, (cauchyLocationPDF_pos θ x hs).le⟩

theorem cauchyLocationDensity_law (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    volume.withDensity (fun x => (cauchyLocationDensity θ s hs x : ℝ≥0∞)) =
      cauchyMeasure θ s := by
  rw [cauchyMeasure_of_scale_ne_zero θ (by exact_mod_cast hs.ne')]
  congr 1
  funext x
  exact ENNReal.ofReal_coe_nnreal.symm

theorem cauchyLocation_sqrt_mul_memLp (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ))
    {f : ℝ → ℝ} (hf : Measurable f) (hLp : MemLp f 2 (cauchyMeasure θ s)) :
    MemLp (fun x => Real.sqrt (cauchyPDFReal θ s x)*f x) 2 volume := by
  have hm : Measurable (cauchyLocationDensity θ s hs) := by
    unfold cauchyLocationDensity cauchyPDFReal
    fun_prop
  apply (memLp_two_iff_integrable_sq (by
    apply Measurable.aestronglyMeasurable
    unfold cauchyPDFReal
    fun_prop)).mpr
  have hi : Integrable (fun x => f x^2)
      (volume.withDensity (fun x => (cauchyLocationDensity θ s hs x : ℝ≥0∞))) := by
    rw [cauchyLocationDensity_law θ hs]
    exact hLp.integrable_sq
  have hh := (integrable_withDensity_iff_integrable_smul hm).mp hi
  convert! hh using 1
  funext x
  simp only [mul_pow, Real.sq_sqrt (cauchyLocationPDF_pos θ x hs).le,
    NNReal.smul_def, smul_eq_mul]
  rfl

theorem cauchyLocationSqrtPDF_memLp (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    MemLp (fun x => Real.sqrt (cauchyPDFReal θ s x)) 2 volume := by
  simpa only [mul_one] using cauchyLocation_sqrt_mul_memLp θ hs measurable_const (memLp_const (1 : ℝ))

theorem cauchyLocationSqrtTangent_memLp (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    MemLp (fun x => (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*
      cauchyLocationScoreValue θ s x) 2 volume := by
  have hm : Measurable (cauchyLocationScoreValue θ s) := by
    unfold cauchyLocationScoreValue
    fun_prop
  simpa only [mul_assoc] using (cauchyLocation_sqrt_mul_memLp θ hs hm
    (cauchyLocationScoreValue_memLp θ hs)).const_mul (1/2 : ℝ)

/-- The pointwise square-root derivative is exactly the half-score tangent. -/
theorem cauchyLocationSqrtPDF_hasDerivAt (θ x : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    HasDerivAt (fun t => Real.sqrt (cauchyPDFReal t s x))
      ((1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x) θ := by
  have hp := cauchyLocationPDF_pos θ x hs
  have hh := (cauchyPDFReal_hasDerivAt_location θ x hs).sqrt hp.ne'
  change HasDerivAt _ ((cauchyPDFReal θ s x*cauchyLocationScoreValue θ s x)/
    (2*Real.sqrt (cauchyPDFReal θ s x))) θ at hh
  convert! hh using 1
  have hsq := Real.sq_sqrt hp.le
  have hz := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  nlinarith only [congrArg (fun y : ℝ => y*cauchyLocationScoreValue θ s x) hsq]

def cauchyLocationSqrtMap (s : ℝ≥0) (hs : 0 < (s : ℝ)) (θ : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (cauchyLocationSqrtPDF_memLp θ hs).toLp _

theorem cauchyLocationSqrtMap_coe (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    cauchyLocationSqrtMap s hs θ =ᵐ[volume] fun x => Real.sqrt (cauchyPDFReal θ s x) :=
  (cauchyLocationSqrtPDF_memLp θ hs).coeFn_toLp

def cauchyLocationSqrtTangentMap (θ : ℝ) (s : ℝ≥0) (hs : 0 < (s : ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  (cauchyLocationSqrtTangent_memLp θ hs).toLp _

theorem cauchyLocationSqrtTangentMap_coe (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    cauchyLocationSqrtTangentMap θ s hs =ᵐ[volume] fun x =>
      (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x :=
  (cauchyLocationSqrtTangent_memLp θ hs).coeFn_toLp

theorem cauchyLocationSqrtPDF_integral_sq (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    (∫ x, Real.sqrt (cauchyPDFReal θ s x)^2) = 1 := by
  simp_rw [Real.sq_sqrt (cauchyLocationPDF_pos θ _ hs).le]
  exact cauchyLocationPDF_integral θ hs




/-- Nearby Cauchy densities are dominated by a fixed integrable Cauchy density. -/
theorem cauchyLocationPDF_local_bound (θ R : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    Integrable (fun x => 2*(1+R^2/(s : ℝ)^2)*cauchyPDFReal θ s x) ∧
    ∀ t, |t-θ| ≤ R → ∀ x,
      cauchyPDFReal t s x ≤ 2*(1+R^2/(s : ℝ)^2)*cauchyPDFReal θ s x := by
  refine ⟨integrable_cauchyPDFReal θ |>.const_mul _, ?_⟩
  intro t ht x
  have hs2 : 0 < (s : ℝ)^2 := sq_pos_of_pos hs
  have hdt := cauchy_den_pos (x-t) hs
  have hdθ := cauchy_den_pos (x-θ) hs
  have hr : 0 ≤ R := (abs_nonneg _).trans ht
  have ht2 : (t-θ)^2 ≤ R^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hr).mpr ht
  have hshift : (x-θ)^2 ≤ 2*(x-t)^2+2*R^2 := by
    nlinarith [sq_nonneg ((x-t)-(t-θ))]
  have hden : ((x-θ)^2+(s : ℝ)^2)*(s : ℝ)^2 ≤
      2*((s : ℝ)^2+R^2)*((x-t)^2+(s : ℝ)^2) := by
    nlinarith [mul_nonneg (sq_nonneg (x-t)) (sq_nonneg R),
      mul_le_mul_of_nonneg_right hshift hs2.le, sq_nonneg ((s : ℝ)^2)]
  have hb : (x-θ)^2+(s : ℝ)^2 ≤
      2*(1+R^2/(s : ℝ)^2)*((x-t)^2+(s : ℝ)^2) := by
    apply (mul_le_mul_iff_left₀ hs2).mp
    calc
      _ = ((x-θ)^2+(s : ℝ)^2)*(s : ℝ)^2 := by ring
      _ ≤ 2*((s : ℝ)^2+R^2)*((x-t)^2+(s : ℝ)^2) := hden
      _ = _ := by field_simp [hs.ne']
  unfold cauchyPDFReal
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc,
    div_le_div_iff₀ hdt hdθ]
  nlinarith [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ Real.pi⁻¹*(s : ℝ) from by positivity)]

/-- The squared half-score tangent has a locally uniform integrable bound. -/
theorem cauchyLocationSqrtTangent_local_bound (θ R : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    Integrable (fun x => (1+R^2/(s : ℝ)^2)*cauchyPDFReal θ s x/(2*(s : ℝ)^2)) ∧
    ∀ t, |t-θ| ≤ R → ∀ x,
      ((1/2 : ℝ)*Real.sqrt (cauchyPDFReal t s x)*cauchyLocationScoreValue t s x)^2 ≤
        (1+R^2/(s : ℝ)^2)*cauchyPDFReal θ s x/(2*(s : ℝ)^2) := by
  refine ⟨(integrable_cauchyPDFReal θ |>.const_mul _).div_const _, ?_⟩
  intro t ht x
  have hb := cauchyLocationScoreValue_abs_le t x hs
  have hb2 := (sq_le_sq₀ (abs_nonneg _) (inv_nonneg.mpr hs.le)).mpr hb
  rw [sq_abs] at hb2
  have hp := cauchyLocationPDF_pos t x hs
  have hd := (cauchyLocationPDF_local_bound θ R hs).2 t ht x
  rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
  calc
    _ ≤ (1/2 : ℝ)^2*cauchyPDFReal t s x*((s : ℝ)⁻¹)^2 :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ ≤ (1/2 : ℝ)^2*(2*(1+R^2/(s : ℝ)^2)*cauchyPDFReal θ s x)*((s : ℝ)⁻¹)^2 := by
      gcongr
    _ = _ := by ring

/-- The mean value theorem supplies one bound for all small nonzero difference quotients. -/
theorem cauchyLocationSqrtPDF_slope_bound (θ x h : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ))
    (hh : |h| ≤ 1) (hne : h ≠ 0) :
    |(Real.sqrt (cauchyPDFReal (θ+h) s x)-Real.sqrt (cauchyPDFReal θ s x))/h| ≤
      Real.sqrt ((1+1/(s : ℝ)^2)*cauchyPDFReal θ s x/(2*(s : ℝ)^2)) := by
  let C := (1+1/(s : ℝ)^2)*cauchyPDFReal θ s x/(2*(s : ℝ)^2)
  have hb (t : ℝ) (ht : t ∈ Set.Icc (θ-1) (θ+1)) :
      ‖(1/2 : ℝ)*Real.sqrt (cauchyPDFReal t s x)*cauchyLocationScoreValue t s x‖ ≤ Real.sqrt C := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    simpa only [one_pow] using (cauchyLocationSqrtTangent_local_bound θ 1 hs).2 t (by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) x
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Set.Icc (θ-1) (θ+1)) => (cauchyLocationSqrtPDF_hasDerivAt t x hs).hasDerivWithinAt)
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
theorem cauchyLocationSqrtPDF_slope_error_bound (θ x h : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ))
    (hh : |h| ≤ 1) (hne : h ≠ 0) :
    ((Real.sqrt (cauchyPDFReal (θ+h) s x)-Real.sqrt (cauchyPDFReal θ s x))/h-
      (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x)^2 ≤
      4*((1+1/(s : ℝ)^2)*cauchyPDFReal θ s x/(2*(s : ℝ)^2)) := by
  have hq := cauchyLocationSqrtPDF_slope_bound θ x h hs hh hne
  have hq2 := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hq
  have hC : 0 ≤ (1+1/(s : ℝ)^2)*cauchyPDFReal θ s x/(2*(s : ℝ)^2) := by
    have hp := (cauchyLocationPDF_pos θ x hs).le
    positivity
  rw [sq_abs, Real.sq_sqrt hC] at hq2
  have ht := (cauchyLocationSqrtTangent_local_bound θ 1 hs).2 θ (by simp) x
  simp only [one_pow] at ht
  nlinarith [sq_nonneg ((Real.sqrt (cauchyPDFReal (θ+h) s x)-Real.sqrt (cauchyPDFReal θ s x))/h+
    (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x)]

/-- L2 convergence of the actual square-root difference quotient. -/
theorem cauchyLocationSqrtPDF_slope_error_tendsto (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    Tendsto (fun h : ℝ => ∫ x,
      ((Real.sqrt (cauchyPDFReal (θ+h) s x)-Real.sqrt (cauchyPDFReal θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x)^2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hm (h : ℝ) : AEStronglyMeasurable (fun x =>
      ((Real.sqrt (cauchyPDFReal (θ+h) s x)-Real.sqrt (cauchyPDFReal θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x)^2) volume := by
    apply Measurable.aestronglyMeasurable
    unfold cauchyPDFReal cauchyLocationScoreValue
    fun_prop
  have hi := (cauchyLocationSqrtTangent_local_bound θ 1 hs).1.const_mul 4
  simp only [one_pow] at hi
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 := by
    have hh : ∀ᶠ h : ℝ in 𝓝 0, h ∈ Metric.ball 0 1 := Metric.ball_mem_nhds (0 : ℝ) (ε := 1) (by norm_num)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with h hh
    exact (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh : |h| < 1).le
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂volume,
      ‖((Real.sqrt (cauchyPDFReal (θ+h) s x)-Real.sqrt (cauchyPDFReal θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x)^2‖ ≤
          4*((1+1/(s : ℝ)^2)*cauchyPDFReal θ s x/(2*(s : ℝ)^2)) := by
    filter_upwards [hsmall, self_mem_nhdsWithin] with h hh hn
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact cauchyLocationSqrtPDF_slope_error_bound θ x h hs hh hn
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun h : ℝ =>
      ((Real.sqrt (cauchyPDFReal (θ+h) s x)-Real.sqrt (cauchyPDFReal θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x)^2)
      (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall fun x => by
      have hh := ((cauchyLocationSqrtPDF_hasDerivAt θ x hs).tendsto_slope_zero.sub_const
        ((1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x)).pow 2
      simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hh
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simpa only [integral_zero] using hh

/-- Actual L2 differentiation of the Cauchy square-root density family. -/
theorem cauchyLocationSqrtMap_hasDerivAt (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    HasDerivAt (cauchyLocationSqrtMap s hs) (cauchyLocationSqrtTangentMap θ s hs) θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have he (h : ℝ) : ‖h⁻¹ • (cauchyLocationSqrtMap s hs (θ+h)-cauchyLocationSqrtMap s hs θ)-
      cauchyLocationSqrtTangentMap θ s hs‖^2 = ∫ x,
      ((Real.sqrt (cauchyPDFReal (θ+h) s x)-Real.sqrt (cauchyPDFReal θ s x))/h-
        (1/2 : ℝ)*Real.sqrt (cauchyPDFReal θ s x)*cauchyLocationScoreValue θ s x)^2 := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (cauchyLocationSqrtMap s hs (θ+h)-cauchyLocationSqrtMap s hs θ))
        (cauchyLocationSqrtTangentMap θ s hs),
      Lp.coeFn_smul h⁻¹ (cauchyLocationSqrtMap s hs (θ+h)-cauchyLocationSqrtMap s hs θ),
      Lp.coeFn_sub (cauchyLocationSqrtMap s hs (θ+h)) (cauchyLocationSqrtMap s hs θ),
      cauchyLocationSqrtMap_coe (θ+h) hs, cauchyLocationSqrtMap_coe θ hs,
      cauchyLocationSqrtTangentMap_coe θ hs] with x h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3, h4, h5, h6]
    ring
  have hh := cauchyLocationSqrtPDF_slope_error_tendsto θ hs
  simp_rw [← he] at hh
  have hn := hh.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn

/-- The actual L2 derivative is continuous on the whole parameter line. -/
theorem cauchyLocationSqrtTangentMap_continuous {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    Continuous (fun θ => cauchyLocationSqrtTangentMap θ s hs) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  let T := fun t x : ℝ => (1/2 : ℝ)*Real.sqrt (cauchyPDFReal t s x)*cauchyLocationScoreValue t s x
  let C := fun x => (1+1/(s : ℝ)^2)*cauchyPDFReal θ s x/(2*(s : ℝ)^2)
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => (T t x-T θ x)^2) volume := by
    apply Measurable.aestronglyMeasurable
    dsimp [T]
    unfold cauchyPDFReal cauchyLocationScoreValue
    fun_prop
  have hi : Integrable (fun x => 4*C x) := by
    simpa only [one_pow] using (cauchyLocationSqrtTangent_local_bound θ 1 hs).1.const_mul 4
  have hnear : ∀ᶠ t : ℝ in 𝓝 θ, |t-θ| ≤ 1 := by
    have hh : ∀ᶠ t : ℝ in 𝓝 θ, t ∈ Metric.ball θ 1 := Metric.ball_mem_nhds θ (ε := 1) (by norm_num)
    filter_upwards [hh] with t ht
    exact (by simpa only [Metric.mem_ball, Real.dist_eq] using ht : |t-θ| < 1).le
  have hbound : ∀ᶠ t in 𝓝 θ, ∀ᵐ x ∂volume, ‖(T t x-T θ x)^2‖ ≤ 4*C x := by
    filter_upwards [hnear] with t ht
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := (cauchyLocationSqrtTangent_local_bound θ 1 hs).2 t ht x
      have h2 := (cauchyLocationSqrtTangent_local_bound θ 1 hs).2 θ (by simp) x
      simp only [one_pow] at h1 h2
      change T t x^2 ≤ C x at h1
      change T θ x^2 ≤ C x at h2
      nlinarith [sq_nonneg (T t x+T θ x)]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun t => (T t x-T θ x)^2) (𝓝 θ) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall fun x => by
      have hroot : ContinuousAt (fun t => Real.sqrt (cauchyPDFReal t s x)) θ := by
        unfold cauchyPDFReal
        fun_prop (disch := exact (cauchy_den_pos (x-θ) hs).ne')
      have hc : ContinuousAt (fun t => T t x) θ :=
        (continuousAt_const.mul hroot).mul (by
          unfold cauchyLocationScoreValue
          fun_prop (disch := exact (cauchy_den_pos (x-θ) hs).ne'))
      simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using (hc.tendsto.sub_const (T θ x)).pow 2
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simp only [integral_zero] at hh
  have he (t : ℝ) : ‖cauchyLocationSqrtTangentMap t s hs-cauchyLocationSqrtTangentMap θ s hs‖^2 =
      ∫ x, (T t x-T θ x)^2 := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cauchyLocationSqrtTangentMap t s hs) (cauchyLocationSqrtTangentMap θ s hs),
      cauchyLocationSqrtTangentMap_coe t hs, cauchyLocationSqrtTangentMap_coe θ hs] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, h3]
  simp_rw [← he] at hh
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt

/-- Continuous differentiability in the fixed-reference L2 space. -/
theorem cauchyLocationSqrtMap_contDiff {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    ContDiff ℝ 1 (cauchyLocationSqrtMap s hs) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun θ => (1 : ℝ →L[ℝ] ℝ).smulRight (cauchyLocationSqrtTangentMap θ s hs), ?_, ?_⟩
  · apply continuous_clm_apply.mpr
    intro v
    change Continuous (fun θ => v • cauchyLocationSqrtTangentMap θ s hs)
    exact continuous_const.fun_smul (cauchyLocationSqrtTangentMap_continuous hs)
  · intro θ
    exact (cauchyLocationSqrtMap_hasDerivAt θ hs).hasFDerivAt

/-- The actual-law score transported to the Lebesgue density interface. -/
def cauchyLocationDensityScore (θ : ℝ) (s : ℝ≥0) (hs : 0 < (s : ℝ)) :
    Score (volume.withDensity (fun x => (cauchyLocationDensity θ s hs x : ℝ≥0∞))) 1 where
  toFun := (cauchyLocationScore θ s hs).toFun
  memLp := by rw [cauchyLocationDensity_law θ hs]; exact (cauchyLocationScore θ s hs).memLp
  centered := by rw [cauchyLocationDensity_law θ hs]; exact (cauchyLocationScore θ s hs).centered

/-- Full dominated DQM for every location at fixed positive scale. -/
def cauchyLocationDQM (s : ℝ≥0) (hs : 0 < (s : ℝ)) :
    DQMDensityModel (volume : Measure ℝ) (Set.univ : Set (E 1)) where
  open_domain := isOpen_univ
  density θ := cauchyLocationDensity (θ 0) s hs
  measurable_density θ := by
    apply Measurable.aemeasurable
    apply measurable_coe_nnreal_real_iff.mp
    change Measurable (cauchyPDFReal (θ.val 0) s)
    unfold cauchyPDFReal
    fun_prop
  probability θ := by
    rw [cauchyLocationDensity_law (θ.val 0) hs]
    infer_instance
  score θ := cauchyLocationDensityScore (θ.val 0) s hs
  sqrtDensityMap θ := cauchyLocationSqrtMap s hs (θ 0)
  sqrtDensityMap_eq θ := cauchyLocationSqrtMap_coe (θ.val 0) hs
  derivative θ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
    (cauchyLocationSqrtTangentMap (θ.val 0) s hs)
  dqm θ := by
    have hp : HasFDerivAt (fun x : E 1 => x 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) θ.val :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    convert! (cauchyLocationSqrtMap_hasDerivAt (θ.val 0) hs).hasFDerivAt.comp θ.val hp using 1
  derivative_eq θ h := by
    change (h 0 • cauchyLocationSqrtTangentMap (θ.val 0) s hs) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (h 0) (cauchyLocationSqrtTangentMap (θ.val 0) s hs),
      cauchyLocationSqrtTangentMap_coe (θ.val 0) hs] with x hx ht
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ht]
    change _ = (1/2 : ℝ)*⟪(cauchyLocationScore (θ.val 0) s hs).toFun x,h⟫*
      Real.sqrt (cauchyPDFReal (θ.val 0) s x)
    simp only [cauchyLocationScore, inner_smul_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply, starRingEnd_apply, star_trivial]
    ring

theorem cauchyLocationDQM_law (θ : Set.univ (α := E 1)) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    volume.withDensity (fun x => ((cauchyLocationDQM s hs).density θ.val x : ℝ≥0∞)) =
      cauchyMeasure (θ.val 0) s := cauchyLocationDensity_law (θ.val 0) hs

theorem cauchyLocationDQM_score (θ : Set.univ (α := E 1)) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    ((cauchyLocationDQM s hs).score θ).toFun =
      (cauchyLocationScore (θ.val 0) s hs).toFun := rfl

theorem cauchyLocationDQM_sqrt_contDiff {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    ContDiff ℝ 1 (cauchyLocationDQM s hs).sqrtDensityMap := by
  exact (cauchyLocationSqrtMap_contDiff hs).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- C1 in L1 for the actual density, obtained by the continuous bilinear square. -/
theorem cauchyLocationDQM_densityL1_contDiff {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    ContDiff ℝ 1 (cauchyLocationDQM s hs).densityL1Map := by
  exact (l2MultiplyL1 (μ := (volume : Measure ℝ))).isBoundedBilinearMap.contDiff.comp
    ((cauchyLocationDQM_sqrt_contDiff hs).prodMk (cauchyLocationDQM_sqrt_contDiff hs))

def cauchyLocationC1Model (s : ℝ≥0) (hs : 0 < (s : ℝ)) :
    C1DensityScoreModel (volume : Measure ℝ) (Set.univ : Set (E 1)) :=
  (cauchyLocationDQM s hs).toC1DensityScoreModel
    (cauchyLocationDQM_densityL1_contDiff hs).contDiffOn



/-- The score is the derivative of the genuine log density. -/
theorem cauchyLocation_logDensity_hasDerivAt (θ x : ℝ) {s : ℝ≥0}
    (hs : 0 < (s : ℝ)) :
    HasDerivAt (fun t => Real.log (cauchyPDFReal t s x))
      (cauchyLocationScoreValue θ s x) θ := by
  convert! (cauchyPDFReal_hasDerivAt_location θ x hs).log
    (cauchyLocationPDF_pos θ x hs).ne' using 1
  field_simp [(cauchyLocationPDF_pos θ x hs).ne']

/-- Strictly positive Fisher information follows from the nonzero absolute
score moment; no observation mean or variance is assumed. -/
theorem cauchyLocationScoreValue_secondMoment_pos (θ : ℝ) {s : ℝ≥0}
    (hs : 0 < (s : ℝ)) :
    0 < ∫ x, (cauchyLocationScoreValue θ s x)^2 ∂cauchyMeasure θ s := by
  have hb := sq_integral_le_integral_sq (cauchyLocationScoreValue_memLp θ hs).norm
  simp only [Real.norm_eq_abs, sq_abs, cauchyLocationScoreValue_absMean θ hs] at hb
  exact (sq_pos_of_pos (by positivity : 0 < 2/(Real.pi*(s : ℝ)))).trans_le hb

/-- Fisher matrix expressed by the actual score second moment. -/
theorem cauchyLocationScore_fisher (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    operatorMatrix 1 (fisherInformation (cauchyLocationScore θ s hs)) =
      (∫ x, (cauchyLocationScoreValue θ s x)^2 ∂cauchyMeasure θ s) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [operatorMatrix_apply, fisherInformation_quadratic]
  simp only [cauchyLocationScore, inner_smul_left, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, conj_trivial, PiLp.single_apply, if_true,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]

theorem cauchyLocationScore_fisher_posDef (θ : ℝ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) :
    (operatorMatrix 1 (fisherInformation (cauchyLocationScore θ s hs))).PosDef := by
  rw [cauchyLocationScore_fisher θ hs]
  exact Matrix.PosDef.one.smul (cauchyLocationScoreValue_secondMoment_pos θ hs)

theorem cauchyLocationDQM_fisher (θ : Set.univ (α := E 1)) {s : ℝ≥0}
    (hs : 0 < (s : ℝ)) :
    fisherInformation ((cauchyLocationDQM s hs).score θ) =
      fisherInformation (cauchyLocationScore (θ.val 0) s hs) := by
  apply ContinuousLinearMap.ext
  intro h
  change (∫ x, ⟪(cauchyLocationScore (θ.val 0) s hs).toFun x,h⟫ •
    (cauchyLocationScore (θ.val 0) s hs).toFun x
    ∂volume.withDensity (fun x => (cauchyLocationDensity (θ.val 0) s hs x : ℝ≥0∞))) = _
  rw [cauchyLocationDensity_law (θ.val 0) hs]
  rfl

theorem cauchyLocationDQM_fisher_posDef (θ : Set.univ (α := E 1)) {s : ℝ≥0}
    (hs : 0 < (s : ℝ)) :
    (operatorMatrix 1 (fisherInformation ((cauchyLocationDQM s hs).score θ))).PosDef := by
  rw [cauchyLocationDQM_fisher θ hs]
  exact cauchyLocationScore_fisher_posDef (θ.val 0) hs

end FormalDP
