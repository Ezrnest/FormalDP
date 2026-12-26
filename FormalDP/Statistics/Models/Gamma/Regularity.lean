import FormalDP.Statistics.Models.Gamma
import FormalDP.Analysis.L2Differentiation
import FormalDP.Statistics.DQM.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regularity of known-shape Gamma models

The logarithmic rate coordinate makes the parameter domain global while
preserving the actual Gamma probability law. A fixed Gamma density times a
quadratic polynomial dominates the squared square-root derivative locally,
including all shapes below one. Positive rate, scale and mean coordinates
are obtained by differentiating their actual logarithmic rate maps.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP

/-- Nonnegative reference density, totalized without changing the Gamma law. -/
def gammaNNRealDensity (a r x : ℝ) : ℝ≥0 := (gammaPDFReal a r x).toNNReal

theorem gammaNNRealDensity_law (a r : ℝ) :
    volume.withDensity (fun x => (gammaNNRealDensity a r x : ℝ≥0∞)) = gammaMeasure a r := rfl

theorem gammaNNRealDensity_coe {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    (gammaNNRealDensity a r x : ℝ) = gammaPDFReal a r x :=
  Real.coe_toNNReal _ (gammaPDFReal_nonneg ha hr x)

/-- Transfer from the observation law to the fixed Lebesgue L² space. -/
theorem gamma_sqrt_mul_memLp {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : Measurable f) (hLp : MemLp f 2 (gammaMeasure a r)) :
    MemLp (fun x => Real.sqrt (gammaPDFReal a r x)*f x) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by
    exact (((measurable_gammaPDFReal a r).sqrt).mul hf).aestronglyMeasurable)).mpr
  have hh := (gamma_integrable_density_iff ha hr _).mp hLp.integrable_sq
  convert! hh using 1
  funext x
  rw [mul_pow, Real.sq_sqrt (gammaPDFReal_nonneg ha hr x)]

theorem gammaSqrtPDF_memLp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MemLp (fun x => Real.sqrt (gammaPDFReal a r x)) 2 volume := by
  letI := isProbabilityMeasure_gammaMeasure ha hr
  simpa only [mul_one] using gamma_sqrt_mul_memLp ha hr measurable_const (memLp_const (1 : ℝ))

def gammaLogRateTangent (a t x : ℝ) : ℝ :=
  (1/2 : ℝ)*Real.sqrt (gammaPDFReal a (Real.exp t) x)*(a-Real.exp t*x)

theorem gammaLogRateTangent_memLp {a : ℝ} (ha : 0 < a) (t : ℝ) :
    MemLp (gammaLogRateTangent a t) 2 volume := by
  letI := isProbabilityMeasure_gammaMeasure ha (Real.exp_pos t)
  have hi : MemLp (fun x : ℝ => a-Real.exp t*x) 2 (gammaMeasure a (Real.exp t)) :=
    (memLp_const a).sub ((gamma_memLp_two ha (Real.exp_pos t)).const_mul (Real.exp t))
  have hh := (gamma_sqrt_mul_memLp ha (Real.exp_pos t) (by fun_prop) hi).const_mul (1/2 : ℝ)
  refine MemLp.ae_eq ?_ hh
  exact Eventually.of_forall fun x => by dsimp [gammaLogRateTangent]; ring

/-- Zero observations may be discarded on a single parameter-independent null set. -/
theorem gammaLogRateSqrtPDF_hasDerivAt {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0)
    (t : ℝ) : HasDerivAt (fun u => Real.sqrt (gammaPDFReal a (Real.exp u) x))
      (gammaLogRateTangent a t x) t := by
  by_cases hxp : 0 < x
  · have hp := gammaPDFReal_pos ha (Real.exp_pos t) hxp
    have hh := ((gammaPDFReal_hasDerivAt_rate ha (Real.exp_pos t) x).comp t
      (Real.hasDerivAt_exp t)).sqrt hp.ne'
    convert! hh using 1
    dsimp [gammaLogRateTangent, gammaRateScoreValue]
    have hsq := Real.sq_sqrt hp.le
    have hz := (Real.sqrt_pos.mpr hp).ne'
    field_simp
    nlinarith only [congrArg (fun z : ℝ => z*(a-Real.exp t*x)) hsq]
  · have hn : ¬0 ≤ x := not_le.mpr (lt_of_le_of_ne (le_of_not_gt hxp) hx)
    simpa only [gammaPDFReal, ite_eq_right hn, Real.sqrt_zero, gammaLogRateTangent, mul_zero,
      zero_mul] using hasDerivAt_const t (0 : ℝ)

theorem gammaLogRateTangent_continuous {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Continuous (fun t => gammaLogRateTangent a t x) := by
  have hc : Continuous (fun t => gammaPDFReal a (Real.exp t) x) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((gammaPDFReal_hasDerivAt_rate ha (Real.exp_pos t) x).comp t
      (Real.hasDerivAt_exp t)).continuousAt
  exact (continuous_const.mul hc.sqrt).mul (continuous_const.sub (Real.continuous_exp.mul continuous_const))

/-- A positive interval of rates has a single Gamma density envelope. -/
theorem gammaPDFReal_le_of_rate_bounds {a l r u : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hlr : l ≤ r) (hru : r ≤ u) (x : ℝ) :
    gammaPDFReal a r x ≤ (u^a/l^a)*gammaPDFReal a l x := by
  have hr : 0 < r := hl.trans_le hlr
  have hu : 0 < u := hr.trans_le hru
  by_cases hx : 0 ≤ x
  · have hp := Real.rpow_le_rpow hr.le hru ha.le
    have he : Real.exp (-(r*x)) ≤ Real.exp (-(l*x)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hprod := mul_le_mul
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (Real.Gamma_pos_of_pos ha).le)
        (Real.rpow_nonneg hx (a-1))) he (Real.exp_pos _).le
      (mul_nonneg (div_nonneg (Real.rpow_nonneg hu.le _) (Real.Gamma_pos_of_pos ha).le)
        (Real.rpow_nonneg hx (a-1)))
    simp only [gammaPDFReal, ite_eq_left hx]
    calc
      _ ≤ u^a/Real.Gamma a*x^(a-1)*Real.exp (-(l*x)) := hprod
      _ = _ := by field_simp [(Real.rpow_pos_of_pos hl a).ne']
  · simp [gammaPDFReal, hx]

/-- Polynomial density envelopes are integrable under every positive Gamma shape. -/
theorem gamma_quadratic_density_integrable {a l u C : ℝ} (ha : 0 < a) (hl : 0 < l) :
    Integrable (fun x => C*gammaPDFReal a l x*(a^2+u^2*x^2)) := by
  have hi := (gamma_integrable_density_iff ha hl _).mp (gamma_integrable_sq ha hl)
  have hh := (((gammaPDFReal_integrable ha hl).const_mul (a^2)).add (hi.const_mul (u^2))).const_mul C
  exact hh.congr (Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)

/-- The squared half-score tangent has a local integrable envelope. -/
theorem gammaLogRateTangent_local_bound {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∃ C : ℝ → ℝ, Integrable C ∧
      ∀ u, |u-t| ≤ 1 → ∀ x, (gammaLogRateTangent a u x)^2 ≤ C x := by
  let l := Real.exp (t-1)
  let v := Real.exp (t+1)
  let c := v^a/l^a
  refine ⟨fun x => c*gammaPDFReal a l x*(a^2+v^2*x^2),
    gamma_quadratic_density_integrable ha (Real.exp_pos _), ?_⟩
  intro u hu x
  have hlr : l ≤ Real.exp u := Real.exp_le_exp.mpr (by rw [abs_le] at hu; linarith [hu.1])
  have hrv : Real.exp u ≤ v := Real.exp_le_exp.mpr (by rw [abs_le] at hu; linarith [hu.2])
  have hp := gammaPDFReal_le_of_rate_bounds ha (Real.exp_pos (t-1)) hlr hrv x
  have hr2 : (Real.exp u)^2 ≤ v^2 := pow_le_pow_left₀ (Real.exp_pos _).le hrv 2
  have hsq : (a-Real.exp u*x)^2 ≤ 4*(a^2+v^2*x^2) := by
    have hh := mul_le_mul_of_nonneg_right hr2 (sq_nonneg x)
    nlinarith [sq_nonneg (a+Real.exp u*x), sq_nonneg a, sq_nonneg (v*x)]
  have hp0 := gammaPDFReal_nonneg ha (Real.exp_pos u) x
  unfold gammaLogRateTangent
  rw [mul_pow, mul_pow, Real.sq_sqrt hp0]
  calc
    _ ≤ gammaPDFReal a (Real.exp u) x*(a^2+v^2*x^2) := by nlinarith
    _ ≤ c*gammaPDFReal a l x*(a^2+v^2*x^2) :=
      mul_le_mul_of_nonneg_right hp (by positivity)

/-- The actual square-root density is a C¹ L² curve in log-rate coordinates. -/
def gammaLogRateSqrtCurve (a : ℝ) (ha : 0 < a) : DominatedL2Curve (volume : Measure ℝ) where
  value t x := Real.sqrt (gammaPDFReal a (Real.exp t) x)
  tangent := gammaLogRateTangent a
  value_memLp t := gammaSqrtPDF_memLp ha (Real.exp_pos t)
  tangent_memLp t := gammaLogRateTangent_memLp ha t
  hasDeriv := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    exact gammaLogRateSqrtPDF_hasDerivAt ha hx
  tangent_continuous := Eventually.of_forall (gammaLogRateTangent_continuous ha)
  local_bound t := by
    obtain ⟨C, hi, hb⟩ := gammaLogRateTangent_local_bound ha t
    exact ⟨1, zero_lt_one, C, hi, Eventually.of_forall (fun x u hu => hb u hu x)⟩

theorem gammaLogRateSqrtMap_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 1 (gammaLogRateSqrtCurve a ha).toLp := (gammaLogRateSqrtCurve a ha).contDiff


/-- Smooth rate coordinates on the original positive parameter domain. -/
structure GammaRateChart where
  rate : ℝ → ℝ
  logRate : ℝ → ℝ
  slope : ℝ → ℝ
  rate_eq : ∀ t, 0 < t → Real.exp (logRate t) = rate t
  hasDeriv : ∀ t, 0 < t → HasDerivAt logRate (slope t) t
  contDiff : ContDiffOn ℝ 1 logRate (Ioi 0)

theorem GammaRateChart.rate_pos (P : GammaRateChart) {t : ℝ} (ht : 0 < t) :
    0 < P.rate t := by rw [← P.rate_eq t ht]; exact Real.exp_pos _

def gammaPositiveDomain : Set (E 1) := {θ | 0 < θ 0}

theorem gammaPositiveDomain_isOpen : IsOpen gammaPositiveDomain :=
  isOpen_lt continuous_const (by fun_prop)

/-- The chain-rule score, still under the actual Gamma law. -/
def gammaChartScoreValue (P : GammaRateChart) (a t x : ℝ) : ℝ :=
  P.slope t*(a-P.rate t*x)

theorem gammaChartScoreValue_memLp (P : GammaRateChart) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    MemLp (gammaChartScoreValue P a t) 2 (gammaMeasure a (P.rate t)) := by
  letI := isProbabilityMeasure_gammaMeasure ha (P.rate_pos ht)
  exact ((memLp_const a).sub ((gamma_memLp_two ha (P.rate_pos ht)).const_mul (P.rate t))).const_mul (P.slope t)

theorem gammaChartScoreValue_centered (P : GammaRateChart) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    (∫ x, gammaChartScoreValue P a t x ∂gammaMeasure a (P.rate t)) = 0 := by
  letI := isProbabilityMeasure_gammaMeasure ha (P.rate_pos ht)
  simp only [gammaChartScoreValue]
  rw [integral_const_mul,
    integral_sub (integrable_const _) ((gamma_integrable_id ha (P.rate_pos ht)).const_mul (P.rate t)),
    integral_const_mul, gamma_integral_id ha (P.rate_pos ht)]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp [(P.rate_pos ht).ne']
  ring

def gammaChartDensityScore (P : GammaRateChart) (a : ℝ) (ha : 0 < a)
    (θ : gammaPositiveDomain) :
    Score (volume.withDensity (fun x => (gammaNNRealDensity a (P.rate (θ.val 0)) x : ℝ≥0∞))) 1 where
  toFun x := gammaChartScoreValue P a (θ.val 0) x • EuclideanSpace.basisFun (Fin 1) ℝ 0
  memLp := by
    rw [gammaNNRealDensity_law]
    exact (gammaChartScoreValue_memLp P ha θ.property).continuousLinearMap_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 1) ℝ 0))
  centered := by
    rw [gammaNNRealDensity_law, integral_smul_const, gammaChartScoreValue_centered P ha θ.property, zero_smul]

/-- Actual positive-domain Gamma DQM, for a proved logarithmic rate chart. -/
def gammaChartDQM (P : GammaRateChart) (a : ℝ) (ha : 0 < a) :
    DQMDensityModel (volume : Measure ℝ) gammaPositiveDomain where
  open_domain := gammaPositiveDomain_isOpen
  density θ := gammaNNRealDensity a (P.rate (θ 0))
  measurable_density θ := by
    exact ((measurable_gammaPDFReal a (P.rate (θ.val 0))).real_toNNReal).aemeasurable
  probability θ := by
    rw [gammaNNRealDensity_law]
    exact isProbabilityMeasure_gammaMeasure ha (P.rate_pos θ.property)
  score := gammaChartDensityScore P a ha
  sqrtDensityMap θ := (gammaLogRateSqrtCurve a ha).toLp (P.logRate (θ 0))
  sqrtDensityMap_eq θ := by
    have hh := (gammaLogRateSqrtCurve a ha).toLp_coe (P.logRate (θ.val 0))
    simpa only [gammaLogRateSqrtCurve, P.rate_eq _ θ.property,
      gammaNNRealDensity_coe ha (P.rate_pos θ.property)] using hh
  derivative θ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
    (P.slope (θ.val 0) • (gammaLogRateSqrtCurve a ha).tangentMap (P.logRate (θ.val 0)))
  dqm θ := by
    have hp := (P.hasDeriv (θ.val 0) θ.property).comp_hasFDerivAt θ.val
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    convert! ((gammaLogRateSqrtCurve a ha).hasDerivAt (P.logRate (θ.val 0))).hasFDerivAt.comp θ.val hp using 1
    apply ContinuousLinearMap.ext
    intro h
    change h 0 • (P.slope (θ.val 0) • (gammaLogRateSqrtCurve a ha).tangentMap (P.logRate (θ.val 0))) =
      (P.slope (θ.val 0)*h 0) • (gammaLogRateSqrtCurve a ha).tangentMap (P.logRate (θ.val 0))
    rw [smul_smul, mul_comm]
  derivative_eq θ h := by
    change (h 0 • (P.slope (θ.val 0) • (gammaLogRateSqrtCurve a ha).tangentMap
      (P.logRate (θ.val 0)))) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_smul (h 0) (P.slope (θ.val 0) •
        (gammaLogRateSqrtCurve a ha).tangentMap (P.logRate (θ.val 0))),
      Lp.coeFn_smul (P.slope (θ.val 0)) ((gammaLogRateSqrtCurve a ha).tangentMap (P.logRate (θ.val 0))),
      (gammaLogRateSqrtCurve a ha).tangentMap_coe (P.logRate (θ.val 0))] with x h1 h2 h3
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h3]
    simp only [gammaLogRateSqrtCurve, gammaLogRateTangent, P.rate_eq _ θ.property,
      gammaChartDensityScore, gammaChartScoreValue, inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply,
      starRingEnd_apply, star_trivial, gammaNNRealDensity_coe ha (P.rate_pos θ.property)]
    ring

theorem gammaChartDQM_law (P : GammaRateChart) {a : ℝ} (ha : 0 < a) (θ : E 1) :
    volume.withDensity (fun x => ((gammaChartDQM P a ha).density θ x : ℝ≥0∞)) =
      gammaMeasure a (P.rate (θ 0)) := gammaNNRealDensity_law _ _

theorem gammaChartDQM_sqrt_contDiff (P : GammaRateChart) {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (gammaChartDQM P a ha).sqrtDensityMap gammaPositiveDomain := by
  change ContDiffOn ℝ 1 (fun θ : E 1 => (gammaLogRateSqrtCurve a ha).toLp (P.logRate (θ 0))) _
  have hp : ContDiffOn ℝ 1 (fun θ : E 1 => P.logRate (θ 0)) gammaPositiveDomain :=
    P.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffOn (fun _ h => h)
  exact (gammaLogRateSqrtMap_contDiff ha).comp_contDiffOn hp

set_option maxHeartbeats 800000 in
theorem gammaChartDQM_densityL1_contDiff (P : GammaRateChart) {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (gammaChartDQM P a ha).densityL1Map gammaPositiveDomain := by
  exact (l2MultiplyL1 (μ := (volume : Measure ℝ))).isBoundedBilinearMap.contDiff.comp_contDiffOn
    ((gammaChartDQM_sqrt_contDiff P ha).prodMk (gammaChartDQM_sqrt_contDiff P ha))

/-- Identity rate, reciprocal scale, and reciprocal mean are the original coordinates. -/
def gammaRateChart : GammaRateChart where
  rate := id
  logRate := Real.log
  slope := Inv.inv
  rate_eq _ ht := Real.exp_log ht
  hasDeriv _ ht := Real.hasDerivAt_log ht.ne'
  contDiff := contDiffOn_id.log (fun _ ht => ne_of_gt ht)

def gammaScaleChart : GammaRateChart where
  rate := Inv.inv
  logRate t := -Real.log t
  slope t := -t⁻¹
  rate_eq t ht := by rw [Real.exp_neg, Real.exp_log ht]
  hasDeriv t ht := (Real.hasDerivAt_log ht.ne').neg
  contDiff := (contDiffOn_id.log (fun _ ht => ne_of_gt ht)).neg

def gammaMeanChart (a : ℝ) (ha : 0 < a) : GammaRateChart where
  rate t := a/t
  logRate t := Real.log a-Real.log t
  slope t := -t⁻¹
  rate_eq t ht := by rw [Real.exp_sub, Real.exp_log ha, Real.exp_log ht]
  hasDeriv t ht := by simpa only [zero_sub] using (Real.hasDerivAt_log ht.ne').const_sub (Real.log a)
  contDiff := contDiffOn_const.sub (contDiffOn_id.log (fun _ ht => ne_of_gt ht))

def gammaRateDQM (a : ℝ) (ha : 0 < a) : DQMDensityModel (volume : Measure ℝ) gammaPositiveDomain :=
  gammaChartDQM gammaRateChart a ha

def gammaScaleDQM (a : ℝ) (ha : 0 < a) : DQMDensityModel (volume : Measure ℝ) gammaPositiveDomain :=
  gammaChartDQM gammaScaleChart a ha

def gammaMeanDQM (a : ℝ) (ha : 0 < a) : DQMDensityModel (volume : Measure ℝ) gammaPositiveDomain :=
  gammaChartDQM (gammaMeanChart a ha) a ha


theorem gammaRateDQM_law {a : ℝ} (ha : 0 < a) (θ : E 1) :
    volume.withDensity (fun x => ((gammaRateDQM a ha).density θ x : ℝ≥0∞)) =
      gammaMeasure a (θ 0) := gammaChartDQM_law _ ha θ

theorem gammaScaleDQM_law {a : ℝ} (ha : 0 < a) (θ : E 1) :
    volume.withDensity (fun x => ((gammaScaleDQM a ha).density θ x : ℝ≥0∞)) =
      gammaMeasure a (θ 0)⁻¹ := gammaChartDQM_law _ ha θ

theorem gammaMeanDQM_law {a : ℝ} (ha : 0 < a) (θ : E 1) :
    volume.withDensity (fun x => ((gammaMeanDQM a ha).density θ x : ℝ≥0∞)) =
      gammaMeasure a (a/(θ 0)) := gammaChartDQM_law _ ha θ

theorem gammaRateDQM_score {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    ((gammaRateDQM a ha).score θ).toFun = (gammaRateScore a (θ.val 0) ha θ.property).toFun := by
  funext x
  change ((θ.val 0)⁻¹*(a-(θ.val 0)*x)) • _ = (a/(θ.val 0)-x) • _
  congr 1
  field_simp [ne_of_gt (show 0 < θ.val 0 from θ.property)]

theorem gammaScaleDQM_score {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    ((gammaScaleDQM a ha).score θ).toFun = (gammaScaleScore a (θ.val 0) ha θ.property).toFun := by
  funext x
  change (-(θ.val 0)⁻¹*(a-(θ.val 0)⁻¹*x)) • _ = ((x-a*(θ.val 0))/(θ.val 0)^2) • _
  congr 1
  field_simp [ne_of_gt (show 0 < θ.val 0 from θ.property)]
  ring

theorem gammaMeanDQM_score {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    ((gammaMeanDQM a ha).score θ).toFun = (gammaMeanScore a (θ.val 0) ha θ.property).toFun := by
  funext x
  change (-(θ.val 0)⁻¹*(a-(a/(θ.val 0))*x)) • _ = (a*(x-(θ.val 0))/(θ.val 0)^2) • _
  congr 1
  field_simp [ne_of_gt (show 0 < θ.val 0 from θ.property)]
  ring

theorem gammaRateDQM_densityL1_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (gammaRateDQM a ha).densityL1Map gammaPositiveDomain :=
  gammaChartDQM_densityL1_contDiff _ ha

theorem gammaScaleDQM_densityL1_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (gammaScaleDQM a ha).densityL1Map gammaPositiveDomain :=
  gammaChartDQM_densityL1_contDiff _ ha

theorem gammaMeanDQM_densityL1_contDiff {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (gammaMeanDQM a ha).densityL1Map gammaPositiveDomain :=
  gammaChartDQM_densityL1_contDiff _ ha

private theorem gamma_fisher_transport {μ ν : Measure ℝ} (s : Score μ 1) (t : Score ν 1)
    (hμ : μ = ν) (hf : s.toFun = t.toFun) : fisherInformation s = fisherInformation t := by
  subst ν
  exact fisherInformation_congr_ae s t (Eventually.of_forall (fun x => congrFun hf x))

theorem gammaRateDQM_fisher {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    operatorMatrix 1 (fisherInformation ((gammaRateDQM a ha).score θ)) =
      (a/(θ.val 0)^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [gamma_fisher_transport _ _ (gammaRateDQM_law ha θ.val) (gammaRateDQM_score ha θ),
    gammaRateScore_fisher ha θ.property]

theorem gammaScaleDQM_fisher {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    operatorMatrix 1 (fisherInformation ((gammaScaleDQM a ha).score θ)) =
      (a/(θ.val 0)^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [gamma_fisher_transport _ _ (gammaScaleDQM_law ha θ.val) (gammaScaleDQM_score ha θ),
    gammaScaleScore_fisher ha θ.property]

theorem gammaMeanDQM_fisher {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    operatorMatrix 1 (fisherInformation ((gammaMeanDQM a ha).score θ)) =
      (a/(θ.val 0)^2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [gamma_fisher_transport _ _ (gammaMeanDQM_law ha θ.val) (gammaMeanDQM_score ha θ),
    gammaMeanScore_fisher ha θ.property]

theorem gammaRateDQM_fisher_posDef {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    (operatorMatrix 1 (fisherInformation ((gammaRateDQM a ha).score θ))).PosDef := by
  rw [gammaRateDQM_fisher ha θ]
  exact Matrix.PosDef.one.smul (div_pos ha (sq_pos_of_pos θ.property))

theorem gammaScaleDQM_fisher_posDef {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    (operatorMatrix 1 (fisherInformation ((gammaScaleDQM a ha).score θ))).PosDef := by
  rw [gammaScaleDQM_fisher ha θ]
  exact Matrix.PosDef.one.smul (div_pos ha (sq_pos_of_pos θ.property))

theorem gammaMeanDQM_fisher_posDef {a : ℝ} (ha : 0 < a) (θ : gammaPositiveDomain) :
    (operatorMatrix 1 (fisherInformation ((gammaMeanDQM a ha).score θ))).PosDef := by
  rw [gammaMeanDQM_fisher ha θ]
  exact Matrix.PosDef.one.smul (div_pos ha (sq_pos_of_pos θ.property))

end FormalDP
