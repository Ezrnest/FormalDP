import FormalDP.Probability.RadialLaplace
import FormalDP.Statistics.Scores.Spherical
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import FormalDP.Analysis.Lp
import FormalDP.Statistics.DQM.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Asymptotics.Lemmas
/-!
# Radial Laplace location score

The actual centered L² spatial-sign score on the radial Laplace location law,
its spherical distribution, fixed radius and Fisher information. Pointwise
log-density, density and square-root density derivatives are proved away from
the null location point. A uniform integrable envelope controls arbitrary
vector increments across the moving cusp, proving full L² differentiation
and dominated DQM. A second local envelope gives continuity of the L²
derivative and L¹-C¹ regularity. Fisher information is positive definite
and continuous, and the actual location family is identifiable.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology NNReal ENNReal
noncomputable section
namespace FormalDP
variable {p : ℕ}

/-- Spatial-sign score, with value zero at the location. -/
def radialLaplaceScoreValue (b : ℝ) (θ x : E p) : E p := b⁻¹ • unitDirection (x-θ)

theorem radialLaplaceScoreValue_measurable (b : ℝ) (θ : E p) :
    Measurable (radialLaplaceScoreValue b θ) :=
  (unitDirection_measurable.comp (measurable_id.sub measurable_const)).const_smul b⁻¹

theorem radialLaplaceScoreValue_identDistrib (b : ℝ) (θ : E p) (G : E p ≃ₗᵢ[ℝ] E p) :
    IdentDistrib (radialLaplaceScoreValue b θ) (fun x => G (radialLaplaceScoreValue b θ x))
      (radialLaplaceLocationLaw b θ) (radialLaplaceLocationLaw b θ) := by
  have hU := radialLaplaceLocationLaw_centered_hasLaw b θ
  have hd : IdentDistrib (fun x : E p => x-θ) (fun x => G (x-θ))
      (radialLaplaceLocationLaw b θ) (radialLaplaceLocationLaw b θ) := by
    refine ⟨hU.aemeasurable, G.continuous.measurable.comp_aemeasurable hU.aemeasurable, ?_⟩
    change _ = (radialLaplaceLocationLaw b θ).map (G ∘ (fun x => x-θ))
    rw [← AEMeasurable.map_map_of_aemeasurable G.continuous.measurable.aemeasurable hU.aemeasurable,
      hU.map_eq, radialLaplaceLaw_map_isometry]
  change IdentDistrib (fun x => b⁻¹ • unitDirection (x-θ))
    (fun x => G (b⁻¹ • unitDirection (x-θ))) _ _
  simpa only [Function.comp_def, Pi.smul_apply, unitDirection_isometry, map_smul] using
    hd.comp (unitDirection_measurable.const_smul b⁻¹)

theorem radialLaplaceScoreValue_memLp (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    MemLp (radialLaplaceScoreValue b θ) 2 (radialLaplaceLocationLaw b θ) := by
  letI := radialLaplaceLocationLaw_probability hp hb θ
  apply MemLp.of_bound (radialLaplaceScoreValue_measurable b θ).aestronglyMeasurable b⁻¹
  apply Eventually.of_forall
  intro x
  simpa [radialLaplaceScoreValue, norm_smul, abs_of_pos hb] using
    mul_le_mul_of_nonneg_left (unitDirection_norm_le (x-θ)) (inv_pos.mpr hb).le

theorem radialLaplaceScoreValue_centered (b : ℝ) (θ : E p) :
    (∫ x, radialLaplaceScoreValue b θ x ∂radialLaplaceLocationLaw b θ) = 0 := by
  have hh := (radialLaplaceScoreValue_identDistrib b θ (LinearIsometryEquiv.neg ℝ)).integral_eq
  change (∫ x, radialLaplaceScoreValue b θ x ∂radialLaplaceLocationLaw b θ) =
    ∫ x, -radialLaplaceScoreValue b θ x ∂radialLaplaceLocationLaw b θ at hh
  rw [integral_neg] at hh
  have hz : (2 : ℝ) • (∫ x, radialLaplaceScoreValue b θ x ∂radialLaplaceLocationLaw b θ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hh
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Centered L² score of the radial Laplace location density. -/
def radialLaplaceScore (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    Score (radialLaplaceLocationLaw b θ) p where
  toFun := radialLaplaceScoreValue b θ
  memLp := radialLaplaceScoreValue_memLp hp hb θ
  centered := radialLaplaceScoreValue_centered b θ

theorem radialLaplaceScore_isSpherical (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    (radialLaplaceScore hp hb θ).IsSpherical :=
  fun G => radialLaplaceScoreValue_identDistrib b θ G

theorem radialLaplaceScore_norm (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    ∀ᵐ x ∂radialLaplaceLocationLaw b θ, ‖(radialLaplaceScore hp hb θ).toFun x‖ = b⁻¹ := by
  filter_upwards [radialLaplaceLocationLaw_unitDirection_norm hp b θ] with x hx
  simp [radialLaplaceScore, radialLaplaceScoreValue, norm_smul, hx, abs_of_pos hb]

theorem radialLaplaceScore_fisherInformation (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    fisherInformation (radialLaplaceScore hp hb θ) = ((p : ℝ)*b^2)⁻¹ •
      ContinuousLinearMap.id ℝ (E p) := by
  letI := radialLaplaceLocationLaw_probability hp hb θ
  rw [(radialLaplaceScore_isSpherical hp hb θ).fisher_eq_scalar hp]
  have he : (∫ x, ‖(radialLaplaceScore hp hb θ).toFun x‖^2 ∂radialLaplaceLocationLaw b θ) = (b⁻¹)^2 := by
    calc
      _ = ∫ _ : E p, (b⁻¹)^2 ∂radialLaplaceLocationLaw b θ :=
        integral_congr_ae ((radialLaplaceScore_norm hp hb θ).mono fun x hx => congrArg (fun r : ℝ => r^2) hx)
      _ = _ := by simp
  rw [he]
  congr 1
  simp [div_eq_mul_inv, mul_comm, mul_inv_rev]
theorem radialLaplacePDF_log (hp : 0 < p) {b : ℝ} (hb : 0 < b) (x : E p) :
    Real.log (radialLaplacePDF p b x) =
      -‖x‖/b - Real.log (∫ y : E p, radialLaplaceWeight b y) := by
  change Real.log (Real.exp (-‖x‖/b) / _) = _
  rw [Real.log_div (Real.exp_pos _).ne' (radialLaplaceWeight_integral_pos hp hb).ne', Real.log_exp]

theorem radialLaplace_logDensity_hasFDerivAt (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ x : E p) (hx : x ≠ θ) :
    HasFDerivAt (fun t : E p => Real.log (radialLaplacePDF p b (x-t)))
      (innerSL ℝ (radialLaplaceScoreValue b θ x)) θ := by
  have hn (z : E p) (hz : z ≠ 0) :
      HasFDerivAt (fun v : E p => ‖v‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
    have hh := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    have he : (1 / (2 * Real.sqrt (‖z‖^2))) • (2 • innerSL ℝ z) =
        ‖z‖⁻¹ • innerSL ℝ z := by
      rw [Real.sqrt_sq (norm_nonneg z)]
      ext v
      simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
      ring
    rw [he] at hh
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using hh
  have hsub : HasFDerivAt (fun t : E p => x-t) (-ContinuousLinearMap.id ℝ (E p)) θ := by
    convert! (hasFDerivAt_const x θ (𝕜 := ℝ)).sub (hasFDerivAt_id θ) using 1
    simp
  have h := (((hn (x-θ) (sub_ne_zero.mpr hx)).comp θ hsub).const_smul (-b⁻¹)).sub_const
    (Real.log (∫ y : E p, radialLaplaceWeight b y))
  simp_rw [radialLaplacePDF_log hp hb]
  convert! h using 1
  · funext t
    simp [div_eq_mul_inv, mul_comm]
  · ext v
    simp [radialLaplaceScoreValue, unitDirection]
theorem radialLaplace_density_hasFDerivAt (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ x : E p) (hx : x ≠ θ) :
    HasFDerivAt (fun t : E p => radialLaplacePDF p b (x-t))
      (radialLaplacePDF p b (x-θ) • innerSL ℝ (radialLaplaceScoreValue b θ x)) θ := by
  have h := (radialLaplace_logDensity_hasFDerivAt hp hb θ x hx).exp
  simpa only [Real.exp_log (radialLaplacePDF_pos hp hb _)] using h

theorem radialLaplace_sqrtDensity_hasFDerivAt (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ x : E p) (hx : x ≠ θ) :
    HasFDerivAt (fun t : E p => Real.sqrt (radialLaplacePDF p b (x-t)))
      ((Real.sqrt (radialLaplacePDF p b (x-θ))/2) • innerSL ℝ (radialLaplaceScoreValue b θ x)) θ := by
  have h := (radialLaplace_density_hasFDerivAt hp hb θ x hx).sqrt
    (radialLaplacePDF_pos hp hb _).ne'
  have hr := Real.sqrt_pos.mpr (radialLaplacePDF_pos hp hb (x-θ))
  have hsq := Real.sq_sqrt (radialLaplacePDF_pos hp hb (x-θ)).le
  have he : (1 / (2 * Real.sqrt (radialLaplacePDF p b (x-θ)))) * radialLaplacePDF p b (x-θ) =
      Real.sqrt (radialLaplacePDF p b (x-θ))/2 := by
    field_simp
    nlinarith
  simpa only [smul_smul, he] using h

theorem radialLaplaceLocationPDF_integrable (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    Integrable (fun x => radialLaplacePDF p b (x-θ)) :=
  (radialLaplacePDF_integrable hp hb).comp_sub_right θ

theorem radialLaplaceSqrtPDF_memLp (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    MemLp (fun x => Real.sqrt (radialLaplacePDF p b (x-θ))) 2 volume := by
  apply (memLp_two_iff_integrable_sq (((radialLaplacePDF_continuous p b).comp (continuous_id.fun_sub continuous_const)).sqrt.measurable.aestronglyMeasurable)).mpr
  simpa only [Function.comp_def, id_eq, Real.sq_sqrt (radialLaplacePDF_pos hp hb _).le] using
    radialLaplaceLocationPDF_integrable hp hb θ

theorem radialLaplaceSqrtPDF_eq_exp (b : ℝ) (θ x : E p) :
    Real.sqrt (radialLaplacePDF p b (x-θ)) =
      Real.exp (-‖x-θ‖/(2*b)) / Real.sqrt (∫ y : E p, radialLaplaceWeight b y) := by
  unfold radialLaplacePDF radialLaplaceWeight
  rw [Real.sqrt_div (by positivity), ← Real.exp_half]
  congr 2
  ring

/-- Uniform quotient bound for all vector increments, including cusp crossings. -/
theorem radialLaplaceSqrtPDF_slope_bound {b : ℝ} (hb : 0 < b)
    (θ x h : E p) (hh : ‖h‖ ≤ 2*b) (hne : h ≠ 0) :
    |(Real.sqrt (radialLaplacePDF p b (x-(θ+h))) - Real.sqrt (radialLaplacePDF p b (x-θ)))/‖h‖| ≤
      Real.sqrt (radialLaplacePDF p b (x-θ))/b := by
  let d := (‖x-θ‖-‖x-(θ+h)‖)/(2*b)
  have hd : |d| ≤ ‖h‖/(2*b) := by
    dsimp [d]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*b)]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2*b)).mpr
    have ht := abs_norm_sub_norm_le (x-θ) (x-(θ+h))
    have he : (x-θ)-(x-(θ+h)) = h := by abel
    rwa [he] at ht
  have hd1 : |d| ≤ 1 := hd.trans ((div_le_one (by positivity)).mpr hh)
  have he : Real.sqrt (radialLaplacePDF p b (x-(θ+h))) =
      Real.exp d * Real.sqrt (radialLaplacePDF p b (x-θ)) := by
    simp_rw [radialLaplaceSqrtPDF_eq_exp]
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    dsimp [d]
    ring
  rw [he, ← sub_one_mul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_norm]
  apply (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr
  have ht := mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_le hd1).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))) (Real.sqrt_nonneg (radialLaplacePDF p b (x-θ)))
  convert! ht using 1
  ring

/-- Pointwise half-score tangent in a vector direction. -/
def radialLaplaceSqrtTangent (b : ℝ) (θ h x : E p) : ℝ :=
  (Real.sqrt (radialLaplacePDF p b (x-θ))/2) * ⟪radialLaplaceScoreValue b θ x, h⟫

theorem radialLaplaceSqrtTangent_bound {b : ℝ} (hb : 0 < b) (θ h x : E p) :
    |radialLaplaceSqrtTangent b θ h x| ≤
      (Real.sqrt (radialLaplacePDF p b (x-θ))/(2*b))*‖h‖ := by
  have hs : ‖radialLaplaceScoreValue b θ x‖ ≤ b⁻¹ := by
    simpa [radialLaplaceScoreValue, norm_smul, abs_of_pos hb] using
      mul_le_mul_of_nonneg_left (unitDirection_norm_le (x-θ)) (inv_pos.mpr hb).le
  have hi := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg h))
  unfold radialLaplaceSqrtTangent
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)

theorem radialLaplaceSqrtPDF_error_bound (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ x h : E p) (hh : ‖h‖ ≤ 2*b) (hne : h ≠ 0) :
    ((Real.sqrt (radialLaplacePDF p b (x-(θ+h))) - Real.sqrt (radialLaplacePDF p b (x-θ)) -
      radialLaplaceSqrtTangent b θ h x)/‖h‖)^2 ≤ 4*radialLaplacePDF p b (x-θ)/b^2 := by
  have hq := radialLaplaceSqrtPDF_slope_bound hb θ x h hh hne
  have ht : |radialLaplaceSqrtTangent b θ h x / ‖h‖| ≤
      Real.sqrt (radialLaplacePDF p b (x-θ))/(2*b) := by
    rw [abs_div, abs_norm]
    exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr (radialLaplaceSqrtTangent_bound hb θ h x)
  have hab : |(Real.sqrt (radialLaplacePDF p b (x-(θ+h))) - Real.sqrt (radialLaplacePDF p b (x-θ)) -
      radialLaplaceSqrtTangent b θ h x)/‖h‖| ≤ 2*Real.sqrt (radialLaplacePDF p b (x-θ))/b := by
    rw [sub_div]
    refine (abs_sub _ _).trans ?_
    have hp0 := Real.sqrt_nonneg (radialLaplacePDF p b (x-θ))
    calc
      _ ≤ Real.sqrt (radialLaplacePDF p b (x-θ))/b + Real.sqrt (radialLaplacePDF p b (x-θ))/(2*b) := add_le_add hq ht
      _ ≤ _ := by
        have he : Real.sqrt (radialLaplacePDF p b (x-θ))/(2*b) = (Real.sqrt (radialLaplacePDF p b (x-θ))/b)/2 := by ring
        rw [he]
        have he2 : 2*Real.sqrt (radialLaplacePDF p b (x-θ))/b = 2*(Real.sqrt (radialLaplacePDF p b (x-θ))/b) := by ring
        rw [he2]
        linarith [div_nonneg hp0 hb.le]
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hab
  simpa only [sq_abs, div_pow, mul_pow, Real.sq_sqrt (radialLaplacePDF_pos hp hb _).le,
    show (2:ℝ)^2=4 by norm_num] using hs
/-- Squared normalized remainder tends to zero in integral over all vector increments. -/
theorem radialLaplaceSqrtPDF_error_tendsto (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    Tendsto (fun h : E p => ∫ x,
      ((Real.sqrt (radialLaplacePDF p b (x-(θ+h))) - Real.sqrt (radialLaplacePDF p b (x-θ)) -
        radialLaplaceSqrtTangent b θ h x)/‖h‖)^2) (𝓝 0) (𝓝 0) := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hm (h : E p) : AEStronglyMeasurable (fun x =>
      ((Real.sqrt (radialLaplacePDF p b (x-(θ+h))) - Real.sqrt (radialLaplacePDF p b (x-θ)) -
        radialLaplaceSqrtTangent b θ h x)/‖h‖)^2) volume := by
    have hpdf (t : E p) : Measurable (fun x : E p => radialLaplacePDF p b (x-t)) :=
      (radialLaplacePDF_continuous p b).measurable.comp (measurable_id.sub measurable_const)
    have hs := radialLaplaceScoreValue_measurable b θ
    have hin : Measurable (fun x => ⟪radialLaplaceScoreValue b θ x, h⟫) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using (innerSL ℝ h).continuous.measurable.comp hs
    have ht : Measurable (radialLaplaceSqrtTangent b θ h) :=
      ((hpdf θ).sqrt.div_const 2).mul hin
    exact (((((hpdf (θ+h)).sqrt.sub (hpdf θ).sqrt).sub ht).div_const ‖h‖).pow_const 2).aestronglyMeasurable
  have hi : Integrable (fun x => 4*radialLaplacePDF p b (x-θ)/b^2) :=
    ((radialLaplaceLocationPDF_integrable hp hb θ).const_mul 4).div_const _
  have hsmall : ∀ᶠ h : E p in 𝓝 0, ‖h‖ ≤ 2*b := by
    filter_upwards [Metric.ball_mem_nhds (0 : E p) (by positivity : 0 < 2*b)] with h hh
    exact (by simpa using hh : ‖h‖ < 2*b).le
  have hbound : ∀ᶠ h : E p in 𝓝 0, ∀ᵐ x ∂volume,
      ‖((Real.sqrt (radialLaplacePDF p b (x-(θ+h))) - Real.sqrt (radialLaplacePDF p b (x-θ)) -
        radialLaplaceSqrtTangent b θ h x)/‖h‖)^2‖ ≤ 4*radialLaplacePDF p b (x-θ)/b^2 := by
    filter_upwards [hsmall] with h hh
    apply Eventually.of_forall
    intro x
    by_cases hn : h = 0
    · simp only [hn, norm_zero, div_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), norm_zero]
      have := radialLaplacePDF_pos hp hb (x-θ)
      positivity
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact radialLaplaceSqrtPDF_error_bound hp hb θ x h hh hn
  have hlim : ∀ᵐ x ∂(volume : Measure (E p)), Tendsto (fun h : E p =>
      ((Real.sqrt (radialLaplacePDF p b (x-(θ+h))) - Real.sqrt (radialLaplacePDF p b (x-θ)) -
        radialLaplaceSqrtTangent b θ h x)/‖h‖)^2) (𝓝 0) (𝓝 (0 : ℝ)) := by
    have hn : ∀ᵐ x ∂(volume : Measure (E p)), x ≠ θ := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    have hl := (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (radialLaplace_sqrtDensity_hasFDerivAt hp hb θ x hx)).norm_right.tendsto_div_nhds_zero.pow 2
    simpa [radialLaplaceSqrtTangent] using hl
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simpa only [integral_zero] using hh
theorem radialLaplaceSqrtTangent_memLp (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ h : E p) :
    MemLp (radialLaplaceSqrtTangent b θ h) 2 volume := by
  have hs := radialLaplaceScoreValue_measurable b θ
  have hin : Measurable (fun x => ⟪radialLaplaceScoreValue b θ x, h⟫) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using (innerSL ℝ h).continuous.measurable.comp hs
  have ht : Measurable (radialLaplaceSqrtTangent b θ h) :=
    ((((radialLaplacePDF_continuous p b).measurable.comp (measurable_id.sub measurable_const)).sqrt).div_const 2).mul hin
  apply ((radialLaplaceSqrtPDF_memLp hp hb θ).const_mul (‖h‖/(2*b))).mono' ht.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  simpa only [Real.norm_eq_abs, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using radialLaplaceSqrtTangent_bound hb θ h x

/-- Square-root density as an actual element of the fixed reference L² space. -/
def radialLaplaceSqrtMap (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) : Lp ℝ 2 (volume : Measure (E p)) :=
  (radialLaplaceSqrtPDF_memLp hp hb θ).toLp _

theorem radialLaplaceSqrtMap_coe (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    radialLaplaceSqrtMap hp hb θ =ᵐ[volume] fun x => Real.sqrt (radialLaplacePDF p b (x-θ)) :=
  (radialLaplaceSqrtPDF_memLp hp hb θ).coeFn_toLp

/-- The linear half-score tangent map into the fixed reference L² space. -/
def radialLaplaceSqrtDerivative (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    E p →L[ℝ] Lp ℝ 2 ((volume : Measure (E p))) :=
  LinearMap.toContinuousLinearMap {
    toFun h := (radialLaplaceSqrtTangent_memLp hp hb θ h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(radialLaplaceSqrtTangent_memLp hp hb θ (h+k)).coeFn_toLp,
        (radialLaplaceSqrtTangent_memLp hp hb θ h).coeFn_toLp,
        (radialLaplaceSqrtTangent_memLp hp hb θ k).coeFn_toLp,
        Lp.coeFn_add ((radialLaplaceSqrtTangent_memLp hp hb θ h).toLp _)
          ((radialLaplaceSqrtTangent_memLp hp hb θ k).toLp _)] with x hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk]
      simp only [radialLaplaceSqrtTangent, inner_add_right, mul_add]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(radialLaplaceSqrtTangent_memLp hp hb θ (c • h)).coeFn_toLp,
        (radialLaplaceSqrtTangent_memLp hp hb θ h).coeFn_toLp,
        Lp.coeFn_smul c ((radialLaplaceSqrtTangent_memLp hp hb θ h).toLp _)] with x hch hh hsmul
      simp only [Pi.smul_apply] at hsmul
      simp only [RingHom.id_apply]
      rw [hsmul, hch, hh]
      simp only [radialLaplaceSqrtTangent, inner_smul_right, smul_eq_mul]
      ring }

theorem radialLaplaceSqrtDerivative_coe (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) (h : E p) :
    radialLaplaceSqrtDerivative hp hb θ h =ᵐ[(volume : Measure (E p))]
      radialLaplaceSqrtTangent b θ h :=
  (radialLaplaceSqrtTangent_memLp hp hb θ h).coeFn_toLp

/-- Full Fréchet differentiation in L², with no fixed-direction restriction. -/
theorem radialLaplaceSqrtMap_hasFDerivAt (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    HasFDerivAt (radialLaplaceSqrtMap hp hb) (radialLaplaceSqrtDerivative hp hb θ) θ := by
  rw [hasFDerivAt_iff_integral_squared_remainder]
  have he (h : E p) : (∫ x, (radialLaplaceSqrtMap hp hb (θ+h) x - radialLaplaceSqrtMap hp hb θ x -
      radialLaplaceSqrtDerivative hp hb θ h x)^2) =
      ∫ x, (Real.sqrt (radialLaplacePDF p b (x-(θ+h))) - Real.sqrt (radialLaplacePDF p b (x-θ)) -
        radialLaplaceSqrtTangent b θ h x)^2 := by
    apply integral_congr_ae
    filter_upwards [radialLaplaceSqrtMap_coe hp hb (θ+h), radialLaplaceSqrtMap_coe hp hb θ,
      radialLaplaceSqrtDerivative_coe hp hb θ h] with x hx hy hz
    rw [hx, hy, hz]
  simp_rw [he]
  apply Asymptotics.isLittleO_of_tendsto
  · intro h hh
    have hz : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    simp [hz, radialLaplaceSqrtTangent]
  · have hh := radialLaplaceSqrtPDF_error_tendsto hp hb θ
    simpa only [div_pow, integral_div] using hh
def radialLaplaceDensity (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ x : E p) : ℝ≥0 :=
  ⟨radialLaplacePDF p b (x-θ), (radialLaplacePDF_pos hp hb _).le⟩

theorem radialLaplaceDensity_law (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    volume.withDensity (fun x => (radialLaplaceDensity hp hb θ x : ℝ≥0∞)) = radialLaplaceLocationLaw b θ := by
  rw [radialLaplaceLocationLaw_density]
  congr 1
  funext x
  exact ENNReal.ofReal_coe_nnreal.symm

def radialLaplaceDensityScore (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : E p) :
    Score (volume.withDensity (fun x => (radialLaplaceDensity hp hb θ x : ℝ≥0∞))) p where
  toFun := (radialLaplaceScore hp hb θ).toFun
  memLp := by rw [radialLaplaceDensity_law hp hb θ]; exact (radialLaplaceScore hp hb θ).memLp
  centered := by rw [radialLaplaceDensity_law hp hb θ]; exact (radialLaplaceScore hp hb θ).centered

/-- Full dominated DQM for the actual radial Laplace location family. -/
def radialLaplaceDQM (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    DQMDensityModel (volume : Measure (E p)) (Set.univ : Set (E p)) where
  open_domain := isOpen_univ
  density := radialLaplaceDensity hp hb
  measurable_density θ := by
    apply Measurable.aemeasurable
    apply measurable_coe_nnreal_real_iff.mp
    exact (radialLaplacePDF_continuous p b).measurable.comp (measurable_id.sub measurable_const)
  probability θ := by rw [radialLaplaceDensity_law hp hb θ.val]; exact radialLaplaceLocationLaw_probability hp hb θ.val
  score θ := radialLaplaceDensityScore hp hb θ.val
  sqrtDensityMap := radialLaplaceSqrtMap hp hb
  sqrtDensityMap_eq θ := radialLaplaceSqrtMap_coe hp hb θ.val
  derivative θ := radialLaplaceSqrtDerivative hp hb θ.val
  dqm θ := radialLaplaceSqrtMap_hasFDerivAt hp hb θ.val
  derivative_eq θ h := by
    filter_upwards [radialLaplaceSqrtDerivative_coe hp hb θ.val h] with x hx
    rw [hx]
    change (Real.sqrt (radialLaplacePDF p b (x-θ.val))/2) * ⟪radialLaplaceScoreValue b θ.val x,h⟫ =
      (1/2 : ℝ)*⟪radialLaplaceScoreValue b θ.val x,h⟫*Real.sqrt (radialLaplacePDF p b (x-θ.val))
    ring

theorem radialLaplaceDQM_law (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : Set.univ (α := E p)) :
    volume.withDensity (fun x => ((radialLaplaceDQM hp hb).density θ.val x : ℝ≥0∞)) =
      radialLaplaceLocationLaw b θ.val := radialLaplaceDensity_law hp hb θ.val

theorem radialLaplaceDQM_score (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : Set.univ (α := E p)) :
    ((radialLaplaceDQM hp hb).score θ).toFun = radialLaplaceScoreValue b θ.val := rfl

theorem radialLaplacePDF_shift_le (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ t x : E p) :
    radialLaplacePDF p b (x-t) ≤ Real.exp (‖t-θ‖/b)*radialLaplacePDF p b (x-θ) := by
  unfold radialLaplacePDF radialLaplaceWeight
  rw [← mul_div_assoc, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (radialLaplaceWeight_integral_pos hp hb).le
  apply Real.exp_le_exp.mpr
  have ht : ‖x-θ‖ ≤ ‖x-t‖+‖t-θ‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x-t) (t-θ)
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right hb).mpr
  linarith

theorem radialLaplaceSqrtTangent_sq_le (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ h x : E p) :
    (radialLaplaceSqrtTangent b θ h x)^2 ≤ radialLaplacePDF p b (x-θ)*‖h‖^2/(4*b^2) := by
  have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (radialLaplaceSqrtTangent_bound hb θ h x)
  simpa only [sq_abs, mul_pow, div_pow, Real.sq_sqrt (radialLaplacePDF_pos hp hb _).le,
    show (2:ℝ)^2=4 by norm_num, div_mul_eq_mul_div] using hh

theorem radialLaplaceSqrtTangent_local_bound (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (θ h : E p) (t : E p) (ht : ‖t-θ‖ ≤ 1) (x : E p) :
    (radialLaplaceSqrtTangent b t h x)^2 ≤ Real.exp (1/b)*radialLaplacePDF p b (x-θ)*‖h‖^2/(4*b^2) := by
  have he : radialLaplacePDF p b (x-t) ≤ Real.exp (1/b)*radialLaplacePDF p b (x-θ) :=
    (radialLaplacePDF_shift_le hp hb θ t x).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht hb.le)) (radialLaplacePDF_pos hp hb _).le)
  exact (radialLaplaceSqrtTangent_sq_le hp hb t h x).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (by positivity))

theorem radialLaplaceScoreValue_continuousAt (b : ℝ) (θ x : E p) (hx : x ≠ θ) :
    ContinuousAt (fun t : E p => radialLaplaceScoreValue b t x) θ := by
  unfold radialLaplaceScoreValue unitDirection
  exact (((continuous_const.sub continuous_id).norm.continuousAt.inv₀
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))).smul
      (continuous_const.sub continuous_id).continuousAt).const_smul b⁻¹

/-- Continuity of each L² tangent follows from a local integrable envelope. -/
theorem radialLaplaceSqrtDerivative_apply_continuous (hp : 0 < p) {b : ℝ} (hb : 0 < b) (h : E p) :
    Continuous (fun θ => radialLaplaceSqrtDerivative hp hb θ h) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  let T := fun t x : E p => radialLaplaceSqrtTangent b t h x
  let C := fun x => Real.exp (1/b)*radialLaplacePDF p b (x-θ)*‖h‖^2/(4*b^2)
  have hmT (t : E p) : Measurable (T t) := by
    have hi : Measurable (fun x => ⟪radialLaplaceScoreValue b t x,h⟫) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ h).continuous.measurable.comp (radialLaplaceScoreValue_measurable b t)
    exact ((((radialLaplacePDF_continuous p b).measurable.comp (measurable_id.sub measurable_const)).sqrt).div_const 2).mul hi
  have hm (t : E p) : AEStronglyMeasurable (fun x => (T t x-T θ x)^2) volume :=
    ((hmT t).sub (hmT θ)).pow_const 2 |>.aestronglyMeasurable
  have hi : Integrable (fun x => 4*C x) :=
    ((((radialLaplaceLocationPDF_integrable hp hb θ).const_mul _).mul_const _).div_const _).const_mul _
  have hnear : ∀ᶠ t : E p in 𝓝 θ, ‖t-θ‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds θ (by norm_num : (0:ℝ)<1)] with t ht
    exact (by simpa only [Metric.mem_ball, dist_eq_norm] using ht : ‖t-θ‖ < 1).le
  have hbound : ∀ᶠ t in 𝓝 θ, ∀ᵐ x ∂volume, ‖(T t x-T θ x)^2‖ ≤ 4*C x := by
    filter_upwards [hnear] with t ht
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := radialLaplaceSqrtTangent_local_bound hp hb θ h t ht x
      have h2 := radialLaplaceSqrtTangent_local_bound hp hb θ h θ (by simp) x
      change T t x^2 ≤ C x at h1
      change T θ x^2 ≤ C x at h2
      nlinarith [sq_nonneg (T t x+T θ x)]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun t => (T t x-T θ x)^2) (𝓝 θ) (𝓝 (0 : ℝ)) := by
    letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    have hne : ∀ᵐ x ∂(volume : Measure (E p)), x ≠ θ := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    have hs : ContinuousAt (fun t : E p => Real.sqrt (radialLaplacePDF p b (x-t))) θ :=
      ((radialLaplacePDF_continuous p b).comp (continuous_const.sub continuous_id)).sqrt.continuousAt
    have hin : ContinuousAt (fun t => ⟪radialLaplaceScoreValue b t x,h⟫) θ := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ h).continuous.continuousAt.comp (radialLaplaceScoreValue_continuousAt b θ x hx)
    have hc : ContinuousAt (fun t => T t x) θ := (hs.div_const 2).mul hin
    simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using (hc.tendsto.sub_const (T θ x)).pow 2
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simp only [integral_zero] at hh
  have he (t : E p) : ‖radialLaplaceSqrtDerivative hp hb t h-radialLaplaceSqrtDerivative hp hb θ h‖^2 =
      ∫ x, (T t x-T θ x)^2 := by
    rw [real_l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (radialLaplaceSqrtDerivative hp hb t h) (radialLaplaceSqrtDerivative hp hb θ h),
      radialLaplaceSqrtDerivative_coe hp hb t h, radialLaplaceSqrtDerivative_coe hp hb θ h] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, h3]
  simp_rw [← he] at hh
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt
/-- Continuous Fréchet differentiability of the reference L² square-root family. -/
theorem radialLaplaceSqrtMap_contDiff (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 1 (radialLaplaceSqrtMap hp hb) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨radialLaplaceSqrtDerivative hp hb, ?_, radialLaplaceSqrtMap_hasFDerivAt hp hb⟩
  exact continuous_clm_apply.mpr (radialLaplaceSqrtDerivative_apply_continuous hp hb)

theorem radialLaplaceDQM_densityL1_contDiff (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 1 (radialLaplaceDQM hp hb).densityL1Map :=
  (l2MultiplyL1 (μ := (volume : Measure (E p)))).isBoundedBilinearMap.contDiff.comp
    ((radialLaplaceSqrtMap_contDiff hp hb).prodMk (radialLaplaceSqrtMap_contDiff hp hb))

/-- The actual density and score satisfy the L¹-C¹ model interface. -/
def radialLaplaceC1Model (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    C1DensityScoreModel (volume : Measure (E p)) (Set.univ : Set (E p)) :=
  (radialLaplaceDQM hp hb).toC1DensityScoreModel
    (radialLaplaceDQM_densityL1_contDiff hp hb).contDiffOn

theorem radialLaplaceDQM_fisher (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : Set.univ (α := E p)) :
    operatorMatrix p (fisherInformation ((radialLaplaceDQM hp hb).score θ)) =
      ((p : ℝ)*b^2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have he : fisherInformation ((radialLaplaceDQM hp hb).score θ) =
      fisherInformation (radialLaplaceScore hp hb θ.val) := by
    ext1 h
    change (∫ x, ⟪radialLaplaceScoreValue b θ.val x,h⟫ • radialLaplaceScoreValue b θ.val x
      ∂volume.withDensity (fun x => (radialLaplaceDensity hp hb θ.val x : ℝ≥0∞))) = _
    rw [radialLaplaceDensity_law hp hb θ.val]
    rfl
  rw [he, radialLaplaceScore_fisherInformation hp hb θ.val, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  rw [hid]

theorem radialLaplaceDQM_fisher_posDef (hp : 0 < p) {b : ℝ} (hb : 0 < b) (θ : Set.univ (α := E p)) :
    (operatorMatrix p (fisherInformation ((radialLaplaceDQM hp hb).score θ))).PosDef := by
  rw [radialLaplaceDQM_fisher hp hb θ]
  exact Matrix.PosDef.one.smul (by positivity)

theorem radialLaplaceDQM_fisher_continuous (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    Continuous (fun θ : Set.univ (α := E p) =>
      operatorMatrix p (fisherInformation ((radialLaplaceDQM hp hb).score θ))) := by
  simp_rw [radialLaplaceDQM_fisher hp hb]
  exact continuous_const
/-- Equality of the actual continuous densities identifies the location. -/
theorem radialLaplaceLocationLaw_injective (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    Function.Injective (radialLaplaceLocationLaw (p := p) b) := by
  intro θ η he
  have hc (t : E p) : Continuous (fun x : E p => radialLaplacePDF p b (x-t)) :=
    (radialLaplacePDF_continuous p b).comp (continuous_id.fun_sub continuous_const)
  rw [radialLaplaceLocationLaw_density, radialLaplaceLocationLaw_density] at he
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (hc θ).measurable.ennreal_ofReal.aemeasurable (hc η).measurable.ennreal_ofReal.aemeasurable).mp he
  have hpdf : (fun x : E p => radialLaplacePDF p b (x-θ)) =ᵐ[volume]
      (fun x => radialLaplacePDF p b (x-η)) := by
    filter_upwards [hae] with x hx
    have hh := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (radialLaplacePDF_pos hp hb _).le] using hh
  have heq := ((hc θ).ae_eq_iff_eq volume (hc η)).mp hpdf
  have hh := congrArg Real.log (congrFun heq θ)
  rw [radialLaplacePDF_log hp hb, radialLaplacePDF_log hp hb] at hh
  simp only [sub_self, norm_zero, neg_zero, zero_div, neg_div] at hh
  have hz : ‖θ-η‖/b = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hb.ne'))

theorem radialLaplaceDQM_injOn (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    Set.InjOn (fun θ : E p => volume.withDensity
      (fun x => ((radialLaplaceDQM hp hb).density θ x : ℝ≥0∞))) Set.univ := by
  intro θ _ η _ he
  change volume.withDensity (fun x => (radialLaplaceDensity hp hb θ x : ℝ≥0∞)) =
    volume.withDensity (fun x => (radialLaplaceDensity hp hb η x : ℝ≥0∞)) at he
  rw [radialLaplaceDensity_law hp hb θ, radialLaplaceDensity_law hp hb η] at he
  exact radialLaplaceLocationLaw_injective hp hb he
end FormalDP
