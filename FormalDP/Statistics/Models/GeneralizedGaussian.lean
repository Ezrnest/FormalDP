import FormalDP.Probability.GeneralizedGaussian
import FormalDP.Statistics.Scores.Spherical
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Generalized Gaussian location score

For the normalized radial density exp (−(‖x−θ‖/b)^α), this module proves
its actual location score, exact first and second score-radius moments,
spherical symmetry, Fisher information and identifiability. The L² condition
is exactly α > max 0 (1 − p/2), including the non-Lipschitz cusp range.

Manuscript: `tab:exact-constants`, `subsubsec:spherical-location-models`.
Pointwise derivatives exclude only the null location point. The companion
`GeneralizedGaussian.Regularity` controls integrated remainders and proves
DQM and L¹-C¹ regularity for this same score.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Location score of the original radial density, set to zero at its null center. -/
def generalizedGaussianScoreValue (b α : ℝ) (θ x : E p) : E p :=
  (α / b^α * ‖x-θ‖^(α-1)) • unitDirection (x-θ)

@[fun_prop] theorem generalizedGaussianScoreValue_measurable (b α : ℝ) (θ : E p) :
    Measurable (generalizedGaussianScoreValue b α θ) := by
  unfold generalizedGaussianScoreValue
  exact (((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const (α-1)).const_mul _).smul
    (unitDirection_measurable.comp (measurable_id.sub measurable_const))

theorem generalizedGaussianScoreValue_identDistrib (b α : ℝ) (θ : E p)
    (G : E p ≃ₗᵢ[ℝ] E p) :
    IdentDistrib (generalizedGaussianScoreValue b α θ)
      (fun x => G (generalizedGaussianScoreValue b α θ x))
      (generalizedGaussianLocationLaw b α θ) (generalizedGaussianLocationLaw b α θ) := by
  have hU := generalizedGaussianLocationLaw_centered_hasLaw b α θ
  have hd : IdentDistrib (fun x : E p => x-θ) (fun x => G (x-θ))
      (generalizedGaussianLocationLaw b α θ) (generalizedGaussianLocationLaw b α θ) := by
    refine ⟨hU.aemeasurable, G.continuous.measurable.comp_aemeasurable hU.aemeasurable, ?_⟩
    change _ = (generalizedGaussianLocationLaw b α θ).map (G ∘ (fun x => x-θ))
    rw [← AEMeasurable.map_map_of_aemeasurable G.continuous.measurable.aemeasurable hU.aemeasurable,
      hU.map_eq, generalizedGaussianLaw_map_isometry]
  have hm : Measurable (fun x : E p => (α / b^α * ‖x‖^(α-1)) • unitDirection x) :=
    ((measurable_norm.pow_const (α-1)).const_mul _).smul unitDirection_measurable
  convert! hd.comp hm using 1
  funext x
  simp only [Function.comp_def, generalizedGaussianScoreValue, G.norm_map,
    unitDirection_isometry, map_smul]

theorem generalizedGaussianScoreValue_norm_ae (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (θ : E p) :
    ∀ᵐ x ∂generalizedGaussianLocationLaw b α θ,
      ‖generalizedGaussianScoreValue b α θ x‖ = α / b^α * ‖x-θ‖^(α-1) := by
  letI := generalizedGaussianLocationLaw_noAtoms hp b α θ
  filter_upwards [Measure.ae_ne (generalizedGaussianLocationLaw b α θ) θ] with x hx
  simp only [generalizedGaussianScoreValue, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (div_pos hα (Real.rpow_pos_of_pos hb α)).le
      (Real.rpow_nonneg (norm_nonneg _) _)),
    unitDirection_norm_of_ne_zero (sub_ne_zero.mpr hx), mul_one]

theorem generalizedGaussianScoreValue_norm_sq_ae (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (θ : E p) :
    ∀ᵐ x ∂generalizedGaussianLocationLaw b α θ,
      ‖generalizedGaussianScoreValue b α θ x‖^2 = (α / b^α)^2 * ‖x-θ‖^(2*α-2) := by
  filter_upwards [generalizedGaussianScoreValue_norm_ae hp hb hα θ] with x hx
  rw [hx, mul_pow]
  have he : (‖x-θ‖^(α-1))^2 = ‖x-θ‖^(2*α-2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (x-θ))]
    congr 1
    norm_num
    ring
  rw [he]

/-- The exact square-integrability threshold for the actual score. -/
theorem generalizedGaussianScoreValue_memLp_iff (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (θ : E p) :
    MemLp (generalizedGaussianScoreValue b α θ) 2 (generalizedGaussianLocationLaw b α θ) ↔
      0 < (p : ℝ) + 2*α-2 := by
  rw [memLp_two_iff_integrable_sq_norm (generalizedGaussianScoreValue_measurable b α θ).aestronglyMeasurable,
    integrable_congr (generalizedGaussianScoreValue_norm_sq_ae hp hb hα θ),
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2
      (div_pos hα (Real.rpow_pos_of_pos hb α)).ne')),
    generalizedGaussianLocationLaw_radialIntegrable_iff hp hb hα]
  ring_nf

theorem generalizedGaussianScoreValue_norm_mean (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hM : 0 < (p : ℝ) + α-1) (θ : E p) :
    (∫ x, ‖generalizedGaussianScoreValue b α θ x‖ ∂generalizedGaussianLocationLaw b α θ) =
      α / b * Real.Gamma (((p : ℝ)+α-1)/α) / Real.Gamma ((p : ℝ)/α) := by
  rw [integral_congr_ae (generalizedGaussianScoreValue_norm_ae hp hb hα θ), integral_const_mul,
    generalizedGaussianLocationLaw_radialMoment hp hb hα (by linarith : 0 < (p : ℝ)+(α-1)),
    Real.rpow_sub hb, Real.rpow_one]
  have he : (p : ℝ)+(α-1) = p+α-1 := by ring
  rw [he]
  field_simp

theorem generalizedGaussianScoreValue_norm_sq_mean (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    (∫ x, ‖generalizedGaussianScoreValue b α θ x‖^2 ∂generalizedGaussianLocationLaw b α θ) =
      α^2 / b^2 * Real.Gamma (((p : ℝ)+2*α-2)/α) / Real.Gamma ((p : ℝ)/α) := by
  rw [integral_congr_ae (generalizedGaussianScoreValue_norm_sq_ae hp hb hα θ), integral_const_mul,
    generalizedGaussianLocationLaw_radialMoment hp hb hα (by linarith : 0 < (p : ℝ)+(2*α-2))]
  have he : (p : ℝ)+(2*α-2) = p+2*α-2 := by ring
  have hbpow : b^(2*α-2) = (b^α)^2 / b^2 := by
    rw [Real.rpow_sub hb, mul_comm (2 : ℝ) α, Real.rpow_mul hb.le,
      Real.rpow_two, Real.rpow_two]
  rw [he, hbpow]
  field_simp

/-- Spherical symmetry centers the location score. -/
theorem generalizedGaussianScoreValue_centered (b α : ℝ) (θ : E p) :
    (∫ x, generalizedGaussianScoreValue b α θ x ∂generalizedGaussianLocationLaw b α θ) = 0 := by
  have hh := (generalizedGaussianScoreValue_identDistrib b α θ (LinearIsometryEquiv.neg ℝ)).integral_eq
  change (∫ x, generalizedGaussianScoreValue b α θ x ∂generalizedGaussianLocationLaw b α θ) =
    ∫ x, -generalizedGaussianScoreValue b α θ x ∂generalizedGaussianLocationLaw b α θ at hh
  rw [integral_neg] at hh
  have hz : (2 : ℝ) • (∫ x, generalizedGaussianScoreValue b α θ x
      ∂generalizedGaussianLocationLaw b α θ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hh
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The actual L² location score under the full Fisher-integrable shape range. -/
def generalizedGaussianScore (hp : 0 < p) {b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    Score (generalizedGaussianLocationLaw b α θ) p where
  toFun := generalizedGaussianScoreValue b α θ
  memLp := (generalizedGaussianScoreValue_memLp_iff hp hb hα θ).mpr hF
  centered := generalizedGaussianScoreValue_centered b α θ

theorem generalizedGaussianScore_isSpherical (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    (generalizedGaussianScore hp hb hα hF θ).IsSpherical :=
  fun G => generalizedGaussianScoreValue_identDistrib b α θ G

/-- Exact Fisher information of the real normalized location density. -/
theorem generalizedGaussianScore_fisherInformation (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    fisherInformation (generalizedGaussianScore hp hb hα hF θ) =
      (α^2 / ((p : ℝ)*b^2) * Real.Gamma (((p : ℝ)+2*α-2)/α) /
        Real.Gamma ((p : ℝ)/α)) • ContinuousLinearMap.id ℝ (E p) := by
  rw [(generalizedGaussianScore_isSpherical hp hb hα hF θ).fisher_eq_scalar hp]
  change ((∫ x, ‖generalizedGaussianScoreValue b α θ x‖^2
    ∂generalizedGaussianLocationLaw b α θ) / (p : ℝ)) • _ = _
  rw [generalizedGaussianScoreValue_norm_sq_mean hp hb hα hF θ]
  congr 1
  ring

theorem generalizedGaussianScoreValue_memLp_iff_shape (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (θ : E p) :
    MemLp (generalizedGaussianScoreValue b α θ) 2 (generalizedGaussianLocationLaw b α θ) ↔
      max 0 (1 - (p : ℝ)/2) < α := by
  rw [generalizedGaussianScoreValue_memLp_iff hp hb hα θ, max_lt_iff]
  constructor
  · intro h
    exact ⟨hα, by linarith⟩
  · rintro ⟨_, h⟩
    linarith

/-- The logarithm retains the original scale and exponent. -/
theorem generalizedGaussianPDF_log (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (x : E p) :
    Real.log (generalizedGaussianPDF p b α x) =
      -(‖x‖/b)^α - Real.log (∫ y : E p, generalizedGaussianWeight b α y) := by
  change Real.log (Real.exp (-(‖x‖/b)^α) / _) = _
  rw [Real.log_div (Real.exp_pos _).ne' (generalizedGaussianWeight_integral_pos hp hb hα).ne',
    Real.log_exp]

/-- At every noncentral observation, the score is the actual parameter derivative. -/
theorem generalizedGaussian_logDensity_hasFDerivAt (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (θ x : E p) (hx : x ≠ θ) :
    HasFDerivAt (fun t : E p => Real.log (generalizedGaussianPDF p b α (x-t)))
      (innerSL ℝ (generalizedGaussianScoreValue b α θ x)) θ := by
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
  have hscaled : HasFDerivAt (fun t : E p => ‖x-t‖ / b)
      (b⁻¹ • ((‖x-θ‖⁻¹ • innerSL ℝ (x-θ)).comp (-ContinuousLinearMap.id ℝ (E p)))) θ := by
    convert! ((hn (x-θ) (sub_ne_zero.mpr hx)).comp θ hsub).const_smul b⁻¹ using 1
    funext t
    simp only [Pi.smul_apply, Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hpow := hscaled.rpow_const (p := α)
    (Or.inl (div_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) hb.ne'))
  have h := hpow.neg.sub_const (Real.log (∫ y : E p, generalizedGaussianWeight b α y))
  simp_rw [generalizedGaussianPDF_log hp hb hα]
  convert! h using 1
  ext v
  simp only [generalizedGaussianScoreValue, unitDirection, map_smul, innerSL_apply_apply,
    neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_neg_right,
    smul_eq_mul]
  rw [Real.div_rpow (norm_nonneg (x-θ)) hb.le, Real.rpow_sub hb, Real.rpow_one]
  field_simp

theorem generalizedGaussian_density_hasFDerivAt (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (θ x : E p) (hx : x ≠ θ) :
    HasFDerivAt (fun t : E p => generalizedGaussianPDF p b α (x-t))
      (generalizedGaussianPDF p b α (x-θ) •
        innerSL ℝ (generalizedGaussianScoreValue b α θ x)) θ := by
  have h := (generalizedGaussian_logDensity_hasFDerivAt hp hb hα θ x hx).exp
  simpa only [Real.exp_log (generalizedGaussianPDF_pos hp hb hα _)] using h

theorem generalizedGaussian_sqrtDensity_hasFDerivAt (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (θ x : E p) (hx : x ≠ θ) :
    HasFDerivAt (fun t : E p => Real.sqrt (generalizedGaussianPDF p b α (x-t)))
      ((Real.sqrt (generalizedGaussianPDF p b α (x-θ))/2) •
        innerSL ℝ (generalizedGaussianScoreValue b α θ x)) θ := by
  have h := (generalizedGaussian_density_hasFDerivAt hp hb hα θ x hx).sqrt
    (generalizedGaussianPDF_pos hp hb hα _).ne'
  have hr := Real.sqrt_pos.mpr (generalizedGaussianPDF_pos hp hb hα (x-θ))
  have hsq := Real.sq_sqrt (generalizedGaussianPDF_pos hp hb hα (x-θ)).le
  convert! h using 1
  rw [smul_smul]
  congr 1
  field_simp
  nlinarith

theorem generalizedGaussianScore_fisher_posDef (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    (operatorMatrix p (fisherInformation (generalizedGaussianScore hp hb hα hF θ))).PosDef := by
  rw [generalizedGaussianScore_fisherInformation hp hb hα hF θ, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  rw [hid]
  apply Matrix.PosDef.one.smul
  have hg1 := Real.Gamma_pos_of_pos (div_pos hF hα)
  have hg2 := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr hp) hα)
  positivity

/-- The actual location law identifies its location parameter. -/
theorem generalizedGaussianLocationLaw_injective (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) :
    Function.Injective (generalizedGaussianLocationLaw (p := p) b α) := by
  intro θ η he
  have hc (t : E p) : Continuous (fun x : E p => generalizedGaussianPDF p b α (x-t)) :=
    (generalizedGaussianPDF_continuous p b hα).comp (continuous_id.sub continuous_const)
  rw [generalizedGaussianLocationLaw_density, generalizedGaussianLocationLaw_density] at he
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (hc θ).measurable.ennreal_ofReal.aemeasurable (hc η).measurable.ennreal_ofReal.aemeasurable).mp he
  have hpdf : (fun x : E p => generalizedGaussianPDF p b α (x-θ)) =ᵐ[volume]
      (fun x => generalizedGaussianPDF p b α (x-η)) := by
    filter_upwards [hae] with x hx
    have hh := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (generalizedGaussianPDF_pos hp hb hα _).le] using hh
  have heq := ((hc θ).ae_eq_iff_eq volume (hc η)).mp hpdf
  have hh := congrArg Real.log (congrFun heq θ)
  rw [generalizedGaussianPDF_log hp hb hα, generalizedGaussianPDF_log hp hb hα] at hh
  simp only [sub_self, norm_zero, zero_div, Real.zero_rpow hα.ne', neg_zero] at hh
  by_contra hne
  have hpw := Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hb) α
  linarith

/-- First score-radius moment throughout the Fisher-integrable range. -/
theorem generalizedGaussianScore_norm_mean (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    (∫ x, ‖(generalizedGaussianScore hp hb hα hF θ).toFun x‖
      ∂generalizedGaussianLocationLaw b α θ) =
      α / b * Real.Gamma (((p : ℝ)+α-1)/α) / Real.Gamma ((p : ℝ)/α) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  exact generalizedGaussianScoreValue_norm_mean hp hb hα (by linarith) θ

theorem generalizedGaussianScore_norm_sq_mean_pos (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) (θ : E p) :
    0 < ∫ x, ‖(generalizedGaussianScore hp hb hα hF θ).toFun x‖^2
      ∂generalizedGaussianLocationLaw b α θ := by
  change 0 < ∫ x, ‖generalizedGaussianScoreValue b α θ x‖^2
    ∂generalizedGaussianLocationLaw b α θ
  rw [generalizedGaussianScoreValue_norm_sq_mean hp hb hα hF θ]
  have hg1 := Real.Gamma_pos_of_pos (div_pos hF hα)
  have hg2 := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr hp) hα)
  positivity

theorem generalizedGaussianScore_fisher_continuous (hp : 0 < p) {b α : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hF : 0 < (p : ℝ)+2*α-2) :
    Continuous (fun θ : E p => fisherInformation (generalizedGaussianScore hp hb hα hF θ)) := by
  simp_rw [generalizedGaussianScore_fisherInformation hp hb hα hF]
  exact continuous_const

end FormalDP
