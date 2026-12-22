import FormalDP.Probability.Student
import FormalDP.Statistics.Scores.Spherical
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Student location score and Fisher information

For every ν > 0, σ > 0 and p > 0, the actual normalized Student law has a
bounded spherical location score. Its exact first and second radial moments,
positive constant Fisher information and law identifiability are proved here.
Pointwise log-density and square-root-density derivatives include x = θ.
The companion `Student.Regularity` supplies the integrated remainder control
and proves full DQM and L¹-C¹ for this same density and score.
Manuscript: `tab:exact-constants`, `subsubsec:spherical-location-models`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- Location score of the original Student density. -/
def studentScoreValue (ν σ : ℝ) (θ x : E p) : E p :=
  ((ν+(p : ℝ))/(ν*σ^2+‖x-θ‖^2)) • (x-θ)

@[fun_prop] theorem studentScoreValue_measurable (ν σ : ℝ) (θ : E p) :
    Measurable (studentScoreValue ν σ θ) := by
  unfold studentScoreValue
  fun_prop

theorem studentScoreValue_norm (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) :
    ‖studentScoreValue ν σ θ x‖ = (ν+(p : ℝ))*‖x-θ‖/(ν*σ^2+‖x-θ‖^2) := by
  have hn : 0 ≤ (ν+(p : ℝ))/(ν*σ^2+‖x-θ‖^2) := by positivity
  simp only [studentScoreValue, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  ring

/-- The score is bounded even when the observation has no first or second moment. -/
theorem studentScoreValue_norm_le (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) :
    ‖studentScoreValue ν σ θ x‖ ≤ (ν+(p : ℝ))/(2*σ*Real.sqrt ν) := by
  rw [studentScoreValue_norm hp hν hσ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq := Real.sq_sqrt hν.le
  have hh := mul_nonneg (show 0 ≤ ν+(p : ℝ) by positivity)
    (sq_nonneg (‖x-θ‖-σ*Real.sqrt ν))
  simp only [sub_sq, mul_pow, Real.sq_sqrt hν.le] at hh
  nlinarith only [hh]

theorem studentScoreValue_memLp (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    MemLp (studentScoreValue ν σ θ) 2 (studentLocationLaw ν σ θ) := by
  letI := studentLocationLaw_probability hp hν hσ θ
  exact MemLp.of_bound (studentScoreValue_measurable ν σ θ).aestronglyMeasurable _
    (Eventually.of_forall (studentScoreValue_norm_le hp hν hσ θ))

theorem studentScoreValue_identDistrib (ν σ : ℝ) (θ : E p)
    (G : E p ≃ₗᵢ[ℝ] E p) :
    IdentDistrib (studentScoreValue ν σ θ)
      (fun x => G (studentScoreValue ν σ θ x))
      (studentLocationLaw ν σ θ) (studentLocationLaw ν σ θ) := by
  have hU := studentLocationLaw_centered_hasLaw ν σ θ
  have hd : IdentDistrib (fun x : E p => x-θ) (fun x => G (x-θ))
      (studentLocationLaw ν σ θ) (studentLocationLaw ν σ θ) := by
    refine ⟨hU.aemeasurable, G.continuous.measurable.comp_aemeasurable hU.aemeasurable, ?_⟩
    change _ = (studentLocationLaw ν σ θ).map (G ∘ (fun x => x-θ))
    rw [← AEMeasurable.map_map_of_aemeasurable G.continuous.measurable.aemeasurable hU.aemeasurable,
      hU.map_eq, studentLaw_map_isometry]
  have hm : Measurable (fun x : E p => ((ν+(p : ℝ))/(ν*σ^2+‖x‖^2)) • x) := by fun_prop
  convert! hd.comp hm using 1
  funext x
  simp only [Function.comp_def, studentScoreValue, G.norm_map, map_smul]

theorem studentScoreValue_centered (ν σ : ℝ) (θ : E p) :
    (∫ x, studentScoreValue ν σ θ x ∂studentLocationLaw ν σ θ) = 0 := by
  have hh := (studentScoreValue_identDistrib ν σ θ (LinearIsometryEquiv.neg ℝ)).integral_eq
  change (∫ x, studentScoreValue ν σ θ x ∂studentLocationLaw ν σ θ) =
    ∫ x, -studentScoreValue ν σ θ x ∂studentLocationLaw ν σ θ at hh
  rw [integral_neg] at hh
  have hz : (2 : ℝ) • (∫ x, studentScoreValue ν σ θ x ∂studentLocationLaw ν σ θ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hh
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

def studentScore (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    Score (studentLocationLaw ν σ θ) p where
  toFun := studentScoreValue ν σ θ
  memLp := studentScoreValue_memLp hp hν hσ θ
  centered := studentScoreValue_centered ν σ θ

theorem studentScore_isSpherical (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    (studentScore hp hν hσ θ).IsSpherical := fun G => studentScoreValue_identDistrib ν σ θ G

/-- The score-radius is a weighted radial moment under the real Student law. -/
theorem studentScoreValue_norm_weight (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) :
    ‖studentScoreValue ν σ θ x‖ = (ν+(p : ℝ))/(σ*Real.sqrt ν)^2 *
      (‖x-θ‖^(1 : ℝ)*(1+(‖x-θ‖/(σ*Real.sqrt ν))^2)^(-1 : ℝ)) := by
  rw [studentScoreValue_norm hp hν hσ, Real.rpow_one, Real.rpow_neg_one]
  have hc : 0 < σ*Real.sqrt ν := by positivity
  have hd : 0 < ν*σ^2+‖x-θ‖^2 := by positivity
  have hb : 0 < 1+(‖x-θ‖/(σ*Real.sqrt ν))^2 := by positivity
  have hsq : (σ*Real.sqrt ν)^2 = ν*σ^2 := by rw [mul_pow, Real.sq_sqrt hν.le]; ring
  rw [div_pow, hsq]
  field_simp

theorem studentScoreValue_norm_sq_weight (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) :
    ‖studentScoreValue ν σ θ x‖^2 = ((ν+(p : ℝ))/(σ*Real.sqrt ν)^2)^2 *
      (‖x-θ‖^(2 : ℝ)*(1+(‖x-θ‖/(σ*Real.sqrt ν))^2)^(-2 : ℝ)) := by
  have hb : ((1+(‖x-θ‖/(σ*Real.sqrt ν))^2)^(-1 : ℝ))^2 =
      (1+(‖x-θ‖/(σ*Real.sqrt ν))^2)^(-2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [studentScoreValue_norm_weight hp hν hσ]
  simp only [mul_pow, Real.rpow_one, Real.rpow_two, hb]

theorem studentScoreValue_norm_mean (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    (∫ x, ‖studentScoreValue ν σ θ x‖ ∂studentLocationLaw ν σ θ) =
      2/(σ*Real.sqrt ν) *
        (Real.Gamma (((p : ℝ)+1)/2)*Real.Gamma ((ν+1)/2) /
          (Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2))) := by
  simp_rw [studentScoreValue_norm_weight hp hν hσ]
  rw [integral_const_mul, studentLocationLaw_weightedRadialMoment hp hν hσ (by positivity) (by linarith)]
  rw [Real.rpow_one, show (ν+2*1-1)/2 = (ν+1)/2 by ring,
    Real.Gamma_add_one (by positivity : (ν+(p : ℝ))/2 ≠ 0)]
  have hg := Real.Gamma_pos_of_pos (show 0 < (ν+(p : ℝ))/2 by positivity)
  have hc : 0 < σ*Real.sqrt ν := by positivity
  have ha : 0 < ν+(p : ℝ) := by positivity
  field_simp

theorem studentScoreValue_norm_sq_mean (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    (∫ x, ‖studentScoreValue ν σ θ x‖^2 ∂studentLocationLaw ν σ θ) =
      (p : ℝ)*(ν+(p : ℝ))/(σ^2*(ν+(p : ℝ)+2)) := by
  simp_rw [studentScoreValue_norm_sq_weight hp hν hσ]
  rw [integral_const_mul, studentLocationLaw_weightedRadialMoment hp hν hσ (by positivity) (by linarith)]
  have hp' : 0 < (p : ℝ)/2 := by positivity
  have hν' : 0 < ν/2 := by positivity
  have ha : 0 < (ν+(p : ℝ))/2 := by positivity
  rw [Real.rpow_two, show ((p : ℝ)+2)/2 = (p : ℝ)/2+1 by ring,
    show (ν+2*2-2)/2 = ν/2+1 by ring,
    show (ν+(p : ℝ))/2+2 = ((ν+(p : ℝ))/2+1)+1 by ring,
    Real.Gamma_add_one hp'.ne', Real.Gamma_add_one hν'.ne',
    Real.Gamma_add_one (show (ν+(p : ℝ))/2+1 ≠ 0 by positivity), Real.Gamma_add_one ha.ne',
    mul_pow, Real.sq_sqrt hν.le]
  have hgp := Real.Gamma_pos_of_pos hp'
  have hgn := Real.Gamma_pos_of_pos hν'
  have hga := Real.Gamma_pos_of_pos ha
  field_simp

theorem studentScore_fisherInformation (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    fisherInformation (studentScore hp hν hσ θ) =
      ((ν+(p : ℝ))/(σ^2*(ν+(p : ℝ)+2))) • ContinuousLinearMap.id ℝ (E p) := by
  rw [(studentScore_isSpherical hp hν hσ θ).fisher_eq_scalar hp]
  change ((∫ x, ‖studentScoreValue ν σ θ x‖^2 ∂studentLocationLaw ν σ θ)/(p : ℝ)) • _ = _
  rw [studentScoreValue_norm_sq_mean hp hν hσ θ]
  congr 1
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp


/-- The exact logarithm of the original normalized Student density. -/
theorem studentPDF_log (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (x : E p) :
    Real.log (studentPDF p ν σ x) =
      -((ν+(p : ℝ))/2)*Real.log (1+‖x‖^2/(ν*σ^2)) -
        Real.log (∫ y : E p, studentWeight p ν σ y) := by
  rw [studentPDF, Real.log_div (studentWeight_pos p ν σ x).ne'
    (studentWeight_integral_pos hp hν hσ).ne']
  unfold studentWeight studentRadialWeight
  rw [Real.log_rpow (by positivity), div_pow, mul_pow, Real.sq_sqrt hν.le, mul_comm (σ^2)]

/-- The actual parameter derivative equals the location score, including x = θ. -/
theorem student_logDensity_hasFDerivAt (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) :
    HasFDerivAt (fun t : E p => Real.log (studentPDF p ν σ (x-t)))
      (innerSL ℝ (studentScoreValue ν σ θ x)) θ := by
  have hsub : HasFDerivAt (fun t : E p => x-t) (-ContinuousLinearMap.id ℝ (E p)) θ := by
    convert! (hasFDerivAt_const x θ (𝕜 := ℝ)).sub (hasFDerivAt_id θ) using 1
    simp
  have hsq := (hasStrictFDerivAt_norm_sq (x-θ)).hasFDerivAt.comp θ hsub
  have hscaled := hsq.const_smul ((ν*σ^2)⁻¹)
  have hl := (hscaled.const_add 1).log (by
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_def]
    positivity)
  have hh := (hl.const_smul (-((ν+(p : ℝ))/2))).sub_const
    (Real.log (∫ y : E p, studentWeight p ν σ y))
  simp_rw [studentPDF_log hp hν hσ]
  convert! hh using 1
  · funext t
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_def, div_eq_mul_inv, mul_comm]
  ext v
  simp only [studentScoreValue, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    neg_apply, inner_neg_right, Pi.smul_apply, Function.comp_def, two_smul, add_apply]
  have hd : 0 < ν*σ^2+‖x-θ‖^2 := by positivity
  field_simp
  ring

theorem student_density_hasFDerivAt (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) :
    HasFDerivAt (fun t : E p => studentPDF p ν σ (x-t))
      (studentPDF p ν σ (x-θ) • innerSL ℝ (studentScoreValue ν σ θ x)) θ := by
  have hh := (student_logDensity_hasFDerivAt hp hν hσ θ x).exp
  simpa only [Real.exp_log (studentPDF_pos hp hν hσ _)] using hh

theorem student_sqrtDensity_hasFDerivAt (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) :
    HasFDerivAt (fun t : E p => Real.sqrt (studentPDF p ν σ (x-t)))
      ((Real.sqrt (studentPDF p ν σ (x-θ))/2) • innerSL ℝ (studentScoreValue ν σ θ x)) θ := by
  have hh := (student_density_hasFDerivAt hp hν hσ θ x).sqrt (studentPDF_pos hp hν hσ _).ne'
  have hr := Real.sqrt_pos.mpr (studentPDF_pos hp hν hσ (x-θ))
  have hsq := Real.sq_sqrt (studentPDF_pos hp hν hσ (x-θ)).le
  convert! hh using 1
  rw [smul_smul]
  congr 1
  field_simp
  nlinarith

theorem studentScore_fisher_posDef (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    (operatorMatrix p (fisherInformation (studentScore hp hν hσ θ))).PosDef := by
  rw [studentScore_fisherInformation hp hν hσ θ, map_smul]
  have hid : operatorMatrix p (ContinuousLinearMap.id ℝ (E p)) = 1 := LinearMap.toMatrix_id _
  rw [hid]
  exact Matrix.PosDef.one.smul (by positivity)

theorem studentScore_fisher_continuous (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    Continuous (fun θ : E p => fisherInformation (studentScore hp hν hσ θ)) := by
  simp_rw [studentScore_fisherInformation hp hν hσ]
  exact continuous_const

/-- Actual law identifiability does not require a moment of the observation. -/
theorem studentLocationLaw_injective (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) : Function.Injective (studentLocationLaw (p := p) ν σ) := by
  intro θ η he
  have hc (t : E p) : Continuous (fun x : E p => studentPDF p ν σ (x-t)) :=
    (studentPDF_continuous p ν σ).comp (continuous_id.sub continuous_const)
  rw [studentLocationLaw_density, studentLocationLaw_density] at he
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (hc θ).measurable.ennreal_ofReal.aemeasurable (hc η).measurable.ennreal_ofReal.aemeasurable).mp he
  have hpdf : (fun x : E p => studentPDF p ν σ (x-θ)) =ᵐ[volume]
      (fun x => studentPDF p ν σ (x-η)) := by
    filter_upwards [hae] with x hx
    have hh := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (studentPDF_pos hp hν hσ _).le] using hh
  have heq := ((hc θ).ae_eq_iff_eq volume (hc η)).mp hpdf
  have hh := congrArg Real.log (congrFun heq θ)
  rw [studentPDF_log hp hν hσ, studentPDF_log hp hν hσ] at hh
  simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero,
    Real.log_one, mul_zero] at hh
  by_contra hne
  have hn : 0 < ‖θ-η‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hl : 0 < Real.log (1+‖θ-η‖^2/(ν*σ^2)) := Real.log_pos (by
    have hd : 0 < ‖θ-η‖^2/(ν*σ^2) := by positivity
    linarith)
  have ha : 0 < (ν+(p : ℝ))/2 := by positivity
  nlinarith

theorem studentScore_norm_mean (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    (∫ x, ‖(studentScore hp hν hσ θ).toFun x‖ ∂studentLocationLaw ν σ θ) =
      2/(σ*Real.sqrt ν) *
        (Real.Gamma (((p : ℝ)+1)/2)*Real.Gamma ((ν+1)/2) /
          (Real.Gamma ((p : ℝ)/2)*Real.Gamma (ν/2))) :=
  studentScoreValue_norm_mean hp hν hσ θ

theorem studentScore_norm_sq_mean_pos (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    0 < ∫ x, ‖(studentScore hp hν hσ θ).toFun x‖^2 ∂studentLocationLaw ν σ θ := by
  change 0 < ∫ x, ‖studentScoreValue ν σ θ x‖^2 ∂studentLocationLaw ν σ θ
  rw [studentScoreValue_norm_sq_mean hp hν hσ θ]
  positivity

end FormalDP
