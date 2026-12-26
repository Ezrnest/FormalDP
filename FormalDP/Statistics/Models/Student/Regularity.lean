import FormalDP.Statistics.Models.Student
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import FormalDP.Statistics.DQM.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Full Student DQM and L¹-C¹ regularity

The bounded actual score controls log-density increments. On each unit
parameter ball it gives one fixed-center square-root-density envelope,
whose square is integrable by probability normalization. The pointwise
Fréchet derivative and dominated convergence prove the full L² remainder
limit; L² translation continuity gives a continuous derivative, and squaring
in L² gives C¹ in L¹. All p > 0, ν > 0 and σ > 0 are retained.
Manuscript: `tab:exact-constants`, `subsubsec:spherical-location-models`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

def studentSlopeConstant (p : ℕ) (ν σ : ℝ) : ℝ := (ν+(p : ℝ))/(2*σ*Real.sqrt ν)

theorem studentLogPDF_sub_bound (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ t x : E p) :
    |Real.log (studentPDF p ν σ (x-t))-Real.log (studentPDF p ν σ (x-θ))| ≤
      studentSlopeConstant p ν σ*‖t-θ‖ := by
  have hh := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun t : E p => Real.log (studentPDF p ν σ (x-t)))
    (f' := fun t => innerSL ℝ (studentScoreValue ν σ t x))
    (C := studentSlopeConstant p ν σ)
    (fun t (_ : t ∈ Set.univ) => (student_logDensity_hasFDerivAt hp hν hσ t x).hasFDerivWithinAt)
    (fun t _ => by simpa only [innerSL_apply_norm, studentSlopeConstant] using studentScoreValue_norm_le hp hν hσ t x)
    (convex_univ : Convex ℝ (Set.univ : Set (E p))) (Set.mem_univ θ) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs] using hh

theorem studentSqrtPDF_local_bound (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ t x : E p) (ht : ‖t-θ‖ ≤ 1) :
    Real.sqrt (studentPDF p ν σ (x-t)) ≤
      Real.sqrt (Real.exp (studentSlopeConstant p ν σ))*Real.sqrt (studentPDF p ν σ (x-θ)) := by
  have hC : 0 ≤ studentSlopeConstant p ν σ := by unfold studentSlopeConstant; positivity
  have hh := (le_abs_self _).trans (studentLogPDF_sub_bound hp hν hσ θ t x)
  have hl : Real.log (studentPDF p ν σ (x-t)) ≤
      studentSlopeConstant p ν σ + Real.log (studentPDF p ν σ (x-θ)) := by
    have hm := mul_le_mul_of_nonneg_left ht hC
    linarith
  have hd := Real.exp_le_exp.mpr hl
  rw [Real.exp_add, Real.exp_log (studentPDF_pos hp hν hσ _),
    Real.exp_log (studentPDF_pos hp hν hσ _)] at hd
  simpa only [Real.sqrt_mul (Real.exp_pos _).le] using Real.sqrt_le_sqrt hd

/-- One fixed-center L² envelope controls all derivatives within distance one. -/
def studentSlopeEnvelope (ν σ : ℝ) (θ x : E p) : ℝ :=
  studentSlopeConstant p ν σ/2 * Real.sqrt (Real.exp (studentSlopeConstant p ν σ)) *
    Real.sqrt (studentPDF p ν σ (x-θ))

theorem studentSlopeEnvelope_nonneg {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) : 0 ≤ studentSlopeEnvelope ν σ θ x := by
  unfold studentSlopeEnvelope studentSlopeConstant
  positivity

theorem studentSqrtPDF_memLp (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    MemLp (fun x => Real.sqrt (studentPDF p ν σ (x-θ))) 2 volume := by
  apply (memLp_two_iff_integrable_sq (((studentPDF_continuous p ν σ).comp
    (continuous_id.fun_sub continuous_const)).sqrt.measurable.aestronglyMeasurable)).mpr
  simpa only [Function.comp_def, id_eq, Real.sq_sqrt (studentPDF_pos hp hν hσ _).le] using
    (studentPDF_integrable hp hν hσ).comp_sub_right θ

theorem studentSlopeEnvelope_memLp (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    MemLp (studentSlopeEnvelope ν σ θ) 2 volume :=
  (studentSqrtPDF_memLp hp hν hσ θ).const_mul _

theorem studentSqrtDerivative_local_bound (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ t x : E p) (ht : ‖t-θ‖ ≤ 1) :
    ‖(Real.sqrt (studentPDF p ν σ (x-t))/2) • innerSL ℝ (studentScoreValue ν σ t x)‖ ≤
      studentSlopeEnvelope ν σ θ x := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), innerSL_apply_norm]
  have hb := studentSqrtPDF_local_bound hp hν hσ θ t x ht
  have hs := studentScoreValue_norm_le hp hν hσ t x
  have hc : 0 ≤ studentSlopeConstant p ν σ := by unfold studentSlopeConstant; positivity
  calc
    _ ≤ (Real.sqrt (Real.exp (studentSlopeConstant p ν σ))*Real.sqrt (studentPDF p ν σ (x-θ))/2)*
        studentSlopeConstant p ν σ :=
      mul_le_mul (div_le_div_of_nonneg_right hb (by norm_num)) hs (norm_nonneg _) (by positivity)
    _ = _ := by unfold studentSlopeEnvelope; ring

theorem studentSqrtPDF_sub_bound (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x h : E p) (hh : ‖h‖ ≤ 1) :
    |Real.sqrt (studentPDF p ν σ (x-(θ+h)))-Real.sqrt (studentPDF p ν σ (x-θ))| ≤
      studentSlopeEnvelope ν σ θ x*‖h‖ := by
  have hb := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun t : E p => Real.sqrt (studentPDF p ν σ (x-t)))
    (f' := fun t => (Real.sqrt (studentPDF p ν σ (x-t))/2) • innerSL ℝ (studentScoreValue ν σ t x))
    (C := studentSlopeEnvelope ν σ θ x)
    (fun t (_ : t ∈ Metric.closedBall θ 1) => (student_sqrtDensity_hasFDerivAt hp hν hσ t x).hasFDerivWithinAt)
    (fun t (ht : t ∈ Metric.closedBall θ 1) =>
      studentSqrtDerivative_local_bound hp hν hσ θ t x (by simpa only [Metric.mem_closedBall, dist_eq_norm] using ht))
    (convex_closedBall θ 1) (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))
    (show θ+h ∈ Metric.closedBall θ 1 by simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hh)
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hb


/-- The actual half-score tangent. -/
def studentSqrtTangent (ν σ : ℝ) (θ h x : E p) : ℝ :=
  (Real.sqrt (studentPDF p ν σ (x-θ))/2) * ⟪studentScoreValue ν σ θ x, h⟫

theorem studentSqrtTangent_bound (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ h x : E p) :
    |studentSqrtTangent ν σ θ h x| ≤ studentSlopeEnvelope ν σ θ x*‖h‖ := by
  let A := (Real.sqrt (studentPDF p ν σ (x-θ))/2) • innerSL ℝ (studentScoreValue ν σ θ x)
  have hA : ‖A‖ ≤ studentSlopeEnvelope ν σ θ x :=
    studentSqrtDerivative_local_bound hp hν hσ θ θ x (by simp)
  have hh := (A.le_opNorm h).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg h))
  simpa only [A, smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, studentSqrtTangent] using hh

theorem studentSqrtTangent_memLp (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ h : E p) :
    MemLp (studentSqrtTangent ν σ θ h) 2 volume := by
  have hin : Measurable (fun x => ⟪studentScoreValue ν σ θ x,h⟫) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ h).continuous.measurable.comp (studentScoreValue_measurable ν σ θ)
  have hm : Measurable (studentSqrtTangent ν σ θ h) :=
    ((((studentPDF_continuous p ν σ).measurable.comp
      (measurable_id.sub measurable_const)).sqrt).div_const 2).mul hin
  apply ((studentSlopeEnvelope_memLp hp hν hσ θ).mul_const ‖h‖).mono' hm.aestronglyMeasurable
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs] using studentSqrtTangent_bound hp hν hσ θ h x

theorem studentSqrtPDF_error_bound (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x h : E p)
    (hh : ‖h‖ ≤ 1) (hne : h ≠ 0) :
    ((Real.sqrt (studentPDF p ν σ (x-(θ+h))) -
      Real.sqrt (studentPDF p ν σ (x-θ)) -
      studentSqrtTangent ν σ θ h x)/‖h‖)^2 ≤
      4*(studentSlopeEnvelope ν σ θ x)^2 := by
  have hq := studentSqrtPDF_sub_bound hp hν hσ θ x h hh
  have ht := studentSqrtTangent_bound hp hν hσ θ h x
  have he := studentSlopeEnvelope_nonneg hν hσ θ x
  have hab : |(Real.sqrt (studentPDF p ν σ (x-(θ+h))) -
      Real.sqrt (studentPDF p ν σ (x-θ)) -
      studentSqrtTangent ν σ θ h x)/‖h‖| ≤
      2*studentSlopeEnvelope ν σ θ x := by
    rw [abs_div, abs_norm]
    apply (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr
    exact (abs_sub _ _).trans ((add_le_add hq ht).trans_eq (by ring))
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hab
  simpa only [sq_abs, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using hs

/-- Dominated convergence of the normalized remainder over all vector increments. -/
theorem studentSqrtPDF_error_tendsto (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    Tendsto (fun h : E p => ∫ x,
      ((Real.sqrt (studentPDF p ν σ (x-(θ+h))) -
        Real.sqrt (studentPDF p ν σ (x-θ)) -
        studentSqrtTangent ν σ θ h x)/‖h‖)^2) (𝓝 0) (𝓝 0) := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have hm (h : E p) : AEStronglyMeasurable (fun x =>
      ((Real.sqrt (studentPDF p ν σ (x-(θ+h))) -
        Real.sqrt (studentPDF p ν σ (x-θ)) -
        studentSqrtTangent ν σ θ h x)/‖h‖)^2) volume := by
    have hpdf (t : E p) : Measurable (fun x : E p => studentPDF p ν σ (x-t)) :=
      (studentPDF_continuous p ν σ).measurable.comp (measurable_id.sub measurable_const)
    have hin : Measurable (fun x => ⟪studentScoreValue ν σ θ x,h⟫) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ h).continuous.measurable.comp (studentScoreValue_measurable ν σ θ)
    have ht : Measurable (studentSqrtTangent ν σ θ h) :=
      ((hpdf θ).sqrt.div_const 2).mul hin
    exact (((((hpdf (θ+h)).sqrt.sub (hpdf θ).sqrt).sub ht).div_const ‖h‖).pow_const 2).aestronglyMeasurable
  have hi : Integrable (fun x => 4*(studentSlopeEnvelope ν σ θ x)^2) :=
    (studentSlopeEnvelope_memLp hp hν hσ θ).integrable_sq.const_mul 4
  have hsmall : ∀ᶠ h : E p in 𝓝 0, ‖h‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : E p) (by norm_num : (0 : ℝ) < 1)] with h hh
    exact (by simpa using hh : ‖h‖ < 1).le
  have hbound : ∀ᶠ h : E p in 𝓝 0, ∀ᵐ x ∂volume,
      ‖((Real.sqrt (studentPDF p ν σ (x-(θ+h))) -
        Real.sqrt (studentPDF p ν σ (x-θ)) -
        studentSqrtTangent ν σ θ h x)/‖h‖)^2‖ ≤
        4*(studentSlopeEnvelope ν σ θ x)^2 := by
    filter_upwards [hsmall] with h hh
    filter_upwards [] with x
    by_cases hn : h = 0
    · simp only [hn, norm_zero, div_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), norm_zero]
      positivity
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact studentSqrtPDF_error_bound hp hν hσ θ x h hh hn
  have hlim : ∀ᵐ x ∂(volume : Measure (E p)), Tendsto (fun h : E p =>
      ((Real.sqrt (studentPDF p ν σ (x-(θ+h))) -
        Real.sqrt (studentPDF p ν σ (x-θ)) -
        studentSqrtTangent ν σ θ h x)/‖h‖)^2) (𝓝 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [] with x
    have hl := (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (student_sqrtDensity_hasFDerivAt hp hν hσ θ x)).norm_right.tendsto_div_nhds_zero.pow 2
    simpa [studentSqrtTangent] using hl
  have hh := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hbound hi hlim
  simpa only [integral_zero] using hh

/-- Square-root density map on the original common Lebesgue reference. -/
def studentSqrtMap (hp : 0 < p) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    Lp ℝ 2 (volume : Measure (E p)) := (studentSqrtPDF_memLp hp hν hσ θ).toLp _

theorem studentSqrtMap_coe (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    studentSqrtMap hp hν hσ θ =ᵐ[volume]
      fun x => Real.sqrt (studentPDF p ν σ (x-θ)) :=
  (studentSqrtPDF_memLp hp hν hσ θ).coeFn_toLp

/-- The half-score linear tangent in the same reference L² space. -/
def studentSqrtDerivative (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    E p →L[ℝ] Lp ℝ 2 (volume : Measure (E p)) :=
  LinearMap.toContinuousLinearMap {
    toFun h := (studentSqrtTangent_memLp hp hν hσ θ h).toLp _
    map_add' := by
      intro h k
      apply Lp.ext
      filter_upwards [(studentSqrtTangent_memLp hp hν hσ θ (h+k)).coeFn_toLp,
        (studentSqrtTangent_memLp hp hν hσ θ h).coeFn_toLp,
        (studentSqrtTangent_memLp hp hν hσ θ k).coeFn_toLp,
        Lp.coeFn_add ((studentSqrtTangent_memLp hp hν hσ θ h).toLp _)
          ((studentSqrtTangent_memLp hp hν hσ θ k).toLp _)] with x hhk hh hk hadd
      simp only [Pi.add_apply] at hadd
      rw [hadd, hhk, hh, hk]
      simp only [studentSqrtTangent, inner_add_right, mul_add]
    map_smul' := by
      intro c h
      apply Lp.ext
      filter_upwards [(studentSqrtTangent_memLp hp hν hσ θ (c • h)).coeFn_toLp,
        (studentSqrtTangent_memLp hp hν hσ θ h).coeFn_toLp,
        Lp.coeFn_smul c ((studentSqrtTangent_memLp hp hν hσ θ h).toLp _)] with x hch hh hsmul
      simp only [Pi.smul_apply] at hsmul
      simp only [RingHom.id_apply]
      rw [hsmul, hch, hh]
      simp only [studentSqrtTangent, inner_smul_right, smul_eq_mul]
      ring }

theorem studentSqrtDerivative_coe (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ h : E p) :
    studentSqrtDerivative hp hν hσ θ h =ᵐ[volume]
      studentSqrtTangent ν σ θ h :=
  (studentSqrtTangent_memLp hp hν hσ θ h).coeFn_toLp

/-- Full DQM for every positive Student degree and scale. -/
theorem studentSqrtMap_hasFDerivAt (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    HasFDerivAt (studentSqrtMap hp hν hσ)
      (studentSqrtDerivative hp hν hσ θ) θ := by
  rw [hasFDerivAt_iff_integral_squared_remainder]
  have he (h : E p) : (∫ x, (studentSqrtMap hp hν hσ (θ+h) x -
      studentSqrtMap hp hν hσ θ x - studentSqrtDerivative hp hν hσ θ h x)^2) =
      ∫ x, (Real.sqrt (studentPDF p ν σ (x-(θ+h))) -
        Real.sqrt (studentPDF p ν σ (x-θ)) - studentSqrtTangent ν σ θ h x)^2 := by
    apply integral_congr_ae
    filter_upwards [studentSqrtMap_coe hp hν hσ (θ+h), studentSqrtMap_coe hp hν hσ θ,
      studentSqrtDerivative_coe hp hν hσ θ h] with x hx hy hz
    rw [hx, hy, hz]
  simp_rw [he]
  apply Asymptotics.isLittleO_of_tendsto
  · intro h hh
    have hz : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    simp [hz, studentSqrtTangent]
  · simpa only [div_pow, integral_div] using studentSqrtPDF_error_tendsto hp hν hσ θ

def studentDensity (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ x : E p) : ℝ≥0 :=
  ⟨studentPDF p ν σ (x-θ), (studentPDF_pos hp hν hσ _).le⟩

theorem studentDensity_law (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    volume.withDensity (fun x => (studentDensity hp hν hσ θ x : ℝ≥0∞)) =
      studentLocationLaw ν σ θ := by
  rw [studentLocationLaw_density]
  congr 1
  funext x
  exact ENNReal.ofReal_coe_nnreal.symm

def studentDensityScore (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : E p) :
    Score (volume.withDensity (fun x => (studentDensity hp hν hσ θ x : ℝ≥0∞))) p where
  toFun := (studentScore hp hν hσ θ).toFun
  memLp := by rw [studentDensity_law hp hν hσ θ]; exact (studentScore hp hν hσ θ).memLp
  centered := by rw [studentDensity_law hp hν hσ θ]; exact (studentScore hp hν hσ θ).centered

/-- Dominated DQM of the actual location family on the whole parameter space. -/
def studentDQM (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    DQMDensityModel (volume : Measure (E p)) (Set.univ : Set (E p)) where
  open_domain := isOpen_univ
  density := studentDensity hp hν hσ
  measurable_density θ := by
    apply Measurable.aemeasurable
    apply measurable_coe_nnreal_real_iff.mp
    exact (studentPDF_continuous p ν σ).measurable.comp (measurable_id.sub measurable_const)
  probability θ := by rw [studentDensity_law hp hν hσ θ.val]; exact studentLocationLaw_probability hp hν hσ θ.val
  score θ := studentDensityScore hp hν hσ θ.val
  sqrtDensityMap := studentSqrtMap hp hν hσ
  sqrtDensityMap_eq θ := studentSqrtMap_coe hp hν hσ θ.val
  derivative θ := studentSqrtDerivative hp hν hσ θ.val
  dqm θ := studentSqrtMap_hasFDerivAt hp hν hσ θ.val
  derivative_eq θ h := by
    filter_upwards [studentSqrtDerivative_coe hp hν hσ θ.val h] with x hx
    rw [hx]
    change (Real.sqrt (studentPDF p ν σ (x-θ.val))/2)*⟪studentScoreValue ν σ θ.val x,h⟫ =
      (1/2 : ℝ)*⟪studentScoreValue ν σ θ.val x,h⟫*Real.sqrt (studentPDF p ν σ (x-θ.val))
    ring

theorem studentDQM_law (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : Set.univ (α := E p)) :
    volume.withDensity (fun x => ((studentDQM hp hν hσ).density θ.val x : ℝ≥0∞)) =
      studentLocationLaw ν σ θ.val := studentDensity_law hp hν hσ θ.val

theorem studentDQM_score (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : Set.univ (α := E p)) :
    ((studentDQM hp hν hσ).score θ).toFun = studentScoreValue ν σ θ.val := rfl

/-- Translation continuity of the fixed L² score tangent gives a continuous derivative. -/
theorem studentSqrtDerivative_apply_continuous (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (h : E p) :
    Continuous (fun θ => studentSqrtDerivative hp hν hσ θ h) := by
  let g : C(E p, C(E p, E p)) :=
    (ContinuousMap.mk (fun z : E p × E p => z.2-z.1) (continuous_snd.sub continuous_fst)).curry
  have hg (θ : E p) : MeasurePreserving (g θ) volume volume := by
    exact measurePreserving_sub_right volume θ
  have hc := continuous_const.compMeasurePreservingLp g.continuous hg
    (by norm_num : (2 : ENNReal) ≠ ∞)
      (f := fun _ : E p => studentSqrtDerivative hp hν hσ 0 h)
  have he (θ : E p) : Lp.compMeasurePreserving (g θ) (hg θ)
      (studentSqrtDerivative hp hν hσ 0 h) =
      studentSqrtDerivative hp hν hσ θ h := by
    apply Lp.ext
    have hbase := (hg θ).quasiMeasurePreserving.ae (studentSqrtDerivative_coe hp hν hσ 0 h)
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (studentSqrtDerivative hp hν hσ 0 h) (hg θ),
      hbase, studentSqrtDerivative_coe hp hν hσ θ h] with x hx hy hz
    rw [hx, hz]
    dsimp only [Function.comp_def] at *
    rw [hy]
    simp only [studentSqrtTangent, studentScoreValue, sub_zero]
    rfl
  simpa only [he] using hc

theorem studentSqrtMap_contDiff (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    ContDiff ℝ 1 (studentSqrtMap hp hν hσ) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨studentSqrtDerivative hp hν hσ, ?_,
    studentSqrtMap_hasFDerivAt hp hν hσ⟩
  exact continuous_clm_apply.mpr (studentSqrtDerivative_apply_continuous hp hν hσ)

theorem studentDQM_densityL1_contDiff (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    ContDiff ℝ 1 (studentDQM hp hν hσ).densityL1Map :=
  (l2MultiplyL1 (μ := (volume : Measure (E p)))).isBoundedBilinearMap.contDiff.comp
    ((studentSqrtMap_contDiff hp hν hσ).prodMk
      (studentSqrtMap_contDiff hp hν hσ))

/-- The original density and score satisfy the L¹-C¹ interface. -/
def studentC1Model (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    C1DensityScoreModel (volume : Measure (E p)) (Set.univ : Set (E p)) :=
  (studentDQM hp hν hσ).toC1DensityScoreModel
    (studentDQM_densityL1_contDiff hp hν hσ).contDiffOn

theorem studentDQM_fisher_eq (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : Set.univ (α := E p)) :
    fisherInformation ((studentDQM hp hν hσ).score θ) =
      fisherInformation (studentScore hp hν hσ θ.val) := by
  ext1 h
  change (∫ x, ⟪studentScoreValue ν σ θ.val x,h⟫ • studentScoreValue ν σ θ.val x
    ∂volume.withDensity (fun x => (studentDensity hp hν hσ θ.val x : ℝ≥0∞))) = _
  rw [studentDensity_law hp hν hσ θ.val]
  rfl

theorem studentDQM_fisher_posDef (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (θ : Set.univ (α := E p)) :
    (operatorMatrix p (fisherInformation ((studentDQM hp hν hσ).score θ))).PosDef := by
  rw [studentDQM_fisher_eq]
  exact studentScore_fisher_posDef hp hν hσ θ.val

theorem studentDQM_fisher_continuous (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    Continuous (fun θ : Set.univ (α := E p) =>
      operatorMatrix p (fisherInformation ((studentDQM hp hν hσ).score θ))) := by
  simp_rw [studentDQM_fisher_eq, studentScore_fisherInformation hp hν hσ]
  exact continuous_const

theorem studentDQM_injOn (hp : 0 < p) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) :
    Set.InjOn (fun θ : E p => volume.withDensity
      (fun x => ((studentDQM hp hν hσ).density θ x : ℝ≥0∞))) Set.univ := by
  intro θ _ η _ he
  change volume.withDensity (fun x => (studentDensity hp hν hσ θ x : ℝ≥0∞)) =
    volume.withDensity (fun x => (studentDensity hp hν hσ η x : ℝ≥0∞)) at he
  rw [studentDensity_law hp hν hσ θ, studentDensity_law hp hν hσ η] at he
  exact studentLocationLaw_injective hp hν hσ he

end FormalDP
