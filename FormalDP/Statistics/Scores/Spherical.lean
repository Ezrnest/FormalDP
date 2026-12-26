import FormalDP.Probability.OrthogonalAveraging
import FormalDP.Statistics.Scores.Clipping
import FormalDP.Probability.Spherical

/-!
# Spherical score moments and radial transformations

Distributional rotation invariance determines isotropic second moments. Radial
square-root rescaling then gives a first-moment bound for every linear image,
which is the tail estimate needed in sharp clipped-score lower bounds.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p d : ℕ}

omit [IsProbabilityMeasure μ] in
theorem Score.IsSpherical.fisher_commutes {s : Score μ p} (hs : s.IsSpherical)
    (G : E p ≃ₗᵢ[ℝ] E p) (v : E p) :
    fisherInformation s (G v) = G (fisherInformation s v) := by
  change (∫ x, ⟪s.toFun x, G v⟫ • s.toFun x ∂μ) =
    G (∫ x, ⟪s.toFun x, v⟫ • s.toFun x ∂μ)
  have he := ((hs G).comp
    (((continuous_id.inner (𝕜 := ℝ) continuous_const).fun_smul continuous_id).measurable :
      Measurable (fun z : E p => ⟪z, G v⟫ • z))).integral_eq
  simp only [Function.comp_apply, id_eq, G.inner_map_map] at he
  rw [he]
  simpa using G.toLinearIsometry.integral_comp_comm (fun x => ⟪s.toFun x, v⟫ • s.toFun x)

omit [IsProbabilityMeasure μ] in
/-- Spherical symmetry determines the Fisher scalar from score energy. -/
theorem Score.IsSpherical.fisher_eq_scalar {s : Score μ p} (hs : s.IsSpherical)
    (hp : 0 < p) :
    fisherInformation s = ((∫ x, ‖s.toFun x‖^2 ∂μ)/(p : ℝ)) •
      ContinuousLinearMap.id ℝ (E p) := by
  obtain ⟨a, ha⟩ := exists_scalar_of_commutes_isometries (fisherInformation s) hs.fisher_commutes
  have he := score_integral_norm_sq_of_isotropic s (ContinuousLinearMap.id ℝ (E p)) ha
  have hnorm : hilbertSchmidtNorm (ContinuousLinearMap.id ℝ (E p))^2 = (p : ℝ) := by
    rw [hilbertSchmidtNorm_sq]
    simp
  simp only [ContinuousLinearMap.id_apply, hnorm] at he
  rw [ha]
  congr 1
  exact (eq_div_iff (by positivity : (p : ℝ) ≠ 0)).mpr he.symm

/-- Measurable orthogonally equivariant transformations preserve centering
and spherical symmetry when their second moment is finite. -/
def Score.mapEquivariant (s : Score μ p) (hs : s.IsSpherical) (f : E p → E p)
    (hf : Measurable f) (he : ∀ (G : E p ≃ₗᵢ[ℝ] E p) z, f (G z) = G (f z))
    (hLp : MemLp (fun x => f (s.toFun x)) 2 μ) : Score μ p where
  toFun x := f (s.toFun x)
  memLp := hLp
  centered := by
    have hneg (z : E p) : f (-z) = -f z := he (LinearIsometryEquiv.neg ℝ) z
    have hh := (hs.centralSymmetry.comp hf).integral_eq
    simp only [Function.comp_apply, hneg, integral_neg] at hh
    have hz : (2 : ℝ) • (∫ x, f (s.toFun x) ∂μ) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hh
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

omit [IsProbabilityMeasure μ] in
theorem Score.mapEquivariant_isSpherical (s : Score μ p) (hs : s.IsSpherical)
    (f : E p → E p) (hf : Measurable f)
    (he : ∀ (G : E p ≃ₗᵢ[ℝ] E p) z, f (G z) = G (f z))
    (hLp : MemLp (fun x => f (s.toFun x)) 2 μ) :
    (s.mapEquivariant hs f hf he hLp).IsSpherical := by
  intro G
  simpa only [Function.comp_def, he, Score.mapEquivariant] using (hs G).comp hf

/-- Radial square-root rescaling has squared norm equal to the original
radius. The inverse convention at zero gives the zero vector. -/
def sqrtRadiusVector (z : E p) : E p := (Real.sqrt ‖z‖)⁻¹ • z

theorem sqrtRadiusVector_measurable : Measurable (sqrtRadiusVector (p := p)) :=
  (measurable_norm.sqrt.inv).smul measurable_id

theorem sqrtRadiusVector_isometry (G : E p ≃ₗᵢ[ℝ] E p) (z : E p) :
    sqrtRadiusVector (G z) = G (sqrtRadiusVector z) := by
  simp [sqrtRadiusVector]

theorem sqrtRadiusVector_norm (z : E p) : ‖sqrtRadiusVector z‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz, sqrtRadiusVector]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hs : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr hn
  rw [sqrtRadiusVector, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  have hh := Real.sq_sqrt hn.le
  field_simp
  nlinarith

theorem sqrtRadiusVector_norm_sq (z : E p) : ‖sqrtRadiusVector z‖^2 = ‖z‖ := by
  rw [sqrtRadiusVector_norm, Real.sq_sqrt (norm_nonneg _)]

theorem sqrtRadiusVector_recover (z : E p) :
    Real.sqrt ‖z‖ • sqrtRadiusVector z = z := by
  by_cases hz : z = 0
  · simp [hz, sqrtRadiusVector]
  rw [sqrtRadiusVector, smul_smul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz))), one_smul]

theorem sqrtRadiusVector_memLp (s : Score μ p) :
    MemLp (fun x => sqrtRadiusVector (s.toFun x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (sqrtRadiusVector_measurable.comp_aemeasurable s.memLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply, sqrtRadiusVector_norm_sq] using (s.memLp.integrable (by norm_num)).norm

/-- A spherical score whose covariance records the original first radius
moment; this is a constructed random vector, not a parametric-model claim. -/
def sqrtRadiusScore (s : Score μ p) (hs : s.IsSpherical) : Score μ p :=
  s.mapEquivariant hs sqrtRadiusVector sqrtRadiusVector_measurable
    sqrtRadiusVector_isometry (sqrtRadiusVector_memLp s)

theorem sqrtRadiusScore_isSpherical (s : Score μ p) (hs : s.IsSpherical) :
    (sqrtRadiusScore s hs).IsSpherical :=
  s.mapEquivariant_isSpherical hs _ _ _ _

theorem sqrtRadiusScore_fisherInformation (s : Score μ p) (hs : s.IsSpherical) (hp : 0 < p) :
    fisherInformation (sqrtRadiusScore s hs) =
      ((∫ x, ‖s.toFun x‖ ∂μ)/(p : ℝ)) • ContinuousLinearMap.id ℝ (E p) := by
  rw [(sqrtRadiusScore_isSpherical s hs).fisher_eq_scalar hp]
  simp only [sqrtRadiusScore, Score.mapEquivariant, sqrtRadiusVector_norm_sq]

/-- Sharp first-moment contraction for a spherical vector. Unlike ordinary
Cauchy--Schwarz, the right side contains E‖S‖, not its second-moment bound. -/
theorem sphericalScore_linear_norm_mean_le (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) (A : E p →L[ℝ] E d) :
    (∫ x, ‖A (s.toFun x)‖ ∂μ) ≤
      (∫ x, ‖s.toFun x‖ ∂μ) * hilbertSchmidtNorm A / Real.sqrt (p : ℝ) := by
  let u := sqrtRadiusScore s hs
  have hu : MemLp (fun x => ‖A (u.toFun x)‖) 2 μ := (u.memLp.continuousLinearMap_comp A).norm
  have hr : MemLp (fun x => Real.sqrt ‖s.toFun x‖) 2 μ := by
    simpa only [sqrtRadiusVector_norm] using (sqrtRadiusVector_memLp s).norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg ‖s.toFun x‖)
    (Filter.Eventually.of_forall fun x => norm_nonneg (A (u.toFun x))) (by simpa using hr) (by simpa using hu)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have he (x : X) : Real.sqrt ‖s.toFun x‖ * ‖A (u.toFun x)‖ = ‖A (s.toFun x)‖ := by
    rw [← abs_of_nonneg (Real.sqrt_nonneg ‖s.toFun x‖), ← Real.norm_eq_abs, ← norm_smul, ← A.map_smul]
    change ‖A (Real.sqrt ‖s.toFun x‖ • sqrtRadiusVector (s.toFun x))‖ = _
    rw [sqrtRadiusVector_recover]
  simp_rw [he, Real.sq_sqrt (norm_nonneg _)] at hcs
  have hi := score_integral_norm_sq_of_isotropic u A (sqrtRadiusScore_fisherInformation s hs hp)
  rw [hi] at hcs
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hmean : 0 ≤ ∫ x, ‖s.toFun x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hnorm := hilbertSchmidtNorm_nonneg A
  have heq : Real.sqrt (∫ x, ‖s.toFun x‖ ∂μ) *
      Real.sqrt (((∫ x, ‖s.toFun x‖ ∂μ)/(p : ℝ))*hilbertSchmidtNorm A^2) =
      (∫ x, ‖s.toFun x‖ ∂μ)*hilbertSchmidtNorm A/Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_mul (div_nonneg hmean hp'.le), Real.sqrt_sq hnorm, Real.sqrt_div hmean]
    have hh := Real.sq_sqrt hmean
    have hn : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp')
    field_simp
    nlinarith
  exact hcs.trans_eq heq

/-- The radial residual left after clipping the score at radius t. -/
def tailScoreVector (t : ℝ) (z : E p) : E p := (max (‖z‖-t) 0 / ‖z‖) • z

theorem tailScoreVector_measurable (t : ℝ) : Measurable (tailScoreVector (p := p) t) :=
  (((measurable_norm.sub measurable_const).max measurable_const).div measurable_norm).smul measurable_id

theorem tailScoreVector_isometry (t : ℝ) (G : E p ≃ₗᵢ[ℝ] E p) (z : E p) :
    tailScoreVector t (G z) = G (tailScoreVector t z) := by
  simp [tailScoreVector]

theorem tailScoreVector_norm {t : ℝ} (ht : 0 ≤ t) (z : E p) :
    ‖tailScoreVector t z‖ = max (‖z‖-t) 0 := by
  by_cases hz : z = 0
  · simp [hz, tailScoreVector, max_eq_right (by linarith : -t ≤ 0)]
  have hn := norm_pos_iff.mpr hz
  rw [tailScoreVector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (le_max_right _ _) hn.le)]
  exact div_mul_cancel₀ _ (ne_of_gt hn)

theorem tailScoreVector_norm_le {t : ℝ} (ht : 0 ≤ t) (z : E p) :
    ‖tailScoreVector t z‖ ≤ ‖z‖ := by
  rw [tailScoreVector_norm ht]
  exact max_le (by linarith) (norm_nonneg z)

/-- The exact score split used by the lower bound, valid also at zero and
at the clipping threshold. -/
theorem scoreVector_eq_clip_add_tail {t : ℝ} (ht : 0 < t) (z : E p) :
    z = (2*t) • clippedScoreVector t z + tailScoreVector t z := by
  by_cases hz : z = 0
  · simp [hz, clippedScoreVector, tailScoreVector]
  have hn := norm_pos_iff.mpr hz
  unfold clippedScoreVector tailScoreVector
  rw [smul_smul, ← add_smul]
  have he : (2*t)*(2*max t ‖z‖)⁻¹+max (‖z‖-t) 0/‖z‖ = 1 := by
    by_cases h : ‖z‖ ≤ t
    · rw [max_eq_left h, max_eq_right (by linarith)]
      field_simp
      ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
      field_simp
      ring
  rw [he, one_smul]

omit [IsProbabilityMeasure μ] in
theorem tailScoreVector_memLp (s : Score μ p) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x => tailScoreVector t (s.toFun x)) 2 μ := by
  apply s.memLp.norm.mono'
    ((tailScoreVector_measurable t).comp_aemeasurable s.memLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => tailScoreVector_norm_le ht _

def tailScore (s : Score μ p) (hs : s.IsSpherical) (t : ℝ) (ht : 0 ≤ t) : Score μ p :=
  s.mapEquivariant hs (tailScoreVector t) (tailScoreVector_measurable t)
    (tailScoreVector_isometry t) (tailScoreVector_memLp s ht)

omit [IsProbabilityMeasure μ] in
theorem tailScore_isSpherical (s : Score μ p) (hs : s.IsSpherical) {t : ℝ} (ht : 0 ≤ t) :
    (tailScore s hs t ht).IsSpherical := s.mapEquivariant_isSpherical hs _ _ _ _

omit [IsProbabilityMeasure μ] in
theorem tailScore_norm_mean (s : Score μ p) (hs : s.IsSpherical) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ‖(tailScore s hs t ht).toFun x‖ ∂μ) = radialExcess μ (fun x => ‖s.toFun x‖) t := by
  simp only [tailScore, Score.mapEquivariant, tailScoreVector_norm ht, radialExcess]

/-- The score tail is controlled by its first radial moment and the actual
statistic's diameter, with the sharp dimension factor. -/
theorem sphericalScore_tail_pairing_le (s : Score μ p) (hs : s.IsSpherical) (hp : 0 < p)
    (Φ : UnitDiameterStatistic X (E d)) (A : E p →L[ℝ] E d)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ⟪A (tailScoreVector t (s.toFun x)), Φ.toFun x⟫ ∂μ) ≤
      radialExcess μ (fun x => ‖s.toFun x‖) t * hilbertSchmidtNorm A /
        (2*Real.sqrt (p : ℝ)) := by
  have hsym := (tailScore_isSpherical s hs ht).centralSymmetry
  have hpair := symmetricScore_pairing_le (tailScore s hs t ht) hsym Φ A
  have hnorm := sphericalScore_linear_norm_mean_le (tailScore s hs t ht)
    (tailScore_isSpherical s hs ht) hp A
  rw [tailScore_norm_mean s hs ht] at hnorm
  change (∫ x, ⟪A (tailScoreVector t (s.toFun x)), Φ.toFun x⟫ ∂μ) ≤ _ at hpair
  calc
    _ ≤ (1/2 : ℝ) * (∫ x, ‖A ((tailScore s hs t ht).toFun x)‖ ∂μ) := hpair
    _ ≤ (1/2 : ℝ) * (radialExcess μ (fun x => ‖s.toFun x‖) t * hilbertSchmidtNorm A /
        Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
/-- Integral Cauchy--Schwarz in a real Euclidean space. -/
theorem integral_inner_le_sqrt_moments {f g : X → E p} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    (∫ x, ⟪f x, g x⟫ ∂μ) ≤
      Real.sqrt (∫ x, ‖f x‖^2 ∂μ)*Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := by
  have hi : Integrable (fun x => ⟪f x, g x⟫) μ :=
    Integrable.mono' (hf.norm.integrable_mul hg.norm)
      (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _)
  have hle := integral_mono hi (hf.norm.integrable_mul hg.norm)
    (fun x => real_inner_le_norm _ _)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => norm_nonneg (f x))
    (Filter.Eventually.of_forall fun x => norm_nonneg (g x))
    (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  exact hle.trans hcs

/-- The sampling and diameter costs control every linear score pairing.
No radial form is imposed on the competing statistic. -/
theorem sphericalScore_pairing_split_le (s : Score μ p) (hs : s.IsSpherical) (hp : 0 < p)
    (Φ : UnitDiameterStatistic X (E d)) (B : E d →L[ℝ] E p) {t : ℝ} (ht : 0 < t) :
    (∫ x, ⟪s.toFun x, B (Φ.toFun x)⟫ ∂μ) ≤
      t*Real.sqrt (∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ)*
        Real.sqrt (∫ x, ‖B (Φ.toFun x)‖^2 ∂μ) +
      radialExcess μ (fun x => ‖s.toFun x‖) t * hilbertSchmidtNorm B /
        (2*Real.sqrt (p : ℝ)) := by
  let g := fun x => (2 : ℝ) • clippedScoreVector t (s.toFun x)
  let ψ := fun x => B (Φ.toFun x)
  have hclip : MemLp (fun x => clippedScoreVector t (s.toFun x)) 2 μ :=
    ((clippedScoreStatistic s t ht).memLp μ 2).ae_eq (clippedScoreStatistic_ae_eq s ht)
  have hg : MemLp g 2 μ := hclip.const_smul (2 : ℝ)
  have hψ : MemLp ψ 2 μ := (Φ.memLp μ 2).continuousLinearMap_comp B
  have hnorm : (∫ x, ‖g x‖^2 ∂μ) = ∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ := by
    congr 1
    ext x
    dsimp [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), clippedScoreVector_norm ht]
    unfold unitClip
    rw [max_eq_left (div_nonneg (norm_nonneg _) ht.le)]
    ring
  have hhead := integral_inner_le_sqrt_moments hg hψ
  rw [hnorm] at hhead
  have htail := sphericalScore_tail_pairing_le s hs hp Φ B.adjoint ht.le
  rw [hilbertSchmidtNorm_adjoint] at htail
  have hi : Integrable (fun x => ⟪g x, ψ x⟫) μ :=
    Integrable.mono' (hg.norm.integrable_mul hψ.norm)
      (hg.aestronglyMeasurable.inner hψ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _)
  have hr := (tailScoreVector_memLp s ht.le).continuousLinearMap_comp B.adjoint
  have hj : Integrable (fun x => ⟪B.adjoint (tailScoreVector t (s.toFun x)), Φ.toFun x⟫) μ :=
    Integrable.mono' (hr.norm.integrable_mul (Φ.memLp μ 2).norm)
      (hr.aestronglyMeasurable.inner (Φ.memLp μ 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _)
  have he : (∫ x, ⟪s.toFun x, ψ x⟫ ∂μ) =
      t*(∫ x, ⟪g x, ψ x⟫ ∂μ)+
        (∫ x, ⟪B.adjoint (tailScoreVector t (s.toFun x)), Φ.toFun x⟫ ∂μ) := by
    rw [← integral_const_mul, ← integral_add (hi.const_mul t) hj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      nth_rw 1 [scoreVector_eq_clip_add_tail ht (s.toFun x)]
      simp only [inner_add_left, inner_smul_left, conj_trivial, g, ψ, B.adjoint_inner_left]
      ring
  change (∫ x, ⟪s.toFun x, ψ x⟫ ∂μ) ≤ _
  rw [he]
  simpa only [mul_assoc, ψ] using add_le_add (mul_le_mul_of_nonneg_left hhead ht.le) htail

/-- A calibrated linear image of any diameter-one statistic pays the sharp
combined second-moment and Hilbert--Schmidt cost. Calibration is a scalar
moment identity; no radial restriction on the competitor is assumed. -/
theorem sphericalScore_calibration_bound (s : Score μ p) (hs : s.IsSpherical) (hp : 0 < p)
    (Φ : UnitDiameterStatistic X (E d)) (B : E d →L[ℝ] E p) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t)
    (htail : (∫ x, max (‖s.toFun x‖/t-1) 0 ∂μ) = c)
    (hcal : (∫ x, ⟪s.toFun x, B (Φ.toFun x)⟫ ∂μ) = (p : ℝ)) :
    (p : ℝ)^2 ≤ (∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ) *
      ((∫ x, ‖B (Φ.toFun x)‖^2 ∂μ)+c*hilbertSchmidtNorm B^2/(4*(p : ℝ))) := by
  let F := ∫ x, (unitClip (‖s.toFun x‖/t))^2 ∂μ
  let V := ∫ x, ‖B (Φ.toFun x)‖^2 ∂μ
  let D := hilbertSchmidtNorm B/(2*Real.sqrt (p : ℝ))
  let M := ∫ x, ‖s.toFun x‖*min ‖s.toFun x‖ t ∂μ
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hR0 : ∀ᵐ x ∂μ, 0 ≤ ‖s.toFun x‖ := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have htail' : radialExcess μ (fun x => ‖s.toFun x‖) t = c*t := by
    rw [integral_radial_tail t ht] at htail
    exact (div_eq_iff (ne_of_gt ht)).mp htail
  have hle := sphericalScore_pairing_split_le s hs hp Φ B ht
  rw [hcal, htail'] at hle
  have hle' : (p : ℝ) ≤ t*(Real.sqrt F*Real.sqrt V+c*D) := by
    convert hle using 1
    dsimp [F, V, D]
    ring
  have hcs : (Real.sqrt F*Real.sqrt V+c*D)^2 ≤ (F+c)*(V+c*D^2) := by
    have he (a b c d : ℝ) : (a*b+c*d)^2 =
        (a^2+c)*(b^2+c*d^2)-c*(a*d-b)^2 := by ring
    rw [he, Real.sq_sqrt hF, Real.sq_sqrt hV]
    exact sub_le_self _ (mul_nonneg hc.le (sq_nonneg _))
  have hmoment := integral_radialClip_balance s.memLp.norm hR0 ht htail
  change F+c = (∫ x, ‖s.toFun x‖*unitClip (‖s.toFun x‖/t) ∂μ)/t at hmoment
  have hM : M = t^2*(F+c) := by
    dsimp [M]
    rw [integral_radius_min hR0 ht]
    have he := (eq_div_iff (ne_of_gt ht)).mp hmoment
    rw [← he]
    ring
  have hD : D^2 = hilbertSchmidtNorm B^2/(4*(p : ℝ)) := by
    dsimp [D]
    rw [div_pow, mul_pow, Real.sq_sqrt hp'.le]
    norm_num
  change (p : ℝ)^2 ≤ M*(V+c*hilbertSchmidtNorm B^2/(4*(p : ℝ)))
  calc
    _ ≤ (t*(Real.sqrt F*Real.sqrt V+c*D))^2 := pow_le_pow_left₀ hp'.le hle' 2
    _ ≤ t^2*((F+c)*(V+c*D^2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg t)
    _ = _ := by rw [hD, hM]; ring

/-- Independent scalar factors and a canonical uniform sphere direction give
spherical symmetry of the actual score, including signed and zero factors. -/
theorem factorizedScore_isSpherical (s : Score μ p) {A R : X → ℝ} {U : X → E p}
    (hA : AEMeasurable A μ) (hR : AEMeasurable R μ)
    (hU : HasLaw U (uniformSphereLaw p) μ)
    (hInd : IndepFun (fun x => (A x, R x)) U μ)
    (hS : s.toFun =ᵐ[μ] fun x => (A x*R x) • U x) : s.IsSpherical := by
  intro G
  have he := IdentDistrib.of_ae_eq s.memLp.aestronglyMeasurable.aemeasurable hS
  exact he.trans ((factorized_uniformSphere_identDistrib hA hR hU hInd G).trans
    (he.comp G.continuous.measurable).symm)

omit [IsProbabilityMeasure μ] in
/-- Identification of the actual radius in the factorized score model. -/
theorem factorizedScore_norm (s : Score μ p) {A R : X → ℝ} {U : X → E p}
    (hU : HasLaw U (uniformSphereLaw p) μ) (hp : 0 < p)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x)
    (hS : s.toFun =ᵐ[μ] fun x => (A x*R x) • U x) :
    (fun x => ‖s.toFun x‖) =ᵐ[μ] fun x => |A x| * R x := by
  filter_upwards [hS, factorized_uniformSphere_norm hU hp hR0] with x hx hn
  rw [hx, hn]

omit [IsProbabilityMeasure μ] in
/-- The factorized energy condition is exactly the positive score energy,
not an extra Fisher assumption. -/
theorem factorizedScore_secondMoment (s : Score μ p) {A R : X → ℝ} {U : X → E p}
    (hU : HasLaw U (uniformSphereLaw p) μ) (hp : 0 < p)
    (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x)
    (hS : s.toFun =ᵐ[μ] fun x => (A x*R x) • U x) :
    (∫ x, ‖s.toFun x‖^2 ∂μ) = ∫ x, (A x)^2*(R x)^2 ∂μ := by
  apply integral_congr_ae
  filter_upwards [factorizedScore_norm s hU hp hR0 hS] with x hx
  rw [hx, mul_pow, sq_abs]

/-- Every measurable equivariant realization has scalar calibration, with
coefficient determined by its actual score pairing. -/
theorem sphericalScore_equivariant_scoreOperator (s : Score μ p) (hs : s.IsSpherical)
    (hp : 0 < p) (Φ : UnitDiameterStatistic X (E p)) (f : E p → E p) (hf : Measurable f)
    (heq : ∀ (G : E p ≃ₗᵢ[ℝ] E p) z, f (G z) = G (f z))
    (hΦ : Φ.toFun =ᵐ[μ] fun x => f (s.toFun x)) :
    scoreOperator s Φ.toFun (Φ.memLp μ 2) =
      ((∫ x, ⟪s.toFun x, f (s.toFun x)⟫ ∂μ)/(p : ℝ)) • ContinuousLinearMap.id ℝ (E p) := by
  have happ (v : E p) : scoreOperator s Φ.toFun (Φ.memLp μ 2) v =
      ∫ x, ⟪s.toFun x, v⟫ • f (s.toFun x) ∂μ := by
    rw [scoreOperator_apply]
    apply integral_congr_ae
    filter_upwards [hΦ] with x hx
    rw [hx]
  have hcomm (G : E p ≃ₗᵢ[ℝ] E p) (v : E p) :
      scoreOperator s Φ.toFun (Φ.memLp μ 2) (G v) =
      G (scoreOperator s Φ.toFun (Φ.memLp μ 2) v) := by
    simp only [happ]
    have he := ((hs G).comp
      ((((continuous_id.inner (𝕜 := ℝ) continuous_const).measurable).fun_smul hf) :
        Measurable (fun z : E p => ⟪z, G v⟫ • f z))).integral_eq
    simp only [Function.comp_apply, id_eq, heq, G.inner_map_map] at he
    rw [he]
    simpa using G.toLinearIsometry.integral_comp_comm (fun x => ⟪s.toFun x, v⟫ • f (s.toFun x))
  obtain ⟨a, ha⟩ := exists_scalar_of_commutes_isometries _ hcomm
  have htrace := scoreOperator_hilbertSchmidt_pairing s Φ (ContinuousLinearMap.id ℝ (E p))
  rw [ha] at htrace
  simp [inner_smul_right] at htrace
  have hpair : (∫ x, ⟪s.toFun x, Φ.toFun x⟫ ∂μ) =
      ∫ x, ⟪s.toFun x, f (s.toFun x)⟫ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hΦ] with x hx
    rw [hx]
  rw [hpair] at htrace
  rw [ha]
  congr 1
  apply (eq_div_iff (by positivity : (p : ℝ) ≠ 0)).mpr
  nlinarith

/-- The normalized score direction is a globally valid diameter-one statistic,
including the zero-score atom. -/
def directionStatistic (s : Score μ p) : UnitDiameterStatistic X (E p) where
  toFun x := (1/2 : ℝ) • unitDirection (s.memLp.aestronglyMeasurable.mk s.toFun x)
  measurable_toFun := measurable_const.fun_smul (unitDirection_measurable.comp
    s.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  diameter_le x y := by
    have hb (z : E p) : ‖(1/2 : ℝ) • unitDirection z‖ ≤ 1/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
      linarith [unitDirection_norm_le z]
    exact (norm_sub_le _ _).trans (by
      linarith [hb (s.memLp.aestronglyMeasurable.mk s.toFun x),
        hb (s.memLp.aestronglyMeasurable.mk s.toFun y)])

omit [IsProbabilityMeasure μ] in
theorem directionStatistic_ae_eq (s : Score μ p) :
    (directionStatistic s).toFun =ᵐ[μ] fun x => (1/2 : ℝ) • unitDirection (s.toFun x) := by
  filter_upwards [s.memLp.aestronglyMeasurable.ae_eq_mk] with x hx
  change (1/2 : ℝ) • unitDirection (s.memLp.aestronglyMeasurable.mk s.toFun x) = _
  rw [← hx]

/-- Exact privacy-endpoint calibration depends only on the mean radius. -/
theorem directionStatistic_scoreOperator (s : Score μ p) (hs : s.IsSpherical) (hp : 0 < p) :
    scoreOperator s (directionStatistic s).toFun ((directionStatistic s).memLp μ 2) =
      ((∫ x, ‖s.toFun x‖ ∂μ)/(2*(p : ℝ))) • ContinuousLinearMap.id ℝ (E p) := by
  rw [sphericalScore_equivariant_scoreOperator s hs hp (directionStatistic s)
    (fun z => (1/2 : ℝ) • unitDirection z) (measurable_const.fun_smul unitDirection_measurable)
    (by intro G z; simp only [unitDirection_isometry, map_smul]) (directionStatistic_ae_eq s)]
  simp only [inner_smul_right, unitDirection_inner, integral_const_mul]
  congr 1
  ring

theorem Score.norm_mean_pos_of_secondMoment (s : Score μ p)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) : 0 < ∫ x, ‖s.toFun x‖ ∂μ := by
  have hn : 0 ≤ ∫ x, ‖s.toFun x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  apply lt_of_le_of_ne hn
  intro hz
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => norm_nonneg (s.toFun x))
    (s.memLp.integrable (by norm_num)).norm).mp hz.symm
  have he : (∫ x, ‖s.toFun x‖^2 ∂μ) = 0 := by
    calc
      _ = ∫ x : X, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        change ‖s.toFun x‖ = 0 at hx
        rw [hx, zero_pow (by decide : 2 ≠ 0)]
      _ = 0 := integral_zero _ _
  linarith

omit [IsProbabilityMeasure μ] in
theorem Score.IsSpherical.fisherMatrix_posDef {s : Score μ p} (hs : s.IsSpherical)
    (hsecond : 0 < ∫ x, ‖s.toFun x‖^2 ∂μ) : (operatorMatrix p (fisherInformation s)).PosDef := by
  have hp := s.pos_dimension_of_secondMoment hsecond
  have he : operatorMatrix p (fisherInformation s) =
      ((∫ x, ‖s.toFun x‖^2 ∂μ)/(p : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [hs.fisher_eq_scalar hp, map_smul]
    congr 1
    exact LinearMap.toMatrix_id _
  rw [he]
  exact Matrix.PosDef.one.smul (div_pos hsecond (by exact_mod_cast hp))

end FormalDP

namespace FormalDP
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : ℕ}

omit [IsProbabilityMeasure μ] in
/-- The score pushforward law is invariant under every orthogonal matrix action. -/
theorem Score.IsSpherical.orthogonalLaw_preserving {s : Score μ p} (hs : s.IsSpherical)
    (G : Orthogonal p) :
    MeasurePreserving (orthogonalOperator G) (μ.map s.toFun) (μ.map s.toFun) := by
  refine ⟨(orthogonalOperator G).continuous.measurable, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (orthogonalOperator G).continuous.measurable.aemeasurable
    s.memLp.aemeasurable]
  exact (hs (orthogonalIsometry G)).map_eq.symm

/-- Under a spherical score law, Haar averaging preserves centering and full calibration,
and does not increase the quadratic term. The score need only be almost everywhere measurable. -/
theorem Score.IsSpherical.orthogonalAverage_moments {s : Score μ p} (hs : s.IsSpherical)
    {ψ : E p → E p} (hψ : StronglyMeasurable ψ) {C : ℝ} (hC : ∀ v, ‖ψ v‖ ≤ C)
    (hmean : ∫ x, ψ (s.toFun x) ∂μ = 0)
    (hcal : ∀ h : E p, (∫ x, ⟪s.toFun x, h⟫ • ψ (s.toFun x) ∂μ) = h) :
    (∫ x, orthogonalAverage ψ (s.toFun x) ∂μ) = 0 ∧
    (∀ h : E p, (∫ x, ⟪s.toFun x, h⟫ • orthogonalAverage ψ (s.toFun x) ∂μ) = h) ∧
    (∫ x, ‖orthogonalAverage ψ (s.toFun x)‖^2 ∂μ) ≤ ∫ x, ‖ψ (s.toFun x)‖^2 ∂μ := by
  let P := μ.map s.toFun
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff s.memLp.aemeasurable).mpr inferInstance
  have hId : MemLp (id : E p → E p) 2 P :=
    (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable s.memLp.aemeasurable).mpr
      (by simpa only [Function.comp_def, id_eq] using s.memLp)
  have hm : (∫ v, ψ v ∂P) = 0 := by
    rw [show (∫ v, ψ v ∂P) = ∫ x, ψ (s.toFun x) ∂μ from
      integral_map s.memLp.aemeasurable hψ.aestronglyMeasurable]
    exact hmean
  have hc (h : E p) : (∫ v, ⟪v, h⟫ • ψ v ∂P) = h := by
    rw [show (∫ v, ⟪v, h⟫ • ψ v ∂P) = ∫ x, ⟪s.toFun x, h⟫ • ψ (s.toFun x) ∂μ from
      integral_map s.memLp.aemeasurable ((continuous_id.inner (𝕜 := ℝ) continuous_const).stronglyMeasurable.fun_smul hψ).aestronglyMeasurable]
    exact hcal h
  have ha := stronglyMeasurable_orthogonalAverage hψ
  have ha0 := integral_orthogonalAverage_eq_zero hψ hC hm hs.orthogonalLaw_preserving
  have ha1 := integral_orthogonalAverage_calibrated hψ hC hId hc hs.orthogonalLaw_preserving
  have ha2 := integral_norm_orthogonalAverage_sq_le (P := P) hψ hC hs.orthogonalLaw_preserving
  rw [integral_map s.memLp.aemeasurable ha.aestronglyMeasurable] at ha0
  have hcal' (h : E p) : (∫ x, ⟪s.toFun x, h⟫ • orthogonalAverage ψ (s.toFun x) ∂μ) = h := by
    have he : (∫ v, ⟪v, h⟫ • orthogonalAverage ψ v ∂P) =
        ∫ x, ⟪s.toFun x, h⟫ • orthogonalAverage ψ (s.toFun x) ∂μ :=
      integral_map s.memLp.aemeasurable
        (show AEStronglyMeasurable (fun v : E p => ⟪v, h⟫ • orthogonalAverage ψ v) P from
          ((continuous_id.inner (𝕜 := ℝ) continuous_const).stronglyMeasurable.fun_smul ha).aestronglyMeasurable)
    exact he.symm.trans (ha1 h)
  have heA : (∫ v, ‖orthogonalAverage ψ v‖^2 ∂P) =
      ∫ x, ‖orthogonalAverage ψ (s.toFun x)‖^2 ∂μ :=
    integral_map s.memLp.aemeasurable
      (show AEStronglyMeasurable (fun v => ‖orthogonalAverage ψ v‖^2) P from (ha.norm.pow 2).aestronglyMeasurable)
  have heψ : (∫ v, ‖ψ v‖^2 ∂P) = ∫ x, ‖ψ (s.toFun x)‖^2 ∂μ :=
    integral_map s.memLp.aemeasurable
      (show AEStronglyMeasurable (fun v => ‖ψ v‖^2) P from (hψ.norm.pow 2).aestronglyMeasurable)
  rw [heA, heψ] at ha2
  exact ⟨ha0, hcal', ha2⟩

/-- An independent scalar multiplier preserves the spherical law of a design.
Independence is imposed on the actual design, so no hidden direction at radius zero is constrained. -/
theorem independentScalarScore_isSpherical (s : Score μ p) {A : X → ℝ} {D : X → E p}
    (hA : AEMeasurable A μ) (hInd : IndepFun A D μ)
    (hSphere : ∀ G : E p ≃ₗᵢ[ℝ] E p, IdentDistrib D (fun x => G (D x)) μ μ)
    (hS : s.toFun =ᵐ[μ] fun x => A x • D x) : s.IsSpherical := by
  intro G
  have hind : IndepFun A (fun x => G (D x)) μ := by
    simpa only [Function.comp_def, id_eq] using hInd.comp measurable_id G.continuous.measurable
  have hj := (IdentDistrib.refl hA).prodMk (hSphere G) hInd hind
  have hd := hj.comp (measurable_fst.fun_smul measurable_snd : Measurable (fun z : ℝ × E p => z.1 • z.2))
  have he := IdentDistrib.of_ae_eq s.memLp.aestronglyMeasurable.aemeasurable hS
  apply he.trans
  apply IdentDistrib.trans _ (he.comp G.continuous.measurable).symm
  simpa only [Function.comp_def, map_smul] using hd

omit [IsProbabilityMeasure μ] in
/-- The first radius moment factors under independence of the amplitude and actual design. -/
theorem independentScalarScore_norm_mean (s : Score μ p) {A : X → ℝ} {D : X → E p}
    (hA : AEMeasurable A μ) (hD : AEMeasurable D μ) (hInd : IndepFun A D μ)
    (hS : s.toFun =ᵐ[μ] fun x => A x • D x) :
    (∫ x, ‖s.toFun x‖ ∂μ) = (∫ x, |A x| ∂μ)*(∫ x, ‖D x‖ ∂μ) := by
  have he : (fun x => ‖s.toFun x‖) =ᵐ[μ] fun x => |A x| *‖D x‖ := by
    filter_upwards [hS] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs]
  rw [integral_congr_ae he]
  simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply] using
    (hInd.comp continuous_norm.measurable continuous_norm.measurable).integral_mul_eq_mul_integral
      hA.norm.aestronglyMeasurable hD.norm.aestronglyMeasurable

end FormalDP
