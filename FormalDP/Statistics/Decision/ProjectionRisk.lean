import FormalDP.Statistics.Decision.QuadraticRisk
import FormalDP.Analysis.LocalInverse
import FormalDP.LinearAlgebra.Factorization

/-!
# Interior projection risk

This file records a quantitative version of the fact that clipping a scalar
release is harmless at an interior target.  The estimate is stated directly
for probability measures and therefore remains independent of privacy
certificates.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace FormalDP

private theorem projectionRisk_scalarE1_norm (x : ℝ) :
    ‖scalarE1 x‖ = |x| := by
  unfold scalarE1
  rw [norm_smul]
  have hunit : ‖EuclideanSpace.basisFun (Fin 1) ℝ 0‖ = 1 := by
    exact (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  rw [hunit, Real.norm_eq_abs, mul_one]

private theorem projectionRisk_scalarE1_coord (z : E 1) :
    scalarE1 (z 0) = z := by
  ext i
  fin_cases i
  simp [scalarE1, EuclideanSpace.basisFun_apply]

private theorem projectionRisk_norm_sub_scalarE1 (z : E 1) (θ : ℝ) :
    ‖z - scalarE1 θ‖ = |z 0 - θ| := by
  have hsub : scalarE1 (z 0) - scalarE1 θ = scalarE1 (z 0 - θ) := by
    unfold scalarE1
    rw [← sub_smul]
  rw [show z - scalarE1 θ = scalarE1 (z 0) - scalarE1 θ by
    rw [projectionRisk_scalarE1_coord]]
  rw [hsub]
  exact projectionRisk_scalarE1_norm (z 0 - θ)

private theorem projectionRisk_sq_le_sq_div_of_ge
    {u d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) (hdu : d ^ 2 ≤ u) :
    u ≤ u ^ 2 / d ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  have hmul := mul_le_mul_of_nonneg_left hdu hu
  simpa [pow_two] using hmul

private theorem projectionRisk_lintegral_le_one_add_lintegral_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (L : α → ℝ≥0∞) :
    (∫⁻ x, L x ∂μ) ≤ 1 + ∫⁻ x, L x ^ 2 ∂μ := by
  calc
    (∫⁻ x, L x ∂μ) ≤ ∫⁻ x, (1 : ℝ≥0∞) + L x ^ 2 ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : L x ≤ 1
      · exact le_add_right hx
      · have h1x : (1 : ℝ≥0∞) ≤ L x := le_of_not_ge hx
        have hxx : L x ≤ L x ^ 2 := by
          simpa [pow_two] using (mul_le_mul_left h1x (L x))
        exact le_add_left hxx
    _ = 1 + ∫⁻ x, L x ^ 2 ∂μ := by
      rw [lintegral_add_left]
      · simp [IsProbabilityMeasure.measure_univ]
      · exact measurable_const

/-! ## Pointwise and probability-measure bounds -/

theorem scalarIntervalProjection_quadraticLoss_sub_le_fourth_div
    (l r : ℝ) (hlr : l ≤ r) {θ d : ℝ}
    (hθ : θ ∈ Set.Icc l r) (hd : 0 < d)
    (hdl : d ≤ θ - l) (hdr : d ≤ r - θ) (z : E 1) :
    ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2) -
        ENNReal.ofReal (‖scalarIntervalProjection l r hlr z - scalarE1 θ‖ ^ 2) ≤
      ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 4 / d ^ 2) := by
  let u : ℝ := ‖z - scalarE1 θ‖ ^ 2
  let v : ℝ := ‖scalarIntervalProjection l r hlr z - scalarE1 θ‖ ^ 2
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  have huv : v ≤ u := scalarIntervalProjection_norm_sq_le l r hlr hθ z
  have hreal : u - v ≤ ‖z - scalarE1 θ‖ ^ 4 / d ^ 2 := by
    by_cases hz : z 0 ∈ Set.Icc l r
    · have hproj := scalarIntervalProjection_eq_self l r hlr hz
      have hzcoord : scalarE1 (z 0) = z := projectionRisk_scalarE1_coord z
      have hproj' : scalarIntervalProjection l r hlr z = z := by
        rw [← hzcoord, hproj]
      have hev : v = u := by
        dsimp [v, u]
        rw [hproj']
      rw [hev]
      simp
      positivity
    · have hz' : z 0 < l ∨ r < z 0 := by
        by_cases hzl : z 0 < l
        · exact Or.inl hzl
        · right
          exact lt_of_not_ge (fun hzr => hz ⟨le_of_not_gt hzl, hzr⟩)
      have hdu : d ^ 2 ≤ u := by
        rw [show u = |z 0 - θ| ^ 2 by
          dsimp [u]
          rw [projectionRisk_norm_sub_scalarE1]
          ]
        rcases hz' with hzl | hzr
        · have habs : d ≤ |z 0 - θ| := by
            rw [abs_of_nonpos (by linarith [hθ.1])]
            linarith [hdl]
          exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 habs
        · have habs : d ≤ |z 0 - θ| := by
            rw [abs_of_nonneg (by linarith [hθ.2])]
            linarith [hdr]
          exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 habs
      have hle : u - v ≤ u := sub_le_self _ hv
      calc
        u - v ≤ u ^ 2 / d ^ 2 :=
          hle.trans (projectionRisk_sq_le_sq_div_of_ge hu hd hdu)
        _ = ‖z - scalarE1 θ‖ ^ 4 / d ^ 2 := by
          dsimp [u]
          ring
  dsimp [u, v] at hreal
  rw [← ENNReal.ofReal_sub _ hv]
  exact ENNReal.ofReal_le_ofReal hreal

theorem scalarIntervalProjection_quadraticRisk_toReal_sub_le
    (μ : Measure (E 1)) [IsProbabilityMeasure μ]
    (l r : ℝ) (hlr : l ≤ r) {θ d : ℝ}
    (hθ : θ ∈ Set.Icc l r) (hd : 0 < d)
    (hdl : d ≤ θ - l) (hdr : d ≤ r - θ)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h4 : (∫⁻ z : E 1, ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 4) ∂μ) ≤ C) :
    |(∫⁻ z : E 1, ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2) ∂μ).toReal -
        (∫⁻ z : E 1,
          ENNReal.ofReal (‖scalarIntervalProjection l r hlr z - scalarE1 θ‖ ^ 2) ∂μ).toReal| ≤
      C.toReal / d ^ 2 := by
  let L : E 1 → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2)
  let Lp : E 1 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖scalarIntervalProjection l r hlr z - scalarE1 θ‖ ^ 2)
  have hL : Measurable L := by
    dsimp [L]
    fun_prop
  have hLp : Measurable Lp := by
    dsimp [Lp]
    exact (((Measurable.norm
      ((scalarIntervalProjection_measurable l r hlr).sub measurable_const)).pow
        measurable_const).ennreal_ofReal)
  have hLsquared : ∀ z : E 1, (L z) ^ 2 =
      ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 4) := by
    intro z
    dsimp [L]
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ ‖z - scalarE1 θ‖ ^ 2) 2]
    congr 1
    ring
  have hMoment : (∫⁻ z, (L z) ^ 2 ∂μ) ≤ C := by
    simpa only [hLsquared] using h4
  have hRisk : (∫⁻ z, L z ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC⟩)
    exact (projectionRisk_lintegral_le_one_add_lintegral_sq μ L).trans
      (by simpa [add_comm] using add_le_add_left hMoment 1)
  have hLp_le : ∀ z, Lp z ≤ L z := by
    intro z
    dsimp [Lp, L]
    exact ENNReal.ofReal_le_ofReal
      (scalarIntervalProjection_norm_sq_le l r hlr hθ z)
  have hLpRisk_le : (∫⁻ z, Lp z ∂μ) ≤ ∫⁻ z, L z ∂μ :=
    lintegral_mono hLp_le
  have hLpRisk : (∫⁻ z, Lp z ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hRisk hLpRisk_le
  have hdiff :
      (∫⁻ z, L z ∂μ) - (∫⁻ z, Lp z ∂μ) ≤
        ENNReal.ofReal (d⁻¹ ^ 2) * C := by
    rw [← lintegral_sub hLp hLpRisk (Filter.Eventually.of_forall hLp_le)]
    calc
      (∫⁻ z, L z - Lp z ∂μ) ≤
          ∫⁻ z, ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 4 / d ^ 2) ∂μ := by
        apply lintegral_mono
        intro z
        exact scalarIntervalProjection_quadraticLoss_sub_le_fourth_div
          l r hlr hθ hd hdl hdr z
      _ = ENNReal.ofReal (d⁻¹ ^ 2) *
          (∫⁻ z, ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 4) ∂μ) := by
        simp_rw [show ∀ z : E 1,
          ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 4 / d ^ 2) =
            ENNReal.ofReal (d⁻¹ ^ 2) *
              ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 4) by
          intro z
          rw [div_eq_mul_inv, ← ENNReal.ofReal_mul]
          · congr 1
            ring
          · positivity]
        rw [← lintegral_const_mul _ (by fun_prop :
          Measurable (fun z : E 1 => ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 4)))]
      _ ≤ ENNReal.ofReal (d⁻¹ ^ 2) * C :=
        mul_le_mul_right h4 _
  have hdiff_real :
      |(∫⁻ z, L z ∂μ).toReal - (∫⁻ z, Lp z ∂μ).toReal| =
        ((∫⁻ z, L z ∂μ) - (∫⁻ z, Lp z ∂μ)).toReal := by
    rw [ENNReal.toReal_sub_of_le hLpRisk_le hRisk]
    rw [abs_of_nonneg]
    exact sub_nonneg.mpr (ENNReal.toReal_mono hRisk hLpRisk_le)
  rw [show (∫⁻ z, L z ∂μ) =
      ∫⁻ z : E 1, ENNReal.ofReal (‖z - scalarE1 θ‖ ^ 2) ∂μ by rfl,
    show (∫⁻ z, Lp z ∂μ) =
      ∫⁻ z : E 1,
        ENNReal.ofReal (‖scalarIntervalProjection l r hlr z - scalarE1 θ‖ ^ 2) ∂μ by rfl,
    hdiff_real]
  calc
    ((∫⁻ z, L z ∂μ) - (∫⁻ z, Lp z ∂μ)).toReal ≤
        (ENNReal.ofReal (d⁻¹ ^ 2) * C).toReal :=
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) hdiff
    _ = C.toReal / d ^ 2 := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      field_simp [ne_of_gt hd]

/-! Weighted projection used by `eq:compact-categorical-release`. -/

section Projection
variable {d : ℕ} {C : Set (E d)}

def weightedCompactProjection (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C) (x : E d) : E d :=
  let B := (positiveDefinite_exists_linearEquiv_norm_sq hW).choose
  B.symm (compactProjection (hC.image B.continuous) (hne.image B)
    (hconv.linear_image B.toLinearMap) (B x))

theorem weightedCompactProjection_mem (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C) (x : E d) :
    weightedCompactProjection W hW hC hne hconv x ∈ C := by
  let B := (positiveDefinite_exists_linearEquiv_norm_sq hW).choose
  obtain ⟨y, hy, he⟩ := compactProjection_mem (hC.image B.continuous)
    (hne.image B) (hconv.linear_image B.toLinearMap) (B x)
  change B.symm _ ∈ C
  rw [← he, B.symm_apply_apply]
  exact hy

theorem weightedCompactProjection_eq_self (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C) {x : E d} (hx : x ∈ C) :
    weightedCompactProjection W hW hC hne hconv x = x := by
  dsimp only [weightedCompactProjection]
  rw [compactProjection_eq_self _ _ _ (mem_image_of_mem _ hx)]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

theorem weightedCompactProjection_continuous (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C) :
    Continuous (weightedCompactProjection W hW hC hne hconv) := by
  let B := (positiveDefinite_exists_linearEquiv_norm_sq hW).choose
  exact B.symm.continuous.comp ((compactProjection_lipschitz
    (hC.image B.continuous) (hne.image B) (hconv.linear_image B.toLinearMap)).continuous.comp B.continuous)

/-- The weighted projection is a nearest point for the same quadratic loss. -/
theorem weightedCompactProjection_minimizes {d : ℕ} {C : Set (E d)}
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    (x : E d) {a : E d} (ha : a ∈ C) :
    quadraticLoss W x (weightedCompactProjection W hW hC hne hconv x) ≤
      quadraticLoss W x a := by
  let B := (positiveDefinite_exists_linearEquiv_norm_sq hW).choose
  have hB := (positiveDefinite_exists_linearEquiv_norm_sq hW).choose_spec
  change ∀ z, ‖B z‖ ^ 2 = ⟪z, W z⟫ at hB
  have hp := (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex
    (hne.image B) (hC.image B.continuous).isComplete (hconv.linear_image B.toLinearMap)
    (B x))).2
  change ‖B x - compactProjection (hC.image B.continuous) (hne.image B)
    (hconv.linear_image B.toLinearMap) (B x)‖ = _ at hp
  have hmin : ‖B x - compactProjection (hC.image B.continuous) (hne.image B)
      (hconv.linear_image B.toLinearMap) (B x)‖ ≤ ‖B x - B a‖ := by
    rw [hp]
    have hb : BddBelow (Set.range (fun w : B '' C => ‖B x - (w : E d)‖)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact norm_nonneg _
    exact ciInf_le (f := fun w : B '' C => ‖B x - (w : E d)‖) hb
      ⟨B a, mem_image_of_mem B ha⟩
  unfold quadraticLoss
  apply ENNReal.ofReal_le_ofReal
  rw [← hB, ← hB, map_sub, map_sub]
  change ‖B (B.symm _) - B x‖ ^ 2 ≤ _
  rw [B.apply_symm_apply, norm_sub_rev, norm_sub_rev (B a)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hmin

theorem weightedCompactProjection_quadraticLoss_le (W : E d →L[ℝ] E d)
    (hW : PositiveDefinite W) (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    {a : E d} (ha : a ∈ C) (x : E d) :
    quadraticLoss W a (weightedCompactProjection W hW hC hne hconv x) ≤ quadraticLoss W a x := by
  let B := (positiveDefinite_exists_linearEquiv_norm_sq hW).choose
  have hB := (positiveDefinite_exists_linearEquiv_norm_sq hW).choose_spec
  change ∀ z, ‖B z‖ ^ 2 = ⟪z, W z⟫ at hB
  have hp := (compactProjection_lipschitz (hC.image B.continuous)
    (hne.image B) (hconv.linear_image B.toLinearMap)).dist_le_mul (B x) (B a)
  rw [compactProjection_eq_self _ _ _ (mem_image_of_mem B ha)] at hp
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hp
  unfold quadraticLoss
  apply ENNReal.ofReal_le_ofReal
  rw [← hB, ← hB, map_sub, map_sub]
  change ‖B (B.symm _) - B a‖ ^ 2 ≤ _
  rw [B.apply_symm_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hp

theorem mechanismRisk_weightedCompactProjection_le {X : Type*} [MeasurableSpace X] {n : ℕ}
    (M : Mechanism X (E d) n) (P : Measure (Dataset X n))
    (W : E d →L[ℝ] E d) (hW : PositiveDefinite W)
    (hC : IsCompact C) (hne : C.Nonempty) (hconv : Convex ℝ C)
    {a : E d} (ha : a ∈ C) :
    mechanismRisk (M.postprocess (weightedCompactProjection W hW hC hne hconv)
      (weightedCompactProjection_continuous W hW hC hne hconv).measurable)
      P (quadraticLoss W a) ≤ mechanismRisk M P (quadraticLoss W a) := by
  rw [mechanismRisk_postprocess _ _ _ _ _ (measurable_quadraticLoss W a)]
  apply lintegral_mono
  intro S
  apply lintegral_mono
  intro x
  exact weightedCompactProjection_quadraticLoss_le W hW hC hne hconv ha x
end Projection

end FormalDP
