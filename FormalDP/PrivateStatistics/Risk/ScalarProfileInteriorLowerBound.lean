import FormalDP.PrivateStatistics.Risk.ScalarProfileConstant

/-!
# Scalar interior profile lower bound

This file evaluates the survival certificate on the positive half-line for
`0 < κ < 1`.  It supplies the exact one-sided second-moment value of the
canonical truncated-Laplace profile; no minimax statement is made here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

theorem scalarProfileInterior_tail_delta_at_radius
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    dpProfileDelta κ
        (scalarProfileInteriorThreshold κ / κ) = (1 / 2 : ℝ) := by
  rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκ]
  have hden : 0 < 1 - κ := sub_pos.mpr hκ1
  have harg : 0 < 1 + κ / (2 * (1 - κ)) := by positivity
  have hexp : Real.exp (κ *
      (scalarProfileInteriorThreshold κ / κ)) =
      1 + κ / (2 * (1 - κ)) := by
    rw [show κ * (scalarProfileInteriorThreshold κ / κ) =
      scalarProfileInteriorThreshold κ by field_simp]
    exact Real.exp_log harg
  rw [hexp]
  field_simp
  ring

private theorem scalarProfileInterior_tail_integrand
    {κ t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    (ht : t ∈ Set.Ioc (0 : ℝ)
      (scalarProfileInteriorThreshold κ / κ)) :
    ENNReal.ofReal (2 * t) *
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
          Real.exp (κ * t))) =
      ENNReal.ofReal
        (t * (((2 - κ) / κ) * Real.exp (-κ * t) -
          2 * (1 - κ) / κ)) := by
  have hL : 0 < scalarProfileInteriorThreshold κ / κ := by
    exact div_pos (scalarProfileInteriorThreshold_pos hκ hκ1) hκ
  have hmono : dpProfileDelta κ t ≤
      dpProfileDelta κ (scalarProfileInteriorThreshold κ / κ) := by
    unfold dpProfileDelta
    exact mul_le_mul_of_nonneg_left
      (dpProfilePhi_mono hκ.le ht.1.le ht.2)
      (sub_nonneg.mpr hκ1.le)
  have htail : 0 ≤ (1 / 2 - dpProfileDelta κ t) := by
    rw [scalarProfileInterior_tail_delta_at_radius hκ hκ1] at hmono
    linarith
  have hexppos : 0 < Real.exp (κ * t) := Real.exp_pos _
  rw [max_eq_right (div_nonneg htail hexppos.le)]
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) ht.1.le)]
  congr 1
  have hneg : Real.exp (-κ * t) = (Real.exp (κ * t))⁻¹ := by
    rw [show -κ * t = -(κ * t) by ring, Real.exp_neg]
  rw [hneg]
  rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκ]
  field_simp [hexppos.ne']
  ring

theorem scalarProfileInterior_tail_integral
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    (∫⁻ t in Set.Ioc (0 : ℝ)
        (scalarProfileInteriorThreshold κ / κ),
      ENNReal.ofReal (2 * t) *
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
          Real.exp (κ * t)))) =
      ENNReal.ofReal (scalarProfileMoment κ / (2 : ℝ)) := by
  let f : ℝ → ℝ := fun t =>
    t * (((2 - κ) / κ) * Real.exp (-κ * t) -
      2 * (1 - κ) / κ)
  let L : ℝ := scalarProfileInteriorThreshold κ / κ
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (scalarProfileInteriorThreshold_pos hκ hκ1) hκ
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hInt : IntegrableOn f (Set.Ioc (0 : ℝ) L) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
    exact hfcont.intervalIntegrable 0 L
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) L)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hmono : dpProfileDelta κ t ≤ dpProfileDelta κ L := by
      unfold dpProfileDelta
      exact mul_le_mul_of_nonneg_left
        (dpProfilePhi_mono hκ.le ht.1.le (by exact ht.2))
        (sub_nonneg.mpr hκ1.le)
    have hdeltaL : dpProfileDelta κ L = (1 / 2 : ℝ) := by
      dsimp [L]
      exact scalarProfileInterior_tail_delta_at_radius hκ hκ1
    have htail : 0 ≤ (1 / 2 - dpProfileDelta κ t) := by
      rw [hdeltaL] at hmono
      linarith
    have hexppos : 0 < Real.exp (κ * t) := Real.exp_pos _
    have hform : f t =
        2 * t * ((1 / 2 - dpProfileDelta κ t) /
          Real.exp (κ * t)) := by
      dsimp [f]
      rw [dpProfileDelta, dpProfilePhi_eq_exp_sub_one_div hκ]
      have hneg : Real.exp (-κ * t) = (Real.exp (κ * t))⁻¹ := by
        rw [show -κ * t = -(κ * t) by ring, Real.exp_neg]
      rw [hneg]
      field_simp [hexppos.ne']
      ring
    rw [hform]
    exact mul_nonneg
      (mul_nonneg (by norm_num) ht.1.le)
      (div_nonneg htail hexppos.le)
  have hcalc : (∫ t : ℝ in Set.Ioc (0 : ℝ) L, f t) =
      scalarProfileMoment κ / (2 : ℝ) := by
    let F : ℝ → ℝ := fun t =>
      -((2 - κ) / κ) * (t / κ + 1 / κ ^ 2) * Real.exp (-κ * t) -
        ((1 - κ) / κ) * t ^ 2
    have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := by
      intro t
      have hpoly : HasDerivAt (fun y : ℝ => y / κ + 1 / κ ^ 2)
          (1 / κ) t := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id t).div_const κ).add_const (1 / κ ^ 2)
      have hexp : HasDerivAt (fun y : ℝ => Real.exp (-κ * y))
          (Real.exp (-κ * t) * (-κ)) t := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id t).const_mul (-κ)).exp
      have hprod := (hpoly.mul hexp).const_mul (-((2 - κ) / κ))
      have hquad : HasDerivAt (fun y : ℝ =>
          -((1 - κ) / κ) * y ^ 2)
          (-((1 - κ) / κ) * (2 * t)) t := by
        simpa [pow_one] using
          (hasDerivAt_pow 2 t).const_mul (-((1 - κ) / κ))
      have hsum := hprod.add hquad
      have hfun : F =
          (fun y => -((2 - κ) / κ) *
            ((y / κ + 1 / κ ^ 2) * Real.exp (-κ * y)) -
            ((1 - κ) / κ) * y ^ 2) := by
        funext y
        dsimp [F]
        ring
      have hval : f t =
          -((2 - κ) / κ) *
              (1 / κ * Real.exp (-κ * t) +
                (t / κ + 1 / κ ^ 2) * (Real.exp (-κ * t) * (-κ))) +
            (-((1 - κ) / κ) * (2 * t)) := by
        dsimp [f]
        field_simp [hκ.ne']
        ring
      have hsumF : HasDerivAt F
          (-((2 - κ) / κ) *
              (1 / κ * Real.exp (-κ * t) +
                (t / κ + 1 / κ ^ 2) * (Real.exp (-κ * t) * (-κ))) +
            (-((1 - κ) / κ) * (2 * t))) t := by
        apply hsum.congr_of_eventuallyEq
        filter_upwards [] with y
        rw [hfun]
        simp only [Pi.add_apply]
        dsimp
        ring
      rw [hval]
      exact hsumF
    have hprimitive : (∫ t : ℝ in (0 : ℝ)..L, f t) = F L - F 0 := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hfcont.intervalIntegrable 0 L)
    rw [← intervalIntegral.integral_of_le hL.le, hprimitive]
    dsimp [F, L]
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hTpos : 0 < scalarProfileInteriorThreshold κ :=
      scalarProfileInteriorThreshold_pos hκ hκ1
    have harg : 0 < 1 + κ / (2 * (1 - κ)) := by positivity
    have hexpT : Real.exp (scalarProfileInteriorThreshold κ) =
        1 + κ / (2 * (1 - κ)) := by
      exact Real.exp_log harg
    have hκL : κ * (scalarProfileInteriorThreshold κ / κ) =
        scalarProfileInteriorThreshold κ := by field_simp
    have hexpL : Real.exp (-κ *
        (scalarProfileInteriorThreshold κ / κ)) =
        (Real.exp (scalarProfileInteriorThreshold κ))⁻¹ := by
      rw [show -κ * (scalarProfileInteriorThreshold κ / κ) =
        -(κ * (scalarProfileInteriorThreshold κ / κ)) by ring,
        hκL, Real.exp_neg]
    rw [hexpL, hexpT]
    simp only [scalarProfileMoment, ite_eq_right hκ0, ite_eq_right (ne_of_lt hκ1)]
    unfold truncatedLaplaceMomentProfile
    simp
    have hnegT : Real.exp (-scalarProfileInteriorThreshold κ) =
        (1 + κ / (2 * (1 - κ)))⁻¹ := by
      rw [show -scalarProfileInteriorThreshold κ =
        -(scalarProfileInteriorThreshold κ) by ring,
        Real.exp_neg, hexpT]
    rw [hnegT]
    have hdenexp : 1 - Real.exp (-scalarProfileInteriorThreshold κ) ≠ 0 := by
      have hexplt : Real.exp (-scalarProfileInteriorThreshold κ) < 1 := by
        rw [← Real.exp_zero]
        apply (Real.exp_lt_exp).mpr
        linarith
      linarith
    have hinvden : 1 - (1 + κ / (2 * (1 - κ)))⁻¹ ≠ 0 := by
      rw [← hnegT]
      exact hdenexp
    have hA : 1 + κ / (2 * (1 - κ)) = (2 - κ) / (2 * (1 - κ)) := by
      have h1κ : (1 - κ) ≠ 0 := sub_ne_zero.mpr hκ1.ne'
      field_simp [h1κ]
      ring
    have hAinv : (1 + κ / (2 * (1 - κ)))⁻¹ =
        2 * (1 - κ) / (2 - κ) := by
      rw [hA]
      have h1κ : (1 - κ) ≠ 0 := sub_ne_zero.mpr hκ1.ne'
      field_simp [h1κ, (by linarith : (2 - κ) ≠ 0)]
    have h2κ : (2 - κ) ≠ 0 := by linarith
    have hAden' : 1 - 2 * (1 - κ) / (2 - κ) =
        κ / (2 - κ) := by
      field_simp [h2κ]
      ring
    rw [hAinv, hAden']
    have h1κ : (1 - κ) ≠ 0 := sub_ne_zero.mpr hκ1.ne'
    field_simp [hκ0, h1κ, h2κ]
    ring
  calc
    (∫⁻ t in Set.Ioc (0 : ℝ) L,
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
            Real.exp (κ * t)))) =
        ∫⁻ t in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (f t) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simpa [L, f] using scalarProfileInterior_tail_integrand hκ hκ1 ht
    _ = ENNReal.ofReal (∫ t : ℝ in Set.Ioc (0 : ℝ) L, f t) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
    _ = ENNReal.ofReal (scalarProfileMoment κ / (2 : ℝ)) := by rw [hcalc]

theorem additiveProfile_secondMoment_lower_bound_of_interior
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hhalf : (μ (Ioi (0 : ℝ))).toReal = (1 / 2 : ℝ))
    (hκ : 0 < κ) (hκ1 : κ < 1) :
    ENNReal.ofReal (scalarProfileMoment κ / (2 : ℝ)) ≤
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := by
  have hbase := additiveProfile_secondMoment_lower_bound μ K hK
    hκ.le hκ1.le hhalf
  have hL : 0 < scalarProfileInteriorThreshold κ / κ := by
    exact div_pos (scalarProfileInteriorThreshold_pos hκ hκ1) hκ
  have hsubset : Set.Ioc (0 : ℝ)
      (scalarProfileInteriorThreshold κ / κ) ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact ht.1
  have hmono :
      (∫⁻ t in Set.Ioc (0 : ℝ)
          (scalarProfileInteriorThreshold κ / κ),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
            Real.exp (κ * t)))) ≤
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
            Real.exp (κ * t)))) := by
    apply lintegral_mono'
      (Measure.restrict_mono hsubset (le_refl (volume : Measure ℝ)))
    exact fun _ => le_rfl
  calc
    ENNReal.ofReal (scalarProfileMoment κ / (2 : ℝ)) =
        (∫⁻ t in Set.Ioc (0 : ℝ)
          (scalarProfileInteriorThreshold κ / κ),
          ENNReal.ofReal (2 * t) *
            ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
              Real.exp (κ * t)))) := by
      symm
      exact scalarProfileInterior_tail_integral hκ hκ1
    _ ≤ (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
            Real.exp (κ * t)))) := hmono
    _ ≤ (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := hbase.ge

end FormalDP
