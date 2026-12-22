import FormalDP.Privacy.ProfileUniform
import FormalDP.Privacy.ProfileLaplace
import FormalDP.Probability.TruncatedLaplaceLimits
import FormalDP.PrivateStatistics.Risk.ScalarProfileMoment
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Scalar profile endpoint constants

This module gives a single named constant for the scalar profile problem.
The two endpoint values are kept as separate simplification theorems, while
the interior value is identified with the exact second moment of the
truncated-Laplace law at the manuscript's support radius.  No minimax claim
is made here; the lower-bound theorem and the profile feasibility theorem
remain separate interfaces.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FormalDP

/- The dimensionless threshold appearing in the interior optimizer. -/
def scalarProfileInteriorThreshold (κ : ℝ) : ℝ :=
  Real.log (1 + κ / (2 * (1 - κ)))

/- The scalar profile second-moment constant, including both endpoint
   conventions.  The interior branch is intentionally total; its use as an
   optimizer is restricted below to `0 < κ < 1`. -/
def scalarProfileMoment (κ : ℝ) : ℝ :=
  if κ = 0 then 1 / 12 else if κ = 1 then 2 else
    truncatedLaplaceMomentProfile (scalarProfileInteriorThreshold κ) / κ ^ 2

@[simp] theorem scalarProfileMoment_zero : scalarProfileMoment 0 = 1 / 12 := by
  simp [scalarProfileMoment]

@[simp] theorem scalarProfileMoment_one : scalarProfileMoment 1 = 2 := by
  simp [scalarProfileMoment]

theorem scalarProfileInteriorThreshold_pos {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) :
    0 < scalarProfileInteriorThreshold κ := by
  unfold scalarProfileInteriorThreshold
  apply Real.log_pos
  have hden : 0 < 2 * (1 - κ) := by linarith
  have hratio : 0 < κ / (2 * (1 - κ)) := div_pos hκ hden
  linarith

theorem scalarProfileMoment_eq_truncatedLaplaceLaw_integral_sq
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    scalarProfileMoment κ =
      ∫ x : ℝ, x ^ 2 ∂truncatedLaplaceLaw κ
        (scalarProfileInteriorThreshold κ / κ) := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hκone : κ ≠ 1 := ne_of_lt hκ1
  have ht : 0 < scalarProfileInteriorThreshold κ :=
    scalarProfileInteriorThreshold_pos hκ hκ1
  have hL : 0 < scalarProfileInteriorThreshold κ / κ := div_pos ht hκ
  have hκL : κ * (scalarProfileInteriorThreshold κ / κ) =
      scalarProfileInteriorThreshold κ := by
    field_simp
  rw [truncatedLaplaceLaw_integral_sq κ
    (scalarProfileInteriorThreshold κ / κ) hκ hL]
  simp only [scalarProfileMoment, hκ0, hκone, ↓reduceIte]
  rw [hκL]
  unfold truncatedLaplaceMomentProfile
  field_simp

/-- The scalar profile risk constant is nonnegative throughout the privacy-share interval. -/
theorem scalarProfileMoment_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    0 ≤ scalarProfileMoment κ := by
  by_cases h0 : κ = 0
  · subst κ
    rw [scalarProfileMoment_zero]
    norm_num
  by_cases h1 : κ = 1
  · subst κ
    rw [scalarProfileMoment_one]
    norm_num
  rw [scalarProfileMoment_eq_truncatedLaplaceLaw_integral_sq
    (lt_of_le_of_ne hκ (Ne.symm h0)) (lt_of_le_of_ne hκ1 h1)]
  exact integral_nonneg (fun x => sq_nonneg x)

/-- The exact scalar profile constant is strictly positive at every legal share. -/
theorem scalarProfileMoment_pos {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    0 < scalarProfileMoment κ := by
  by_cases h0 : κ = 0
  · simp [h0]
  by_cases h1 : κ = 1
  · simp [h1]
  have hk0 : 0 < κ := lt_of_le_of_ne hκ (Ne.symm h0)
  have hk1 : κ < 1 := lt_of_le_of_ne hκ1 h1
  rw [scalarProfileMoment_eq_truncatedLaplaceLaw_integral_sq hk0 hk1]
  exact truncatedLaplaceLaw_integral_sq_pos _ _ hk0
    (div_pos (scalarProfileInteriorThreshold_pos hk0 hk1) hk0)

theorem uniformZeroProfileKernel_centered_secondMoment_eq_scalarProfileMoment
    (x : ℝ) :
    (∫ z : ℝ, (z - x) ^ 2 ∂uniformZeroProfileKernel.kernel x) =
      scalarProfileMoment 0 := by
  rw [uniformZeroProfileKernel_centered_secondMoment]
  simp

theorem laplaceOneProfileKernel_centered_secondMoment_eq_scalarProfileMoment
    (x : ℝ) :
    (∫ z : ℝ, (z - x) ^ 2 ∂laplaceOneProfileKernel.kernel x) =
      scalarProfileMoment 1 := by
  rw [laplaceOneProfileKernel_centered_secondMoment]
  simp

/-! The endpoint tail certificates already force the corresponding
one-sided half of the scalar constant.  This is deliberately stated without
symmetry: the stronger full endpoint values require the atomlessness and
reflection reductions supplied by the later minimax module. -/

private theorem scalarProfile_zero_tail_integrand_on_Ioc
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (2 * t) *
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 0 t) /
          Real.exp (0 * t))) =
      ENNReal.ofReal (2 * t * (1 / 2 - t)) := by
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have htail : 0 ≤ (1 / 2 : ℝ) - t := by linarith [ht.2]
  rw [dpProfileDelta_zero ht0]
  simp only [zero_mul, Real.exp_zero, div_one, max_eq_right htail]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) * t)]

theorem scalarProfile_zero_tail_integral_Ioc :
    (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
      ENNReal.ofReal (2 * t) *
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 0 t) /
          Real.exp (0 * t)))) = ENNReal.ofReal (1 / 24) := by
  have hpoly : (fun t : ℝ => 2 * t * (1 / 2 - t)) =
      (fun t : ℝ => t - 2 * t ^ 2) := by
    funext t
    ring
  have hInt : IntegrableOn
      (fun t : ℝ => 2 * t * (1 / 2 - t))
      (Set.Ioc (0 : ℝ) (1 / 2)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
    exact (by fun_prop : Continuous
      (fun t : ℝ => 2 * t * (1 / 2 - t))).intervalIntegrable 0 (1 / 2)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))]
      (fun t : ℝ => 2 * t * (1 / 2 - t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg
      (mul_nonneg (by norm_num) (le_of_lt ht.1)) (by linarith [ht.2])
  have hpolyint :
      (∫ t : ℝ in Set.Ioc (0 : ℝ) (1 / 2),
        2 * t * (1 / 2 - t)) = 1 / 24 := by
    rw [← intervalIntegral.integral_of_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2), hpoly,
      intervalIntegral.integral_sub]
    · rw [integral_id, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    · exact continuous_id.intervalIntegrable 0 (1 / 2)
    · exact ((continuous_pow 2).intervalIntegrable (0 : ℝ) (1 / 2)).const_mul 2
  calc
    (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 0 t) /
            Real.exp (0 * t)))) =
        ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (2 * t * (1 / 2 - t)) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact scalarProfile_zero_tail_integrand_on_Ioc ht
    _ = ENNReal.ofReal
        (∫ t : ℝ in Set.Ioc (0 : ℝ) (1 / 2),
          2 * t * (1 / 2 - t)) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
    _ = ENNReal.ofReal (1 / 24) := by rw [hpolyint]

theorem additiveProfile_secondMoment_lower_bound_kappa_zero
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel 0 ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hhalf : (μ (Ioi (0 : ℝ))).toReal = (1 / 2 : ℝ)) :
    ENNReal.ofReal (scalarProfileMoment 0 / (2 : ℝ)) ≤
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := by
  have hbase := additiveProfile_secondMoment_lower_bound μ K hK
    (by norm_num) (by norm_num) hhalf
  have hsubset : Set.Ioc (0 : ℝ) (1 / 2) ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact ht.1
  have hmono :
      (∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 0 t) /
            Real.exp (0 * t)))) ≤
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 0 t) /
            Real.exp (0 * t)))) := by
    apply lintegral_mono'
      (Measure.restrict_mono hsubset (le_refl (volume : Measure ℝ)))
    exact fun _ => le_rfl
  calc
    ENNReal.ofReal (scalarProfileMoment 0 / (2 : ℝ)) =
        ENNReal.ofReal (1 / 24 : ℝ) := by
      congr 1
      norm_num [scalarProfileMoment]
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 0 t) /
            Real.exp (0 * t))) := by
      rw [scalarProfile_zero_tail_integral_Ioc]
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 0 t) /
            Real.exp (0 * t))) := hmono
    _ ≤ (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := hbase.ge

private theorem scalarProfile_one_tail_integrand
    {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    ENNReal.ofReal (2 * t) *
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 1 t) /
          Real.exp (1 * t))) =
      ENNReal.ofReal (t * Real.exp (-t)) := by
  have hpos : 0 ≤ (1 / 2 : ℝ) / Real.exp t := by positivity
  rw [dpProfileDelta_one]
  simp only [one_mul, sub_zero, max_eq_right hpos]
  have he : (1 / 2 : ℝ) / Real.exp t =
      (1 / 2 : ℝ) * Real.exp (-t) := by
    rw [Real.exp_neg]
    ring
  rw [he]
  rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (le_of_lt ht))]
  congr 1
  ring

theorem scalarProfile_one_tail_integral :
    (∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * t) *
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 1 t) /
          Real.exp (1 * t)))) = ENNReal.ofReal (1 : ℝ) := by
  have hInt : IntegrableOn (fun t : ℝ => t * Real.exp (-t))
      (Set.Ioi (0 : ℝ)) := by
    have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpow : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hpow, Real.rpow_one]
    simp [mul_comm]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t : ℝ => t * Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
  have hInt_value :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), t * Real.exp (-t)) = 1 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (2 : ℝ)) (r := (1 : ℝ)) (by norm_num) (by norm_num)
    convert h using 1 <;>
      norm_num [Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  calc
    (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 1 t) /
            Real.exp (1 * t)))) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t * Real.exp (-t)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact scalarProfile_one_tail_integrand ht
    _ = ENNReal.ofReal
        (∫ t : ℝ in Set.Ioi (0 : ℝ), t * Real.exp (-t)) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
    _ = ENNReal.ofReal (1 : ℝ) := by rw [hInt_value]

theorem additiveProfile_secondMoment_lower_bound_kappa_one
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel 1 ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hhalf : (μ (Ioi (0 : ℝ))).toReal = (1 / 2 : ℝ)) :
    ENNReal.ofReal (scalarProfileMoment 1 / (2 : ℝ)) ≤
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := by
  have hbase := additiveProfile_secondMoment_lower_bound μ K hK
    (by norm_num) (by norm_num) hhalf
  calc
    ENNReal.ofReal (scalarProfileMoment 1 / (2 : ℝ)) =
        ENNReal.ofReal (1 : ℝ) := by
      congr 1
      norm_num [scalarProfileMoment]
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) *
          ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta 1 t) /
            Real.exp (1 * t))) := by
      rw [scalarProfile_one_tail_integral]
    _ ≤ (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := hbase.ge

end FormalDP

namespace FormalDP
open Filter Asymptotics
open scoped Topology

private theorem real_log_linear_remainder :
    (fun t : ℝ => Real.log (1 + t) - t) =O[𝓝 0] (fun t => t ^ 2) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))
  obtain ⟨C, hC⟩ := isBigO_iff.mp (Complex.log_sub_self_isBigO.comp_tendsto ht)
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t ht
  have he : (Complex.log (1 + (t : ℂ)) - (t : ℂ)).re = Real.log (1 + t) - t := by
    rw [Complex.sub_re, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.log_ofReal_re, Complex.ofReal_re]
  calc
    ‖Real.log (1 + t) - t‖ = |(Complex.log (1 + (t : ℂ)) - (t : ℂ)).re| := by rw [he]; rfl
    _ ≤ ‖Complex.log (1 + (t : ℂ)) - (t : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ C * ‖(t : ℂ) ^ 2‖ := ht
    _ = C * ‖t ^ 2‖ := by rw [← Complex.ofReal_pow, Complex.norm_real]

/-- The unnumbered zero-share threshold expansion in DP supplement S3:
log(1 + κ / (2(1−κ))) = κ/2 + O(κ²), without a one-sided restriction. -/
theorem scalarProfileInteriorThreshold_taylor_zero :
    (fun κ : ℝ => scalarProfileInteriorThreshold κ - κ / 2)
      =O[𝓝 0] (fun κ => κ ^ 2) := by
  let u : ℝ → ℝ := fun κ => κ / (2 * (1 - κ))
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := by
    dsimp [u]
    convert! tendsto_id.div (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id))
      (by norm_num : (2 : ℝ) * (1 - 0) ≠ 0) using 1
    norm_num
  have hv : Tendsto (fun κ : ℝ => (2 * (1 - κ))⁻¹) (𝓝 0) (𝓝 (1 / 2)) := by
    have h : ContinuousAt (fun κ : ℝ => (2 * (1 - κ))⁻¹) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto
  have hu : u =O[𝓝 0] (fun κ : ℝ => κ) := by
    simpa only [u, div_eq_mul_inv, mul_one] using
      (isBigO_refl (fun κ : ℝ => κ) (𝓝 0)).mul
        (isBigO_const_of_tendsto hv (one_ne_zero (α := ℝ)))
  have hlog : (fun κ => Real.log (1 + u κ) - u κ) =O[𝓝 0] (fun κ : ℝ => κ ^ 2) :=
    (real_log_linear_remainder.comp_tendsto hu0).trans (hu.pow 2)
  have hrat : (fun κ => u κ - κ / 2) =O[𝓝 0] (fun κ : ℝ => κ ^ 2) := by
    have h := (isBigO_refl (fun κ : ℝ => κ ^ 2) (𝓝 0)).mul
      (isBigO_const_of_tendsto hv (one_ne_zero (α := ℝ)))
    simp only [mul_one] at h
    apply h.congr' _ (Filter.EventuallyEq.refl _ _)
    filter_upwards [show ∀ᶠ κ : ℝ in 𝓝 0, κ ≠ 1 from
      eventually_ne_nhds (by norm_num : (0 : ℝ) ≠ 1)] with κ hκ
    dsimp [u]
    field_simp [sub_ne_zero.mpr hκ.symm]
    ring
  simpa only [scalarProfileInteriorThreshold, u, sub_add_sub_cancel] using hlog.add hrat

end FormalDP
