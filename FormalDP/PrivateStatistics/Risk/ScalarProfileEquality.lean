import FormalDP.PrivateStatistics.Risk.ScalarProfileMinimax
import FormalDP.PrivateStatistics.Risk.ScalarProfileSurvival
import FormalDP.Privacy.ProfileTV
import FormalDP.Privacy.ProfilePullback

/-!
# Equality in the scalar additive profile moment bound

The scalar equality case in the Binomial strictness argument must not assume
symmetry or centering of the competing noise. The full profile gives two
half-line bounds with their actual masses. Sharpness of the second moment
then forces the continuous absolute-tail certificate at every positive radius.

The scalar equality
case in `subsec:binomial-transition-proof`, used by `eq:binomial-strict-bounds`.
The proof uses sharp absolute tails instead of differentiating the source's
mass-dependent integral. It retains the full additive competition class and
both endpoints, and does not claim the subsequent conditional-noise reduction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace FormalDP

/-- The sharp absolute-tail certificate, in the original scalar units. -/
def scalarProfileAbsTail (κ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * max 0 ((1/2 - dpProfileDelta κ t) / Real.exp (κ*t)))

theorem scalarProfileAbsTail_continuous (κ : ℝ) : Continuous (scalarProfileAbsTail κ) := by
  unfold scalarProfileAbsTail
  have hd := dpProfileDelta_continuous κ
  apply ENNReal.continuous_ofReal.comp
  have he : Continuous (fun t : ℝ => Real.exp (κ * t)) :=
    Real.continuous_exp.comp (continuous_const.fun_mul continuous_id)
  have hq := ((continuous_const (y := (1/2 : ℝ))).fun_sub hd).div he
    (fun t => Real.exp_ne_zero _)
  simp only [Pi.div_def] at hq
  exact continuous_const.fun_mul (continuous_const.max hq)

private theorem scalar_absTail_sum (μ : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ {a : ℝ | t < |a|} = μ (Ioi t) + μ (Iio (-t)) := by
  have he : {a : ℝ | t < |a|} = Ioi t ∪ Iio (-t) := by
    ext a
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor
    · rintro (ha | ha)
      · exact Or.inl ha
      · exact Or.inr (by linarith)
    · rintro (ha | ha)
      · exact Or.inl ha
      · exact Or.inr (by linarith)
  rw [he, measure_union _ measurableSet_Iio]
  exact Set.disjoint_left.mpr fun a ha hb => by
    change t < a at ha
    change a < -t at hb
    linarith

private theorem scalar_reflected_additive
    (μ : Measure ℝ) {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z)) (x : ℝ) :
    K.reflected.kernel x = (μ.map (fun z : ℝ => -z)).map (fun z : ℝ => x+z) := by
  rw [K.reflected_kernel_apply, hK (-x),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  ring

/-- Both tails obey the profile bound with the actual mass on their half-line. -/
theorem additiveProfile_negative_survival_lower_bound_of_mass
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    max 0 (((μ (Iio (0 : ℝ))).toReal - dpProfileDelta κ t) / Real.exp (κ*t)) ≤
      (μ (Iio (-t))).toReal := by
  let ν := μ.map (fun z : ℝ => -z)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hb := additiveProfile_survival_lower_bound_of_mass ν K.reflected
    (scalar_reflected_additive μ K hK) hκ hκ1 ht
  have he (x : ℝ) : ν (Ioi x) = μ (Iio (-x)) := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext z
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro hz <;> linarith
  simpa only [he, neg_zero] using hb

/-- The sharp absolute-tail lower bound is valid for every additive profile,
including asymmetric and noncentered noises. -/
theorem additiveProfile_absTail_lower_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    scalarProfileAbsTail κ t ≤ μ {a : ℝ | t < |a|} := by
  letI := additiveProfile_noise_noAtoms μ K hK
  have hsum : (μ (Ioi (0 : ℝ))).toReal + (μ (Iio (0 : ℝ))).toReal = 1 := by
    rw [measure_congr (Iio_ae_eq_Iic (μ := μ)),
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      ← compl_Ioi, measure_add_measure_compl measurableSet_Ioi]
    simp
  have hp := le_trans (le_max_right 0 _) (additiveProfile_survival_lower_bound_of_mass μ K hK hκ hκ1 ht)
  have hn := le_trans (le_max_right 0 _)
    (additiveProfile_negative_survival_lower_bound_of_mass μ K hK hκ hκ1 ht)
  have hreal : 2 * max 0 ((1/2 - dpProfileDelta κ t) / Real.exp (κ*t)) ≤
      (μ (Ioi t)).toReal + (μ (Iio (-t))).toReal := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
    apply max_le
    · positivity
    · have he : 2 * ((1/2 - dpProfileDelta κ t) / Real.exp (κ*t)) =
          ((μ (Ioi (0 : ℝ))).toReal - dpProfileDelta κ t) / Real.exp (κ*t) +
          ((μ (Iio (0 : ℝ))).toReal - dpProfileDelta κ t) / Real.exp (κ*t) := by
        rw [← add_div, ← mul_div_assoc]
        congr 1
        linarith
      rw [he]
      exact add_le_add hp hn
  rw [scalar_absTail_sum μ ht]
  simpa only [scalarProfileAbsTail, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top μ _)] using ENNReal.ofReal_le_ofReal hreal

/-- Translation of fixed events supplies continuity of both scalar tails. -/
theorem additiveProfile_continuous_tails
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    Continuous (fun t : ℝ => μ (Ioi t)) ∧ Continuous (fun t : ℝ => μ (Iio (-t))) := by
  have hp (t : ℝ) : K.kernel (-t) (Ioi 0) = μ (Ioi t) := by
    rw [hK, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext z
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro hz <;> linarith
  have hn (t : ℝ) : K.kernel t (Iio 0) = μ (Iio (-t)) := by
    rw [hK, Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 1
    ext z
    simp only [mem_preimage, mem_Iio]
    constructor <;> intro hz <;> linarith
  constructor
  · simpa only [Function.comp_def, hp] using
      (K.continuous_event hκ hκ1 (Ioi 0) measurableSet_Ioi).comp continuous_neg
  · simpa only [hn] using K.continuous_event hκ hκ1 (Iio 0) measurableSet_Iio

/-- Integrating the absolute-tail certificate gives the full sharp moment,
with the uniform and pure Laplace endpoints included. -/
theorem scalarProfileAbsTail_integral {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (∫⁻ t in Ioi (0 : ℝ), scalarProfileAbsTail κ t * ENNReal.ofReal (2*t)) =
      ENNReal.ofReal (scalarProfileMoment κ) := by
  have hscale (S : Set ℝ) :
      (∫⁻ t in S, scalarProfileAbsTail κ t * ENNReal.ofReal (2*t)) =
        2 * ∫⁻ t in S, ENNReal.ofReal (2*t) *
          ENNReal.ofReal (max 0 ((1/2-dpProfileDelta κ t)/Real.exp (κ*t))) := by
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (2*t) *
        ENNReal.ofReal (max 0 ((1/2-dpProfileDelta κ t)/Real.exp (κ*t)))) := by
      have hd := (dpProfileDelta_continuous κ).measurable
      fun_prop
    rw [← lintegral_const_mul 2 hm]
    apply lintegral_congr
    intro t
    simp only [scalarProfileAbsTail, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    ac_rfl
  apply le_antisymm
  · obtain ⟨A, hA⟩ := exists_scalarProfileMoment_attaining_additive hκ hκ1
    exact (scalarSecondMoment_lower_bound_of_absSurvival A.noise _
      (fun t ht => additiveProfile_absTail_lower_bound A.noise A.kernel A.additive
        hκ hκ1 ht.le)).trans hA.le
  · have htwice (x : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal (x/2) = ENNReal.ofReal x := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    by_cases h0 : κ = 0
    · subst κ
      have he := hscale (Ioc (0 : ℝ) (1/2))
      rw [scalarProfile_zero_tail_integral_Ioc] at he
      have hv : (2 : ℝ≥0∞) * ENNReal.ofReal (1/24 : ℝ) =
          ENNReal.ofReal (scalarProfileMoment 0) := by
        simpa only [scalarProfileMoment_zero, show (1/12 : ℝ)/2 = 1/24 by norm_num] using
          htwice (1/12)
      rw [hv] at he
      exact he.symm.le.trans (lintegral_mono_set (fun t ht => ht.1))
    by_cases h1 : κ = 1
    · subst κ
      rw [hscale, scalarProfile_one_tail_integral]
      norm_num
    · have hp : 0 < κ := lt_of_le_of_ne hκ (Ne.symm h0)
      have hl : κ < 1 := lt_of_le_of_ne hκ1 h1
      have he := hscale (Ioc (0 : ℝ) (scalarProfileInteriorThreshold κ / κ))
      rw [scalarProfileInterior_tail_integral hp hl, htwice] at he
      exact he.symm.le.trans (lintegral_mono_set (fun t ht => ht.1))

/-- Minimal second moment identifies the absolute tail at every positive
radius, without assuming symmetry or centering. -/
theorem additiveProfile_absTail_eq_of_minimal_secondMoment
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (scalarProfileMoment κ)) :
    ∀ t : ℝ, 0 < t → μ {a : ℝ | t < |a|} = scalarProfileAbsTail κ t := by
  have hc := additiveProfile_continuous_tails μ K hK hκ hκ1
  have ht : ContinuousOn (fun t : ℝ => μ {a : ℝ | t < |a|}) (Ioi (0 : ℝ)) := by
    apply (hc.1.add hc.2).continuousOn.congr
    intro t ht
    exact scalar_absTail_sum μ ht.le
  exact scalarSecondMoment_absSurvival_eq_of_sharp μ _
    (scalarProfileAbsTail_continuous κ).continuousOn ht
    (fun t ht => additiveProfile_absTail_lower_bound μ K hK hκ hκ1 ht.le)
    (by rw [scalarProfileAbsTail_integral hκ hκ1]; exact ENNReal.ofReal_ne_top)
    (hm.trans (scalarProfileAbsTail_integral hκ hκ1).symm)

private theorem scalar_halfLine_mass_sum
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (μ (Ioi (0 : ℝ))).toReal + (μ (Iio (0 : ℝ))).toReal = 1 := by
  rw [measure_congr (Iio_ae_eq_Iic (μ := μ)),
    ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    ← compl_Ioi, measure_add_measure_compl measurableSet_Ioi]
  simp

/-- At every non-pure share, a minimal law puts half its mass on each side
of zero. The vanishing sharp tail at its finite radius forces this balance. -/
theorem additiveProfile_half_of_minimal_secondMoment_of_lt_one
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z))
    (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hm : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (scalarProfileMoment κ)) :
    (μ (Ioi (0 : ℝ))).toReal = 1/2 := by
  obtain ⟨L, hL, hd⟩ : ∃ L : ℝ, 0 < L ∧ dpProfileDelta κ L = 1/2 := by
    by_cases h0 : κ = 0
    · subst κ
      exact ⟨1/2, by norm_num, by rw [dpProfileDelta_zero (by norm_num)]⟩
    · have hp : 0 < κ := lt_of_le_of_ne hκ (Ne.symm h0)
      exact ⟨scalarProfileInteriorThreshold κ / κ,
        div_pos (scalarProfileInteriorThreshold_pos hp hκ1) hp,
        scalarProfileInterior_tail_delta_at_radius hp hκ1⟩
  have ha := additiveProfile_absTail_eq_of_minimal_secondMoment μ K hK hκ hκ1.le hm L hL
  have hz : μ (Ioi L) + μ (Iio (-L)) = 0 := by
    simpa only [scalar_absTail_sum μ hL.le, scalarProfileAbsTail, hd,
      sub_self, zero_div, max_self, mul_zero, ENNReal.ofReal_zero] using ha
  obtain ⟨hp0, hn0⟩ := add_eq_zero.mp hz
  have hp := le_trans (le_max_right 0 _)
    (additiveProfile_survival_lower_bound_of_mass μ K hK hκ hκ1.le hL.le)
  have hn := le_trans (le_max_right 0 _)
    (additiveProfile_negative_survival_lower_bound_of_mass μ K hK hκ hκ1.le hL.le)
  rw [hp0, ENNReal.toReal_zero, hd, div_le_iff₀ (Real.exp_pos _), zero_mul] at hp
  rw [hn0, ENNReal.toReal_zero, hd, div_le_iff₀ (Real.exp_pos _), zero_mul] at hn
  letI := additiveProfile_noise_noAtoms μ K hK
  have hs := scalar_halfLine_mass_sum μ
  linarith

/-- At the pure endpoint, minimality first determines both exponential tails
with their actual (not yet assumed equal) half-line masses. -/
theorem additiveProfile_pure_tails_of_minimal_secondMoment
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel 1 ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z))
    (hm : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (scalarProfileMoment 1))
    {t : ℝ} (ht : 0 < t) :
    (μ (Ioi t)).toReal = (μ (Ioi (0 : ℝ))).toReal / Real.exp t ∧
    (μ (Iio (-t))).toReal = (μ (Iio (0 : ℝ))).toReal / Real.exp t := by
  have ha := additiveProfile_absTail_eq_of_minimal_secondMoment μ K hK
    (by norm_num) (by norm_num) hm t ht
  have hp := le_trans (le_max_right 0 _)
    (additiveProfile_survival_lower_bound_of_mass μ K hK (by norm_num) (by norm_num) ht.le)
  have hn := le_trans (le_max_right 0 _)
    (additiveProfile_negative_survival_lower_bound_of_mass μ K hK
      (by norm_num) (by norm_num) ht.le)
  simp only [dpProfileDelta_one, sub_zero, one_mul] at hp hn
  have he : scalarProfileAbsTail 1 t = ENNReal.ofReal (1 / Real.exp t) := by
    unfold scalarProfileAbsTail
    simp only [dpProfileDelta_one, sub_zero, one_mul]
    rw [max_eq_right (by positivity)]
    congr 1
    ring
  rw [scalar_absTail_sum μ ht.le, he] at ha
  have har := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    ENNReal.toReal_ofReal (by positivity)] at har
  letI := additiveProfile_noise_noAtoms μ K hK
  have hs := scalar_halfLine_mass_sum μ
  have hd : (μ (Ioi (0 : ℝ))).toReal / Real.exp t +
      (μ (Iio (0 : ℝ))).toReal / Real.exp t = 1 / Real.exp t := by rw [← add_div, hs]
  constructor <;> linarith

private theorem additiveProfile_pure_half_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel 1 ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z))
    (hm : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (scalarProfileMoment 1)) :
    1/2 ≤ (μ (Ioi (0 : ℝ))).toReal := by
  letI := additiveProfile_noise_noAtoms μ K hK
  have hineq (h : ℝ) (hh : 0 < h) :
      1 ≤ (1 + Real.exp h) * (μ (Ioi (0 : ℝ))).toReal := by
    have hp := K.profile h 0 (Ioi 0) measurableSet_Ioi
    rw [hK h, hK 0, Measure.map_apply (by fun_prop) measurableSet_Ioi,
      Measure.map_apply (by fun_prop) measurableSet_Ioi] at hp
    have hpre : (fun z : ℝ => h+z) ⁻¹' Ioi 0 = Ioi (-h) := by
      ext z
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro hz <;> linarith
    simp only [hpre, zero_add, profileFactor, profileDefect,
      dpProfileDelta_one, ENNReal.ofReal_zero, add_zero, one_mul,
      dist_zero_right, Real.norm_eq_abs, abs_of_pos hh] at hp
    have hpr : (μ (Ioi (-h))).toReal ≤ Real.exp h * (μ (Ioi (0 : ℝ))).toReal := by
      have ht : ENNReal.ofReal (Real.exp h) * μ (Ioi 0) ≠ ∞ := by finiteness
      have hr := (ENNReal.toReal_le_toReal (measure_ne_top μ _) ht).mpr hp
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos h).le] using hr
    have hs : (μ (Ioi (-h))).toReal + (μ (Iio (-h))).toReal = 1 := by
      rw [measure_congr (Iio_ae_eq_Iic (μ := μ)),
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        ← compl_Ioi, measure_add_measure_compl measurableSet_Ioi]
      simp
    have hn := (additiveProfile_pure_tails_of_minimal_secondMoment μ K hK hm hh).2
    have hn' := (eq_div_iff (Real.exp_ne_zero h)).mp hn
    have hs0 := scalar_halfLine_mass_sum μ
    have he : 0 < Real.exp h - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hh)
    have hi : (Real.exp h - 1) * 1 ≤
        (Real.exp h - 1) * ((1+Real.exp h) * (μ (Ioi (0 : ℝ))).toReal) := by
      nlinarith [mul_le_mul_of_nonneg_right hpr (Real.exp_pos h).le]
    exact (mul_le_mul_iff_right₀ he).mp hi
  have hc : Continuous (fun h : ℝ => (1+Real.exp h) * (μ (Ioi (0 : ℝ))).toReal) := by
    fun_prop
  have hlim : Tendsto (fun h : ℝ => (1+Real.exp h) * (μ (Ioi (0 : ℝ))).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1+Real.exp (0 : ℝ)) * (μ (Ioi (0 : ℝ))).toReal)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he : 1 ≤ (1+Real.exp (0 : ℝ)) * (μ (Ioi (0 : ℝ))).toReal :=
    ge_of_tendsto hlim
      (by
        filter_upwards [show Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin] with h hh
        exact hineq h hh)
  norm_num only [Real.exp_zero] at he
  linarith

/-- The pure endpoint also forces balance. Cross-origin half-line events
exclude every asymmetric two-sided exponential law. -/
theorem additiveProfile_half_of_minimal_secondMoment
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (scalarProfileMoment κ)) :
    (μ (Ioi (0 : ℝ))).toReal = 1/2 := by
  by_cases h1 : κ = 1
  · subst κ
    have hp := additiveProfile_pure_half_le μ K hK hm
    let ν := μ.map (fun z : ℝ => -z)
    letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hνm : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂ν) = ENNReal.ofReal (scalarProfileMoment 1) := by
      rw [show ν = μ.map (fun z : ℝ => -z) from rfl,
        lintegral_map (by fun_prop) (by fun_prop)]
      simpa only [neg_sq] using hm
    have hn := additiveProfile_pure_half_le ν K.reflected (scalar_reflected_additive μ K hK) hνm
    have he : ν (Ioi (0 : ℝ)) = μ (Iio (0 : ℝ)) := by
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      congr 1
      ext z
      simp
    rw [he] at hn
    letI := additiveProfile_noise_noAtoms μ K hK
    have hs := scalar_halfLine_mass_sum μ
    linarith
  · exact additiveProfile_half_of_minimal_secondMoment_of_lt_one μ K hK hκ
      (lt_of_le_of_ne hκ1 h1) hm

/-- Equality specifies each tail separately, including both privacy endpoints. -/
theorem additiveProfile_tails_of_minimal_secondMoment
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (scalarProfileMoment κ))
    {t : ℝ} (ht : 0 < t) :
    (μ (Ioi t)).toReal = max 0 ((1/2-dpProfileDelta κ t)/Real.exp (κ*t)) ∧
    (μ (Iio (-t))).toReal = max 0 ((1/2-dpProfileDelta κ t)/Real.exp (κ*t)) := by
  letI := additiveProfile_noise_noAtoms μ K hK
  have hhalf := additiveProfile_half_of_minimal_secondMoment μ K hK hκ hκ1 hm
  have hneg : (μ (Iio (0 : ℝ))).toReal = 1/2 := by
    have hs := scalar_halfLine_mass_sum μ
    linarith
  have hp := additiveProfile_survival_lower_bound μ K hK hκ hκ1 hhalf ht.le
  have hn := additiveProfile_negative_survival_lower_bound_of_mass μ K hK hκ hκ1 ht.le
  rw [hneg] at hn
  have ha := additiveProfile_absTail_eq_of_minimal_secondMoment μ K hK hκ hκ1 hm t ht
  rw [scalar_absTail_sum μ ht.le] at ha
  have har := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    scalarProfileAbsTail, ENNReal.toReal_ofReal (by positivity)] at har
  constructor <;> linarith

/-- The minimizing scalar additive law is unique in the full competition
class; neither competitor is assumed symmetric or centered. -/
theorem additiveProfile_noise_eq_of_minimal_secondMoment
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {κ : ℝ}
    (K L : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z))
    (hL : ∀ x : ℝ, L.kernel x = ν.map (fun z : ℝ => x+z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hμ : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (scalarProfileMoment κ))
    (hν : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂ν) = ENNReal.ofReal (scalarProfileMoment κ)) :
    μ = ν := by
  letI := additiveProfile_noise_noAtoms μ K hK
  letI := additiveProfile_noise_noAtoms ν L hL
  apply Measure.ext_of_Iic
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  by_cases hx : x < 0
  · have hp := (additiveProfile_tails_of_minimal_secondMoment μ K hK hκ hκ1 hμ (neg_pos.mpr hx)).2
    have hq := (additiveProfile_tails_of_minimal_secondMoment ν L hL hκ hκ1 hν (neg_pos.mpr hx)).2
    have heμ : μ (Iio x) = μ (Iic x) := measure_congr (Iio_ae_eq_Iic (μ := μ))
    have heν : ν (Iio x) = ν (Iic x) := measure_congr (Iio_ae_eq_Iic (μ := ν))
    rw [← heμ, ← heν]
    simpa only [neg_neg] using hp.trans hq.symm
  · have he : (μ (Ioi x)).toReal = (ν (Ioi x)).toReal := by
      rcases eq_or_lt_of_le (le_of_not_gt hx) with hzero | hpos
      · subst x
        exact (additiveProfile_half_of_minimal_secondMoment μ K hK hκ hκ1 hμ).trans
          (additiveProfile_half_of_minimal_secondMoment ν L hL hκ hκ1 hν).symm
      · exact (additiveProfile_tails_of_minimal_secondMoment μ K hK hκ hκ1 hμ hpos).1.trans
          (additiveProfile_tails_of_minimal_secondMoment ν L hL hκ hκ1 hν hpos).1.symm
    have hs (ξ : Measure ℝ) [IsProbabilityMeasure ξ] :
        (ξ (Ioi x)).toReal + (ξ (Iic x)).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top ξ _) (measure_ne_top ξ _),
        ← compl_Ioi, measure_add_measure_compl measurableSet_Ioi]
      simp
    have hsμ := hs μ
    have hsν := hs ν
    linarith

/-- The complete equality case: among all feasible additive scalar laws,
the sharp moment is attained exactly by the canonical uniform, truncated
Laplace, or Laplace law. -/
theorem additiveProfile_secondMoment_eq_iff_optimalLaw
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (scalarProfileMoment κ) ↔
      μ = scalarProfileOptimalLaw κ := by
  obtain ⟨A, hA, hm⟩ := exists_scalarProfileMoment_attaining_additive_eq_optimalLaw hκ hκ1
  constructor
  · intro hμ
    exact (additiveProfile_noise_eq_of_minimal_secondMoment μ A.noise K A.kernel
      hK A.additive hκ hκ1 hμ hm).trans hA
  · intro hμ
    rw [hμ, ← hA]
    exact hm

private theorem scalar_div_map_mul (μ : Measure ℝ) {d : ℝ} (hd : d ≠ 0) :
    (μ.map (fun z : ℝ => z/d)).map (fun z : ℝ => d*z) = μ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := μ) using 1
  congr 1
  funext z
  simp only [Function.comp_apply, id_eq]
  field_simp

private theorem scalar_scaled_profile_normalized
    (μ : Measure ℝ) {κ d : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => d*x+z)) (hd : d ≠ 0)
    (x : ℝ) :
    (K.postprocess (fun z : ℝ => z/d) (by fun_prop)).kernel x =
      (μ.map (fun z : ℝ => z/d)).map (fun z : ℝ => x+z) := by
  rw [ProfileKernel.postprocess_kernel, hK, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  field_simp

/-- The original-unit sharp moment bound for an additive channel with
response `d`; the noise need not be centered or symmetric. -/
theorem scaledAdditiveProfile_secondMoment_lower_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ d : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => d*x+z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : d ≠ 0) :
    ENNReal.ofReal (d^2 * scalarProfileMoment κ) ≤ ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ := by
  let ν := μ.map (fun z : ℝ => z/d)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h := additiveProfile_secondMoment_lower_bound_of_symmetrization ν
    (K.postprocess (fun z : ℝ => z/d) (by fun_prop))
    (scalar_scaled_profile_normalized μ K hK hd) hκ hκ1
  calc
    ENNReal.ofReal (d^2 * scalarProfileMoment κ) =
        ENNReal.ofReal (d^2) * ENNReal.ofReal (scalarProfileMoment κ) :=
      ENNReal.ofReal_mul (sq_nonneg d)
    _ ≤ ENNReal.ofReal (d^2) * ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂ν :=
      mul_le_mul_right h _
    _ = ∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ := by
      rw [← scalarSecondMoment_map_mul, scalar_div_map_mul μ hd]

/-- Equality at any nonzero response uniquely identifies the correspondingly
scaled canonical law. Negative responses are retained as well. -/
theorem scaledAdditiveProfile_secondMoment_eq_iff_optimalLaw
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ d : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => d*x+z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : d ≠ 0) :
    (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) = ENNReal.ofReal (d^2 * scalarProfileMoment κ) ↔
      μ = (scalarProfileOptimalLaw κ).map (fun z : ℝ => d*z) := by
  let ν := μ.map (fun z : ℝ => z/d)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  constructor
  · intro hm
    have hν : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂ν) = ENNReal.ofReal (scalarProfileMoment κ) := by
      have he : ν = μ.map (fun z : ℝ => d⁻¹*z) := by
        simp only [ν, div_eq_mul_inv, mul_comm]
      rw [he, scalarSecondMoment_map_mul, hm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp
    have he := (additiveProfile_secondMoment_eq_iff_optimalLaw ν
      (K.postprocess (fun z : ℝ => z/d) (by fun_prop))
      (scalar_scaled_profile_normalized μ K hK hd) hκ hκ1).mp hν
    rw [← he]
    exact (scalar_div_map_mul μ hd).symm
  · intro he
    obtain ⟨A, hA, hm⟩ := exists_scalarProfileMoment_attaining_additive_eq_optimalLaw hκ hκ1
    rw [he, ← hA, scalarSecondMoment_map_mul]
    change ENNReal.ofReal (d^2) * A.noiseSecondMoment = _
    rw [hm, ← ENNReal.ofReal_mul (sq_nonneg d)]

/-- A moment smaller than the unit profile optimum rules out an additive
profile, independently of the shape or centering of the noise. -/
theorem not_additiveProfile_of_secondMoment_lt
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂μ) < ENNReal.ofReal (scalarProfileMoment κ)) :
    ¬ ∃ K : ProfileKernel κ ℝ ℝ, ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x+z) := by
  rintro ⟨K, hK⟩
  exact (not_lt_of_ge (additiveProfile_secondMoment_lower_bound_of_symmetrization μ K hK hκ hκ1)) hm

/-- Shrinking the canonical optimal noise violates the unit input profile.
The moment argument treats uniform, truncated Laplace, and Laplace together. -/
theorem scalarProfileOptimalLaw_scaled_not_additiveProfile
    {κ d : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : d^2 < 1) :
    ¬ ∃ K : ProfileKernel κ ℝ ℝ, ∀ x : ℝ,
      K.kernel x = ((scalarProfileOptimalLaw κ).map (fun z : ℝ => d*z)).map
        (fun z : ℝ => x+z) := by
  obtain ⟨A, hA, hm⟩ := exists_scalarProfileMoment_attaining_additive_eq_optimalLaw hκ hκ1
  rw [← hA]
  letI : IsProbabilityMeasure (A.noise.map (fun z : ℝ => d*z)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply not_additiveProfile_of_secondMoment_lt _ hκ hκ1
  rw [scalarSecondMoment_map_mul]
  change ENNReal.ofReal (d^2) * A.noiseSecondMoment < _
  rw [hm, ← ENNReal.ofReal_mul (sq_nonneg d)]
  exact (ENNReal.ofReal_lt_ofReal_iff (scalarProfileMoment_pos hκ hκ1)).mpr
    (by nlinarith [scalarProfileMoment_pos hκ hκ1])

/-- Restricting a full input kernel to a contractive line detects the same
infeasibility. In applications the line may leave the model's score slice. -/
theorem not_profile_linearReadout_of_scaled_optimalLaw
    {F : Type*} [MeasurableSpace F] [PseudoMetricSpace F] {κ d : ℝ}
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : d^2 < 1)
    (readout : F → ℝ) (line : ℝ → F) (hline : Measurable line)
    (hLip : ∀ x y : ℝ, dist (line x) (line y) ≤ dist x y)
    (hreadout : ∀ x : ℝ, readout (line x) = x) :
    ¬ ∃ K : ProfileKernel κ F ℝ, ∀ x : F,
      K.kernel x = ((scalarProfileOptimalLaw κ).map (fun z : ℝ => d*z)).map
        (fun z : ℝ => readout x+z) := by
  rintro ⟨K, hK⟩
  apply scalarProfileOptimalLaw_scaled_not_additiveProfile hκ hκ1 hd
  refine ⟨K.pullback line hline hκ hκ1 hLip, ?_⟩
  intro x
  simp only [ProfileKernel.pullback_kernel_apply, hK, hreadout]

end FormalDP
