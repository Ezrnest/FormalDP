import FormalDP.PrivateStatistics.Risk.ScalarProfileInteriorLowerBound
import FormalDP.PrivateStatistics.Risk.ScalarProfileKernelMoment
import Mathlib.Topology.Algebra.Module.Cardinality
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace FormalDP

/-- An additive scalar profile cannot have atoms: off the countable set of
atoms the singleton profile bound is just the defect, which vanishes as the
input displacement tends to zero.  This needs neither symmetry nor a moment
assumption, and also covers both endpoint profiles. -/
theorem additiveProfile_noise_noAtoms
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z)) :
    NullSingletonClass μ := by
  have hcount : Set.Countable {w : ℝ | 0 < μ {w}} := by
    simpa only [id_eq, Set.setOf_eq_eq_singleton] using
      (Measure.countable_meas_level_set_pos (μ := μ) measurable_id)
  have hdense := hcount.dense_compl ℝ
  refine ⟨fun z => ?_⟩
  have hbound : ∀ w ∈ {w : ℝ | 0 < μ {w}}ᶜ,
      μ {z} ≤ profileDefect κ (dist z w) := by
    intro w hw
    have hwzero : μ {w} = 0 := le_antisymm (not_lt.mp hw) bot_le
    have hz := K.profile 0 (z - w) {z} (measurableSet_singleton z)
    rw [hK 0, hK (z - w)] at hz
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton z),
      Measure.map_apply (by fun_prop) (measurableSet_singleton z)] at hz
    have hpre : (fun a : ℝ => z - w + a) ⁻¹' {z} = {w} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    simp only [zero_add, hpre, hwzero, mul_zero, zero_add] at hz
    simpa only [dist_zero_left, Real.norm_eq_abs, Real.dist_eq,
      Set.preimage_id'] using hz
  have hclosed : IsClosed {w : ℝ | μ {z} ≤ profileDefect κ (dist z w)} :=
    isClosed_le continuous_const
      (ENNReal.continuous_ofReal.comp
        ((dpProfileDelta_continuous κ).comp (continuous_const.dist continuous_id)))
  have hz : z ∈ {w : ℝ | μ {z} ≤ profileDefect κ (dist z w)} :=
    closure_minimal (s := {w : ℝ | 0 < μ {w}}ᶜ) (t := {w : ℝ | μ {z} ≤ profileDefect κ (dist z w)}) (fun _ hw => hbound _ hw) hclosed (hdense z)
  apply le_antisymm _ bot_le
  simpa [profileDefect, dpProfileDelta] using hz

theorem Measure.symmetric_absTail_toReal_eq_two
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : ∀ A : Set ℝ, MeasurableSet A →
      μ A = μ ((fun z : ℝ => -z) ⁻¹' A))
    (t : ℝ) (ht : 0 < t) :
    (μ {a : ℝ | t < |a|}).toReal =
      2 * (μ (Ioi t)).toReal := by
  have hpre : (fun z : ℝ => -z) ⁻¹' Ioi t = Iio (-t) := by
    ext z
    simp only [Set.mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro hz <;> linarith
  have hsym' : μ (Ioi t) = μ (Iio (-t)) := by
    simpa [hpre] using hsym (Ioi t) measurableSet_Ioi
  have hset : {a : ℝ | t < |a|} = Ioi t ∪ Iio (-t) := by
    ext a
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
    constructor
    · intro ha
      rcases lt_abs.mp ha with ha | ha
      · exact Or.inl ha
      · right
        linarith
    · intro ha
      rcases ha with ha | ha
      · exact lt_abs.mpr (Or.inl ha)
      · apply lt_abs.mpr
        right
        linarith
  have hdis : Disjoint (Ioi t) (Iio (-t)) := by
    exact Set.disjoint_left.2 (fun x hx hy => by
      change t < x at hx
      change x < -t at hy
      linarith)
  have hsum : μ (Ioi t ∪ Iio (-t)) = μ (Ioi t) + μ (Iio (-t)) := by
    rw [measure_union hdis measurableSet_Iio]
  have htop1 : μ (Ioi t) ≠ ∞ := measure_ne_top μ _
  have htop2 : μ (Iio (-t)) ≠ ∞ := measure_ne_top μ _
  rw [hset, hsum, ENNReal.toReal_add htop1 htop2, hsym']
  ring

/-- Symmetry doubles the one-sided scalar profile survival certificate. -/
theorem additiveProfile_secondMoment_lower_bound_of_symmetric_full
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hsym : ∀ A : Set ℝ, MeasurableSet A →
      μ A = μ ((fun z : ℝ => -z) ⁻¹' A))
    (hzero : μ ({0} : Set ℝ) = 0)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (scalarProfileMoment κ) ≤
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := by
  have hhalf := Measure.symmetric_openHalf_toReal_eq_half μ hsym hzero
  have hcake := MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul
    (f := fun z : ℝ => |z|) (g := fun t : ℝ => 2 * t) μ
    (Eventually.of_forall (fun z => abs_nonneg z))
    (continuous_abs.measurable.aemeasurable)
    (fun t _ht => (continuous_id.intervalIntegrable 0 t).const_mul 2)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by norm_num) ht.le)
  have hleft :
      (∫⁻ z : ℝ, ENNReal.ofReal
          (∫ u in (0 : ℝ)..|z|, 2 * u) ∂μ) =
        ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
    apply lintegral_congr
    intro z
    congr 1
    rw [intervalIntegral.integral_const_mul, integral_id]
    have hz : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith [abs_nonneg z]
  rw [hleft] at hcake
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t))) ≤
      μ {a : ℝ | t < |a|} * ENNReal.ofReal (2 * t) := by
    intro t ht
    have htpos : 0 < t := ht
    have hsurv := additiveProfile_survival_lower_bound μ K hK hκ hκ1 hhalf htpos.le
    have hμtop : μ (Ioi t) ≠ ∞ := measure_ne_top μ _
    have hsurv' :
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
          Real.exp (κ * t))) ≤ μ (Ioi t) := by
      rw [← ENNReal.ofReal_toReal hμtop]
      exact ENNReal.ofReal_le_ofReal hsurv
    have hpre : (fun z : ℝ => -z) ⁻¹' Ioi t = Iio (-t) := by
      ext z
      simp only [Set.mem_preimage, mem_Ioi, mem_Iio]
      constructor <;> intro hz <;> linarith
    have hsym' : μ (Ioi t) = μ (Iio (-t)) := by
      simpa [hpre] using hsym (Ioi t) measurableSet_Ioi
    have hset : {a : ℝ | t < |a|} = Ioi t ∪ Iio (-t) := by
      ext a
      simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
      constructor
      · intro ha
        rcases lt_abs.mp ha with ha | ha
        · exact Or.inl ha
        · right
          linarith
      · intro ha
        rcases ha with ha | ha
        · exact lt_abs.mpr (Or.inl ha)
        · apply lt_abs.mpr
          right
          linarith
    have hdis : Disjoint (Ioi t) (Iio (-t)) := by
      exact Set.disjoint_left.2 (fun x hx hy => by
        change t < x at hx
        change x < -t at hy
        linarith)
    have hsum : μ (Ioi t ∪ Iio (-t)) = μ (Ioi t) + μ (Iio (-t)) := by
      rw [measure_union hdis measurableSet_Iio]
    have hsurvneg := hsurv'
    rw [hsym'] at hsurvneg
    have habs : ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
          Real.exp (κ * t))) +
        ENNReal.ofReal (max 0 ((1 / 2 - dpProfileDelta κ t) /
          Real.exp (κ * t))) ≤ μ {a : ℝ | t < |a|} := by
      rw [hset, hsum]
      exact add_le_add hsurv' hsurvneg
    have ht0 : 0 ≤ t := ht.le
    have hb0 : 0 ≤ max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t)) := le_max_left _ _
    have hmul := mul_le_mul_left habs (ENNReal.ofReal (2 * t))
    let b : ℝ := max 0 ((1 / 2 - dpProfileDelta κ t) /
      Real.exp (κ * t))
    have hb2 : 0 ≤ 2 * b := mul_nonneg (by norm_num) hb0
    have heq : ENNReal.ofReal (4 * t * b) =
        (ENNReal.ofReal b + ENNReal.ofReal b) * ENNReal.ofReal (2 * t) := by
      calc
        ENNReal.ofReal (4 * t * b) = ENNReal.ofReal ((2 * t) * (2 * b)) := by
          congr 1
          ring
        _ = ENNReal.ofReal (2 * t) * ENNReal.ofReal (2 * b) :=
          ENNReal.ofReal_mul (mul_nonneg (by norm_num) ht0)
        _ = ENNReal.ofReal (2 * t) *
            (ENNReal.ofReal b + ENNReal.ofReal b) := by
          have hbmul : ENNReal.ofReal (2 * b) =
              ENNReal.ofReal b + ENNReal.ofReal b := by
            rw [ENNReal.ofReal_mul (by norm_num)]
            norm_num
            ring
          rw [hbmul]
        _ = (ENNReal.ofReal b + ENNReal.ofReal b) * ENNReal.ofReal (2 * t) := by
          rw [mul_comm]
    rw [show max 0 ((1 / 2 - dpProfileDelta κ t) /
      Real.exp (κ * t)) = b by rfl, heq]
    exact hmul
  have hbound :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t)))) ≤
      (∫⁻ t in Ioi (0 : ℝ), μ {a : ℝ | t < |a|} * ENNReal.ofReal (2 * t)) := by
    apply setLIntegral_mono'
    exact measurableSet_Ioi
    exact hpoint
  have hmain :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t)))) ≤
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := by
    exact hbound.trans hcake.ge
  have hscaleTail (S : Set ℝ) (hS : MeasurableSet S)
      (hSub : S ⊆ Ioi (0 : ℝ)) :
      (∫⁻ t in S, ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t)))) =
        (2 : ℝ≥0∞) * (∫⁻ t in S,
          ENNReal.ofReal (2 * t) * ENNReal.ofReal
            (max 0 ((1 / 2 - dpProfileDelta κ t) / Real.exp (κ * t)))) := by
    have hfun : ∀ t ∈ S, ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t))) =
      (2 : ℝ≥0∞) * (ENNReal.ofReal (2 * t) * ENNReal.ofReal
        (max 0 ((1 / 2 - dpProfileDelta κ t) / Real.exp (κ * t)))) := by
      intro t ht
      have ht0 : 0 ≤ t := (hSub ht).le
      let b : ℝ := max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t))
      have hb0 : 0 ≤ b := le_max_left _ _
      have heq : ENNReal.ofReal (4 * t * b) =
          (2 : ℝ≥0∞) * (ENNReal.ofReal (2 * t) * ENNReal.ofReal b) := by
        calc
          ENNReal.ofReal (4 * t * b) = ENNReal.ofReal ((2 : ℝ) *
              ((2 * t) * b)) := by congr 1 <;> ring
          _ = ENNReal.ofReal 2 * ENNReal.ofReal ((2 * t) * b) :=
            ENNReal.ofReal_mul (by norm_num)
          _ = (2 : ℝ≥0∞) * (ENNReal.ofReal (2 * t) * ENNReal.ofReal b) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            norm_num
      simpa [b] using heq
    rw [setLIntegral_congr_fun hS hfun]
    have hdp : Measurable (fun t : ℝ => dpProfileDelta κ t) :=
      (dpProfileDelta_continuous κ).measurable
    have harg : Measurable (fun t : ℝ =>
        (1 / 2 - dpProfileDelta κ t) / Real.exp (κ * t)) := by
      apply Measurable.div
      · exact measurable_const.sub hdp
      · exact (measurable_const.mul measurable_id).exp
    have hb : Measurable (fun t : ℝ =>
        max 0 ((1 / 2 - dpProfileDelta κ t) / Real.exp (κ * t))) :=
      measurable_const.max harg
    have hprod : Measurable (fun t : ℝ =>
        ENNReal.ofReal (2 * t) * ENNReal.ofReal
          (max 0 ((1 / 2 - dpProfileDelta κ t) / Real.exp (κ * t)))) := by
      apply Measurable.fun_mul
      · exact (measurable_const.mul measurable_id).ennreal_ofReal
      · exact hb.ennreal_ofReal
    rw [← lintegral_const_mul (2 : ℝ≥0∞) hprod]
  have hsubmain (S : Set ℝ) (hS : MeasurableSet S)
      (hSub : S ⊆ Ioi (0 : ℝ)) :
      (∫⁻ t in S, ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta κ t) /
        Real.exp (κ * t)))) ≤
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ) := by
    exact (lintegral_mono_set hSub).trans hmain
  by_cases hκ0 : κ = 0
  · subst κ
    have hS : Ioc (0 : ℝ) (1 / 2) ⊆ Ioi (0 : ℝ) := by
      intro t ht
      exact ht.1
    have hI := hscaleTail (Ioc (0 : ℝ) (1 / 2)) measurableSet_Ioc hS
    have hsub := hsubmain (Ioc (0 : ℝ) (1 / 2)) measurableSet_Ioc hS
    calc
      ENNReal.ofReal (scalarProfileMoment 0) =
          (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 24 : ℝ) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
        rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        norm_num [scalarProfileMoment]
      _ = (2 : ℝ≥0∞) *
          (∫⁻ t in Ioc (0 : ℝ) (1 / 2),
            ENNReal.ofReal (2 * t) * ENNReal.ofReal
              (max 0 ((1 / 2 - dpProfileDelta 0 t) /
                Real.exp (0 * t)))) := by
        rw [scalarProfile_zero_tail_integral_Ioc]
      _ = ∫⁻ t in Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta 0 t) /
            Real.exp (0 * t))) := hI.symm
      _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := hsub
  by_cases hκ1' : κ = 1
  · subst κ
    have hI := hscaleTail (Ioi (0 : ℝ)) measurableSet_Ioi
        (subset_rfl)
    calc
      ENNReal.ofReal (scalarProfileMoment 1) =
          (2 : ℝ≥0∞) * ENNReal.ofReal (1 : ℝ) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
        rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        norm_num [scalarProfileMoment]
      _ = (2 : ℝ≥0∞) *
          (∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (2 * t) * ENNReal.ofReal
              (max 0 ((1 / 2 - dpProfileDelta 1 t) /
                Real.exp (1 * t)))) := by
        rw [scalarProfile_one_tail_integral]
      _ = ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta 1 t) /
            Real.exp (1 * t))) := hI.symm
      _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := hmain
  · have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
    have hκlt : κ < 1 := lt_of_le_of_ne hκ1 hκ1'
    let L : ℝ := scalarProfileInteriorThreshold κ / κ
    have hL : 0 < L := by
      dsimp [L]
      exact div_pos (scalarProfileInteriorThreshold_pos hκpos hκlt) hκpos
    have hS : Ioc (0 : ℝ) L ⊆ Ioi (0 : ℝ) := by
      intro t ht
      exact ht.1
    have hI := hscaleTail (Ioc (0 : ℝ) L) measurableSet_Ioc hS
    have hsub := hsubmain (Ioc (0 : ℝ) L) measurableSet_Ioc hS
    calc
      ENNReal.ofReal (scalarProfileMoment κ) =
          (2 : ℝ≥0∞) * ENNReal.ofReal (scalarProfileMoment κ / (2 : ℝ)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
        rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        congr 1
        ring
      _ = (2 : ℝ≥0∞) *
          (∫⁻ t in Ioc (0 : ℝ) L,
            ENNReal.ofReal (2 * t) * ENNReal.ofReal
              (max 0 ((1 / 2 - dpProfileDelta κ t) /
                Real.exp (κ * t)))) := by
        rw [scalarProfileInterior_tail_integral hκpos hκlt]
      _ = ∫⁻ t in Ioc (0 : ℝ) L,
          ENNReal.ofReal (4 * t * max 0 ((1 / 2 - dpProfileDelta κ t) /
            Real.exp (κ * t))) := hI.symm
      _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := hsub

/-- The sharp symmetric additive lower bound with atomlessness discharged
from the profile inequality itself. -/
theorem additiveProfile_secondMoment_lower_bound_of_symmetry
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hsym : ∀ A : Set ℝ, MeasurableSet A →
      μ A = μ ((fun z : ℝ => -z) ⁻¹' A))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (scalarProfileMoment κ) ≤
      ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
  letI := additiveProfile_noise_noAtoms μ K hK
  exact additiveProfile_secondMoment_lower_bound_of_symmetric_full
    μ K hK hsym (measure_singleton 0) hκ hκ1

/- The interior truncated-Laplace candidate has exactly the scalar profile
   moment, while every symmetric atomless additive profile law satisfies the
   matching lower bound.  This comparison is intentionally restricted to
   that additive symmetric class; it does not assert the unrestricted
   profile-kernel minimax theorem. -/
theorem truncatedLaplaceInteriorProfileKernel_minimal_centered_secondMoment
    {κ : ℝ} (hκ : 0 < κ) (hκlt : κ < 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hsym : ∀ A : Set ℝ, MeasurableSet A →
      μ A = μ ((fun z : ℝ => -z) ⁻¹' A))
    (hzero : μ ({0} : Set ℝ) = 0)
    (x : ℝ) :
    ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂
          (truncatedLaplaceProfileKernel_of_interior_radius hκ hκlt).kernel x) ≤
      ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
  rw [truncatedLaplaceInteriorProfileKernel_centered_secondMoment hκ hκlt x]
  exact additiveProfile_secondMoment_lower_bound_of_symmetric_full
    μ K hK hsym hzero hκ.le hκlt.le

/- The two endpoint candidates satisfy the same restricted comparison.  Keeping
   them as concrete kernel statements makes the endpoint branches directly
   usable by risk modules, while the competing class remains explicitly the
   symmetric atomless additive profile class. -/
theorem uniformZeroProfileKernel_minimal_centered_secondMoment
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel 0 ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hsym : ∀ A : Set ℝ, MeasurableSet A →
      μ A = μ ((fun z : ℝ => -z) ⁻¹' A))
    (hzero : μ ({0} : Set ℝ) = 0)
    (x : ℝ) :
    ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂uniformZeroProfileKernel.kernel x) ≤
      ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
  rw [uniformZeroProfileKernel_centered_secondMoment_eq_scalarProfileMoment]
  exact additiveProfile_secondMoment_lower_bound_of_symmetric_full
    μ K hK hsym hzero (by norm_num) (by norm_num)

theorem laplaceOneProfileKernel_minimal_centered_secondMoment
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (K : ProfileKernel 1 ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hsym : ∀ A : Set ℝ, MeasurableSet A →
      μ A = μ ((fun z : ℝ => -z) ⁻¹' A))
    (hzero : μ ({0} : Set ℝ) = 0)
    (x : ℝ) :
    ENNReal.ofReal
        (∫ z : ℝ, (z - x) ^ 2 ∂laplaceOneProfileKernel.kernel x) ≤
      ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
  rw [laplaceOneProfileKernel_centered_secondMoment_eq_scalarProfileMoment]
  exact additiveProfile_secondMoment_lower_bound_of_symmetric_full
    μ K hK hsym hzero (by norm_num) (by norm_num)

end FormalDP
