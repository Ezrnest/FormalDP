import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import FormalDP.Probability.Laplace

/-! # Logistic location probability laws
The actual Lebesgue density with CDF sigmoid((x−θ)/s), at positive scale.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace FormalDP

def logisticLocationCDF (θ s x : ℝ) : ℝ := Real.sigmoid ((x-θ)/s)

def logisticLocationPDF (θ s x : ℝ) : ℝ :=
  logisticLocationCDF θ s x*(1-logisticLocationCDF θ s x)/s

theorem logisticLocationPDF_pos (θ x : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < logisticLocationPDF θ s x := by
  exact div_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))) hs

theorem logisticLocationCDF_hasDerivAt (θ x s : ℝ) :
    HasDerivAt (logisticLocationCDF θ s) (logisticLocationPDF θ s x) x := by
  convert! (Real.hasDerivAt_sigmoid ((x-θ)/s)).comp x
    (((hasDerivAt_id x).sub_const θ).div_const s) using 1;
    simp only [logisticLocationPDF, logisticLocationCDF, div_eq_mul_inv, one_mul]

theorem logisticLocationPDF_le_laplace (θ x : ℝ) {s : ℝ} (hs : 0 < s) :
    logisticLocationPDF θ s x ≤ 2*laplaceLocationPDF θ s x := by
  have h (z : ℝ) (hz : 0 ≤ z) : Real.sigmoid z*(1-Real.sigmoid z) ≤ Real.exp (-z) := by
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg]
    have hq := Real.sigmoid_le_one z
    have hp := Real.sigmoid_nonneg z
    calc
      _ = (Real.sigmoid z)^2*Real.exp (-z) := by ring
      _ ≤ 1*Real.exp (-z) := mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      _ = _ := one_mul _
  have he (z : ℝ) : Real.sigmoid z*(1-Real.sigmoid z) ≤ Real.exp (-|z|) := by
    rcases le_total 0 z with hz | hz
    · simpa only [abs_of_nonneg hz] using h z hz
    · have hh := h (-z) (neg_nonneg.mpr hz)
      rw [Real.sigmoid_neg] at hh
      simpa only [abs_of_nonpos hz, sub_sub_cancel, neg_neg, mul_comm] using hh
  have hh := div_le_div_of_nonneg_right (he ((x-θ)/s)) hs.le
  unfold logisticLocationPDF logisticLocationCDF laplaceLocationPDF standardLaplacePDF
  convert! hh using 1; ring

theorem logisticLocationPDF_integrable (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (logisticLocationPDF θ s) := by
  apply ((laplaceLocationPDF_integrable θ hs).const_mul 2).mono'
  · apply Measurable.aestronglyMeasurable
    unfold logisticLocationPDF logisticLocationCDF
    fun_prop
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (logisticLocationPDF_pos θ x hs)]
      exact logisticLocationPDF_le_laplace θ x hs

theorem logisticLocationCDF_tendsto_atTop (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (logisticLocationCDF θ s) atTop (𝓝 1) := by
  apply Real.tendsto_sigmoid_atTop.comp
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (θ+s*a)] with x hx
  exact (le_div_iff₀ hs).mpr (by nlinarith)

theorem logisticLocationCDF_tendsto_atBot (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (logisticLocationCDF θ s) atBot (𝓝 0) := by
  apply Real.tendsto_sigmoid_atBot.comp
  apply tendsto_atBot.mpr
  intro a
  filter_upwards [eventually_le_atBot (θ+s*a)] with x hx
  exact (div_le_iff₀ hs).mpr (by nlinarith)

theorem logisticLocationPDF_integral (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, logisticLocationPDF θ s x) = 1 := by
  have hh := integral_of_hasDerivAt_of_tendsto (fun x => logisticLocationCDF_hasDerivAt θ x s)
    (logisticLocationPDF_integrable θ hs) (logisticLocationCDF_tendsto_atBot θ hs)
    (logisticLocationCDF_tendsto_atTop θ hs)
  simpa only [sub_zero] using hh

/-- Actual density law; positive scale is required by its probability instance. -/
def logisticLocationLaw (θ s : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (logisticLocationPDF θ s x))

instance logisticLocationLaw_probability (θ s : ℝ) [Fact (0 < s)] :
    IsProbabilityMeasure (logisticLocationLaw θ s) where
  measure_univ := by
    have hs : 0 < s := Fact.out
    rw [logisticLocationLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (logisticLocationPDF_integrable θ hs)
        (Eventually.of_forall fun x => (logisticLocationPDF_pos θ x hs).le),
      logisticLocationPDF_integral θ hs]
    norm_num

instance logisticLocationLaw_noAtoms (θ s : ℝ) : NoAtoms (logisticLocationLaw θ s) := by
  unfold logisticLocationLaw
  infer_instance

/-- The actual observation law has exactly the manuscript's logistic CDF. -/
theorem logisticLocationLaw_Iic (θ x : ℝ) {s : ℝ} (hs : 0 < s) :
    logisticLocationLaw θ s (Set.Iic x) = ENNReal.ofReal (logisticLocationCDF θ s x) := by
  rw [logisticLocationLaw, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (logisticLocationPDF_integrable θ hs).restrict
      (Eventually.of_forall fun y => (logisticLocationPDF_pos θ y hs).le)]
  congr 1
  have hh := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (fun y _ => logisticLocationCDF_hasDerivAt θ y s)
    (logisticLocationPDF_integrable θ hs).integrableOn (logisticLocationCDF_tendsto_atBot θ hs)
  simpa only [sub_zero] using hh

/-- Parameter differentiation of the CDF has the opposite sign to its spatial density. -/
theorem logisticLocationCDF_hasDerivAt_location (θ x s : ℝ) :
    HasDerivAt (fun t => logisticLocationCDF t s x) (-logisticLocationPDF θ s x) θ := by
  convert! (Real.hasDerivAt_sigmoid ((x-θ)/s)).comp θ
    (((hasDerivAt_id θ).const_sub x).div_const s) using 1
  simp only [logisticLocationPDF, logisticLocationCDF]
  ring

/-- The logarithmic location derivative is the manuscript's bounded score. -/
theorem logisticLocationPDF_hasDerivAt_location (θ x s : ℝ) :
    HasDerivAt (fun t => logisticLocationPDF t s x)
      (logisticLocationPDF θ s x*((2*logisticLocationCDF θ s x-1)/s)) θ := by
  have hd := logisticLocationCDF_hasDerivAt_location θ x s
  convert! (hd.mul (hd.const_sub 1)).div_const s using 1
  simp only [logisticLocationPDF]
  ring

/-- The actual log-density derivative, with positivity discharged. -/
theorem logisticLocationLogPDF_hasDerivAt_location (θ x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => Real.log (logisticLocationPDF t s x))
      ((2*logisticLocationCDF θ s x-1)/s) θ := by
  have hp := (logisticLocationPDF_pos θ x hs).ne'
  convert! (logisticLocationPDF_hasDerivAt_location θ x s).log hp using 1
  field_simp

/-- Identifiability follows directly from the exact strictly increasing CDF. -/
theorem logisticLocationLaw_injective {s : ℝ} (hs : 0 < s) :
    Function.Injective (fun θ => logisticLocationLaw θ s) := by
  intro θ t he
  have hh := congrArg (fun μ : Measure ℝ => μ (Set.Iic θ)) he
  change logisticLocationLaw θ s (Set.Iic θ) = logisticLocationLaw t s (Set.Iic θ) at hh
  rw [logisticLocationLaw_Iic θ θ hs, logisticLocationLaw_Iic t θ hs] at hh
  have hr := congrArg ENNReal.toReal hh
  simp only [logisticLocationCDF, ENNReal.toReal_ofReal (Real.sigmoid_nonneg _)] at hr
  change Real.sigmoid ((θ-θ)/s) = Real.sigmoid ((θ-t)/s) at hr
  have hz := Real.sigmoid_injective hr
  have hn := hs.ne'
  field_simp at hz
  linarith

/-- The probability integral transform for the actual logistic law. -/
theorem logisticLocationCDF_map (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (logisticLocationLaw θ s).map (logisticLocationCDF θ s) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  letI : Fact (0 < s) := ⟨hs⟩
  have hm : Measurable (logisticLocationCDF θ s) := by
    unfold logisticLocationCDF
    fun_prop
  letI : IsProbabilityMeasure ((logisticLocationLaw θ s).map (logisticLocationCDF θ s)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases hy0 : y ≤ 0
  · have he : (logisticLocationCDF θ s) ⁻¹' Set.Iic y = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr (hy0.trans_lt (Real.sigmoid_pos _))
    rw [he, measure_empty, Set.Iic_inter_Ioc_of_le (hy0.trans (by norm_num)),
      Set.Ioc_eq_empty_of_le hy0, measure_empty]
  · have hypos : 0 < y := lt_of_not_ge hy0
    by_cases hy1 : 1 ≤ y
    · have he : (logisticLocationCDF θ s) ⁻¹' Set.Iic y = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (Real.sigmoid_le_one _).trans hy1
      have hi : Set.Iic y ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 := by
        exact Set.inter_eq_right.mpr (fun x hx => hx.2.trans hy1)
      rw [he, measure_univ, hi, Real.volume_Ioc]
      norm_num
    · have hylt : y < 1 := lt_of_not_ge hy1
      obtain ⟨z, hz⟩ := (Real.range_sigmoid ▸ (show y ∈ Set.Ioo (0 : ℝ) 1 from ⟨hypos, hylt⟩))
      have hpre : (logisticLocationCDF θ s) ⁻¹' Set.Iic y = Set.Iic (θ+s*z) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, logisticLocationCDF, ← hz, Real.sigmoid_le_iff]
        rw [div_le_iff₀ hs]
        constructor <;> intro h <;> nlinarith
      rw [hpre, logisticLocationLaw_Iic θ (θ+s*z) hs,
        Set.Iic_inter_Ioc_of_le hylt.le, Real.volume_Ioc, sub_zero]
      congr 1
      unfold logisticLocationCDF
      have he : (θ+s*z-θ)/s = z := by field_simp; ring
      rw [he, hz]

/-- Every nonnegative integer moment of the CDF transform is the uniform moment. -/
theorem logisticLocationCDF_moment (θ : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (∫ x, (logisticLocationCDF θ s x)^k ∂logisticLocationLaw θ s) = 1/(k+1 : ℝ) := by
  have hm : Measurable (logisticLocationCDF θ s) := by
    unfold logisticLocationCDF
    fun_prop
  have he := integral_map hm.aemeasurable
    ((by fun_prop : Measurable (fun u : ℝ => u^k)).aestronglyMeasurable : AEStronglyMeasurable (fun u : ℝ => u^k)
      ((logisticLocationLaw θ s).map (logisticLocationCDF θ s)))
  rw [logisticLocationCDF_map θ hs] at he
  rw [← he, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  simp

/-- The absolute standardized location score. -/
def logisticStandardRadius (θ s x : ℝ) : ℝ := |2*logisticLocationCDF θ s x-1|

/-- The absolute standardized score has the unit-interval uniform law. -/
theorem logisticStandardRadius_law (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    (logisticLocationLaw θ s).map (logisticStandardRadius θ s) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have hm : Measurable (logisticLocationCDF θ s) := by unfold logisticLocationCDF; fun_prop
  have he : (logisticLocationLaw θ s).map (logisticStandardRadius θ s) =
      ((logisticLocationLaw θ s).map (logisticLocationCDF θ s)).map (fun u : ℝ => |2*u-1|) := by
    rw [Measure.map_map (by fun_prop) hm]
    rfl
  rw [he, logisticLocationCDF_map θ hs]
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (by measurability), Measure.restrict_apply measurableSet_Iic]
  by_cases hy0 : y < 0
  · have he : (fun u : ℝ => |2*u-1|) ⁻¹' Set.Iic y = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr (hy0.trans_le (abs_nonneg _))
    rw [he, Set.empty_inter, measure_empty, Set.Iic_inter_Ioc_of_le (by linarith),
      Set.Ioc_eq_empty_of_le hy0.le, measure_empty]
  · have hy : 0 ≤ y := le_of_not_gt hy0
    by_cases hy1 : 1 ≤ y
    · have he : ((fun u : ℝ => |2*u-1|) ⁻¹' Set.Iic y) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
        apply Set.inter_eq_right.mpr
        intro u hu
        change |2*u-1| ≤ y
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2]
      have he' : Set.Iic y ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 :=
        Set.inter_eq_right.mpr (fun u hu => hu.2.trans hy1)
      rw [he, he']
    · have hylt : y < 1 := lt_of_not_ge hy1
      have he : ((fun u : ℝ => |2*u-1|) ⁻¹' Set.Iic y) ∩ Set.Ioc 0 1 =
          Set.Icc ((1-y)/2) ((1+y)/2) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Icc, abs_le]
        constructor
        · rintro ⟨⟨hl, hr⟩, _⟩
          constructor <;> linarith
        · rintro ⟨hl, hr⟩
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      rw [he, Real.volume_Icc, Set.Iic_inter_Ioc_of_le hylt.le, Real.volume_Ioc]
      congr 1
      ring

/-- Integrate any measurable radial function using the exact uniform radius law. -/
theorem logisticStandardRadius_integral (θ : ℝ) {s : ℝ} (hs : 0 < s)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (logisticStandardRadius θ s x) ∂logisticLocationLaw θ s) = ∫ u in Set.Ioc (0 : ℝ) 1, f u := by
  have hm : Measurable (logisticStandardRadius θ s) := by
    unfold logisticStandardRadius logisticLocationCDF
    fun_prop
  have he := integral_map (μ := logisticLocationLaw θ s) hm.aemeasurable hf.aestronglyMeasurable
  rw [logisticStandardRadius_law θ hs] at he
  exact he.symm

/-- The exact uniform tail-excess integral used by logistic clipping. -/
theorem logisticStandardRadius_tail (θ : ℝ) {s a : ℝ} (hs : 0 < s)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x, max (logisticStandardRadius θ s x/a-1) 0 ∂logisticLocationLaw θ s) = (1-a)^2/(2*a) := by
  rw [logisticStandardRadius_integral θ hs (f := fun u => max (u/a-1) 0) (by fun_prop),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : Continuous (fun u : ℝ => max (u/a-1) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1)]
  have h0 : (∫ u in (0 : ℝ)..a, max (u/a-1) 0) = 0 := by
    have he : (∫ u in (0 : ℝ)..a, max (u/a-1) 0) = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ha.1.le] at hu
      exact max_eq_right (sub_nonpos.mpr ((div_le_one ha.1).mpr hu.2))
    rw [he]
    simp
  have h1 : (∫ u in a..(1 : ℝ), max (u/a-1) 0) = ∫ u in a..(1 : ℝ), u/a-1 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ha.2.le] at hu
    exact max_eq_left (sub_nonneg.mpr ((one_le_div ha.1).mpr hu.1))
  rw [h0, h1, zero_add, intervalIntegral.integral_sub (f := fun u : ℝ => u/a) (g := fun _ : ℝ => (1 : ℝ))
    ((show Continuous (fun u : ℝ => u/a) from by fun_prop).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  have ha0 := ha.1.ne'
  field_simp
  ring

/-- The truncated radius pairing is the denominator of the logistic efficiency formula. -/
theorem logisticStandardRadius_denominator (θ : ℝ) {s a : ℝ} (hs : 0 < s)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x, logisticStandardRadius θ s x*min (logisticStandardRadius θ s x) a ∂logisticLocationLaw θ s) =
      a*(3-a^2)/6 := by
  rw [logisticStandardRadius_integral θ hs (f := fun u => u*min u a) (by fun_prop),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : Continuous (fun u : ℝ => u*min u a) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1)]
  have h0 : (∫ u in (0 : ℝ)..a, u*min u a) = ∫ u in (0 : ℝ)..a, u^2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ha.1.le] at hu
    dsimp only
    rw [min_eq_left hu.2]
    ring
  have h1 : (∫ u in a..(1 : ℝ), u*min u a) = ∫ u in a..(1 : ℝ), u*a := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ha.2.le] at hu
    dsimp only
    rw [min_eq_right hu.1]
  rw [h0, h1, integral_pow, intervalIntegral.integral_mul_const, integral_id]
  norm_num
  ring

/-- Reflection preserves the unit-uniform CDF law, including its endpoint convention. -/
theorem logisticCDFUniform_reflection :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun u => 1-u) = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (by measurability), Measure.restrict_apply measurableSet_Iic]
  by_cases hy0 : y < 0
  · have he : ((fun u : ℝ => 1-u) ⁻¹' Set.Iic y) ∩ Set.Ioc 0 1 = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu, _, h1⟩
      linarith
    rw [he, measure_empty, Set.Iic_inter_Ioc_of_le (by linarith), Set.Ioc_eq_empty_of_le hy0.le, measure_empty]
  · have hy : 0 ≤ y := le_of_not_gt hy0
    by_cases hy1 : 1 ≤ y
    · have he : ((fun u : ℝ => 1-u) ⁻¹' Set.Iic y) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
        apply Set.inter_eq_right.mpr
        intro u hu
        change 1-u ≤ y
        linarith [hu.1]
      rw [he, Set.inter_eq_right.mpr (show Set.Ioc (0 : ℝ) 1 ⊆ Set.Iic y from fun u hu => hu.2.trans hy1)]
    · have hyl : y < 1 := lt_of_not_ge hy1
      have he : ((fun u : ℝ => 1-u) ⁻¹' Set.Iic y) ∩ Set.Ioc 0 1 = Set.Icc (1-y) 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Icc]
        constructor
        · rintro ⟨hu, _, h1⟩
          exact ⟨by linarith, h1⟩
        · rintro ⟨hu, h1⟩
          exact ⟨by linarith, by linarith, h1⟩
      rw [he, Real.volume_Icc, Set.Iic_inter_Ioc_of_le hyl.le, Real.volume_Ioc]
      congr 1
      ring

end FormalDP
