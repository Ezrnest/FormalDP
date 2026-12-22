import FormalDP.Statistics.DQM.Comparison.HellingerComparison
import Mathlib.Probability.Distributions.Bernoulli

/-! Total variation comparisons for Bernoulli observations in the sign-mean parameter. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FormalDP

def bernoulliSignParameter (t : ℝ) (ht : |t| ≤ 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 + t) / 2, by rcases abs_le.mp ht with ⟨ha, hb⟩; constructor <;> linarith⟩

def bernoulliSignLaw (t : ℝ) (ht : |t| ≤ 1) : Measure Bool :=
  bernoulliMeasure true false (bernoulliSignParameter t ht)

instance bernoulliSignLaw_isProbability (t : ℝ) (ht : |t| ≤ 1) :
    IsProbabilityMeasure (bernoulliSignLaw t ht) := by
  unfold bernoulliSignLaw
  infer_instance

private def signBoolDensity (t : ℝ) (b : Bool) : ℝ≥0 :=
  Real.toNNReal (if b then 1 + t else 1 - t)

private def fairBool : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure fairBool := by
  unfold fairBool
  infer_instance

private theorem fairBool_withDensity (t : ℝ) (ht : |t| ≤ 1) :
    (fairBool.withDensity fun b => (signBoolDensity t b : ℝ≥0∞)) = bernoulliSignLaw t ht := by
  apply Measure.ext_of_singleton
  intro b
  · rw [withDensity_apply _ (measurableSet_singleton b),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac]
    unfold fairBool bernoulliSignLaw
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp),
        bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
      simp only [smul_eq_mul, signBoolDensity, Bool.false_eq_true, if_false,
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
        Real.coe_toNNReal _ (sub_nonneg.mpr (abs_le.mp ht).2)]
      change ENNReal.ofReal (1 - 1 / 2) * ENNReal.ofReal (1 - t) = ENNReal.ofReal (1 - (1 + t) / 2)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp),
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
      simp only [smul_eq_mul, signBoolDensity, if_true,
        ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
        Real.coe_toNNReal _ (by linarith [(abs_le.mp ht).1] : 0 ≤ 1 + t)]
      change ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 + t) = ENNReal.ofReal ((1 + t) / 2)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

/-- Raw iid sampling comparison for opposite sign means. -/
theorem bernoulliSignLaw_iidTV_le (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (n : ℕ) :
    probabilityTV (iidLaw (bernoulliSignLaw t (by rw [abs_of_nonneg ht]; linarith)) n)
      (iidLaw (bernoulliSignLaw (-t) (by rw [abs_neg, abs_of_nonneg ht]; linarith)) n) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * (2 * t)) := by
  have hp : |t| ≤ 1 := by rw [abs_of_nonneg ht]; linarith
  have hq : |-t| ≤ 1 := by rwa [abs_neg]
  let f := signBoolDensity t
  let g := signBoolDensity (-t)
  let F : Bool → ℝ := fun b => Real.sqrt (f b : ℝ)
  let G : Bool → ℝ := fun b => Real.sqrt (g b : ℝ)
  have hf : MemLp F 2 fairBool := by
    apply MemLp.of_bound (measurable_of_finite F).aestronglyMeasurable (max ‖F true‖ ‖F false‖)
    exact Filter.Eventually.of_forall fun b => by cases b <;> simp
  have hg : MemLp G 2 fairBool := by
    apply MemLp.of_bound (measurable_of_finite G).aestronglyMeasurable (max ‖G true‖ ‖G false‖)
    exact Filter.Eventually.of_forall fun b => by cases b <;> simp
  haveI : IsProbabilityMeasure (fairBool.withDensity fun b => (f b : ℝ≥0∞)) := by
    rw [show f = signBoolDensity t from rfl, fairBool_withDensity t hp]
    infer_instance
  haveI : IsProbabilityMeasure (fairBool.withDensity fun b => (g b : ℝ≥0∞)) := by
    rw [show g = signBoolDensity (-t) from rfl, fairBool_withDensity (-t) hq]
    infer_instance
  have hroot : |Real.sqrt (1 + t) - Real.sqrt (1 - t)| ≤ 2 * t := by
    have ha : 0 ≤ Real.sqrt (1 + t) - Real.sqrt (1 - t) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hb : 1 ≤ Real.sqrt (1 + t) + Real.sqrt (1 - t) := by
      have := Real.sqrt_le_sqrt (show 1 ≤ 1 + t by linarith)
      rw [Real.sqrt_one] at this
      linarith [Real.sqrt_nonneg (1 - t)]
    rw [abs_of_nonneg ha]
    calc
      _ ≤ (Real.sqrt (1 + t) - Real.sqrt (1 - t)) * (Real.sqrt (1 + t) + Real.sqrt (1 - t)) := by
        simpa using mul_le_mul_of_nonneg_left hb ha
      _ = 2 * t := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t by linarith),
          Real.sq_sqrt (show 0 ≤ 1 - t by linarith)]
  have hfg : ∀ b, ‖F b - G b‖ ≤ 2 * t := by
    intro b
    have ha : 0 ≤ 1 + t := by linarith
    have hb : 0 ≤ 1 - t := by linarith
    cases b
    · change ‖Real.sqrt ((1 - t).toNNReal : ℝ) - Real.sqrt ((1 - -t).toNNReal : ℝ)‖ ≤ 2 * t
      simpa only [sub_neg_eq_add, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb,
        Real.norm_eq_abs, abs_sub_comm] using hroot
    · change ‖Real.sqrt ((1 + t).toNNReal : ℝ) - Real.sqrt ((1 + -t).toNNReal : ℝ)‖ ≤ 2 * t
      simpa only [← sub_eq_add_neg, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb,
        Real.norm_eq_abs] using hroot
  have hnorm : ‖hf.toLp F - hg.toLp G‖ ≤ 2 * t := by
    rw [← MemLp.toLp_sub hf hg, Lp.norm_toLp]
    have hb := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := fairBool)
      (Filter.Eventually.of_forall hfg)
    have hb' : eLpNorm (F - G) 2 fairBool ≤ ENNReal.ofReal (2 * t) := by
      rw [show F - G = (fun b => F b - G b) by ext b; rfl]
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hb
    exact (ENNReal.toReal_le_toReal (hf.sub hg).eLpNorm_ne_top ENNReal.ofReal_ne_top).2 hb'
      |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hh := iid_probabilityTV_withDensity_le_sqrtDensity_distance (μ := fairBool)
    f g (measurable_of_finite f).aemeasurable (measurable_of_finite g).aemeasurable
    (hf.toLp F) (hg.toLp G) hf.coeFn_toLp hg.coeFn_toLp n
  have hbool : probabilityTV (iidLaw (bernoulliSignLaw t hp) n) (iidLaw (bernoulliSignLaw (-t) hq) n) ≤
      ENNReal.ofReal (Real.sqrt (n : ℝ) * (2 * t)) := by
    rw [probabilityTV_congr_measure
      (congrArg (fun P => iidLaw P n) (fairBool_withDensity t hp)).symm
      (congrArg (fun P => iidLaw P n) (fairBool_withDensity (-t) hq)).symm]
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)))
  exact hbool

end FormalDP
end
