import FormalDP.PrivateStatistics.Risk.ScalarProfileFolner

/-! Quadratic risk in a scalar location experiment and translation averaging. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
namespace ProfileKernel

/-- Risk when the kernel observes the location parameter plus independent input noise. -/
def scalarLocationRisk {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (P : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((z - t) ^ 2) ∂K.kernel (t + x) ∂P

/-- Simultaneously translating a channel translates the location parameter. -/
theorem scalarLocationRisk_translated {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (P : Measure ℝ) (a t : ℝ) :
    scalarLocationRisk (K.translated a) P t = scalarLocationRisk K P (t + a) := by
  unfold scalarLocationRisk
  apply lintegral_congr
  intro x
  rw [translated_kernel_apply, lintegral_map (by fun_prop) (by fun_prop)]
  have he : t + x + a = t + a + x := by ring
  rw [he]
  apply lintegral_congr
  intro z
  congr 2
  ring

/-- Location risk is the usual profile risk under the translated input law. -/
theorem scalarLocationRisk_eq_profileRisk {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (P : Measure ℝ) (t : ℝ) :
    scalarLocationRisk K P t =
      profileRisk K (P.map (fun x => t + x)) (fun z => ENNReal.ofReal ((z - t) ^ 2)) := by
  unfold scalarLocationRisk profileRisk
  rw [lintegral_map _ (by fun_prop)]
  have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal ((q.2 - t) ^ 2)) := by
    fun_prop
  exact hm.lintegral_kernel_prod_right' (κ := K.kernel)

/-- Averaging simultaneous translations averages the original location risks. -/
theorem scalarLocationRisk_scalarProfileAverage {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (P π : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (t : ℝ) :
    scalarLocationRisk (scalarProfileAverage K π hκ hκ1) P t =
      ∫⁻ a, scalarLocationRisk K P (t + a) ∂π := by
  letI : IsProbabilityMeasure (P.map (fun x => t + x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [scalarLocationRisk_eq_profileRisk, profileRisk_scalarProfileAverage
    K π hκ hκ1 _ _ (by fun_prop)]
  apply lintegral_congr
  intro a
  rw [← scalarLocationRisk_eq_profileRisk, scalarLocationRisk_translated]

/-- Translation averaging cannot increase the worst location-experiment risk. -/
theorem scalarLocationRisk_scalarProfileAverage_iSup_le {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (P π : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure π]
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (⨆ t, scalarLocationRisk (scalarProfileAverage K π hκ hκ1) P t) ≤
      ⨆ t, scalarLocationRisk K P t := by
  apply iSup_le
  intro t
  rw [scalarLocationRisk_scalarProfileAverage]
  calc
    _ ≤ ∫⁻ _ : ℝ, (⨆ t, scalarLocationRisk K P t) ∂π :=
      lintegral_mono (fun a => le_iSup (scalarLocationRisk K P) (t + a))
    _ = _ := by simp

/-- At zero, location risk is the second moment of the actual output mixture. -/
theorem scalarLocationRisk_zero_eq_bind {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (P : Measure ℝ) :
    scalarLocationRisk K P 0 =
      ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂(P.bind K.kernel) := by
  simp only [scalarLocationRisk, zero_add, sub_zero]
  rw [Measure.lintegral_bind K.kernel.aemeasurable (by fun_prop)]

/-- Every averaged output mixture inherits a uniform location-risk bound. -/
theorem scalarFolnerAverage_mixture_secondMoment_le {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (T : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {C : ℝ≥0∞}
    (hRisk : (⨆ t, scalarLocationRisk K P t) ≤ C) :
    (∫⁻ z, ENNReal.ofReal (z ^ 2)
      ∂(P.bind (scalarFolnerAverage K T hκ hκ1).kernel)) ≤ C := by
  rw [← scalarLocationRisk_zero_eq_bind]
  exact (le_iSup (scalarLocationRisk (scalarFolnerAverage K T hκ hκ1) P) 0).trans
    ((scalarLocationRisk_scalarProfileAverage_iSup_le K P
      (uniformLocationLaw 0 (2 * T)) hκ hκ1).trans hRisk)

/-- For an additive channel, every location has the same convolution risk. -/
theorem scalarLocationRisk_additive {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (P Q : ProbabilityMeasure ℝ)
    (hK : ∀ x, K.kernel x = (Q : Measure ℝ).map (fun z => x + z)) (t : ℝ) :
    scalarLocationRisk K (P : Measure ℝ) t =
      ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂(additiveOutputProbabilityMeasure P Q : Measure ℝ) := by
  unfold scalarLocationRisk
  simp_rw [hK]
  have he (x : ℝ) :
      (∫⁻ z, ENNReal.ofReal ((z - t) ^ 2) ∂(Q : Measure ℝ).map (fun z => t + x + z)) =
        ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂additiveNoiseKernel Q x := by
    rw [additiveNoiseKernel_apply]
    rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop)]
    apply lintegral_congr
    intro z
    congr 2
    ring
  simp_rw [he]
  rw [← Measure.lintegral_bind (additiveNoiseKernel Q).aemeasurable (by fun_prop)]
  change (∫⁻ z, ENNReal.ofReal (z ^ 2) ∂(additiveNoiseBindProbabilityMeasure P Q : Measure ℝ)) = _
  rw [additiveNoiseBindProbabilityMeasure_eq_output]

/-- Quadratic risk for observation `a*u + X` and target `u`. -/
def scalarScaledLocationRisk {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (P : Measure ℝ) (a u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((z - u) ^ 2) ∂K.kernel (a * u + x) ∂P

/-- Scaling actions changes quadratic risk by the square of the scale. -/
theorem scalarLocationRisk_postprocess_mul {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (P : Measure ℝ) (a u : ℝ) :
    scalarLocationRisk (K.postprocess (fun z => a * z) (by fun_prop)) P (a * u) =
      ENNReal.ofReal (a ^ 2) * scalarScaledLocationRisk K P a u := by
  unfold scalarLocationRisk scalarScaledLocationRisk
  simp only [postprocess_kernel]
  simp_rw [lintegral_map (by fun_prop : Measurable (fun z : ℝ =>
    ENNReal.ofReal ((z - a * u) ^ 2))) (by fun_prop : Measurable (fun z : ℝ => a * z))]
  simp_rw [show ∀ z : ℝ, (a * z - a * u) ^ 2 = a ^ 2 * (z - u) ^ 2 by
    intro z; ring]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg a)]
  rw [← lintegral_const_mul _ (by
    have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal ((q.2 - u) ^ 2)) := by fun_prop
    exact (hm.lintegral_kernel_prod_right' (κ := K.kernel)).comp (by fun_prop))]
  apply lintegral_congr
  intro x
  exact lintegral_const_mul _ (by fun_prop)

/-- Conversely, dividing actions by a nonzero scale recovers normalized risk. -/
theorem scalarScaledLocationRisk_postprocess_div {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (P : Measure ℝ) (a u : ℝ) (ha : a ≠ 0) :
    scalarScaledLocationRisk (K.postprocess (fun z => z / a) (by fun_prop)) P a u =
      (ENNReal.ofReal (a ^ 2))⁻¹ * scalarLocationRisk K P (a * u) := by
  unfold scalarLocationRisk scalarScaledLocationRisk
  simp only [postprocess_kernel]
  simp_rw [lintegral_map (by fun_prop : Measurable (fun z : ℝ =>
    ENNReal.ofReal ((z - u) ^ 2))) (by fun_prop : Measurable (fun z : ℝ => z / a))]
  simp_rw [show ∀ z : ℝ, (z / a - u) ^ 2 = (a ^ 2)⁻¹ * (z - a * u) ^ 2 by
    intro z; field_simp]
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a)),
    ENNReal.ofReal_inv_of_pos (sq_pos_of_ne_zero ha)]
  rw [← lintegral_const_mul _ (by
    have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal ((q.2 - a * u) ^ 2)) := by fun_prop
    exact (hm.lintegral_kernel_prod_right' (κ := K.kernel)).comp (by fun_prop))]
  apply lintegral_congr
  intro x
  exact lintegral_const_mul _ (by fun_prop)

/-- Rescaling the full parameter space and actions preserves the worst-risk identity. -/
theorem scalarLocationRisk_postprocess_mul_iSup {κ : ℝ}
    (K : ProfileKernel κ ℝ ℝ) (P : Measure ℝ) (a : ℝ) (ha : a ≠ 0) :
    (⨆ t, scalarLocationRisk (K.postprocess (fun z => a * z) (by fun_prop)) P t) =
      ENNReal.ofReal (a ^ 2) * ⨆ u, scalarScaledLocationRisk K P a u := by
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup_le
    intro t
    have ht : a * (t / a) = t := by field_simp
    exact le_iSup_of_le (t / a) (by
      rw [← scalarLocationRisk_postprocess_mul, ht])
  · apply iSup_le
    intro u
    rw [← scalarLocationRisk_postprocess_mul]
    exact le_iSup _ (a * u)

end ProfileKernel
end FormalDP
