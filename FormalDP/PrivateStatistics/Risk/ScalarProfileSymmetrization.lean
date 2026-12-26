import FormalDP.PrivateStatistics.Risk.ScalarProfileReflection
import FormalDP.PrivateStatistics.Risk.ScalarProfileSymmetricLowerBound

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace FormalDP

/-- Symmetrisation removes the symmetry restriction from the scalar additive
second-moment lower bound while preserving the original extended moment. -/
theorem additiveProfile_secondMoment_lower_bound_of_symmetrization
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {κ : ℝ} (K : ProfileKernel κ ℝ ℝ)
    (hK : ∀ x : ℝ, K.kernel x = μ.map (fun z : ℝ => x + z))
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ENNReal.ofReal (scalarProfileMoment κ) ≤
      ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
  let μr : Measure ℝ := μ.map (fun z : ℝ => -z)
  let Ksym : ProfileKernel κ ℝ ℝ := reflectionAverage K hκ hκ1
  let ν : Measure ℝ := Ksym.kernel 0
  have hKref (x : ℝ) : K.reflected.kernel x =
      μr.map (fun z : ℝ => x + z) := by
    rw [K.reflected_kernel_apply, hK (-x)]
    rw [show μr.map (fun z : ℝ => x + z) =
        μ.map ((fun z : ℝ => x + z) ∘ (fun z : ℝ => -z)) by
      dsimp [μr]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp only [Function.comp_apply]
    ring
  have hKsym (x : ℝ) : Ksym.kernel x =
      (1 / 2 : ℝ≥0∞) • μ.map (fun z : ℝ => x + z) +
        (1 / 2 : ℝ≥0∞) • μr.map (fun z : ℝ => x + z) := by
    apply Measure.ext
    intro A hA
    rw [show Ksym = reflectionAverage K hκ hκ1 by rfl]
    rw [reflectionAverage_kernel_apply K hκ hκ1 x A hA]
    rw [hK x, hKref x]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp only [smul_eq_mul]
  have hν : ν =
      (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • μr := by
    rw [show ν = Ksym.kernel 0 by rfl, hKsym]
    have hμ0 : μ.map (fun z : ℝ => (0 : ℝ) + z) = μ := by
      rw [show (fun z : ℝ => (0 : ℝ) + z) = id by funext z; simp,
        Measure.map_id]
    have hμr0 : μr.map (fun z : ℝ => (0 : ℝ) + z) = μr := by
      rw [show (fun z : ℝ => (0 : ℝ) + z) = id by funext z; simp,
        Measure.map_id]
    rw [hμ0, hμr0]
  have hAdd : ∀ x : ℝ, Ksym.kernel x = ν.map (fun z : ℝ => x + z) := by
    intro x
    rw [hν, Measure.map_add _ _ (by fun_prop : Measurable (fun z : ℝ => x + z)),
      Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop)]
    exact hKsym x
  have hnegneg : μr.map (fun z : ℝ => -z) = μ := by
    rw [show μr = μ.map (fun z : ℝ => -z) by rfl]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hfun : (fun z : ℝ => -z) ∘ (fun z : ℝ => -z) = id := by
      funext z
      simp
    rw [hfun, Measure.map_id]
  have hSym : ∀ A : Set ℝ, MeasurableSet A →
      ν A = ν ((fun z : ℝ => -z) ⁻¹' A) := by
    intro A hA
    have hmap : ν.map (fun z : ℝ => -z) = ν := by
      rw [hν, Measure.map_add _ _ (by fun_prop : Measurable (fun z : ℝ => -z)),
        Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop)]
      rw [show μ.map (fun z : ℝ => -z) = μr by rfl, hnegneg]
      rw [add_comm]
    have hmapA := congrArg (fun m : Measure ℝ => m A) hmap
    have hneg : Measurable (fun z : ℝ => -z) := by fun_prop
    rw [Measure.map_apply hneg hA] at hmapA
    exact hmapA.symm
  have hMomentR :
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μr) =
        ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
    rw [show μr = μ.map (fun z : ℝ => -z) by rfl]
    rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
    apply MeasureTheory.lintegral_congr
    intro z
    congr 1
    ring
  have hMoment :
      (∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂ν) =
        ∫⁻ z : ℝ, ENNReal.ofReal (z ^ 2) ∂μ := by
    rw [hν]
    rw [MeasureTheory.lintegral_add_measure,
      MeasureTheory.lintegral_smul_measure,
      MeasureTheory.lintegral_smul_measure]
    rw [hMomentR]
    simp only [smul_eq_mul]
    rw [← add_mul]
    rw [show (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 by
      rw [div_eq_mul_inv, one_mul, ENNReal.inv_two_add_inv_two]]
    simp
  letI : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hbound := additiveProfile_secondMoment_lower_bound_of_symmetry
    ν Ksym hAdd hSym hκ hκ1
  rw [hMoment] at hbound
  exact hbound

end FormalDP
