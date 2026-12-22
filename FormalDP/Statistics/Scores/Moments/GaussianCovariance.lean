import FormalDP.Probability.Gaussian
import FormalDP.Probability.BoundedStatistics
import FormalDP.Statistics.Scores.Moments.SecondMoment
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Statistics / Scores / Moments / GaussianCovariance

Coordinate Gaussian noise has explicit covariance and centered directional moments.
-/

section

/-! Exact covariance of the mechanism's actual coordinate Gaussian law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
variable {p : ℕ}

/-- The centered scalar Gaussian has second moment equal to its variance, including zero. -/
theorem gaussianReal_zero_second_moment (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa only [id_eq, integral_id_gaussianReal, sub_zero] using h

/-- Every projection of actual centered Gaussian noise has mean zero. -/
theorem coordinateGaussian_direction_centered (v : ℝ≥0) (a : E p) :
    (∫ z : E p, ⟪z, a⟫ ∂coordinateGaussian 0 v) = 0 := by
  rw [coordinateGaussian, integral_map (euclideanCoordinateEquiv p).measurable.aemeasurable (by fun_prop)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hc (i : Fin p) : Integrable (fun z : Fin p → ℝ => a i * z i)
      (Measure.pi (fun _ : Fin p => gaussianReal 0 v)) :=
    ((memLp_id_gaussianReal (μ := 0) (v := v) 1).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) i)).integrable le_rfl |>.const_mul _
  change (∫ z : Fin p → ℝ, ∑ i, a i * z i ∂Measure.pi (fun _ : Fin p => gaussianReal 0 v)) = 0
  rw [integral_finsetSum _ (fun i _ => hc i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul]
  have he := integral_map (μ := Measure.pi (fun _ : Fin p => gaussianReal 0 v)) (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) i).measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x) _)
  rw [(measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) i).map_eq] at he
  rw [← he, integral_id_gaussianReal, mul_zero]

/-- The exact directional second moment is v times squared Euclidean length. -/
theorem coordinateGaussian_direction_second_moment (v : ℝ≥0) (a : E p) :
    (∫ z : E p, ⟪z, a⟫ ^ 2 ∂coordinateGaussian 0 v) = (v : ℝ) * ‖a‖ ^ 2 := by
  let Q := Measure.pi (fun _ : Fin p => gaussianReal 0 v)
  let f := fun i : Fin p => fun z : Fin p → ℝ => a i * z i
  have hc (i : Fin p) : MemLp (f i) 2 Q :=
    ((memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) i)).const_mul _
  have he (i : Fin p) (k : ℕ) : (∫ z : Fin p → ℝ, z i ^ k ∂Q) = ∫ x : ℝ, x ^ k ∂gaussianReal 0 v := by
    have h := integral_map (μ := Measure.pi (fun _ : Fin p => gaussianReal 0 v)) (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) i).measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ k) _)
    rw [(measurePreserving_eval (fun _ : Fin p => gaussianReal 0 v) i).map_eq] at h
    exact h.symm
  have h0 (i : Fin p) : ∫ z, f i z ∂Q = 0 := by
    dsimp [f]
    rw [integral_const_mul, ← show (∫ z : Fin p → ℝ, z i ^ 1 ∂Q) = ∫ z : Fin p → ℝ, z i ∂Q by simp,
      he]
    simp only [pow_one, integral_id_gaussianReal, mul_zero]
  have hind : iIndepFun f Q := iIndepFun_pi (fun i => by fun_prop)
  have hb := independent_centered_sum_second_moment f hc hind h0 Finset.univ
  rw [coordinateGaussian, integral_map (euclideanCoordinateEquiv p).measurable.aemeasurable (by fun_prop)]
  change (∫ z : Fin p → ℝ, (∑ i, a i * z i) ^ 2 ∂Q) = _
  rw [hb]
  simp only [f, mul_pow, integral_const_mul, he, gaussianReal_zero_second_moment]
  rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq, mul_comm]
/-- The actual centered coordinate Gaussian has vector expectation zero. -/
theorem coordinateGaussian_zero_integral (v : ℝ≥0) :
    (∫ z : E p, z ∂coordinateGaussian 0 v) = 0 := by
  apply ext_inner_left ℝ
  intro a
  rw [← integral_inner ((coordinateGaussian_memLp (0 : E p) v 1 (by norm_num)).integrable le_rfl)]
  simpa only [real_inner_comm, inner_zero_right] using coordinateGaussian_direction_centered v a
end FormalDP
end

end

section

/-! A globally bounded output-space version of a conditional mean.
Clipping changes no value outside a null set of the actual observation law. -/
noncomputable section
open MeasureTheory
namespace FormalDP

/-- Bounded input variables admit globally bounded measurable conditional-mean versions
on any measurable observation space. -/
theorem exists_bounded_conditionalMean {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] (π : Ω → Y) (hπ : Measurable π)
    (f : Ω → ℝ) (hf : Integrable f μ) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ᵐ x ∂μ, 0 ≤ f x) (hu : ∀ᵐ x ∂μ, f x ≤ C) :
    ∃ T : Y → ℝ, StronglyMeasurable T ∧ (∀ y, 0 ≤ T y ∧ T y ≤ C) ∧
      (fun x => T (π x)) =ᵐ[μ] μ[f | (inferInstance : MeasurableSpace Y).comap π] := by
  obtain ⟨g, hg, he⟩ :=
    (stronglyMeasurable_condExp (μ := μ) (f := f)
      (m := (inferInstance : MeasurableSpace Y).comap π)).exists_eq_measurable_comp
  let T := fun y => max 0 (min C (g y))
  refine ⟨T, (measurable_const.max (measurable_const.min hg.measurable)).stronglyMeasurable, ?_, ?_⟩
  · intro y
    exact ⟨le_max_left _ _, max_le hC (min_le_left _ _)⟩
  · have hlo := condExp_nonneg (m := (inferInstance : MeasurableSpace Y).comap π) hl
    have hup := condExp_mono (m := (inferInstance : MeasurableSpace Y).comap π)
      hf (integrable_const C) hu
    rw [condExp_const hπ.comap_le] at hup
    filter_upwards [hlo, hup] with x hx0 hxC
    change 0 ≤ μ[f | (inferInstance : MeasurableSpace Y).comap π] x at hx0
    have heg := congrFun he x
    change μ[f | (inferInstance : MeasurableSpace Y).comap π] x = g (π x) at heg
    rw [heg] at hx0 hxC ⊢
    exact (max_eq_right (le_min hC hx0)).trans (min_eq_right hxC)

end FormalDP
end

end
