import FormalDP.Statistics.Models.LocalMoments

/-!
# Scalar moments in the Gaussian regression experiment

Express the original design and vector response as the pushforward
of the design and an independent scalar error. The second moment
identity only needs a square integrable regression function.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace FeatureRegression
open ClippedLocation
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p r : ℕ} {K C R B σ : ℝ}

def errorLaw (σ : ℝ) := gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))

instance error_probability (σ : ℝ) : IsProbabilityMeasure (errorLaw σ) := by
  unfold errorLaw
  infer_instance

theorem error_coordinate (σ : ℝ) :
    (gaussianLocationLaw (0 : E 1) σ).map (fun z => z 0) = errorLaw σ := by
  rw [gaussianLocationLaw_eq_coordinateGaussian,coordinateGaussian,Measure.map_map
    (by fun_prop) (euclideanCoordinateEquiv 1).measurable]
  exact (measurePreserving_eval (fun _ : Fin 1 => errorLaw σ) 0).map_eq

theorem error_memLp (σ : ℝ) : MemLp id 2 (errorLaw σ) := memLp_id_gaussianReal 2

theorem error_second (σ : ℝ) : (∫ z, z^2 ∂errorLaw σ) = σ^2 := by
  have hh : Var[id; errorLaw σ] = σ^2 := variance_fun_id_gaussianReal
  rw [variance_eq_sub (error_memLp σ)] at hh
  simpa [errorLaw] using hh

theorem shifted_second (σ t : ℝ) :
    (∫ z, (t+z)^2 ∂errorLaw σ) = t^2 + σ^2 := by
  have hu : Integrable (fun z => 2*t*z) (errorLaw σ) :=
    ((error_memLp σ).integrable (by norm_num)).const_mul _
  have hi : Integrable (fun z => z^2) (errorLaw σ) := (error_memLp σ).integrable_sq
  simp only [add_sq]
  have ht : Integrable (fun z => t^2 + 2*t*z) (errorLaw σ) := (integrable_const _).add hu
  rw [integral_add ht hi,integral_add (integrable_const _) hu,
    integral_const_mul,error_second]
  simp [errorLaw]

def draw (f : X → ℝ) (z : X × ℝ) := (z.1, response (f z.1 + z.2))

theorem measurable_draw {f : X → ℝ} (hf : Measurable f) : Measurable (draw f) :=
  measurable_fst.prodMk (response_measurable.comp ((hf.comp measurable_fst).add measurable_snd))

variable [IsProbabilityMeasure μ]

theorem scalar_law (σ : ℝ) (f : RegressionFunction μ) :
    law μ σ f.eval = (μ.prod (errorLaw σ)).map (draw f.eval) := by
  have he := Measure.map_prod_map μ (gaussianLocationLaw (0 : E 1) σ)
    measurable_id (show Measurable (fun z : E 1 => z 0) by fun_prop)
  rw [Measure.map_id,error_coordinate] at he
  rw [he,Measure.map_map (measurable_draw f.measurable) (by fun_prop)]
  refine congrArg (Measure.map · (μ.prod (gaussianLocationLaw (0 : E 1) σ))) ?_
  funext z
  refine Prod.ext (by rfl) ?_
  ext j
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hj]
  simp [observe,draw,response_apply]

theorem response_memLp (σ : ℝ) (f : RegressionFunction μ) :
    MemLp (fun z => z.2 0) 2 (law μ σ f.eval) := by
  rw [scalar_law]
  apply (memLp_map_measure_iff (by fun_prop) (measurable_draw f.measurable).aemeasurable).mpr
  have hu : MemLp (fun z => f.eval z.1 + z.2) 2 (μ.prod (errorLaw σ)) :=
    (f.memLp.comp_measurePreserving measurePreserving_fst).add
      ((error_memLp σ).comp_measurePreserving measurePreserving_snd)
  simpa [Function.comp_def,draw,response_apply] using hu

theorem response_second (σ : ℝ) (f : RegressionFunction μ) :
    (∫ z, (z.2 0)^2 ∂law μ σ f.eval) = ‖f.toLp‖^2 + σ^2 := by
  have hu : MemLp (fun z => f.eval z.1 + z.2) 2 (μ.prod (errorLaw σ)) :=
    (f.memLp.comp_measurePreserving measurePreserving_fst).add
      ((error_memLp σ).comp_measurePreserving measurePreserving_snd)
  rw [scalar_law,integral_map (measurable_draw f.measurable).aemeasurable (by fun_prop)]
  simp only [draw,response_apply]
  rw [integral_prod _ hu.integrable_sq]
  simp only [shifted_second]
  rw [integral_add f.memLp.integrable_sq (integrable_const _),RegressionFunction.norm_sq]
  simp

theorem clipped_moment (σ : ℝ) (f : RegressionFunction μ) (V : LocalFeatures μ p r K C)
    {b : ℝ} (hb : 0 < b) (j : Fin p) (i : Fin r) :
    (∫ z, V.piece j i z.1 * (clip b (z.2 0) / b) ∂law μ σ f.eval) =
      V.localMoment (errorLaw σ) b f j i := by
  have hu : Integrable (fun z : X × ℝ => V.piece j i z.1 * clip b (f.eval z.1 + z.2))
      (μ.prod (errorLaw σ)) := by
    refine Integrable.of_bound (((V.measurable_piece j i).comp measurable_fst).mul
      ((continuous_clip b).measurable.comp ((f.measurable.comp measurable_fst).add
        measurable_snd))).aestronglyMeasurable (Real.sqrt p*K*b) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (V.piece_abs _ _ _) (clip_le hb.le _) (abs_nonneg _)
      ((norm_nonneg _).trans (V.bound z.1))
  have hm : Measurable (fun z : X × E 1 => V.piece j i z.1 * (clip b (z.2 0) / b)) :=
    ((V.measurable_piece j i).comp measurable_fst).mul (by fun_prop)
  rw [scalar_law,integral_map (measurable_draw f.measurable).aemeasurable hm.aestronglyMeasurable]
  simp only [draw,response_apply,← mul_div_assoc]
  rw [integral_div,integral_prod _ hu]
  simp only [integral_const_mul,LocalFeatures.localMoment,ClippedLocation.moment]

end FeatureRegression
end FormalDP
end
