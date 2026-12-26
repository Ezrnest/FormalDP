import FormalDP.Statistics.VanTrees.CosineProduct
import FormalDP.Statistics.DensityModels.LikelihoodEnvelope

/-!
# Location experiments with bounded cosine noise

Noise is centered and supported in a cube. The score for translation is
the negative log-density gradient in the noise variable, including the
zero-density boundary where the directional derivative is zero.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
open CosinePrior
namespace CosineLocation

variable (p : ℕ) {a : ℝ} (ha : 0 < a)

theorem density_neg (a : ℝ) (x : E p) : density p a (-x) = density p a x := by
  have he (t : ℝ) : -t ∈ Set.Ioo (-a) a ↔ t ∈ Set.Ioo (-a) a := by
    simp only [Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  unfold density
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change scalar a (-(x i)) = scalar a (x i)
  simp only [scalar, Set.indicator, he, mul_neg, Real.cos_neg]

include ha

theorem ae_cube : ∀ᵐ x ∂prior p a, x ∈ cube p a :=
  prior_ae_mem_of_tsupport_subset _ (measurable_density p ha) (support p ha)

theorem memLp : MemLp id 2 (prior p a) := by
  letI := probability p ha
  apply MemLp.of_bound measurable_id.aestronglyMeasurable (Real.sqrt (p * a^2))
  filter_upwards [ae_cube p ha] with x hx
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (norm_sq_le p a hx)

theorem centered : (∫ x, x ∂prior p a) = 0 := by
  rw [prior, integral_withDensity_eq_integral_smul (measurable_density p ha)]
  let f := fun x : E p => density p a x • x
  have he : (fun x => f (-x)) = fun x => -f x := by
    funext x
    simp [f, density_neg]
  have h := integral_neg_eq_self f volume
  rw [he, integral_neg] at h
  change (∫ x, f x) = 0
  ext i
  exact eq_zero_of_neg_eq (congrArg (fun y : E p => y i) h)

variable {p}

def law (a : ℝ) (θ : E p) := (prior p a).map (fun x => θ + x)

theorem density_law (θ : E p) :
    volume.withDensity (fun y => (density p a (y - θ) : ℝ≥0∞)) = law a θ := by
  ext s hs
  have hm : Measurable (fun x : E p => θ + x) := measurable_const.add measurable_id
  rw [law, Measure.map_apply hm hs, prior, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have hf : Measurable (fun y : E p => (density p a (y - θ) : ℝ≥0∞)) :=
    ((measurable_density p ha).comp (measurable_id.sub measurable_const)).coe_nnreal_ennreal
  have h := (measurePreserving_add_left (volume : Measure (E p)) θ).setLIntegral_comp_preimage hs hf
  simpa only [add_sub_cancel_left] using h.symm

def field (a : ℝ) (θ y : E p) : E p := -vectorScore p a (y - θ)

omit ha in
theorem field_measurable (p : ℕ) (a : ℝ) :
    Measurable (fun z : E p × E p => field a z.1 z.2) := by
  have hm : Measurable (vectorScore p a) :=
    (show Measurable (WithLp.toLp 2 : (Fin p → ℝ) → E p) by fun_prop).comp
      (Measurable.of_eval fun i => (measurable_score a).comp (by fun_prop))
  exact (hm.comp (measurable_snd.sub measurable_fst)).neg

omit ha in
theorem field_fixed (a : ℝ) (θ : E p) : Measurable (field a θ) :=
  (field_measurable p a).comp (f := fun y : E p => (θ,y)) measurable_prodMk_left

theorem field_memLp (θ : E p) : MemLp (field a θ) 2 (law a θ) := by
  apply (memLp_map_measure_iff (field_fixed a θ).aestronglyMeasurable (by fun_prop)).mpr
  simpa only [Function.comp_def, field, add_sub_cancel_left, Pi.neg_def] using
    (vectorScore_memLp p ha).neg

theorem field_centered (θ : E p) : (∫ y, field a θ y ∂law a θ) = 0 := by
  letI := probability p ha
  rw [law, integral_map (by fun_prop) (field_fixed a θ).aestronglyMeasurable]
  simp only [field, add_sub_cancel_left, integral_neg, neg_eq_zero]
  rw [← integral_congr_ae (priorLogScore_eq p ha)]
  exact (c1PriorScore (density p a) (density_c1 p ha) (energy p ha)).centered

theorem derivative (θ y b : E p) : HasLineDerivAt ℝ (fun x => (density p a (y - x) : ℝ))
    ((density p a (y - θ) : ℝ) * ⟪field a θ y,b⟫) θ b := by
  have h := line_derivative p ha (y - θ) (-b)
  rw [field, inner_neg_left, ← inner_neg_right]
  unfold HasLineDerivAt at *
  have he (t : ℝ) : y - (θ + t • b) = y - θ + t • (-b) := by rw [smul_neg]; abel
  simp_rw [he]
  exact h

def experiment (ha : 0 < a) (U : Set (E p)) : RegularExperiment U (E p) :=
  letI := probability p ha
  { ref := volume
    law := ⟨law a, measurable_of_density (ν := volume) (law a) (fun θ y => density p a (y - θ))
      ((measurable_density p ha).comp (measurable_snd.sub measurable_fst)) (density_law ha)⟩
    markov := ⟨fun θ => (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
    score θ := ⟨field a θ, field_memLp ha θ, field_centered ha θ⟩
    measurable_score := field_measurable p a
    density := fun θ y => density p a (y - θ)
    measurable_density := (measurable_density p ha).comp (measurable_snd.sub measurable_fst)
    withDensity := density_law ha
    deriv := fun θ _ => derivative ha θ }

theorem fisher (U : Set (E p)) (θ : E p) :
    operatorMatrix p (fisherInformation ((experiment ha U).score θ)) =
      information a • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext i j
  rw [← secondMoment_score, secondMoment_matrix_apply, Matrix.smul_apply, Matrix.one_apply]
  change (∫ y, field a θ y i * field a θ y j ∂law a θ) = _
  have hm : Measurable (fun y => field a θ y i * field a θ y j) := by
    have := field_fixed a θ
    fun_prop
  rw [law, integral_map (by fun_prop) hm.aestronglyMeasurable]
  simp only [field, add_sub_cancel_left, PiLp.neg_apply, neg_mul_neg, vectorScore_entry p ha]
  split <;> simp

/-- The spatial support of translations by a bounded set remains
bounded. Density and derivative therefore have one common envelope. -/
theorem enveloped (U : Set (E p)) : (experiment ha U).Enveloped := by
  let f (z : E p) := (density p a z : ℝ)
  have hc : ContDiff ℝ 1 f := density_c1 p ha
  have hs : HasCompactSupport f := compact p ha
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨D,hD⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (contDiff_one_iff_fderiv.mp hc).2
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (show IsCompact (tsupport f) from hs).isBounded
  change HasC1Envelope volume (fun t x : E p => f (x-t))
  refine ⟨hc.continuous.measurable.comp (measurable_snd.sub measurable_fst),
    fun x => hc.comp (contDiff_const.sub contDiff_id), fun n => ?_⟩
  let S := Metric.closedBall (0 : E p) (R + n)
  have hS : IsCompact S := isCompact_closedBall _ _
  refine ⟨S.indicator (fun _ => C + D),
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet,
    fun x t ht => ?_⟩
  have hd := ((hc.differentiable one_ne_zero (x-t)).hasFDerivAt.comp t
    ((hasFDerivAt_id t).const_sub x)).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    refine add_le_add (hC _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    rw [norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hD _)
  have h : x-t ∉ tsupport f := by
    intro hy
    have hh := Metric.mem_closedBall.mp (hR hy)
    rw [dist_zero_right] at hh
    exact hx (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (norm_le_norm_sub_add x t).trans (add_le_add hh ht)))
  have hz : f (x-t) = 0 := by_contra fun hn => h (subset_tsupport f hn)
  rw [Set.indicator_of_notMem hx, hz, fderiv_of_notMem_tsupport ℝ h]
  simp

end CosineLocation
end FormalDP
end
