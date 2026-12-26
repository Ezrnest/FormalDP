import FormalDP.Statistics.VanTrees.CosineDensity
import FormalDP.Statistics.VanTrees.Moments
import FormalDP.Statistics.DensityModels.IndependentDensities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Rectangular cosine prior in Euclidean coordinates

The product prior is C¹ on the entire parameter space. Its canonical
gradient score is identified almost surely with the coordinate scores.
Both the support and the exact information are dimension explicit.
-/

noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace FormalDP
namespace CosinePrior

open ProbabilityTheory

def density (p : ℕ) (a : ℝ) (θ : E p) : ℝ≥0 := (∏ i, scalar a (θ i)).toNNReal

abbrev prior (p : ℕ) (a : ℝ) : Measure (E p) :=
  volume.withDensity (fun θ => (density p a θ : ℝ≥0∞))

def vectorScore (p : ℕ) (a : ℝ) (θ : E p) : E p :=
  WithLp.toLp 2 (fun i => score a (θ i))

def cube (p : ℕ) (a : ℝ) : Set (E p) := {θ | ∀ i, |θ i| ≤ a}

variable (p : ℕ) {a : ℝ} (ha : 0 < a)
include ha

theorem density_coe (θ : E p) : (density p a θ : ℝ) = ∏ i, scalar a (θ i) :=
  Real.coe_toNNReal _ (Finset.prod_nonneg fun _ _ => nonneg ha _)

theorem density_c1 : ContDiff ℝ 1 (fun θ => (density p a θ : ℝ)) := by
  simp_rw [density_coe p ha]
  exact contDiff_prod (f := fun i (θ : E p) => scalar a (θ i)) fun i _ =>
    (scalar_c1 ha).comp (show ContDiff ℝ 1 (fun θ : E p => θ i) by fun_prop)

theorem measurable_density : Measurable (density p a) :=
  measurable_coe_nnreal_real_iff.mp (density_c1 p ha).continuous.measurable

theorem prior_eq :
    prior p a = (Measure.pi (fun _ : Fin p => law a)).map (WithLp.toLp 2) := by
  letI : IsProbabilityMeasure (law a) := law_probability ha
  have hi : Integrable (scalar a) volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (scalar_integral ha))
  have h := pi_ofReal_density (fun _ : Fin p => (volume : Measure ℝ)) (fun _ => law a)
    (fun _ => scalar a) (fun _ => nonneg ha) (fun _ => hi) (fun _ => rfl)
  have he := PiLp.volume_preserving_toLp (Fin p)
  rw [h]
  ext B hB
  rw [prior, withDensity_apply _ hB, ← he.map_eq,
    setLIntegral_map hB (measurable_density p ha).coe_nnreal_ennreal he.measurable,
    Measure.map_apply he.measurable hB, withDensity_apply _ (he.measurable hB)]
  exact lintegral_congr fun θ => rfl

theorem probability : IsProbabilityMeasure (prior p a) := by
  letI : IsProbabilityMeasure (law a) := law_probability ha
  rw [prior_eq p ha]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem support : tsupport (fun θ => (density p a θ : ℝ)) ⊆ cube p a := by
  have hc : IsClosed (cube p a) := by
    rw [cube, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  refine closure_minimal ?_ hc
  intro θ hθ i
  have hp : scalar a (θ i) ≠ 0 := by
    intro hz
    exact hθ (by dsimp only; rw [density_coe p ha, Finset.prod_eq_zero (Finset.mem_univ i) hz])
  have hi := (scalar_pos_iff ha _).mp ((nonneg ha _).lt_of_ne (Ne.symm hp))
  exact abs_le.mpr ⟨hi.1.le,hi.2.le⟩

omit ha in
theorem norm_sq_le (a : ℝ) {θ : E p} (hθ : θ ∈ cube p a) :
    ‖θ‖^2 ≤ p * a^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin p, a^2 := Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hθ i) 2
    _ = _ := by simp

omit ha in
theorem cube_compact (a : ℝ) : IsCompact (cube p a) := by
  have hc : IsClosed (cube p a) := by
    rw [cube, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : E p) (Real.sqrt (p * a^2))).of_isClosed_subset hc
  intro θ hθ
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact norm_sq_le p a hθ

theorem compact : HasCompactSupport (fun θ => (density p a θ : ℝ)) :=
  (cube_compact p a).of_isClosed_subset (isClosed_tsupport _) (support p ha)

theorem line_derivative (θ v : E p) :
    HasLineDerivAt ℝ (fun x => (density p a x : ℝ))
      ((density p a θ : ℝ) * ⟪vectorScore p a θ,v⟫) θ v := by
  have h (i : Fin p) : HasLineDerivAt ℝ (fun x : E p => scalar a (x i))
      (scalar a (θ i) * (score a (θ i) * v i)) θ v := by
    unfold HasLineDerivAt
    have hg := ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (θ i)
    convert! (scalar_hasDerivAt ha _).comp (0 : ℝ) hg using 1
    simp [mul_assoc]
  simp_rw [density_coe p ha]
  have hinner : ⟪vectorScore p a θ,v⟫ = ∑ i, score a (θ i) * v i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [vectorScore, mul_comm]
  rw [hinner]
  exact product_density_hasLineDeriv (fun i x => scalar a (x i)) _ θ v h

theorem priorLogScore_eq : priorLogScore (density p a) =ᵐ[prior p a] vectorScore p a := by
  rw [prior, Filter.EventuallyEq, ae_withDensity_iff (measurable_density p ha).coe_nnreal_ennreal]
  filter_upwards [] with θ hθ
  have hn : (density p a θ : ℝ) ≠ 0 := by simpa using hθ
  refine ext_inner_right ℝ fun v => mul_left_cancel₀ hn ?_
  exact (prior_gradient_lineDeriv (density p a) _
    (priorLogScore_hasGradient _ (density_c1 p ha)) θ v).unique (line_derivative p ha θ v)

theorem vectorScore_memLp : MemLp (vectorScore p a) 2 (prior p a) := by
  letI : IsProbabilityMeasure (law a) := law_probability ha
  have hm : Measurable (vectorScore p a) :=
    (show Measurable (WithLp.toLp 2 : (Fin p → ℝ) → E p) by fun_prop).comp
      (Measurable.of_eval fun i => (measurable_score a).comp (by fun_prop))
  rw [prior_eq p ha]
  apply (memLp_map_measure_iff hm.aestronglyMeasurable (by fun_prop)).mpr
  apply memLp_piLp_iff.mpr
  intro i
  exact (score_memLp ha).comp_measurePreserving (measurePreserving_eval (fun _ => law a) i)

theorem energy :
    Integrable (fun θ => ‖gradient (fun x => (density p a x : ℝ)) θ‖ ^ 2 /
      (density p a θ : ℝ)) volume := by
  have h : MemLp (priorLogScore (density p a)) 2 (prior p a) :=
    (vectorScore_memLp p ha).ae_eq (priorLogScore_eq p ha).symm
  have hi := (integrable_withDensity_iff_integrable_coe_smul₀
    (measurable_density p ha).aemeasurable).mp
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h)
  simpa only [smul_eq_mul, priorLogScore_energy] using hi

theorem vectorScore_entry (i j : Fin p) :
    (∫ θ, vectorScore p a θ i * vectorScore p a θ j ∂prior p a) =
      if i = j then information a else 0 := by
  letI : IsProbabilityMeasure (law a) := law_probability ha
  let μ := fun _ : Fin p => law a
  let f := fun (i : Fin p) (x : Fin p → ℝ) => score a (x i)
  have hm (i : Fin p) : Measurable (f i) := (measurable_score a).comp (measurable_pi_apply i)
  have hθ (i : Fin p) : Measurable (fun θ => vectorScore p a θ i) :=
    (measurable_score a).comp (show Measurable (fun θ : E p => θ i) by fun_prop)
  rw [prior_eq p ha, integral_map (PiLp.volume_preserving_toLp (Fin p)).measurable.aemeasurable
    ((hθ i).fun_mul (hθ j)).aestronglyMeasurable]
  change (∫ x, f i x * f j x ∂Measure.pi μ) = _
  have hev (i : Fin p) (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ x, g (x i) ∂Measure.pi μ) = ∫ y, g y ∂law a := by
    have h := measurePreserving_eval μ i
    exact (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
      (by rw [h.map_eq])
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp_rw [← pow_two]
    exact (hev i (fun x => score a x ^ 2) ((measurable_score a).pow_const _)).trans (score_second ha)
  · rw [ite_eq_right hij]
    have h : iIndepFun f (Measure.pi μ) :=
      iIndepFun_pi (X := fun _ => score a) (fun _ => (measurable_score a).aemeasurable)
    refine ((h.indepFun hij).integral_mul_eq_mul_integral (hm i).aestronglyMeasurable
      (hm j).aestronglyMeasurable).trans ?_
    have hi : (∫ x, f i x ∂Measure.pi μ) = 0 :=
      (hev i _ (measurable_score a)).trans (score_centered ha)
    rw [hi, zero_mul]

/-- Appendix C. The canonical C¹ Fisher matrix is exactly π²/a² times
the identity, including in dimension zero. -/
theorem fisher [IsProbabilityMeasure (prior p a)] :
    operatorMatrix p (fisherInformation (c1PriorScore (density p a)
      (density_c1 p ha) (energy p ha))) = information a • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext i j
  rw [← secondMoment_score, secondMoment_matrix_apply, Matrix.smul_apply, Matrix.one_apply]
  have h := vectorScore_entry p ha i j
  refine (integral_congr_ae ?_).trans (h.trans ?_)
  · filter_upwards [priorLogScore_eq p ha] with θ hθ
    change priorLogScore (density p a) θ i * priorLogScore (density p a) θ j = _
    rw [hθ]
  · split <;> simp


theorem fisher_posDef [IsProbabilityMeasure (prior p a)] :
    (operatorMatrix p (fisherInformation (c1PriorScore (density p a)
      (density_c1 p ha) (energy p ha)))).PosDef := by
  rw [fisher p ha]
  exact Matrix.PosDef.one.smul (information_pos ha)

theorem fisher_trace [IsProbabilityMeasure (prior p a)] :
    Matrix.trace (operatorMatrix p (fisherInformation (c1PriorScore (density p a)
      (density_c1 p ha) (energy p ha)))) = p * information a := by
  rw [fisher p ha, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin, mul_comm]

theorem support_closedBall {R : ℝ} (hR : 0 ≤ R) (h : p * a^2 ≤ R^2) :
    tsupport (fun θ => (density p a θ : ℝ)) ⊆ Metric.closedBall 0 R := by
  intro θ hθ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (sq_le_sq₀ (norm_nonneg _) hR).mp ((norm_sq_le p a (support p ha hθ)).trans h)


end CosinePrior
end FormalDP
end
