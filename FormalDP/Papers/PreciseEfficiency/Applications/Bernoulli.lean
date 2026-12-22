import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information
import FormalDP.Papers.PreciseEfficiency.Reductions.TwoPoint
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.RegionContinuity
import FormalDP.Papers.PreciseEfficiency.Geometry.Stability.UniformContinuity
import FormalDP.Papers.PreciseEfficiency.Geometry.Convexity
import FormalDP.Statistics.DensityModels.TotalVariation

/-!
# Papers / PreciseEfficiency / Applications / Bernoulli

Bernoulli scores and total variation reveal a gap between regions near the sampling limit.
-/

section

/-! Nondegenerate Bernoulli score and Fisher information for
`rem:unified-sampling-regime-geometry`. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace FormalDP

def bernoulliProbability (θ : Set.Ioo (0 : ℝ) 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨θ, θ.property.1.le, θ.property.2.le⟩

instance (θ : Set.Ioo (0 : ℝ) 1) : IsProbabilityMeasure (bernoulliProbability θ) := by
  unfold bernoulliProbability
  infer_instance

/-! The Bernoulli model gives an exact one-record TV coordinate.  This is the
    concrete input-law identity used by the approximate-DP record contraction
    bounds; it keeps the interior parameter hypotheses explicit. -/
theorem bernoulliProbability_probabilityTV
    (θ η : Set.Ioo (0 : ℝ) 1) :
    probabilityTV (bernoulliProbability θ) (bernoulliProbability η) =
      ENNReal.ofReal |θ.val - η.val| := by
  have htrue :
      (bernoulliProbability θ).real {true} -
        (bernoulliProbability η).real {true} = θ.val - η.val := by
    rw [Measure.real_def, Measure.real_def]
    rw [bernoulliProbability, bernoulliProbability]
    rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true),
      ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton true)]
    simp [Set.mem_singleton_iff]
  have hfalse :
      (bernoulliProbability θ).real {false} -
        (bernoulliProbability η).real {false} = η.val - θ.val := by
    rw [Measure.real_def, Measure.real_def]
    rw [bernoulliProbability, bernoulliProbability]
    rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton false),
      ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton false)]
    simp [Set.mem_singleton_iff]
  apply le_antisymm
  · unfold probabilityTV
    apply iSup_le
    intro A
    apply iSup_le
    intro hA
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
    · have hAu : A = Set.univ := by
        ext x
        cases x <;> simp [ht, hf]
      rw [hAu, probReal_univ, probReal_univ]
      simp
    · have hA' : A = ({true} : Set Bool) := by
        ext x
        cases x <;> simp [ht, hf]
      rw [hA', htrue]
    · have hA' : A = ({false} : Set Bool) := by
        ext x
        cases x <;> simp [ht, hf]
      rw [hA', hfalse]
      simp only [abs_sub_comm]
      exact le_rfl
    · have hA' : A = (∅ : Set Bool) := by
        ext x
        cases x <;> simp [ht, hf]
      rw [hA']
      simp [Measure.real_def]
  · rw [← htrue]
    exact probabilityTV_event_le _ _ {true} (measurableSet_singleton true)

/- The real-valued form is the coordinate consumed by the DP contraction
   normalizations. -/
theorem bernoulliProbability_probabilityTV_toReal
    (θ η : Set.Ioo (0 : ℝ) 1) :
    (probabilityTV (bernoulliProbability θ) (bernoulliProbability η)).toReal =
      |θ.val - η.val| := by
  rw [bernoulliProbability_probabilityTV, ENNReal.toReal_ofReal (abs_nonneg _)]

def bernoulliScoreValue (θ : ℝ) (x : Bool) : ℝ := if x then θ⁻¹ else -(1 - θ)⁻¹

theorem bernoulliScoreValue_mean (θ : Set.Ioo (0 : ℝ) 1) :
    (∫ x, bernoulliScoreValue θ x ∂bernoulliProbability θ) = 0 := by
  rw [bernoulliProbability, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [bernoulliScoreValue, Bool.false_eq_true, if_false, if_true, smul_eq_mul,
    mul_neg, mul_inv_cancel₀ θ.property.1.ne', mul_inv_cancel₀ (sub_pos.mpr θ.property.2).ne', add_neg_cancel]

theorem bernoulliScoreValue_secondMoment (θ : Set.Ioo (0 : ℝ) 1) :
    (∫ x, (bernoulliScoreValue θ x)^2 ∂bernoulliProbability θ) =
      (θ.val * (1 - θ.val))⁻¹ := by
  rw [bernoulliProbability, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [bernoulliScoreValue, Bool.false_eq_true, if_false, if_true, smul_eq_mul, neg_sq]
  have hθ := θ.property.1.ne'
  have ht := (sub_pos.mpr θ.property.2).ne'
  field_simp
  ring

theorem bernoulliScoreValue_memLp (θ : Set.Ioo (0 : ℝ) 1) :
    MemLp (bernoulliScoreValue θ) 2 (bernoulliProbability θ) := by
  apply MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable
    (θ.val⁻¹ + (1 - θ.val)⁻¹)
  apply Filter.Eventually.of_forall
  intro x
  have hθ : 0 < θ.val⁻¹ := inv_pos.mpr θ.property.1
  have ht : 0 < (1 - θ.val)⁻¹ := inv_pos.mpr (sub_pos.mpr θ.property.2)
  cases x <;> simp only [bernoulliScoreValue, Bool.false_eq_true, if_false, if_true,
    Real.norm_eq_abs, abs_neg, abs_of_pos hθ, abs_of_pos ht] <;> linarith

/-- The score is the derivative of the log probability of each observation. -/
theorem bernoulli_logProbability_derivative (θ : Set.Ioo (0 : ℝ) 1) (x : Bool) :
    HasDerivAt (fun t : ℝ => Real.log (if x then t else 1 - t)) (bernoulliScoreValue θ x) θ := by
  cases x
  · simpa [bernoulliScoreValue, div_eq_mul_inv] using
      ((hasDerivAt_const (θ : ℝ) (1 : ℝ)).sub (hasDerivAt_id (θ : ℝ))).log
        (sub_pos.mpr θ.property.2).ne'
  · simpa [bernoulliScoreValue] using Real.hasDerivAt_log θ.property.1.ne'

/-- Euclidean coordinates for the scalar Bernoulli score. -/
def bernoulliScore (θ : Set.Ioo (0 : ℝ) 1) : Score (bernoulliProbability θ) (Module.finrank ℝ ℝ) where
  toFun := fun x => (stdOrthonormalBasis ℝ ℝ).repr (bernoulliScoreValue θ x)
  memLp := (bernoulliScoreValue_memLp θ).continuousLinearMap_comp
    (stdOrthonormalBasis ℝ ℝ).repr.toLinearIsometry.toContinuousLinearMap
  centered := by
    calc
      _ = (stdOrthonormalBasis ℝ ℝ).repr (∫ x, bernoulliScoreValue θ x ∂bernoulliProbability θ) :=
        (stdOrthonormalBasis ℝ ℝ).repr.toLinearIsometry.toContinuousLinearMap.integral_comp_comm
          ((bernoulliScoreValue_memLp θ).integrable (by norm_num))
      _ = 0 := by rw [bernoulliScoreValue_mean, map_zero]

theorem bernoulli_fisher_unit (θ : Set.Ioo (0 : ℝ) 1) :
    ⟪(stdOrthonormalBasis ℝ ℝ).repr 1,
      fisherInformation (bernoulliScore θ) ((stdOrthonormalBasis ℝ ℝ).repr 1)⟫ =
      (θ.val * (1 - θ.val))⁻¹ := by
  rw [fisherInformation_quadratic]
  simpa [bernoulliScore] using bernoulliScoreValue_secondMoment θ

theorem bernoulli_fisher_ne_zero (θ : Set.Ioo (0 : ℝ) 1) :
    operatorMatrix _ (fisherInformation (bernoulliScore θ)) ≠ 0 := by
  intro hz
  have ho : fisherInformation (bernoulliScore θ) = 0 := (operatorMatrix _).injective (by simpa using hz)
  have hq := bernoulli_fisher_unit θ
  rw [ho, zero_apply, inner_zero_right] at hq
  have hp : 0 < (θ.val * (1 - θ.val))⁻¹ := inv_pos.mpr (mul_pos θ.property.1 (sub_pos.mpr θ.property.2))
  linarith

theorem bernoulli_sampling_region_eq (θ : Set.Ioo (0 : ℝ) 1) :
    unifiedInformationRegion (bernoulliScore θ) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) =
      {0, operatorMatrix _ (fisherInformation (bernoulliScore θ))} :=
  twoPoint_sampling_region_eq (bernoulliScore θ)

theorem bernoulli_sampling_region_not_convex (θ : Set.Ioo (0 : ℝ) 1) :
    ¬ Convex ℝ (unifiedInformationRegion (bernoulliScore θ) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) :=
  twoPoint_sampling_region_not_convex (bernoulliScore θ) (bernoulli_fisher_ne_zero θ)

/-- A concrete missing midpoint witnesses the failure of downward closure. -/
theorem bernoulli_sampling_midpoint_counterexample (θ : Set.Ioo (0 : ℝ) 1) :
    let I := operatorMatrix _ (fisherInformation (bernoulliScore θ))
    ((1 / 2 : ℝ) • I).PosSemidef ∧ (I - (1 / 2 : ℝ) • I).PosSemidef ∧
      (1 / 2 : ℝ) • I ∉ unifiedInformationRegion (bernoulliScore θ)
        (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) := by
  dsimp only
  have hF := (operatorMatrix_posSemidef_iff _).mpr (fisherInformation_positiveSemidefinite (bernoulliScore θ))
  have hh := hF.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨hh, ?_, twoPoint_sampling_midpoint_not_mem (bernoulliScore θ) (bernoulli_fisher_ne_zero θ)⟩
  have he : operatorMatrix _ (fisherInformation (bernoulliScore θ)) -
      (1 / 2 : ℝ) • operatorMatrix _ (fisherInformation (bernoulliScore θ)) =
      (1 / 2 : ℝ) • operatorMatrix _ (fisherInformation (bernoulliScore θ)) := by module
  rw [he]
  exact hh
end FormalDP
end

end

section

/-! The endpoint Hausdorff obstruction in `rem:unified-sampling-regime-geometry`. -/
noncomputable section
open MeasureTheory
namespace FormalDP
section TwoPoint
variable [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
  {μ : Measure Bool} [IsProbabilityMeasure μ] {p : ℕ}

theorem twoPoint_operator_sampling_region_eq (s : Score μ p) :
    unifiedOperatorRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) = {0, fisherInformation s} := by
  rw [unifiedOperatorRegion, twoPoint_sampling_region_eq]
  simp only [Set.image_insert_eq, Set.image_singleton, map_zero, ContinuousLinearEquiv.symm_apply_apply]

/-- The distance is uniformly separated from zero for every interior beta. -/
theorem twoPoint_sampling_hausdorff_gap (s : Score μ p) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hb : β < 1) :
    ‖fisherInformation s‖ / 3 ≤ Metric.hausdorffDist (unifiedOperatorRegion s hβ)
      (unifiedOperatorRegion s (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) := by
  rw [twoPoint_operator_sampling_region_eq]
  have hc : Convex ℝ (unifiedOperatorRegion s hβ) :=
    (unifiedInformationRegion_convex s hβ hb).linear_image (operatorMatrix p).symm.toLinearMap
  have h0 : 0 ∈ unifiedOperatorRegion s hβ :=
    ⟨0, zero_mem_unifiedInformationRegion s hβ, map_zero _⟩
  apply convex_hausdorff_pair_gap hc h0
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (unifiedOperatorRegion_nonempty s hβ) (Set.insert_nonempty _ _)
    (unifiedOperatorRegion_isCompact s hβ).isBounded (Set.toFinite _).isBounded

end TwoPoint

/-- For the concrete nondegenerate Bernoulli model the uniform gap is strictly positive. -/
theorem bernoulli_sampling_hausdorff_gap (θ : Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : Set.Ico (0 : ℝ) 1,
      c ≤ Metric.hausdorffDist
        (unifiedOperatorRegion (bernoulliScore θ) ⟨β.property.1, β.property.2.le⟩)
        (unifiedOperatorRegion (bernoulliScore θ) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)) := by
  have hn : fisherInformation (bernoulliScore θ) ≠ 0 := by
    intro hz
    apply bernoulli_fisher_ne_zero θ
    rw [hz, map_zero]
  refine ⟨‖fisherInformation (bernoulliScore θ)‖ / 3, div_pos (norm_pos_iff.mpr hn) (by norm_num), ?_⟩
  intro β
  exact twoPoint_sampling_hausdorff_gap (bernoulliScore θ) _ β.property.2

/-- No sequence of interior regions converges to the Bernoulli sampling region.
This applies in particular to every sequence of beta values approaching one from below. -/
theorem bernoulli_sampling_hausdorff_not_tendsto (θ : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ico (0 : ℝ) 1) :
    ¬ Filter.Tendsto (fun n => Metric.hausdorffDist
      (unifiedOperatorRegion (bernoulliScore θ) ⟨(β n).property.1, (β n).property.2.le⟩)
      (unifiedOperatorRegion (bernoulliScore θ) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)))
      Filter.atTop (nhds (0 : ℝ)) := by
  intro ht
  obtain ⟨c, hc, hb⟩ := bernoulli_sampling_hausdorff_gap θ
  have hz : c ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall fun n => hb (β n))
  linarith
end FormalDP
end

end
