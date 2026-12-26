import FormalDP.Papers.PreciseEfficiency.Reductions.Scalar.Information

/-! # Reductions / Scalar / Influence -/


noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP
variable {X : Type*} [MeasurableSpace X]

/-- Feasible centered scalar influence with unit score cross moment and a
positive global diameter certificate. The width is optimized, not fixed. -/
structure ScalarInfluence (μ : Measure X) (S : X → ℝ) where
  toFun : X → ℝ
  measurable_toFun : Measurable toFun
  memLp : MemLp toFun 2 μ
  mean_zero : (∫ x, toFun x ∂μ) = 0
  cross_one : (∫ x, S x * toFun x ∂μ) = 1
  width : ℝ
  width_pos : 0 < width
  diameter_le : DiameterLE toFun width

namespace ScalarInfluence
variable {μ : Measure X} {S : X → ℝ} [IsProbabilityMeasure μ]

/-- Quadratic influence objective with the chosen global diameter bound. -/
def objective (ψ : ScalarInfluence μ S) (β : ℝ) : ℝ :=
  β * (∫ x, (ψ.toFun x)^2 ∂μ) + (1-β)/2 * ψ.width^2

/-- Every feasible influence gives an actual unit-diameter statistic. -/
def statistic (ψ : ScalarInfluence μ S) : UnitDiameterStatistic X ℝ :=
  statisticOfDiameter ψ.toFun ψ.measurable_toFun ψ.width_pos ψ.diameter_le

omit [IsProbabilityMeasure μ] in
theorem statistic_cross (ψ : ScalarInfluence μ S) :
    (∫ x, S x * ψ.statistic.toFun x ∂μ) = ψ.width⁻¹ := by
  change (∫ x, S x * (ψ.width⁻¹ * ψ.toFun x) ∂μ) = _
  simp_rw [mul_left_comm (S _)]
  rw [integral_const_mul, ψ.cross_one, mul_one]

/-- The influence normalization is exact, including the noise penalty. -/
theorem statistic_objective (ψ : ScalarInfluence μ S) (β : ℝ) :
    scalarVarianceObjective μ S ψ.statistic.toFun β = ψ.objective β := by
  unfold scalarVarianceObjective
  rw [ψ.statistic_cross]
  have hv : variance ψ.statistic.toFun μ = ψ.width⁻¹^2 * variance ψ.toFun μ :=
    variance_const_mul _ _ _
  rw [hv, variance_eq_sub ψ.memLp, ψ.mean_zero]
  simp only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), sub_zero]
  unfold objective
  field_simp [ψ.width_pos.ne']

end ScalarInfluence

variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- Center and normalize an actual statistic by its nonzero score covariance.
The absolute covariance controls the global diameter for either sign. -/
def normalizedScalarInfluence (S : X → ℝ) (hSLp : MemLp S 2 μ)
    (hSzero : (∫ x, S x ∂μ) = 0) (Φ : UnitDiameterStatistic X ℝ)
    (hc : (∫ x, S x * Φ.toFun x ∂μ) ≠ 0) : ScalarInfluence μ S where
  toFun x := (Φ.toFun x - ∫ y, Φ.toFun y ∂μ) / (∫ y, S y * Φ.toFun y ∂μ)
  measurable_toFun := (Φ.measurable_toFun.sub_const _).div_const _
  memLp := by
    simpa only [div_eq_mul_inv, Pi.sub_apply] using ((Φ.memLp μ 2).sub (memLp_const _)).mul_const
      (∫ y, S y * Φ.toFun y ∂μ)⁻¹
  mean_zero := by
    rw [integral_div, integral_sub (Φ.memLp μ 2 |>.integrable (by norm_num)) (integrable_const _)]
    simp
  cross_one := by
    have hprod : Integrable (fun x => S x * Φ.toFun x) μ :=
      memLp_one_iff_integrable.mp (hSLp.mul (Φ.memLp μ 2))
    have he : (fun x => S x * ((Φ.toFun x - ∫ y, Φ.toFun y ∂μ) /
        (∫ y, S y * Φ.toFun y ∂μ))) =
      (fun x => (S x * Φ.toFun x - S x * (∫ y, Φ.toFun y ∂μ)) /
        (∫ y, S y * Φ.toFun y ∂μ)) := by funext x; ring
    rw [he, integral_div, integral_sub hprod
      ((hSLp.integrable (by norm_num)).mul_const _), integral_mul_const, hSzero]
    simpa using div_self hc
  width := |∫ y, S y * Φ.toFun y ∂μ|⁻¹
  width_pos := inv_pos.mpr (abs_pos.mpr hc)
  diameter_le := by
    intro x y
    rw [Real.norm_eq_abs]
    have he : (Φ.toFun x - ∫ z, Φ.toFun z ∂μ) / (∫ z, S z * Φ.toFun z ∂μ) -
        (Φ.toFun y - ∫ z, Φ.toFun z ∂μ) / (∫ z, S z * Φ.toFun z ∂μ) =
        (Φ.toFun x - Φ.toFun y) / (∫ z, S z * Φ.toFun z ∂μ) := by ring
    rw [he, abs_div]
    have hΦ := Φ.diameter_le x y
    rw [Real.norm_eq_abs] at hΦ
    simpa only [one_div] using div_le_div_of_nonneg_right hΦ (abs_nonneg _)

/-- Centering and covariance normalization preserve the full objective exactly. -/
theorem normalizedScalarInfluence_objective (S : X → ℝ) (hSLp : MemLp S 2 μ)
    (hSzero : (∫ x, S x ∂μ) = 0) (Φ : UnitDiameterStatistic X ℝ)
    (hc : (∫ x, S x * Φ.toFun x ∂μ) ≠ 0) (β : ℝ) :
    (normalizedScalarInfluence S hSLp hSzero Φ hc).objective β =
      scalarVarianceObjective μ S Φ.toFun β := by
  let ψ := normalizedScalarInfluence S hSLp hSzero Φ hc
  have hv := variance_eq_sub ψ.memLp
  rw [ψ.mean_zero] at hv
  simp only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), sub_zero] at hv
  have hv' : variance ψ.toFun μ = variance Φ.toFun μ * (∫ x, S x * Φ.toFun x ∂μ)⁻¹^2 := by
    change variance (fun x => (Φ.toFun x - ∫ y, Φ.toFun y ∂μ) /
      (∫ y, S y * Φ.toFun y ∂μ)) μ = _
    simp only [div_eq_mul_inv]
    rw [variance_mul_const, variance_sub_const Φ.measurable_toFun.aestronglyMeasurable]
  change β * (∫ x, (ψ.toFun x)^2 ∂μ) + (1-β)/2 * ψ.width^2 = _
  rw [← hv, hv']
  change β * (variance Φ.toFun μ * (∫ x, S x * Φ.toFun x ∂μ)⁻¹^2) +
    (1-β)/2 * |∫ x, S x * Φ.toFun x ∂μ|⁻¹^2 = _
  simp only [inv_pow, sq_abs]
  unfold scalarVarianceObjective
  ring

/-- Exact normalized-influence variational reformulation. Positive widths
range over all global diameter certificates, and zero-covariance statistics
remain excluded on the original side. -/
theorem scalarVarianceObjective_iInf_eq_influence (S : X → ℝ) (hSLp : MemLp S 2 μ)
    (hSzero : (∫ x, S x ∂μ) = 0) (β : ℝ) :
    (⨅ Φ : UnitDiameterStatistic X ℝ, ⨅ (_ : (∫ x, S x * Φ.toFun x ∂μ) ≠ 0),
      ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β)) =
      ⨅ ψ : ScalarInfluence μ S, ENNReal.ofReal (ψ.objective β) := by
  apply le_antisymm
  · apply le_iInf
    intro ψ
    have hc : (∫ x, S x * ψ.statistic.toFun x ∂μ) ≠ 0 := by
      rw [ψ.statistic_cross]
      exact inv_ne_zero ψ.width_pos.ne'
    apply iInf_le_of_le ψ.statistic
    apply iInf_le_of_le hc
    rw [ψ.statistic_objective]
  · apply le_iInf
    intro Φ
    apply le_iInf
    intro hc
    apply iInf_le_of_le (normalizedScalarInfluence S hSLp hSzero Φ hc)
    rw [normalizedScalarInfluence_objective]

end FormalDP
end

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FormalDP
namespace ScalarInfluence
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : X → ℝ}
  [IsProbabilityMeasure μ]

/-- Actual diameter over every input, not just an essential range. -/
def diameter (ψ : ScalarInfluence μ S) : ℝ := Metric.diam (Set.range ψ.toFun)

omit [IsProbabilityMeasure μ] in
theorem bounded_range (ψ : ScalarInfluence μ S) : Bornology.IsBounded (Set.range ψ.toFun) :=
  Metric.isBounded_range_iff.mpr ⟨ψ.width, fun x y => by
    simpa only [dist_eq_norm] using ψ.diameter_le x y⟩

omit [IsProbabilityMeasure μ] in
theorem diameter_le_width (ψ : ScalarInfluence μ S) : ψ.diameter ≤ ψ.width := by
  apply Metric.diam_le_of_forall_dist_le ψ.width_pos.le
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  simpa only [dist_eq_norm] using ψ.diameter_le x y

theorem diameter_pos (ψ : ScalarInfluence μ S) : 0 < ψ.diameter := by
  by_contra hn
  have hd : ψ.diameter ≤ 0 := le_of_not_gt hn
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let x₀ : X := Classical.arbitrary X
  have hconst : ψ.toFun = fun _ => ψ.toFun x₀ := by
    funext x
    apply dist_le_zero.mp
    exact (Metric.dist_le_diam_of_mem ψ.bounded_range ⟨x, rfl⟩ ⟨x₀, rfl⟩).trans hd
  have hz : ψ.toFun x₀ = 0 := by
    have hm := ψ.mean_zero
    rw [hconst] at hm
    simpa using hm
  have hc := ψ.cross_one
  rw [hconst, hz] at hc
  simp at hc

/-- Tightening the stored bound leaves the influence and both moments unchanged. -/
def minimalWidth (ψ : ScalarInfluence μ S) : ScalarInfluence μ S :=
  { ψ with
    width := ψ.diameter
    width_pos := ψ.diameter_pos
    diameter_le := fun x y => by
      simpa only [dist_eq_norm, diameter] using
        Metric.dist_le_diam_of_mem ψ.bounded_range (Set.mem_range_self x) (Set.mem_range_self y) }

/-- The manuscript influence objective uses the true global diameter. -/
def intrinsicObjective (ψ : ScalarInfluence μ S) (β : ℝ) : ℝ :=
  β * (∫ x, (ψ.toFun x)^2 ∂μ) + (1-β)/2 * ψ.diameter^2

theorem minimalWidth_objective (ψ : ScalarInfluence μ S) (β : ℝ) :
    ψ.minimalWidth.objective β = ψ.intrinsicObjective β := rfl

theorem intrinsicObjective_le (ψ : ScalarInfluence μ S) {β : ℝ} (hβ : β ≤ 1) :
    ψ.intrinsicObjective β ≤ ψ.objective β := by
  unfold intrinsicObjective objective
  have hd : ψ.diameter^2 ≤ ψ.width^2 := by
    nlinarith [ψ.diameter_pos, ψ.width_pos, ψ.diameter_le_width]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by linarith))

end ScalarInfluence
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Optimizing positive diameter certificates is exactly equivalent to using
the true diameter. Unit score covariance rules out diameter zero. -/
theorem scalarInfluence_iInf_eq_intrinsic (S : X → ℝ) {β : ℝ} (hβ : β ≤ 1) :
    (⨅ ψ : ScalarInfluence μ S, ENNReal.ofReal (ψ.objective β)) =
      ⨅ ψ : ScalarInfluence μ S, ENNReal.ofReal (ψ.intrinsicObjective β) := by
  apply le_antisymm
  · apply le_iInf
    intro ψ
    apply iInf_le_of_le ψ.minimalWidth
    rw [ψ.minimalWidth_objective]
  · apply le_iInf
    intro ψ
    exact iInf_le_of_le ψ (ENNReal.ofReal_le_ofReal (ψ.intrinsicObjective_le hβ))

/-- The exact normalized influence formulation of the scalar quotient problem.
Manuscript: `eq:trans-scalar-influence`. -/
theorem scalarVarianceObjective_iInf_eq_intrinsicInfluence (S : X → ℝ)
    (hSLp : MemLp S 2 μ) (hSzero : (∫ x, S x ∂μ) = 0) {β : ℝ} (hβ : β ≤ 1) :
    (⨅ Φ : UnitDiameterStatistic X ℝ, ⨅ (_ : (∫ x, S x * Φ.toFun x ∂μ) ≠ 0),
      ENNReal.ofReal (scalarVarianceObjective μ S Φ.toFun β)) =
      ⨅ ψ : ScalarInfluence μ S, ENNReal.ofReal (ψ.intrinsicObjective β) := by
  rw [scalarVarianceObjective_iInf_eq_influence S hSLp hSzero β,
    scalarInfluence_iInf_eq_intrinsic S hβ]

/-- The true unified constant equals the normalized influence infimum, with
its full global diameter penalty. No clipping or multiplier existence is assumed. -/
theorem scalar_unifiedConstant_eq_influence (s : Score μ 1)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    unifiedEfficiencyConstant s (1 : Matrix (Fin 1) (Fin 1) ℝ) ⟨hb0, hb1.le⟩ =
      ⨅ ψ : ScalarInfluence μ S, ENNReal.ofReal (ψ.intrinsicObjective β) := by
  rw [scalar_unifiedConstant_eq_iInf s hI hb0 hb1]
  apply scalarVarianceObjective_iInf_eq_intrinsicInfluence _ _ _ hb1.le
  · exact MemLp.ae_eq (directionalScore_ae_eq s _) (s.memLp.inner_const _)
  · rw [← integral_congr_ae (directionalScore_ae_eq s _)]
    exact score_mean_inner s _

/-- Scalar target pullback weight in the exact normalized influence formula. -/
theorem scalar_targetConstant_eq_influence (s : Score μ 1) (d : ℝ)
    (hI : (operatorMatrix 1 (fisherInformation s)).PosDef)
    {β : ℝ} (hb0 : 0 ≤ β) (hb1 : β < 1) :
    let S := measurableDirectionalScore s (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    unifiedEfficiencyConstant s (d^2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ⟨hb0, hb1.le⟩ =
      ENNReal.ofReal (d^2) *
      ⨅ ψ : ScalarInfluence μ S, ENNReal.ofReal (ψ.intrinsicObjective β) := by
  rw [unifiedEfficiencyConstant_smul_weight s _ (sq_nonneg d),
    scalar_unifiedConstant_eq_influence s hI hb0 hb1]

end FormalDP
end
